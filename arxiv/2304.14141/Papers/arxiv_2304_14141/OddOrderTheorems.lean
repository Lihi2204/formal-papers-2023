module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Konstantinos Gaitanas, "On subset sums of
   $\mathbb{Z}_n^{\times}$ which are equally distributed modulo $n$", arXiv:2304.14141 (v1),
   https://arxiv.org/abs/2304.14141, DOI: https://doi.org/10.1007/s00013-023-01853-2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_14141.ChatterjeeDhillon
public import Papers.arxiv_2304_14141.ChatterjeeDhillonPart2
public import Papers.arxiv_2304_14141.CountingSets
public import Papers.arxiv_2304_14141.MainTheorem

/-!
# End-to-End Odd-Order Structure and Counting Theorems

This module combines the analytic linear-independence results of `ChatterjeeDhillon.lean` and
`ChatterjeeDhillonPart2.lean`, the signed-block decomposition and converse results of
`MainTheorem.lean`, and the orbit/congruence counting machinery of `CountingSets.lean` to prove
the complete end-to-end odd-order theorems of `arXiv:2304.14141v1`:

1. **Theorem 2.3, Part 1 (odd order $r$)** (`theorem_2_3_part1_of_odd_orderOfTwoMod`,
   `theorem_2_3_part1_finset_of_odd_orderOfTwoMod`): when $q \ge 3$ is an odd prime power and
   $r = \mathrm{orderOfTwoMod}\,q$ is odd, every multiset (and every finite set) of units in
   $\mathbb{Z}_q^{\times}$ with equally distributed non-empty subset sums decomposes into
   $r$-element signed geometric progression blocks with ratio $\pm 2$.
2. **Theorem 2.3, Part 2 (odd order $r$)** (`theorem_2_3_part2_of_odd_orderOfTwoMod`,
   `theorem_2_3_part2_repaired_of_odd_orderOfTwoMod`): when $q \ge 3$ is odd,
   $r = \mathrm{orderOfTwoMod}\,q$ is odd, $q$ satisfies the repaired arithmetic criterion
   `ChatterjeeDhillonPart2RepairedCond q` (equivalently $L_2 \cup \{\pi\}$ is linearly independent
   over $\overline{\mathbb{Q}}$), and $A$ avoids $\{1, (q-1)/2, (q+1)/2, q-1\}$, $A$ decomposes
   into $r$-element signed geometric progression blocks with ratio $\pm 2$. Joint non-vacuity is
   witnessed at $q = 161 = 7 \cdot 23$ (`theorem_2_3_part2_repaired_hypotheses_nonempty`).
3. **Theorem 3.2, Case 1 (odd order $r$)** (`theorem_3_2_odd_order`): when $q \ge 3$ is an odd
   prime power and $r = \mathrm{orderOfTwoMod}\,q$ is odd, the number $\mathcal{E}(q)$ of
   non-empty subsets $A \subseteq \mathbb{Z}_q^{\times}$ whose non-empty subset sums are equally
   distributed modulo $q$ satisfies
   $\mathcal{E}(q) = \frac{1}{q}\left((2^r + 2)^{\varphi(q)/(2r)} +
   (q - 1) \cdot 3^{\varphi(q)/(2r)}\right) - 1$.

## Main declarations

- `Papers.arxiv_2304_14141.theorem_2_3_part1_of_odd_orderOfTwoMod`
- `Papers.arxiv_2304_14141.theorem_2_3_part1_finset_of_odd_orderOfTwoMod`
- `Papers.arxiv_2304_14141.theorem_2_3_part2_of_odd_orderOfTwoMod`
- `Papers.arxiv_2304_14141.theorem_2_3_part2_repaired_of_odd_orderOfTwoMod`
- `Papers.arxiv_2304_14141.theorem_2_3_part2_repaired_hypotheses_nonempty`
- `Papers.arxiv_2304_14141.theorem_3_2_odd_order`

## Source correspondence

- `main.tex` (`arXiv:2304.14141v1`):
  - Lines 116–129 (Theorem 2.3, odd-order case):
    `theorem_2_3_part1_of_odd_orderOfTwoMod`, `theorem_2_3_part1_finset_of_odd_orderOfTwoMod`,
    `theorem_2_3_part2_of_odd_orderOfTwoMod`,
    `theorem_2_3_part2_repaired_of_odd_orderOfTwoMod`.
  - Lines 186–197 (Theorem 3.2, Case 1 odd $r$):
    `theorem_3_2_odd_order`.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2304_14141

/-! ### 1. End-to-End Theorem 2.3 for Odd Multiplicative Order $r$ -/

section OddOrderTheorem2_3

private lemma val_coprime_of_isUnit {q : ℕ} (hq : 3 ≤ q) {a : ZMod q} (ha : IsUnit a) :
    a.val.Coprime q := by
  have : NeZero q := ⟨by omega⟩
  rcases ha with ⟨u, rfl⟩
  exact ZMod.val_coe_unit_coprime u

private lemma foldedResidue_mem_cyclotomicLogIndices1_of_isUnit {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) {a : ZMod q} (ha : IsUnit a) :
    foldedResidue q a.val ∈ cyclotomicLogIndices1 q :=
  foldedResidue_mem_cyclotomicLogIndices1 hq hodd (val_coprime_of_isUnit hq ha)

private lemma foldedResidue_two_mul_mem_cyclotomicLogIndices1_of_isUnit {q : ℕ} (hq : 3 ≤ q)
    (hodd : Odd q) {a : ZMod q} (ha : IsUnit a) :
    foldedResidue q (2 * a.val) ∈ cyclotomicLogIndices1 q :=
  foldedResidue_mem_cyclotomicLogIndices1 hq hodd
    ((Nat.coprime_two_left.mpr hodd).mul_left (val_coprime_of_isUnit hq ha))

/-- **Theorem 2.3, Part 1 for odd multiplicative order $r$ (`\label{mtheor}`, `main.tex:116-126`)**:
if $q \ge 3$ is an odd prime power, $r = \mathrm{orderOfTwoMod}\,q$ is odd, and
$A : \mathrm{Multiset}\,(\mathrm{ZMod}\,q)$ consists of units with non-empty subset sums equally
distributed modulo $q$, then $A$ decomposes as a sum of signed $\pm 2^{j-1}$ blocks of size $r$. -/
theorem theorem_2_3_part1_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hpp : IsPrimePow q) (hr : Odd (orderOfTwoMod q))
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (hA : IsZModEquidistributed q A) :
    ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
      A = ∑ i : Fin t, B i ∧
      ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i) := by
  have hli : LinearIndependent ℚ
      (fun b : cyclotomicLogIndices1 q ↦
        Real.log (2 * Real.sin ((b.1 : ℝ) * Real.pi / (q : ℝ)))) := by
    simpa only [cyclotomicLogVal_def] using
      (linearIndependent_rat_cyclotomicLogVal1_iff_isPrimePow hq hodd).mpr hpp
  have hinv := map_foldedResidue_two_mul_eq_of_linearIndependent hq hunits hA
    (fun a ha ↦ foldedResidue_two_mul_mem_cyclotomicLogIndices1_of_isUnit hq hodd (hunits a ha))
    (fun a ha ↦ foldedResidue_mem_cyclotomicLogIndices1_of_isUnit hq hodd (hunits a ha))
    hli
  exact exists_signedPowTwoMultiset_decomposition_of_odd_orderOfTwoMod hq hodd hr hunits hinv

/-- **Theorem 2.3, Part 1 (Finset version, odd order $r$)**: for an odd prime power $q \ge 3$ with
odd $r = \mathrm{orderOfTwoMod}\,q$, any finite set $A \subseteq \mathbb{Z}_q^{\times}$ whose
non-empty subset sums are equally distributed modulo $q$ partitions into pairwise disjoint
$r$-element signed geometric progression blocks `B i` with ratio $\pm 2$. -/
theorem theorem_2_3_part1_finset_of_odd_orderOfTwoMod {q : ℕ} [NeZero q] (hq : 3 ≤ q)
    (hodd : Odd q) (hpp : IsPrimePow q) (hr : Odd (orderOfTwoMod q))
    {A : Finset (ZMod q)} (hsub : A ⊆ zmodUnitsFinset q)
    (hA : IsFinsetEquidistributedMod q A) :
    ∃ (t : ℕ) (B : Fin t → Finset (ZMod q)) (b : Fin t → ZMod q),
      Pairwise (fun i j ↦ Disjoint (B i) (B j)) ∧
      A = Finset.univ.biUnion B ∧
      ∀ i : Fin t, IsSignedPowTwoFinset q (orderOfTwoMod q) (B i) (b i) := by
  have hunits : ∀ a ∈ A.val, IsUnit a :=
    fun a ha ↦ mem_zmodUnitsFinset_iff.mp (hsub ha)
  obtain ⟨t, M, b, hA_eq, hM⟩ := theorem_2_3_part1_of_odd_orderOfTwoMod hq hodd hpp hr hunits
    ((isFinsetEquidistributedMod_iff q A).mp hA)
  have hnodup_sum : (∑ i : Fin t, M i).Nodup := hA_eq ▸ A.nodup
  have hnodup_i : ∀ i : Fin t, (M i).Nodup := fun i ↦ by
    have hle : M i ≤ ∑ j : Fin t, M j :=
      Finset.single_le_sum (f := M) (fun j _ ↦ Multiset.zero_le (M j)) (Finset.mem_univ i)
    exact Multiset.nodup_of_le hle hnodup_sum
  let B : Fin t → Finset (ZMod q) := fun i ↦ ⟨M i, hnodup_i i⟩
  have hdisj : Pairwise (fun i j ↦ Disjoint (B i) (B j)) := by
    intro i j hij
    rw [Finset.disjoint_left]
    intro x hxi hxj
    have hle : M i + M j ≤ ∑ k : Fin t, M k := by
      have hpair : ({i, j} : Finset (Fin t)) ⊆ Finset.univ := Finset.subset_univ _
      have hsum_le := Finset.sum_le_sum_of_subset (f := M) hpair
      rwa [Finset.sum_pair hij] at hsum_le
    have hnodup_pair : (M i + M j).Nodup := Multiset.nodup_of_le hle hnodup_sum
    exact Multiset.disjoint_left.mp (Multiset.nodup_add.mp hnodup_pair).2.2 hxi hxj
  have hbiUnion : A = Finset.univ.biUnion B := by
    ext x
    rw [Finset.mem_biUnion]
    have hmem : x ∈ A ↔ x ∈ ∑ i : Fin t, M i := by
      change x ∈ A.val ↔ _; rw [hA_eq]
    rw [hmem]
    constructor
    · intro hx
      have hx' : x ∈ (Finset.univ : Finset (Fin t)).val.bind M := by
        have hbind : ∀ S : Finset (Fin t), ∑ i ∈ S, M i = S.val.bind M := fun S ↦ by
          induction S using Finset.induction_on with
          | empty => simp
          | @insert a S ha ih =>
            rw [Finset.sum_insert ha, Finset.insert_val_of_notMem ha, Multiset.cons_bind, ih]
        rwa [← hbind Finset.univ]
      rcases Multiset.mem_bind.mp hx' with ⟨i, _, hxi⟩
      exact ⟨i, Finset.mem_univ i, hxi⟩
    · rintro ⟨i, _, hxi⟩
      have hle : M i ≤ ∑ j : Fin t, M j :=
        Finset.single_le_sum (f := M) (fun j _ ↦ Multiset.zero_le (M j)) (Finset.mem_univ i)
      exact Multiset.mem_of_le hle hxi
  exact ⟨t, B, b, hdisj, hbiUnion, fun i ↦ (isSignedPowTwoFinset_iff q _ (B i) (b i)).mpr (hM i)⟩

/-- **Theorem 2.3, Part 2 for odd order $r$ (`\label{mtheor}`, `main.tex:120, 127`)**:
if $q \ge 3$ is odd, $r = \mathrm{orderOfTwoMod}\,q$ is odd, $L_2 \cup \{\pi\}$ is linearly
independent over $\overline{\mathbb{Q}}$, and $A$ is a multiset of units in $\mathbb{Z}_q^{\times}$
avoiding $\{1, (q-1)/2, (q+1)/2, q-1\}$ with equally distributed non-empty subset sums, then $A$
decomposes into $r$-element signed geometric progression blocks with ratio $\pm 2$. -/
theorem theorem_2_3_part2_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hr : Odd (orderOfTwoMod q))
    (hli : LinearIndependent (integralClosure ℚ ℂ) (cyclotomicLogFamily2 q))
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (h1 : (1 : ZMod q) ∉ A) (hm1 : (-1 : ZMod q) ∉ A)
    (hhalf1 : (((q - 1) / 2 : ℕ) : ZMod q) ∉ A)
    (hhalf2 : (((q + 1) / 2 : ℕ) : ZMod q) ∉ A)
    (hA : IsZModEquidistributed q A) :
    ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
      A = ∑ i : Fin t, B i ∧
      ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i) := by
  have : NeZero q := ⟨by omega⟩
  have hli_rat : LinearIndependent ℚ
      (fun b : cyclotomicLogIndices2 q ↦
        Real.log (2 * Real.sin ((b.1 : ℝ) * Real.pi / (q : ℝ)))) := by
    simpa only [cyclotomicLogVal_def] using
      (linearIndependent_cyclotomicLogFamily2_iff_rat q).mp hli
  have hmem2 : ∀ a ∈ A, foldedResidue q a.val ∈ cyclotomicLogIndices2 q := by
    intro a ha
    have h1mem := foldedResidue_mem_cyclotomicLogIndices1_of_isUnit hq hodd (hunits a ha)
    rw [mem_cyclotomicLogIndices1_iff] at h1mem
    rw [mem_cyclotomicLogIndices2_iff]
    refine ⟨⟨?_, h1mem.1.2⟩, h1mem.2⟩
    by_contra hlt2
    have hfeq : foldedResidue q a.val = 1 := by omega
    rcases (foldedResidue_eq_one_iff hq (ZMod.val_lt a)).mp hfeq with hval1 | hvalm1
    · have ha1 : a = 1 := by
        rw [← ZMod.natCast_zmod_val a, hval1, Nat.cast_one]
      exact h1 (ha1 ▸ ha)
    · have ham1 : a = -1 := by
        rw [← ZMod.natCast_zmod_val a, hvalm1, Nat.cast_sub (by omega : 1 ≤ q),
          ZMod.natCast_self, Nat.cast_one, zero_sub]
      exact hm1 (ham1 ▸ ha)
  have hmem2_two : ∀ a ∈ A, foldedResidue q (2 * a.val) ∈ cyclotomicLogIndices2 q := by
    intro a ha
    have h1mem := foldedResidue_two_mul_mem_cyclotomicLogIndices1_of_isUnit hq hodd (hunits a ha)
    rw [mem_cyclotomicLogIndices1_iff] at h1mem
    rw [mem_cyclotomicLogIndices2_iff]
    refine ⟨⟨?_, h1mem.1.2⟩, h1mem.2⟩
    by_contra hlt2
    have hfeq : foldedResidue q (2 * a.val) = 1 := by omega
    rcases (foldedResidue_two_mul_eq_one_iff hq hodd (ZMod.val_lt a)).mp hfeq with hv1 | hv2
    · have ha1 : a = (((q - 1) / 2 : ℕ) : ZMod q) := by
        rw [← ZMod.natCast_zmod_val a, hv1]
      exact hhalf1 (ha1 ▸ ha)
    · have ha2 : a = (((q + 1) / 2 : ℕ) : ZMod q) := by
        rw [← ZMod.natCast_zmod_val a, hv2]
      exact hhalf2 (ha2 ▸ ha)
  have hinv :=
    map_foldedResidue_two_mul_eq_of_linearIndependent hq hunits hA hmem2_two hmem2 hli_rat
  exact exists_signedPowTwoMultiset_decomposition_of_odd_orderOfTwoMod hq hodd hr hunits hinv

/-- **Theorem 2.3, Part 2 under the repaired arithmetic criterion of Theorem 2.2, Part 2
(`\label{mtheor}`, `main.tex:120, 127`)**: if $q \ge 3$ is an odd composite integer satisfying
`ChatterjeeDhillonPart2RepairedCond q` with odd $r = \mathrm{orderOfTwoMod}\,q$, and $A$ is a
multiset of units in $\mathbb{Z}_q^{\times}$ avoiding $\{1, (q-1)/2, (q+1)/2, q-1\}$ with equally
distributed non-empty subset sums, then $A$ decomposes into $r$-element signed geometric
progression blocks with ratio $\pm 2$. -/
theorem theorem_2_3_part2_repaired_of_odd_orderOfTwoMod {q : ℕ} (hq : 3 ≤ q) (hodd : Odd q)
    (hcard : 2 ≤ q.primeFactors.card) (hcond : ChatterjeeDhillonPart2RepairedCond q)
    (hr : Odd (orderOfTwoMod q))
    {A : Multiset (ZMod q)} (hunits : ∀ a ∈ A, IsUnit a)
    (h1 : (1 : ZMod q) ∉ A) (hm1 : (-1 : ZMod q) ∉ A)
    (hhalf1 : (((q - 1) / 2 : ℕ) : ZMod q) ∉ A)
    (hhalf2 : (((q + 1) / 2 : ℕ) : ZMod q) ∉ A)
    (hA : IsZModEquidistributed q A) :
    ∃ (t : ℕ) (B : Fin t → Multiset (ZMod q)) (b : Fin t → ZMod q),
      A = ∑ i : Fin t, B i ∧
      ∀ i : Fin t, IsSignedPowTwoMultiset q (orderOfTwoMod q) (B i) (b i) :=
  theorem_2_3_part2_of_odd_orderOfTwoMod hq hodd hr
    ((theorem_2_2_part2_repaired hq hodd hcard).mpr hcond)
    hunits h1 hm1 hhalf1 hhalf2 hA

private lemma orderOf_zmod_eq_of_pow {n a k : ℕ} (hk : 0 < k)
    (hpow : (a : ZMod n) ^ k = 1)
    (hmin : ∀ m < k, 0 < m → (a : ZMod n) ^ m ≠ 1) :
    orderOf (a : ZMod n) = k := by
  have hle : orderOf (a : ZMod n) ≤ k := orderOf_le_of_pow_eq_one hk hpow
  have hpos : 0 < orderOf (a : ZMod n) :=
    orderOf_pos_iff.mpr (isOfFinOrder_iff_pow_eq_one.mpr ⟨k, hk, hpow⟩)
  by_contra hne
  exact hmin _ (lt_of_le_of_ne hle hne) hpos (pow_orderOf_eq_one _)

private lemma orderOfTwoMod_161 : orderOfTwoMod 161 = 33 := by
  rw [orderOfTwoMod_def]
  exact orderOf_zmod_eq_of_pow (by omega) (by decide)
    (fun m hm h0 ↦ by interval_cases m <;> decide)

private lemma primeFactors_161 : (161 : ℕ).primeFactors = {7, 23} := by
  rw [show (161 : ℕ) = 7 * 23 by norm_num, Nat.primeFactors_mul (by omega) (by omega),
    Nat.Prime.primeFactors (by decide : Nat.Prime 7),
    Nat.Prime.primeFactors (by decide : Nat.Prime 23)]
  rfl

private lemma chatterjeeDhillonPart2RepairedCond_161 :
    ChatterjeeDhillonPart2RepairedCond 161 := by
  rw [chatterjeeDhillonPart2RepairedCond_def]
  left
  rw [chatterjeeDhillonCondI_Repaired_def]
  refine ⟨7, 23, 1, 1, by decide, by decide, by decide, by decide, by decide,
    le_refl 1, le_refl 1, by decide, Or.inl ⟨by decide, by decide, Or.inl ⟨?_, ?_⟩⟩⟩
  · rw [pow_one, isPrimitiveRootMod_iff]
    refine ⟨by decide, ?_⟩
    rw [show (23 : ℕ).totient = 22 by decide]
    exact orderOf_zmod_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)
  · rw [pow_one, PaperLib.ZMod.isSemiPrimitiveRootMod_iff_orderOf_eq (by omega),
      Int.cast_natCast]
    refine ⟨by decide, ?_⟩
    rw [show (7 : ℕ).totient / 2 = 3 by decide]
    exact orderOf_zmod_eq_of_pow (by omega) (by decide)
      (fun m hm h0 ↦ by interval_cases m <;> decide)

/-- Joint non-vacuity witness for `theorem_2_3_part2_repaired_of_odd_orderOfTwoMod`:
at $q = 161 = 7 \cdot 23$, `orderOfTwoMod 161 = 33` is odd, `ChatterjeeDhillonPart2RepairedCond 161`
holds, and the non-empty $33$-element coset $A = \{3 \cdot 2^j : 0 \le j < 33\} \subseteq
\mathbb{Z}_{161}^{\times}$ is equidistributed modulo $161$ and avoids $\{1, 80, 81, 160\}$. -/
theorem theorem_2_3_part2_repaired_hypotheses_nonempty :
    ∃ (q : ℕ) (A : Multiset (ZMod q)),
      3 ≤ q ∧ Odd q ∧ 2 ≤ q.primeFactors.card ∧ ChatterjeeDhillonPart2RepairedCond q ∧
      Odd (orderOfTwoMod q) ∧ A ≠ 0 ∧ (∀ a ∈ A, IsUnit a) ∧
      (1 : ZMod q) ∉ A ∧ (-1 : ZMod q) ∉ A ∧
      (((q - 1) / 2 : ℕ) : ZMod q) ∉ A ∧ (((q + 1) / 2 : ℕ) : ZMod q) ∉ A ∧
      IsZModEquidistributed q A := by
  have hodd161 : Odd 161 := by decide
  have h3unit : IsUnit (3 : ZMod 161) := by
    have hcop : Nat.Coprime 3 161 := by decide
    simpa [ZMod.coe_unitOfCoprime] using (ZMod.unitOfCoprime 3 hcop).isUnit
  refine ⟨161, (cosetPowTwoFinset 161 3).val, by omega, hodd161,
    by rw [primeFactors_161]; decide, chatterjeeDhillonPart2RepairedCond_161,
    by rw [orderOfTwoMod_161]; decide, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have hmem : (3 : ZMod 161) ∈ (cosetPowTwoFinset 161 3).val :=
      self_mem_cosetPowTwoFinset hodd161 (3 : ZMod 161)
    rw [h0] at hmem
    exact Multiset.notMem_zero _ hmem
  · intro a ha
    exact mem_zmodUnitsFinset_iff.mp (cosetPowTwoFinset_subset_units hodd161 h3unit ha)
  · change (1 : ZMod 161) ∉ cosetPowTwoFinset 161 3
    rw [cosetPowTwoFinset_def, orderOfTwoMod_161]; decide
  · change (-1 : ZMod 161) ∉ cosetPowTwoFinset 161 3
    rw [cosetPowTwoFinset_def, orderOfTwoMod_161]; decide
  · change (((161 - 1) / 2 : ℕ) : ZMod 161) ∉ cosetPowTwoFinset 161 3
    rw [cosetPowTwoFinset_def, orderOfTwoMod_161]; decide
  · change (((161 + 1) / 2 : ℕ) : ZMod 161) ∉ cosetPowTwoFinset 161 3
    rw [cosetPowTwoFinset_def, orderOfTwoMod_161]; decide
  · exact (isFinsetEquidistributedMod_iff 161 (cosetPowTwoFinset 161 3)).mp
      (isFinsetEquidistributedMod_cosetPowTwoFinset hodd161 h3unit)

end OddOrderTheorem2_3

/-! ### 2. End-to-End Theorem 3.2, Case 1 (Odd Multiplicative Order $r$) -/

section OddOrderTheorem3_2

private noncomputable def natToBoolVec (r x : ℕ) : Fin r → Bool :=
  if hx : x < 2 ^ r then
    Classical.choose
      ((bijOn_signVecToNat_range r).2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr hx)))
  else
    fun _ ↦ false

private lemma signVecToNat_natToBoolVec {r x : ℕ} (hx : x < 2 ^ r) :
    signVecToNat (natToBoolVec r x) = x := by
  dsimp only [natToBoolVec]
  rw [dite_eq_left_of_eq_true (eq_true hx)]
  exact (Classical.choose_spec
    ((bijOn_signVecToNat_range r).2.2 (Finset.mem_coe.mpr (Finset.mem_range.mpr hx)))).2

private lemma natToBoolVec_signVecToNat {r : ℕ} (ε : Fin r → Bool) :
    natToBoolVec r (signVecToNat ε) = ε :=
  injective_signVecToNat r (signVecToNat_natToBoolVec (signVecToNat_lt_two_pow ε))

private lemma signedPowTwoBlock_toFinset_subset_orbit {q : ℕ} (b : ZMod q)
    {ε : Fin (orderOfTwoMod q) → ℤ} (hε : IsSignedVec ε) :
    (signedPowTwoBlock q (orderOfTwoMod q) b ε).toFinset ⊆ signedPowTwoOrbit q b := by
  intro x hx
  rw [Multiset.mem_toFinset, signedPowTwoBlock_def, Multiset.mem_map] at hx
  rcases hx with ⟨j, _, rfl⟩
  rw [signedPowTwoOrbit_def, Finset.mem_union]
  rcases (isSignedVec_iff ε).mp hε j with h1 | hm1
  · left
    rw [h1, Int.cast_one, mul_one, cosetPowTwoFinset_def, Finset.mem_image]
    exact ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
  · right
    rw [hm1, Int.cast_neg, Int.cast_one, cosetPowTwoFinset_def, Finset.mem_image]
    exact ⟨j.1, Finset.mem_range.mpr j.2, by ring⟩

private lemma isFinsetEquidistributedMod_empty (q : ℕ) :
    IsFinsetEquidistributedMod q ∅ := by
  rw [isFinsetEquidistributedMod_iff, isZModEquidistributed_iff]
  intro m₁ m₂
  simp

private lemma isFinsetEquidistributedMod_signedPowTwoOrbit {q : ℕ} (hq : Odd q) (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    IsFinsetEquidistributedMod q (signedPowTwoOrbit q b) := by
  rw [signedPowTwoOrbit_def]
  exact isFinsetEquidistributedMod_disjoint_union
    (disjoint_cosetPowTwoFinset_neg_of_odd hq3 hr hb)
    (isFinsetEquidistributedMod_cosetPowTwoFinset hq hb)
    (isFinsetEquidistributedMod_cosetPowTwoFinset hq hb.neg)

private lemma isFinsetEquidistributedMod_biUnion {q : ℕ} {ι : Type*}
    (S : Finset ι) (f : ι → Finset (ZMod q))
    (hdisj : (S : Set ι).PairwiseDisjoint f)
    (heq : ∀ i ∈ S, IsFinsetEquidistributedMod q (f i)) :
    IsFinsetEquidistributedMod q (S.biUnion f) := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    rw [Finset.biUnion_empty]
    exact isFinsetEquidistributedMod_empty q
  | @insert a S ha ih =>
    rw [Finset.biUnion_insert]
    have hdisj_a : Disjoint (f a) (S.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    refine isFinsetEquidistributedMod_disjoint_union hdisj_a
      (heq a (Finset.mem_insert_self a S))
      (ih ?_ (fun i hi ↦ heq i (Finset.mem_insert_of_mem hi)))
    intro i hi j hj hij
    exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) hij

private lemma sum_cosetPowTwoFinset_eq_zero {q : ℕ} {b : ZMod q} (hb : IsUnit b) :
    ∑ x ∈ cosetPowTwoFinset q b, x = 0 := by
  have hinj : Set.InjOn (fun j : ℕ ↦ b * (2 : ZMod q) ^ j)
      (Finset.range (orderOfTwoMod q) : Set ℕ) := by
    intro i hi j hj h
    rw [Finset.mem_coe, Finset.mem_range, orderOfTwoMod_def] at hi hj
    exact pow_injOn_Iio_orderOf hi hj (hb.mul_left_cancel h)
  rw [cosetPowTwoFinset_def, Finset.sum_image hinj, ← Finset.mul_sum]
  have hgeom : ∀ m : ℕ, ∑ j ∈ Finset.range m, (2 : ZMod q) ^ j = (2 : ZMod q) ^ m - 1 := by
    intro m
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring
  rw [hgeom, two_pow_orderOfTwoMod_eq_one, sub_self, mul_zero]

private lemma sum_signedPowTwoOrbit_eq_zero {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b) :
    ∑ x ∈ signedPowTwoOrbit q b, x = 0 := by
  rw [signedPowTwoOrbit_def,
    Finset.sum_union (disjoint_cosetPowTwoFinset_neg_of_odd hq3 hr hb),
    sum_cosetPowTwoFinset_eq_zero hb, sum_cosetPowTwoFinset_eq_zero hb.neg, add_zero]

private lemma mem_toFinset_signedPowTwoBlock_boolToSign_iff {q : ℕ} (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) {b : ZMod q} (hb : IsUnit b)
    (ε : Fin (orderOfTwoMod q) → Bool) (j : Fin (orderOfTwoMod q)) :
    b * (2 : ZMod q) ^ (j : ℕ) ∈
      (signedPowTwoBlock q (orderOfTwoMod q) b (boolToSign ε)).toFinset ↔ ε j = true := by
  rw [Multiset.mem_toFinset, signedPowTwoBlock_def, Multiset.mem_map]
  constructor
  · rintro ⟨k, _, hk⟩
    cases hεk : ε k
    · exfalso
      have hsign : boolToSign ε k = -1 := by rw [boolToSign_def]; dsimp only; rw [hεk]; rfl
      rw [hsign, Int.cast_neg, Int.cast_one] at hk
      have hdisj := disjoint_cosetPowTwoFinset_neg_of_odd hq3 hr hb
      have hpos : b * (2 : ZMod q) ^ (j : ℕ) ∈ cosetPowTwoFinset q b := by
        rw [cosetPowTwoFinset_def]; exact Finset.mem_image.mpr ⟨j.1, Finset.mem_range.mpr j.2, rfl⟩
      have hneg : (-b) * (2 : ZMod q) ^ (k : ℕ) ∈ cosetPowTwoFinset q (-b) := by
        rw [cosetPowTwoFinset_def]; exact Finset.mem_image.mpr ⟨k.1, Finset.mem_range.mpr k.2, rfl⟩
      have heq : (-b) * (2 : ZMod q) ^ (k : ℕ) = b * (2 : ZMod q) ^ (j : ℕ) := by
        calc (-b) * (2 : ZMod q) ^ (k : ℕ)
            = b * (-1 : ZMod q) * (2 : ZMod q) ^ (k : ℕ) := by ring
          _ = b * (2 : ZMod q) ^ (j : ℕ) := hk
      exact Finset.disjoint_left.mp hdisj hpos (heq ▸ hneg)
    · have hsign : boolToSign ε k = 1 := by rw [boolToSign_def]; dsimp only; rw [hεk]; rfl
      rw [hsign, Int.cast_one, mul_one] at hk
      have hk_lt : (k : ℕ) < orderOf (2 : ZMod q) := by rw [← orderOfTwoMod_def]; exact k.2
      have hj_lt : (j : ℕ) < orderOf (2 : ZMod q) := by rw [← orderOfTwoMod_def]; exact j.2
      have hkj : k = j := Fin.ext (pow_injOn_Iio_orderOf hk_lt hj_lt (hb.mul_left_cancel hk))
      exact hkj ▸ hεk
  · intro hεj
    refine ⟨j, Finset.mem_univ j, ?_⟩
    have hsign : boolToSign ε j = 1 := by rw [boolToSign_def]; dsimp only; rw [hεj]; rfl
    rw [hsign, Int.cast_one, mul_one]

private lemma finset_biUnion_val_eq_sum {ι α : Type*} [DecidableEq α] (S : Finset ι)
    (f : ι → Finset α) (hdisj : (S : Set ι).PairwiseDisjoint f) :
    (S.biUnion f).val = ∑ i ∈ S, (f i).val := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S ha ih =>
    have hdisj_a : Disjoint (f a) (S.biUnion f) := by
      rw [Finset.disjoint_biUnion_right]
      intro i hi
      exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_self a S))
        (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi)) (fun h ↦ ha (h ▸ hi))
    rw [Finset.biUnion_insert, ← Finset.disjUnion_eq_union _ _ hdisj_a, Finset.disjUnion_val,
      Finset.sum_insert ha, ih]
    intro i hi j hj hij
    exact hdisj (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hi))
      (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hj)) hij

private lemma signVec_to_boolToSign {r : ℕ} {ε : Fin r → ℤ} (hε : IsSignedVec ε) :
    ∃ δ : Fin r → Bool, ε = boolToSign δ := by
  refine ⟨fun j ↦ decide (ε j = 1), ?_⟩
  ext j
  rw [boolToSign_def]
  rcases (isSignedVec_iff ε).mp hε j with h1 | hm1
  · simp [h1]
  · have hne : (-1 : ℤ) ≠ 1 := by decide
    simp [hm1, hne]

private lemma exists_leader_family_of_odd {q : ℕ} [NeZero q] (hq : Odd q) (hq3 : 3 ≤ q)
    (hr : Odd (orderOfTwoMod q)) :
    ∃ b : Fin (q.totient / (2 * orderOfTwoMod q)) → ZMod q,
      (∀ i, IsUnit (b i)) ∧
      Pairwise (fun i j ↦ Disjoint (signedPowTwoOrbit q (b i)) (signedPowTwoOrbit q (b j))) ∧
      Finset.univ.biUnion (fun i ↦ signedPowTwoOrbit q (b i)) = zmodUnitsFinset q := by
  let t := q.totient / (2 * orderOfTwoMod q)
  have hcard : Fintype.card (leaderOrbitFinset q) = t := by
    rw [Fintype.card_coe]
    exact card_leaderOrbitFinset_of_odd hq hq3 hr
  let e : Fin t ≃ leaderOrbitFinset q := (Fintype.equivFinOfCardEq hcard).symm
  have hrep : ∀ i : Fin t, ∃ x ∈ zmodUnitsFinset q, signedPowTwoOrbit q x = (e i).1 := by
    intro i
    have hmem : (e i).1 ∈ (zmodUnitsFinset q).image (signedPowTwoOrbit q) := by
      rw [← leaderOrbitFinset_def]
      exact (e i).2
    exact Finset.mem_image.mp hmem
  choose b hb_mem hb_orb using hrep
  refine ⟨b, fun i ↦ mem_zmodUnitsFinset_iff.mp (hb_mem i), ?_, ?_⟩
  · intro i j hij
    have hne : signedPowTwoOrbit q (b i) ≠ signedPowTwoOrbit q (b j) := by
      rw [hb_orb i, hb_orb j]
      intro heq
      exact hij (e.injective (Subtype.ext heq))
    exact (signedPowTwoOrbit_eq_or_disjoint hq (b i) (b j)).resolve_left hne
  · ext x
    rw [Finset.mem_biUnion]
    constructor
    · rintro ⟨i, _, hxi⟩
      exact signedPowTwoOrbit_subset_units hq (mem_zmodUnitsFinset_iff.mp (hb_mem i)) hxi
    · intro hx
      have horb : signedPowTwoOrbit q x ∈ leaderOrbitFinset q := by
        rw [leaderOrbitFinset_def]
        exact Finset.mem_image.mpr ⟨x, hx, rfl⟩
      let i : Fin t := e.symm ⟨signedPowTwoOrbit q x, horb⟩
      refine ⟨i, Finset.mem_univ i, ?_⟩
      have hei : (e i).1 = signedPowTwoOrbit q x := by
        simp [i]
      rw [hb_orb i, hei]
      exact self_mem_signedPowTwoOrbit hq x

/-- **Theorem 3.2, Case 1 (`\label{count}`, `main.tex:186-197`, odd multiplicative order $r$)**:
for any odd prime power $q \ge 3$ such that $r = \mathrm{orderOfTwoMod}\,q$ is odd, the number
$\mathcal{E}(q)$ of non-empty subsets $A \subseteq \mathbb{Z}_q^{\times}$ whose non-empty subset
sums are equally distributed modulo $q$ is
$$\mathcal{E}(q) = \frac{1}{q}\left((2^r + 2)^{\varphi(q)/(2r)} +
(q - 1) \cdot 3^{\varphi(q)/(2r)}\right) - 1.$$ -/
theorem theorem_3_2_odd_order {q : ℕ} [NeZero q] (hq : 3 ≤ q) (hodd : Odd q)
    (hpp : IsPrimePow q) (hr : Odd (orderOfTwoMod q)) :
    equidistributedUnitsSubsetCount q =
      ((2 ^ orderOfTwoMod q + 2) ^ (q.totient / (2 * orderOfTwoMod q)) +
        (q - 1) * 3 ^ (q.totient / (2 * orderOfTwoMod q))) / q - 1 := by
  let r := orderOfTwoMod q
  let t := q.totient / (2 * r)
  let k := (2 ^ r - 1) / q
  have hr_pos : 0 < r := orderOfTwoMod_pos hodd
  have h2r_ge : 1 ≤ 2 ^ r := Nat.one_le_two_pow
  have hdvd : q ∣ 2 ^ r - 1 := by
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub h2r_ge, Nat.cast_pow, Nat.cast_two, Nat.cast_one,
      two_pow_orderOfTwoMod_eq_one, sub_self]
  have hkq : k * q = 2 ^ r - 1 := Nat.div_mul_cancel hdvd
  obtain ⟨b, hb, hdisj_orb, hcover⟩ := exists_leader_family_of_odd hodd hq hr
  let blk : Fin t → ℕ → Finset (ZMod q) := fun i x ↦
    (signedPowTwoBlock q r (b i) (boolToSign (natToBoolVec r x))).toFinset
  have hblk_sub : ∀ i x, blk i x ⊆ signedPowTwoOrbit q (b i) := fun i x ↦
    signedPowTwoBlock_toFinset_subset_orbit (b i) (isSignedVec_boolToSign _)
  have hblk_card : ∀ i x, (blk i x).card = r := fun i x ↦
    card_toFinset_signedPowTwoBlock_of_odd hq hr (hb i) (isSignedVec_boolToSign _)
  have hblk_val : ∀ i x, (blk i x).val =
      signedPowTwoBlock q r (b i) (boolToSign (natToBoolVec r x)) := fun i x ↦
    Multiset.toFinset_val _ |>.trans (Multiset.dedup_eq_self.mpr
      (nodup_signedPowTwoBlock_of_odd hq hr (hb i) (isSignedVec_boolToSign _)))
  let Φ : (Σ _VZ : (Σ _V : Finset (Fin t), Finset (Fin t)), Fin t → ℕ) → Finset (ZMod q) :=
    fun c ↦ c.1.1.biUnion (fun i ↦ signedPowTwoOrbit q (b i)) ∪
      c.1.2.biUnion (fun i ↦ blk i (c.2 i))
  have hΦ_inter : ∀ c ∈ validOddOrderBlockSubsets q t b, ∀ i : Fin t,
      Φ c ∩ signedPowTwoOrbit q (b i) =
        if i ∈ c.1.1 then signedPowTwoOrbit q (b i)
        else if i ∈ c.1.2 then blk i (c.2 i) else ∅ := by
    intro c hc i
    rw [validOddOrderBlockSubsets_def, Finset.mem_sigma, Finset.mem_filter, Finset.mem_sigma,
      Finset.mem_powerset, Finset.mem_powerset] at hc
    have hVZ_disj : Disjoint c.1.1 c.1.2 := Finset.subset_sdiff.mp hc.1.1.2 |>.2.symm
    ext y
    simp only [Φ, Finset.mem_inter, Finset.mem_union, Finset.mem_biUnion]
    split_ifs with hiV hiZ
    · constructor
      · rintro ⟨_, hyi⟩; exact hyi
      · intro hyi; exact ⟨Or.inl ⟨i, hiV, hyi⟩, hyi⟩
    · constructor
      · rintro ⟨⟨j, hjV, hyj⟩ | ⟨j, hjZ, hyj⟩, hyi⟩
        · have hij : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_orb hne) hyj hyi
          exact absurd (hij ▸ hjV) hiV
        · have hij : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_orb hne) (hblk_sub j (c.2 j) hyj) hyi
          exact hij ▸ hyj
      · intro hyb
        exact ⟨Or.inr ⟨i, hiZ, hyb⟩, hblk_sub i (c.2 i) hyb⟩
    · constructor
      · rintro ⟨⟨j, hjV, hyj⟩ | ⟨j, hjZ, hyj⟩, hyi⟩
        · have hij : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_orb hne) hyj hyi
          exact absurd (hij ▸ hjV) hiV
        · have hij : j = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_orb hne) (hblk_sub j (c.2 j) hyj) hyi
          exact absurd (hij ▸ hjZ) hiZ
      · intro hy; exact absurd hy (Finset.notMem_empty y)
  have hcard_eq :
      (validOddOrderBlockSubsets q t b).card = (equidistributedUnitsSubsets q).card := by
    refine Finset.card_nbij Φ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_coe, validOddOrderBlockSubsets_def, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset] at hc
      rcases hc with ⟨⟨⟨_, hZ_sub⟩, hne⟩, hx_sol⟩
      have hVZ_disj : Disjoint c.1.1 c.1.2 := (Finset.subset_sdiff.mp hZ_sub).2.symm
      rw [fixedLeaderCongruenceSolutions_def, Finset.mem_filter] at hx_sol
      rcases hx_sol with ⟨hx_pi, hx_sum⟩
      rw [Fintype.mem_piFinset] at hx_pi
      rw [Finset.mem_coe, mem_equidistributedUnitsSubsets_iff]
      refine ⟨?_, ?_, ?_⟩
      · refine Finset.union_subset ?_ ?_
        · refine Finset.biUnion_subset.mpr fun i _ ↦ signedPowTwoOrbit_subset_units hodd (hb i)
        · refine Finset.biUnion_subset.mpr fun i _ ↦
            (hblk_sub i (c.2 i)).trans (signedPowTwoOrbit_subset_units hodd (hb i))
      · rcases hne with ⟨i, hiV⟩ | ⟨i, hiZ⟩
        · exact ⟨b i, Finset.mem_union_left _
            (Finset.mem_biUnion.mpr ⟨i, hiV, self_mem_signedPowTwoOrbit hodd (b i)⟩)⟩
        · have hpos : 0 < (blk i (c.2 i)).card := by rw [hblk_card]; exact hr_pos
          obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
          exact ⟨y, Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiZ, hy⟩)⟩
      · have hV_eq : IsFinsetEquidistributedMod q
            (c.1.1.biUnion (fun i ↦ signedPowTwoOrbit q (b i))) :=
          isFinsetEquidistributedMod_biUnion c.1.1 (fun i ↦ signedPowTwoOrbit q (b i))
            (fun i _ j _ hij ↦ hdisj_orb hij)
            (fun i _ ↦ isFinsetEquidistributedMod_signedPowTwoOrbit hodd hq hr (hb i))
        have hZ_disj_blk : (c.1.2 : Set (Fin t)).PairwiseDisjoint (fun i ↦ blk i (c.2 i)) :=
          fun i _ j _ hij ↦ (hdisj_orb hij).mono (hblk_sub i _) (hblk_sub j _)
        have hZ_eq : IsFinsetEquidistributedMod q
            (c.1.2.biUnion (fun i ↦ blk i (c.2 i))) := by
          rw [isFinsetEquidistributedMod_iff]
          let eZ : Fin c.1.2.card ≃ c.1.2 :=
            (Fintype.equivFinOfCardEq (Fintype.card_coe c.1.2)).symm
          let B' : Fin c.1.2.card → Multiset (ZMod q) := fun u ↦ (blk (eZ u).1 (c.2 (eZ u).1)).val
          let b' : Fin c.1.2.card → ZMod q := fun u ↦ b (eZ u).1
          have hval_Z :
              (c.1.2.biUnion (fun i ↦ blk i (c.2 i))).val = ∑ u : Fin c.1.2.card, B' u := by
            rw [finset_biUnion_val_eq_sum c.1.2 _ hZ_disj_blk, ← Finset.sum_attach c.1.2]
            exact (Equiv.sum_comp eZ (fun i : c.1.2 ↦ (blk i.1 (c.2 i.1)).val)).symm
          have hB'_signed : ∀ u : Fin c.1.2.card, IsSignedPowTwoMultiset q r (B' u) (b' u) := by
            intro u
            rw [isSignedPowTwoMultiset_iff]
            exact ⟨hb (eZ u).1, boolToSign (natToBoolVec r (c.2 (eZ u).1)),
              isSignedVec_boolToSign _, hblk_val (eZ u).1 (c.2 (eZ u).1)⟩
          have hsum_Z : (c.1.2.biUnion (fun i ↦ blk i (c.2 i))).val.sum = 0 := by
            rw [hval_Z, Multiset.sum_sum]
            have hterm : ∀ u : Fin c.1.2.card,
                (B' u).sum = 2 * (b (eZ u).1 * ((c.2 (eZ u).1 : ℕ) : ZMod q)) := by
              intro u
              have hxu_lt : c.2 (eZ u).1 < 2 ^ r := by
                have hmem_pi := hx_pi (eZ u).1
                simp only [(eZ u).2, ↓reduceIte, Finset.mem_Iic] at hmem_pi
                change c.2 (eZ u).1 ≤ k * q at hmem_pi
                omega
              dsimp only [B']
              rw [hblk_val, sum_signedPowTwoBlock_eq_two_mul_positiveBlockSum q (b (eZ u).1)
                (natToBoolVec r (c.2 (eZ u).1)),
                positiveBlockSum_eq_mul_signVecToNat, signVecToNat_natToBoolVec hxu_lt]
            simp_rw [hterm, ← Finset.mul_sum]
            have hreidx : ∑ u : Fin c.1.2.card, b (eZ u).1 * ((c.2 (eZ u).1 : ℕ) : ZMod q) =
                ∑ i ∈ c.1.2, b i * ((c.2 i : ℕ) : ZMod q) := by
              rw [← Finset.sum_attach c.1.2 (fun i ↦ b i * ((c.2 i : ℕ) : ZMod q))]
              exact Equiv.sum_comp eZ (fun i : c.1.2 ↦ b i.1 * ((c.2 i.1 : ℕ) : ZMod q))
            rw [hreidx, hx_sum, mul_zero]
          exact (theorem_2_4 hodd two_pow_orderOfTwoMod_eq_one hval_Z hB'_signed hsum_Z).1
        have hdisj_VZ_sets :
            Disjoint (c.1.1.biUnion (fun i ↦ signedPowTwoOrbit q (b i)))
              (c.1.2.biUnion (fun i ↦ blk i (c.2 i))) := by
          rw [Finset.disjoint_biUnion_left]
          intro i hiV
          rw [Finset.disjoint_biUnion_right]
          intro j hjZ
          have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hVZ_disj hiV (h ▸ hjZ)
          exact (hdisj_orb hij).mono_right (hblk_sub j (c.2 j))
        exact isFinsetEquidistributedMod_disjoint_union hdisj_VZ_sets hV_eq hZ_eq
    · intro c₁ hc₁ c₂ hc₂ hΦ_eq
      rw [Finset.mem_coe] at hc₁ hc₂
      have hc₁_mem := hc₁
      have hc₂_mem := hc₂
      rw [validOddOrderBlockSubsets_def, Finset.mem_sigma, Finset.mem_filter, Finset.mem_sigma,
        Finset.mem_powerset, Finset.mem_powerset] at hc₁ hc₂
      have hV_eq : c₁.1.1 = c₂.1.1 := by
        ext i
        have hi := congrArg Finset.card ((hΦ_inter c₁ hc₁_mem i).symm.trans
          ((congrArg (· ∩ signedPowTwoOrbit q (b i)) hΦ_eq).trans (hΦ_inter c₂ hc₂_mem i)))
        have horb_c : (signedPowTwoOrbit q (b i)).card = 2 * r :=
          card_signedPowTwoOrbit_of_odd hq hr (hb i)
        by_cases h1V : i ∈ c₁.1.1 <;> by_cases h2V : i ∈ c₂.1.1
        · simp [h1V, h2V]
        · simp only [h1V, h2V, ↓reduceIte, horb_c] at hi
          by_cases h2Z : i ∈ c₂.1.2 <;> simp [h2Z, hblk_card] at hi <;> omega
        · simp only [h1V, h2V, ↓reduceIte, horb_c] at hi
          by_cases h1Z : i ∈ c₁.1.2 <;> simp [h1Z, hblk_card] at hi <;> omega
        · simp [h1V, h2V]
      have hZ_eq : c₁.1.2 = c₂.1.2 := by
        ext i
        have hi := congrArg Finset.card ((hΦ_inter c₁ hc₁_mem i).symm.trans
          ((congrArg (· ∩ signedPowTwoOrbit q (b i)) hΦ_eq).trans (hΦ_inter c₂ hc₂_mem i)))
        by_cases h1V : i ∈ c₁.1.1
        · have h2V : i ∈ c₂.1.1 := hV_eq ▸ h1V
          have h1nZ : i ∉ c₁.1.2 :=
            Finset.disjoint_left.mp (Finset.subset_sdiff.mp hc₁.1.1.2).2.symm h1V
          have h2nZ : i ∉ c₂.1.2 :=
            Finset.disjoint_left.mp (Finset.subset_sdiff.mp hc₂.1.1.2).2.symm h2V
          simp [h1nZ, h2nZ]
        · have h2V : i ∉ c₂.1.1 := by rwa [← hV_eq]
          simp only [h1V, h2V, ↓reduceIte] at hi
          by_cases h1Z : i ∈ c₁.1.2 <;> by_cases h2Z : i ∈ c₂.1.2 <;>
            simp [h1Z, h2Z, hblk_card] at hi <;> simp [h1Z, h2Z] <;> omega
      have hx_eq : c₁.2 = c₂.2 := by
        funext i
        have hx₁_mem := hc₁.2
        have hx₂_mem := hc₂.2
        rw [fixedLeaderCongruenceSolutions_def] at hx₁_mem hx₂_mem
        have hx₁_pi := (Finset.mem_filter.mp hx₁_mem).1
        have hx₂_pi := (Finset.mem_filter.mp hx₂_mem).1
        rw [Fintype.mem_piFinset] at hx₁_pi hx₂_pi
        by_cases hiZ : i ∈ c₁.1.2
        · have hiZ₂ : i ∈ c₂.1.2 := hZ_eq ▸ hiZ
          have hiV₁ : i ∉ c₁.1.1 :=
            Finset.disjoint_right.mp (Finset.subset_sdiff.mp hc₁.1.1.2).2.symm hiZ
          have hiV₂ : i ∉ c₂.1.1 := hV_eq ▸ hiV₁
          have hblk_eq : blk i (c₁.2 i) = blk i (c₂.2 i) := by
            have hi := (hΦ_inter c₁ hc₁_mem i).symm.trans
              ((congrArg (· ∩ signedPowTwoOrbit q (b i)) hΦ_eq).trans (hΦ_inter c₂ hc₂_mem i))
            simpa [hiV₁, hiV₂, hiZ, hiZ₂] using hi
          have hvec_eq : natToBoolVec r (c₁.2 i) = natToBoolVec r (c₂.2 i) := by
            ext j
            have hiff : natToBoolVec r (c₁.2 i) j = true ↔ natToBoolVec r (c₂.2 i) j = true := by
              rw [← mem_toFinset_signedPowTwoBlock_boolToSign_iff hq hr (hb i),
                ← mem_toFinset_signedPowTwoBlock_boolToSign_iff hq hr (hb i)]
              dsimp only [blk] at hblk_eq
              rw [hblk_eq]
            cases h1 : natToBoolVec r (c₁.2 i) j <;> cases h2 : natToBoolVec r (c₂.2 i) j <;>
              simp_all
          have h1lt : c₁.2 i < 2 ^ r := by
            have h := hx₁_pi i
            simp only [hiZ, ↓reduceIte, Finset.mem_Iic] at h
            change c₁.2 i ≤ k * q at h
            omega
          have h2lt : c₂.2 i < 2 ^ r := by
            have h := hx₂_pi i
            simp only [hiZ₂, ↓reduceIte, Finset.mem_Iic] at h
            change c₂.2 i ≤ k * q at h
            omega
          calc c₁.2 i = signVecToNat (natToBoolVec r (c₁.2 i)) :=
                (signVecToNat_natToBoolVec h1lt).symm
            _ = signVecToNat (natToBoolVec r (c₂.2 i)) := congrArg signVecToNat hvec_eq
            _ = c₂.2 i := signVecToNat_natToBoolVec h2lt
        · have hiZ₂ : i ∉ c₂.1.2 := by rwa [← hZ_eq]
          have h1 := hx₁_pi i; simp only [hiZ, ↓reduceIte, Finset.mem_singleton] at h1
          have h2 := hx₂_pi i; simp only [hiZ₂, ↓reduceIte, Finset.mem_singleton] at h2
          exact h1.trans h2.symm
      rcases c₁ with ⟨⟨V₁, Z₁⟩, x₁⟩
      rcases c₂ with ⟨⟨V₂, Z₂⟩, x₂⟩
      dsimp only at hV_eq hZ_eq hx_eq
      subst hV_eq; subst hZ_eq; subst hx_eq; rfl
    · intro A hA
      rw [Finset.mem_coe, mem_equidistributedUnitsSubsets_iff] at hA
      rcases hA with ⟨hA_sub, hA_ne, hA_eq⟩
      obtain ⟨m, B, d, hB_disj, hA_biU, hB_signed⟩ :=
        theorem_2_3_part1_finset_of_odd_orderOfTwoMod hq hodd hpp hr hA_sub hA_eq
      have hd_orbit : ∀ u : Fin m, ∃ i : Fin t, d u ∈ signedPowTwoOrbit q (b i) := by
        intro u
        have hdu_unit : IsUnit (d u) :=
          ((isSignedPowTwoMultiset_iff q r (B u).val (d u)).mp
            ((isSignedPowTwoFinset_iff q r (B u) (d u)).mp (hB_signed u))).1
        have hdu : d u ∈ zmodUnitsFinset q := mem_zmodUnitsFinset_iff.mpr hdu_unit
        rw [← hcover, Finset.mem_biUnion] at hdu
        rcases hdu with ⟨i, _, hi⟩
        exact ⟨i, hi⟩
      choose idx hidx using hd_orbit
      have hB_bi : ∀ u : Fin m, IsSignedPowTwoFinset q r (B u) (b (idx u)) :=
        fun u ↦ isSignedPowTwoFinset_of_mem_signedPowTwoOrbit hodd (hidx u) (hB_signed u)
      have hB_sub_orb : ∀ u : Fin m, B u ⊆ signedPowTwoOrbit q (b (idx u)) := by
        intro u
        rcases (isSignedPowTwoMultiset_iff q r (B u).val (b (idx u))).mp
            ((isSignedPowTwoFinset_iff q r (B u) (b (idx u))).mp (hB_bi u)) with
          ⟨_, ε, hε, hEq⟩
        intro y hy
        have hy' : y ∈ (signedPowTwoBlock q r (b (idx u)) ε).toFinset := by
          rw [Multiset.mem_toFinset, ← hEq]; exact hy
        exact signedPowTwoBlock_toFinset_subset_orbit (b (idx u)) hε hy'
      let U : Fin t → Finset (Fin m) := fun i ↦ Finset.univ.filter (fun u : Fin m ↦ idx u = i)
      have hA_inter : ∀ i : Fin t, A ∩ signedPowTwoOrbit q (b i) = (U i).biUnion B := by
        intro i
        ext y
        rw [Finset.mem_inter, hA_biU, Finset.mem_biUnion, Finset.mem_biUnion]
        constructor
        · rintro ⟨⟨u, _, hyu⟩, hyi⟩
          have hui : idx u = i := by
            by_contra hne
            exact Finset.disjoint_left.mp (hdisj_orb hne) (hB_sub_orb u hyu) hyi
          exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ u, hui⟩, hyu⟩
        · rintro ⟨u, hu, hyu⟩
          have hui : idx u = i := (Finset.mem_filter.mp hu).2
          exact ⟨⟨u, Finset.mem_univ u, hyu⟩, hui ▸ hB_sub_orb u hyu⟩
      have hU_card_mul : ∀ i : Fin t, (A ∩ signedPowTwoOrbit q (b i)).card = (U i).card * r := by
        intro i
        rw [hA_inter i, Finset.card_biUnion (fun u _ v _ huv ↦ hB_disj huv)]
        have hconst : ∑ u ∈ U i, (B u).card = ∑ _u ∈ U i, r :=
          Finset.sum_congr rfl fun u _ ↦ (hB_bi u).card_eq
        rw [hconst, Finset.sum_const, smul_eq_mul]
      have hU_le2 : ∀ i : Fin t, (U i).card ≤ 2 := by
        intro i
        have hle : (U i).card * r ≤ 2 * r := by
          rw [← hU_card_mul i, ← card_signedPowTwoOrbit_of_odd hq hr (hb i)]
          exact Finset.card_le_card Finset.inter_subset_right
        exact Nat.le_of_mul_le_mul_right hle hr_pos
      let V : Finset (Fin t) := Finset.univ.filter (fun i : Fin t ↦ (U i).card = 2)
      let Z : Finset (Fin t) := Finset.univ.filter (fun i : Fin t ↦ (U i).card = 1)
      have hA_inter_V : ∀ i ∈ V, A ∩ signedPowTwoOrbit q (b i) = signedPowTwoOrbit q (b i) := by
        intro i hiV
        have hcard2 : (U i).card = 2 := (Finset.mem_filter.mp hiV).2
        apply Finset.eq_of_subset_of_card_le Finset.inter_subset_right
        rw [hU_card_mul i, hcard2, card_signedPowTwoOrbit_of_odd hq hr (hb i)]
      have hZ_rep : ∀ i ∈ Z, ∃ x : ℕ, x < 2 ^ r ∧ A ∩ signedPowTwoOrbit q (b i) = blk i x := by
        intro i hiZ
        have hcard1 : (U i).card = 1 := (Finset.mem_filter.mp hiZ).2
        obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard1
        have hu_mem : u ∈ U i := hu_eq ▸ Finset.mem_singleton_self u
        have hui : idx u = i := (Finset.mem_filter.mp hu_mem).2
        have hBu : IsSignedPowTwoFinset q r (B u) (b i) := hui ▸ hB_bi u
        rcases (isSignedPowTwoMultiset_iff q r (B u).val (b i)).mp
            ((isSignedPowTwoFinset_iff q r (B u) (b i)).mp hBu) with ⟨_, ε, hε, hEq⟩
        obtain ⟨δ, rfl⟩ := signVec_to_boolToSign hε
        refine ⟨signVecToNat δ, signVecToNat_lt_two_pow δ, ?_⟩
        rw [hA_inter i, hu_eq, Finset.singleton_biUnion]
        dsimp only [blk]
        rw [natToBoolVec_signVecToNat δ]
        ext y
        rw [Multiset.mem_toFinset, ← hEq]
        rfl
      let x : Fin t → ℕ := fun i ↦ if hi : i ∈ Z then Classical.choose (hZ_rep i hi) else 0
      have hx_lt : ∀ i ∈ Z, x i < 2 ^ r := fun i hi ↦ by
        dsimp only [x]; rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact (Classical.choose_spec (hZ_rep i hi)).1
      have hA_inter_Z : ∀ i ∈ Z, A ∩ signedPowTwoOrbit q (b i) = blk i (x i) := fun i hi ↦ by
        dsimp only [x]; rw [dite_eq_left_of_eq_true (eq_true hi)]
        exact (Classical.choose_spec (hZ_rep i hi)).2
      have hA_eq_Φ : Φ ⟨⟨V, Z⟩, x⟩ = A := by
        ext y
        have hy_cover : y ∈ A → ∃ i : Fin t, y ∈ signedPowTwoOrbit q (b i) := fun hyA ↦ by
          have hyu : y ∈ zmodUnitsFinset q := hA_sub hyA
          rw [← hcover, Finset.mem_biUnion] at hyu
          rcases hyu with ⟨i, _, hi⟩
          exact ⟨i, hi⟩
        constructor
        · intro hy
          rw [Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hy
          rcases hy with ⟨i, hiV, hyi⟩ | ⟨i, hiZ, hyi⟩
          · rw [← hA_inter_V i hiV] at hyi
            exact (Finset.mem_inter.mp hyi).1
          · rw [← hA_inter_Z i hiZ] at hyi
            exact (Finset.mem_inter.mp hyi).1
        · intro hyA
          obtain ⟨i, hyi⟩ := hy_cover hyA
          have hcard_pos : 0 < (U i).card := by
            by_contra h0
            have h0' : (U i).card = 0 := by omega
            have hcard0 : (A ∩ signedPowTwoOrbit q (b i)).card = 0 := by
              rw [hU_card_mul i, h0', zero_mul]
            have hempty := Finset.card_eq_zero.mp hcard0
            have hyint : y ∈ A ∩ signedPowTwoOrbit q (b i) := Finset.mem_inter.mpr ⟨hyA, hyi⟩
            rw [hempty] at hyint
            exact Finset.notMem_empty y hyint
          have hle2 := hU_le2 i
          have hcases : (U i).card = 2 ∨ (U i).card = 1 := by omega
          rcases hcases with h2 | h1
          · have hiV : i ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h2⟩
            exact Finset.mem_union_left _ (Finset.mem_biUnion.mpr ⟨i, hiV, hyi⟩)
          · have hiZ : i ∈ Z := Finset.mem_filter.mpr ⟨Finset.mem_univ i, h1⟩
            have hyb : y ∈ blk i (x i) := by
              rw [← hA_inter_Z i hiZ]
              exact Finset.mem_inter.mpr ⟨hyA, hyi⟩
            exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, hiZ, hyb⟩)
      refine ⟨⟨⟨V, Z⟩, x⟩, ?_, hA_eq_Φ⟩
      rw [Finset.mem_coe, validOddOrderBlockSubsets_def, Finset.mem_sigma, Finset.mem_filter,
        Finset.mem_sigma, Finset.mem_powerset, Finset.mem_powerset]
      refine ⟨⟨⟨Finset.subset_univ V, ?_⟩, ?_⟩, ?_⟩
      · intro i hiZ
        rw [Finset.mem_sdiff]
        refine ⟨Finset.mem_univ i, fun hiV ↦ ?_⟩
        have h1 : (U i).card = 1 := (Finset.mem_filter.mp hiZ).2
        have h2 : (U i).card = 2 := (Finset.mem_filter.mp hiV).2
        omega
      · obtain ⟨y, hyA⟩ := hA_ne
        rw [← hA_eq_Φ, Finset.mem_union, Finset.mem_biUnion, Finset.mem_biUnion] at hyA
        rcases hyA with ⟨i, hiV, _⟩ | ⟨i, hiZ, _⟩
        · exact Or.inl ⟨i, hiV⟩
        · exact Or.inr ⟨i, hiZ⟩
      · rw [fixedLeaderCongruenceSolutions_def, Finset.mem_filter, Fintype.mem_piFinset]
        refine ⟨fun i ↦ ?_, ?_⟩
        · by_cases hiZ : i ∈ Z
          · simp only [hiZ, ↓reduceIte, Finset.mem_Iic]
            change x i ≤ k * q
            have hlt := hx_lt i hiZ
            omega
          · simp only [hiZ, ↓reduceIte, Finset.mem_singleton]
            dsimp only [x]; rw [dite_eq_right_of_eq_false (eq_false hiZ)]
        · have hsum_A : ∑ a ∈ A, a = 0 := by
            rw [Finset.sum_eq_multiset_sum, Multiset.map_id']
            exact sum_eq_zero_of_isZModEquidistributed hq
              ((isFinsetEquidistributedMod_iff q A).mp hA_eq)
          have hdisj_VZ : Disjoint V Z := by
            rw [Finset.disjoint_left]
            intro i hiV hiZ
            have h2 := (Finset.mem_filter.mp hiV).2
            have h1 := (Finset.mem_filter.mp hiZ).2
            omega
          have hdisj_parts :
              Disjoint (V.biUnion (fun i ↦ signedPowTwoOrbit q (b i)))
                (Z.biUnion (fun i ↦ blk i (x i))) := by
            rw [Finset.disjoint_biUnion_left]
            intro i hiV
            rw [Finset.disjoint_biUnion_right]
            intro j hjZ
            have hij : i ≠ j := fun h ↦ Finset.disjoint_left.mp hdisj_VZ hiV (h ▸ hjZ)
            exact (hdisj_orb hij).mono_right (hblk_sub j (x j))
          rw [← hA_eq_Φ] at hsum_A
          dsimp only [Φ] at hsum_A
          rw [Finset.sum_union hdisj_parts,
            Finset.sum_biUnion (fun i _ j _ hij ↦ hdisj_orb hij),
            Finset.sum_biUnion
              (fun i _ j _ hij ↦ (hdisj_orb hij).mono (hblk_sub i _) (hblk_sub j _))]
            at hsum_A
          have hsum_V : ∑ i ∈ V, ∑ a ∈ signedPowTwoOrbit q (b i), a = 0 :=
            Finset.sum_eq_zero fun i _ ↦ sum_signedPowTwoOrbit_eq_zero hq hr (hb i)
          rw [hsum_V, zero_add] at hsum_A
          have hsum_Z_eq :
              ∑ i ∈ Z, ∑ a ∈ blk i (x i), a = 2 * ∑ i ∈ Z, b i * ((x i : ℕ) : ZMod q) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i hiZ ↦ ?_
            have hsum_blk : ∑ a ∈ blk i (x i), a =
                (signedPowTwoBlock q r (b i) (boolToSign (natToBoolVec r (x i)))).sum := by
              rw [← hblk_val i (x i), Finset.sum_eq_multiset_sum, Multiset.map_id']
            rw [hsum_blk, sum_signedPowTwoBlock_eq_two_mul_positiveBlockSum q (b i)
              (natToBoolVec r (x i)),
              positiveBlockSum_eq_mul_signVecToNat, signVecToNat_natToBoolVec (hx_lt i hiZ)]
          rw [hsum_Z_eq] at hsum_A
          have h2_unit : IsUnit (2 : ZMod q) := by
            rw [← coe_unitTwoMod q hodd]; exact (unitTwoMod q hodd).isUnit
          exact h2_unit.mul_left_cancel (hsum_A.trans (mul_zero 2).symm)
  rw [equidistributedUnitsSubsetCount_def, ← hcard_eq, card_validOddOrderBlockSubsets_eq hb]

end OddOrderTheorem3_2

end Papers.arxiv_2304_14141
