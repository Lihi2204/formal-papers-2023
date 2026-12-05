module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Patrick Arras, Felix Joos, "Independent
   Sets in Discrete Tori of Odd Sidelength", arXiv:2310.02747, https://arxiv.org/abs/2310.02747,
   DOI: https://doi.org/10.1137/24m1703288. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_02747.ClusterExpansionTypes
public import Papers.arxiv_2310_02747.MaxIndepSets
public import Papers.arxiv_2310_02747.PolymerModel

/-!
# Initial Cluster Expansion Terms and Asymptotic Conjecture for Odd Tori

This module computes the first two cluster expansion terms $L_1(\mathcal{P}(\mathbb{Z}_m^n, I))$
and $L_2(\mathcal{P}(\mathbb{Z}_m^n, I))$ for odd $m \ge 5$ and any maximum independent set $I$,
and formalizes the conjectured asymptotic counts of independent sets in $\mathbb{Z}_5^n$ and
$\mathbb{Z}_7^n$ from Section 4.2 of Patrick Arras and Felix Joos, *Independent Sets in Discrete
Tori of Odd Sidelength* (`arXiv:2310.02747`), proved under standard Lean axioms.

## Main declarations

- **Cluster expansion terms on $\mathbb{Z}_m^n$**:
  `clusterExpansionTerm_one_discreteTorus`, `clusterExpansionTerm_two_discreteTorus`.
- **Asymptotic conjecture for $\mathbb{Z}_5^n$ and $\mathbb{Z}_7^n$**:
  `indepCountFiveSevenConjecture`, `indepCountFiveSevenConjecture_def`,
  `indepCountFiveSevenConjecture_iff`.

## Source correspondence

Corresponds to `indepsets_odd_tori.tex` (`arXiv:2310.02747`),
Section 4.2 (`L689–752`):
- `\label{thm: L1L2}` (`L689–733`):
  `clusterExpansionTerm_one_discreteTorus`, `clusterExpansionTerm_two_discreteTorus`.
- `\label{conj: pfct57}` (`L744–752`):
  `indepCountFiveSevenConjecture`, `indepCountFiveSevenConjecture_def`,
  `indepCountFiveSevenConjecture_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2310_02747

/-! ### 1. Complement of $I_0$ and Singleton Polymer Weights on $\mathbb{Z}_m^n$ -/

section TorusNeighborhoods

private lemma odd_eq_two_mul_div_add_one' {m : ℕ} (hodd : Odd m) : m = 2 * (m / 2) + 1 := by
  rcases hodd with ⟨k, rfl⟩
  omega

private lemma mem_I₀_iff {m n : ℕ} [NeZero m] (hodd : Odd m) (hn : 1 ≤ n)
    (v : Fin n → Fin m) :
    v ∈ iotaFinset m n hn (1, fun _ ↦ 1) ↔ Odd (vertexClass v).val := by
  rw [iotaFinset_one_ones_eq_biUnion_classSet hn, Finset.mem_biUnion]
  have hm_eq := odd_eq_two_mul_div_add_one' hodd
  constructor
  · rintro ⟨k, hk, hv⟩
    rw [Finset.mem_range] at hk
    rw [mem_classSet] at hv
    have hlt : 1 + 2 * k < m := by omega
    rw [hv, Fin.val_ofNat, Nat.mod_eq_of_lt hlt]
    exact ⟨k, by omega⟩
  · rintro ⟨k, hk⟩
    have hlt : (vertexClass v).val < m := (vertexClass v).isLt
    refine ⟨k, Finset.mem_range.mpr (by omega), mem_classSet.mpr (Fin.ext ?_)⟩
    rw [Fin.val_ofNat, Nat.mod_eq_of_lt (by omega), hk]
    omega

private lemma mem_compl_I₀_iff {m n : ℕ} [NeZero m] (hodd : Odd m) (hn : 1 ≤ n)
    (v : Fin n → Fin m) :
    v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1) ↔ Even (vertexClass v).val := by
  simp [Finset.mem_sdiff, mem_I₀_iff hodd hn, Nat.not_odd_iff_even]

private lemma compl_I₀_eq_biUnion {m n : ℕ} [NeZero m] (hodd : Odd m) (hn : 1 ≤ n) :
    Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1) = (evenClasses m).biUnion (classSet m n) := by
  ext v
  simp [mem_compl_I₀_iff hodd hn]

private lemma mem_relNeighborFinset_singleton_I₀_iff {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) (hn : 1 ≤ n) {v : Fin n → Fin m}
    (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) (u : Fin n → Fin m) :
    u ∈ relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ↔
      ∃ p : Fin n × Bool,
        u = v + unitDir m n p ∧ (if p.2 then vertexClass v ≠ -1 else vertexClass v ≠ 0) := by
  have hv_not : v ∉ iotaFinset m n hn (1, fun _ ↦ 1) := (Finset.mem_sdiff.mp hv).2
  have hv_even : Even (vertexClass v).val := (mem_compl_I₀_iff hodd hn v).mp hv
  rw [mem_relNeighborFinset_of_disjoint _ (Finset.disjoint_singleton_left.mpr hv_not)]
  simp only [Finset.mem_singleton, exists_eq_left, discreteTorus_adj_unitDir_iff hm,
    mem_I₀_iff hodd hn]
  constructor
  · rintro ⟨⟨⟨i, b⟩, rfl⟩, hodd_u⟩
    refine ⟨(i, b), rfl, ?_⟩
    rw [vertexClass_add_unitDir] at hodd_u
    cases b
    · simpa [odd_val_sub_one_iff hm hodd hv_even] using hodd_u
    · simpa [odd_val_add_one_iff hm hodd hv_even] using hodd_u
  · rintro ⟨⟨i, b⟩, rfl, hcond⟩
    refine ⟨⟨(i, b), rfl⟩, ?_⟩
    rw [vertexClass_add_unitDir]
    cases b
    · simpa [odd_val_sub_one_iff hm hodd hv_even] using hcond
    · simpa [odd_val_add_one_iff hm hodd hv_even] using hcond

private lemma relNeighborFinset_singleton_I₀_card {m n : ℕ} [NeZero m] (hm : 3 ≤ m)
    (hodd : Odd m) (hn : 1 ≤ n) {v : Fin n → Fin m}
    (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) :
    (2 : ℝ)⁻¹ ^
        (relNeighborFinset (discreteTorus m n) {v}
          (iotaFinset m n hn (1, fun _ ↦ 1))).card =
      classWeight m n (vertexClass v) := by
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  have h0_ne_neg1 : (0 : Fin m) ≠ -1 := zero_ne_neg_one (by omega)
  by_cases hp0 : vertexClass v = 0
  · have himg : relNeighborFinset (discreteTorus m n) {v} I₀ =
        Finset.univ.image fun i : Fin n ↦ v + unitVec m n i := by
      ext u
      rw [mem_relNeighborFinset_singleton_I₀_iff hm hodd hn hv, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, b⟩, rfl, hcond⟩
        cases b
        · exact False.elim (hcond hp0)
        · exact ⟨i, Finset.mem_univ i, by simp⟩
      · rintro ⟨i, _, rfl⟩
        exact ⟨(i, true), by simp, by simp [hp0, h0_ne_neg1]⟩
    have hinj : Function.Injective (fun i : Fin n ↦ v + unitVec m n i) := fun i j h ↦ by
      have h' : unitDir m n (i, true) = unitDir m n (j, true) := by
        simpa using add_left_cancel h
      exact congrArg Prod.fst (unitDir_injective hm h')
    rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
      hp0, classWeight_zero]
  · by_cases hpm1 : vertexClass v = -1
    · have himg : relNeighborFinset (discreteTorus m n) {v} I₀ =
          Finset.univ.image fun i : Fin n ↦ v - unitVec m n i := by
        ext u
        rw [mem_relNeighborFinset_singleton_I₀_iff hm hodd hn hv, Finset.mem_image]
        constructor
        · rintro ⟨⟨i, b⟩, rfl, hcond⟩
          cases b
          · exact ⟨i, Finset.mem_univ i, by simp [sub_eq_add_neg]⟩
          · exact False.elim (hcond hpm1)
        · rintro ⟨i, _, rfl⟩
          exact ⟨(i, false), by simp [sub_eq_add_neg], by simp [hpm1, h0_ne_neg1.symm]⟩
      have hinj : Function.Injective (fun i : Fin n ↦ v - unitVec m n i) := fun i j h ↦ by
        have h1 : v + (-unitVec m n i) = v + (-unitVec m n j) := by
          rw [← sub_eq_add_neg, ← sub_eq_add_neg]
          exact h
        have h' : unitDir m n (i, false) = unitDir m n (j, false) := by
          simpa using add_left_cancel h1
        exact congrArg Prod.fst (unitDir_injective hm h')
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin,
        hpm1, classWeight_neg_one]
    · have himg : relNeighborFinset (discreteTorus m n) {v} I₀ =
          Finset.univ.image fun p : Fin n × Bool ↦ v + unitDir m n p := by
        ext u
        rw [mem_relNeighborFinset_singleton_I₀_iff hm hodd hn hv, Finset.mem_image]
        constructor
        · rintro ⟨p, rfl, _⟩; exact ⟨p, Finset.mem_univ p, rfl⟩
        · rintro ⟨p, _, rfl⟩
          refine ⟨p, rfl, ?_⟩
          cases p.2 <;> simp [hp0, hpm1]
      have hinj : Function.Injective (fun p : Fin n × Bool ↦ v + unitDir m n p) :=
        fun p q h ↦ unitDir_injective hm (add_left_cancel h)
      rw [himg, Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_prod,
        Fintype.card_fin, Fintype.card_bool, mul_comm, classWeight_of_ne hp0 hpm1]

end TorusNeighborhoods

/-! ### 2. First Cluster Expansion Term $L_1$ on $\mathbb{Z}_m^n$ -/

section FirstTerm

private lemma sum_compl_I₀_classFn {m n : ℕ} [NeZero m] (hodd : Odd m) (hn : 1 ≤ n)
    (f : Fin m → ℝ) :
    (∑ v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1), f (vertexClass v)) =
      (m : ℝ) ^ (n - 1) * ∑ p ∈ evenClasses m, f p := by
  rw [compl_I₀_eq_biUnion hodd hn, Finset.sum_biUnion]
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    have hconst : ∑ v ∈ classSet m n p, f (vertexClass v) =
        ∑ _v ∈ classSet m n p, f p :=
      Finset.sum_congr rfl fun v hv ↦ by rw [mem_classSet.mp hv]
    rw [hconst, Finset.sum_const, nsmul_eq_mul, card_classSet hn p, Nat.cast_pow, mul_comm]
  · intro p _ q _ hpq
    exact pairwiseDisjoint_classSet m n (Set.mem_univ p) (Set.mem_univ q) hpq

/-- Exact formula for the first cluster expansion term $L_1(\mathcal{P}(\mathbb{Z}_m^n, I))$
for odd $m \ge 5$, $n \ge 1$, and any maximum independent set $I$. -/
theorem clusterExpansionTerm_one_discreteTorus {m n : ℕ} (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {I : Finset (Fin n → Fin m)} (hI : I ∈ (discreteTorus m n).maxIndepFinsets) :
    clusterExpansionTerm (discreteTorus m n) I 1 =
      (m : ℝ) ^ (n - 1) * (2 * (2 : ℝ)⁻¹ ^ n + ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (2 * n)) := by
  have : NeZero m := ⟨by omega⟩
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  have hI₀ : I₀ ∈ (discreteTorus m n).maxIndepFinsets :=
    iotaFinset_mem_maxIndepFinsets (by omega) hodd hn (1, fun _ ↦ 1)
  obtain ⟨e, he⟩ := exists_torusIso_image_iota_eq (by omega) hodd hn hI hI₀
  rw [Iso.clusterExpansionTerm_eq e I 1, he, clusterExpansionTerm_one_eq]
  have hsum_v :
      (∑ v ∈ Finset.univ \ I₀, (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {v} I₀).card) =
        ∑ v ∈ Finset.univ \ I₀, classWeight m n (vertexClass v) :=
    Finset.sum_congr rfl fun v hv ↦ relNeighborFinset_singleton_I₀_card (by omega) hodd hn hv
  rw [hsum_v, sum_compl_I₀_classFn hodd hn (classWeight m n),
    sum_evenClasses_classWeight hm hodd]

end FirstTerm

/-! ### 3. Second Cluster Expansion Term $L_2$ on $\mathbb{Z}_m^n$ -/

section SecondTerm

private lemma sum_compl_I₀_diag {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    (∑ v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1),
        (2 : ℝ)⁻¹ ^ (2 * (relNeighborFinset (discreteTorus m n) {v}
          (iotaFinset m n hn (1, fun _ ↦ 1))).card)) =
      (m : ℝ) ^ (n - 1) *
        (2 * (2 : ℝ)⁻¹ ^ (2 * n) + ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n)) := by
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  have hsum : (∑ v ∈ Finset.univ \ I₀,
      (2 : ℝ)⁻¹ ^ (2 * (relNeighborFinset (discreteTorus m n) {v} I₀).card)) =
      ∑ v ∈ Finset.univ \ I₀, classWeight m n (vertexClass v) ^ 2 := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hcw := relNeighborFinset_singleton_I₀_card (by omega) hodd hn hv
    rw [mul_comm 2, pow_mul, hcw]
  rw [hsum, sum_compl_I₀_classFn hodd hn (fun p ↦ classWeight m n p ^ 2),
    sum_evenClasses_classWeight_sq hm hodd]

private lemma sum_compl_I₀_adj {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    (∑ p ∈ ((Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) ×ˢ
        (Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))).filter
        (fun p ↦ (discreteTorus m n).Adj p.1 p.2),
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.1}
          (iotaFinset m n hn (1, fun _ ↦ 1))).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.2}
            (iotaFinset m n hn (1, fun _ ↦ 1))).card) =
      (m : ℝ) ^ (n - 1) * (2 * (n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n)) := by
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  let U := Finset.univ \ I₀
  let adjPlus : Finset ((Fin n → Fin m) × (Fin n → Fin m)) :=
    (classSet m n (-1) ×ˢ (Finset.univ : Finset (Fin n))).image
      fun q ↦ (q.1, q.1 + unitVec m n q.2)
  let adjMinus : Finset ((Fin n → Fin m) × (Fin n → Fin m)) :=
    (classSet m n 0 ×ˢ (Finset.univ : Finset (Fin n))).image
      fun q ↦ (q.1, q.1 - unitVec m n q.2)
  have hsub1 : classSet m n (-1 : Fin m) ⊆ U := fun v hv ↦
    (mem_compl_I₀_iff hodd hn v).mpr
      ((mem_evenClasses).mp (mem_classSet.mp hv ▸ neg_one_mem_evenClasses (by omega) hodd))
  have hsub0 : classSet m n (0 : Fin m) ⊆ U := fun v hv ↦
    (mem_compl_I₀_iff hodd hn v).mpr
      ((mem_evenClasses).mp (mem_classSet.mp hv ▸ zero_mem_evenClasses))
  have hu_eq : (U ×ˢ U).filter (fun p ↦ (discreteTorus m n).Adj p.1 p.2) =
      adjPlus ∪ adjMinus := by
    ext ⟨v, w⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_union, Finset.mem_image,
      Prod.exists, Finset.mem_univ, and_true, adjPlus, adjMinus]
    constructor
    · rintro ⟨⟨hvU, hwU⟩, hadj⟩
      obtain ⟨⟨i, b⟩, rfl⟩ := (discreteTorus_adj_unitDir_iff (by omega) v w).mp hadj
      have hv_even : Even (vertexClass v).val := (mem_compl_I₀_iff hodd hn v).mp hvU
      have hw_even : Even (vertexClass (v + unitDir m n (i, b))).val :=
        (mem_compl_I₀_iff hodd hn _).mp hwU
      rw [vertexClass_add_unitDir] at hw_even
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte] at hw_even
        have hv0 : vertexClass v = 0 := by
          by_contra hne
          exact Nat.not_odd_iff_even.mpr hw_even
            ((odd_val_sub_one_iff (by omega) hodd hv_even).mpr hne)
        exact Or.inr ⟨v, i, mem_classSet.mpr hv0, by simp [sub_eq_add_neg]⟩
      · simp only [↓reduceIte] at hw_even
        have hvm1 : vertexClass v = -1 := by
          by_contra hne
          exact Nat.not_odd_iff_even.mpr hw_even
            ((odd_val_add_one_iff (by omega) hodd hv_even).mpr hne)
        exact Or.inl ⟨v, i, mem_classSet.mpr hvm1, by simp⟩
    · rintro (⟨v', i, hv', heq⟩ | ⟨v', i, hv', heq⟩)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hw_cls : v' + unitVec m n i ∈ classSet m n (0 : Fin m) := by
          rw [mem_classSet, vertexClass_add, mem_classSet.mp hv', vertexClass_unitVec,
            neg_add_cancel]
        refine ⟨⟨hsub1 hv', hsub0 hw_cls⟩, (discreteTorus_adj_unitDir_iff (by omega) _ _).mpr ?_⟩
        exact ⟨(i, true), by simp⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj heq
        have hw_cls : v' - unitVec m n i ∈ classSet m n (-1 : Fin m) := by
          rw [mem_classSet, vertexClass_sub, mem_classSet.mp hv', vertexClass_unitVec, zero_sub]
        refine ⟨⟨hsub0 hv', hsub1 hw_cls⟩, (discreteTorus_adj_unitDir_iff (by omega) _ _).mpr ?_⟩
        exact ⟨(i, false), by simp [sub_eq_add_neg]⟩
  have hdisj : Disjoint adjPlus adjMinus := by
    rw [Finset.disjoint_left]
    rintro ⟨v, w⟩ hp hm_mem
    simp only [Finset.mem_image, Finset.mem_product, Prod.exists, Finset.mem_univ, and_true,
      adjPlus, adjMinus] at hp hm_mem
    rcases hp with ⟨v₁, i₁, hv₁, heq₁⟩
    rcases hm_mem with ⟨v₂, i₂, hv₂, heq₂⟩
    have hv_eq : v₁ = v₂ := (Prod.mk.inj heq₁).1.trans (Prod.mk.inj heq₂).1.symm
    have hcls1 : vertexClass v₁ = -1 := mem_classSet.mp hv₁
    have hcls2 : vertexClass v₂ = 0 := mem_classSet.mp hv₂
    rw [hv_eq, hcls2] at hcls1
    exact (zero_ne_neg_one (m := m) (by omega)) hcls1
  have hinj1 :
      Function.Injective (fun q : (Fin n → Fin m) × Fin n ↦ (q.1, q.1 + unitVec m n q.2)) :=
    fun q₁ q₂ h ↦ by
      have hv_eq := (Prod.mk.inj h).1
      have hw_eq := (Prod.mk.inj h).2
      rw [hv_eq] at hw_eq
      have hdir : unitDir m n (q₁.2, true) = unitDir m n (q₂.2, true) := by
        simpa using add_left_cancel hw_eq
      exact Prod.ext hv_eq (congrArg Prod.fst (unitDir_injective (by omega) hdir))
  have hinj2 :
      Function.Injective (fun q : (Fin n → Fin m) × Fin n ↦ (q.1, q.1 - unitVec m n q.2)) :=
    fun q₁ q₂ h ↦ by
      have hv_eq := (Prod.mk.inj h).1
      have hw_eq := (Prod.mk.inj h).2
      rw [hv_eq] at hw_eq
      have h1 : q₂.1 + (-unitVec m n q₁.2) = q₂.1 + (-unitVec m n q₂.2) := by
        simpa [sub_eq_add_neg] using hw_eq
      have hdir : unitDir m n (q₁.2, false) = unitDir m n (q₂.2, false) := by
        simpa using add_left_cancel h1
      exact Prod.ext hv_eq (congrArg Prod.fst (unitDir_injective (by omega) hdir))
  have hsum_plus :
      (∑ p ∈ adjPlus,
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.1} I₀).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.2} I₀).card) =
        (m : ℝ) ^ (n - 1) * (n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj1 h)]
    have hconst : ∑ q ∈ classSet m n (-1) ×ˢ (Finset.univ : Finset (Fin n)),
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {q.1} I₀).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {q.1 + unitVec m n q.2} I₀).card =
        ∑ _q ∈ classSet m n (-1) ×ˢ (Finset.univ : Finset (Fin n)), (2 : ℝ)⁻¹ ^ (2 * n) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q.1 ∈ classSet m n (-1 : Fin m) := (Finset.mem_product.mp hq).1
      have hq2 : q.1 + unitVec m n q.2 ∈ classSet m n (0 : Fin m) := by
        rw [mem_classSet, vertexClass_add, mem_classSet.mp hq1, vertexClass_unitVec,
          neg_add_cancel]
      rw [relNeighborFinset_singleton_I₀_card (by omega) hodd hn (hsub1 hq1),
        relNeighborFinset_singleton_I₀_card (by omega) hodd hn (hsub0 hq2),
        mem_classSet.mp hq1, mem_classSet.mp hq2, classWeight_neg_one, classWeight_zero,
        ← pow_add, two_mul]
    rw [hconst, Finset.sum_const, Finset.card_product, card_classSet hn (-1), Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  have hsum_minus :
      (∑ p ∈ adjMinus,
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.1} I₀).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.2} I₀).card) =
        (m : ℝ) ^ (n - 1) * (n : ℝ) * (2 : ℝ)⁻¹ ^ (2 * n) := by
    rw [Finset.sum_image (fun x _ y _ h ↦ hinj2 h)]
    have hconst : ∑ q ∈ classSet m n 0 ×ˢ (Finset.univ : Finset (Fin n)),
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {q.1} I₀).card *
          (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {q.1 - unitVec m n q.2} I₀).card =
        ∑ _q ∈ classSet m n 0 ×ˢ (Finset.univ : Finset (Fin n)), (2 : ℝ)⁻¹ ^ (2 * n) := by
      refine Finset.sum_congr rfl fun q hq ↦ ?_
      have hq1 : q.1 ∈ classSet m n (0 : Fin m) := (Finset.mem_product.mp hq).1
      have hq2 : q.1 - unitVec m n q.2 ∈ classSet m n (-1 : Fin m) := by
        rw [mem_classSet, vertexClass_sub, mem_classSet.mp hq1, vertexClass_unitVec, zero_sub]
      rw [relNeighborFinset_singleton_I₀_card (by omega) hodd hn (hsub0 hq1),
        relNeighborFinset_singleton_I₀_card (by omega) hodd hn (hsub1 hq2),
        mem_classSet.mp hq1, mem_classSet.mp hq2, classWeight_zero, classWeight_neg_one,
        ← pow_add, two_mul]
    rw [hconst, Finset.sum_const, Finset.card_product, card_classSet hn 0, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, Nat.cast_mul, Nat.cast_pow]
  rw [hu_eq, Finset.sum_union hdisj, hsum_plus, hsum_minus]
  ring

private def diffTwoPos (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  Finset.univ.image fun i : Fin n ↦ unitVec m n i + unitVec m n i

private def diffTwoNeg (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  Finset.univ.image fun i : Fin n ↦ -(unitVec m n i + unitVec m n i)

private def diffCross (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).image
    fun p ↦ unitVec m n p.1 - unitVec m n p.2

private def diffAdd (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    fun p ↦ unitVec m n p.1 + unitVec m n p.2

private def diffSub (m n : ℕ) [NeZero m] : Finset (Fin n → Fin m) :=
  (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).image
    fun p ↦ -(unitVec m n p.1 + unitVec m n p.2)

private lemma diffTwoPos_card {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (diffTwoPos m n).card = n := by
  have h20 : (2 : Fin m) ≠ 0 := (fin_five_ne (m := m) hm).1.2.2.1.symm
  rw [diffTwoPos, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne_ij
    have hv := congrFun hij i
    simp only [Pi.add_apply, unitVec_apply_self, unitVec_apply_of_ne hne_ij, add_zero] at hv
    exact h20 (by simpa [← fin_two_eq_one_add_one] using hv)

private lemma diffTwoNeg_card {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    (diffTwoNeg m n).card = n := by
  have hm20 : (-2 : Fin m) ≠ 0 := (fin_five_ne (m := m) hm).1.2.2.2.1.symm
  rw [diffTwoNeg, Finset.card_image_of_injective]
  · simp
  · intro i j hij
    by_contra hne_ij
    have hv := congrFun hij i
    simp only [Pi.neg_apply, Pi.add_apply, unitVec_apply_self, unitVec_apply_of_ne hne_ij,
      add_zero, neg_zero] at hv
    have h2 : (-2 : Fin m) = -(1 + 1 : Fin m) := congrArg Neg.neg fin_two_eq_one_add_one
    exact hm20 (by rw [h2, hv])

private lemma offDiag_fin_card (n : ℕ) :
    ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card : ℝ) =
      (n : ℝ) * (n : ℝ) - (n : ℝ) := by
  let diag : Finset (Fin n × Fin n) := (Finset.univ : Finset (Fin n)).image fun i ↦ (i, i)
  have heq : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2) = Finset.univ \ diag := by
    ext ⟨a, b⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff, Finset.mem_image,
      Prod.mk.injEq, diag]
    constructor
    · intro hab
      rintro ⟨i, hi1, hi2⟩
      exact hab (hi1.symm.trans hi2)
    · intro hnot hab
      exact hnot ⟨a, rfl, hab⟩
  have hdiag_card : diag.card = n := by
    rw [Finset.card_image_of_injective _ fun i j h ↦ (Prod.mk.inj h).1]
    simp
  have hcard : (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2).card = n * n - n := by
    rw [heq, Finset.card_sdiff]
    simp [hdiag_card]
  have hle : n ≤ n * n := Nat.le_mul_self n
  rw [hcard, Nat.cast_sub hle, Nat.cast_mul]

private lemma ltDiag_fin_card (n : ℕ) :
    2 * ((Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2).card : ℝ) =
      (n : ℝ) * (n : ℝ) - (n : ℝ) := by
  let off := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 ≠ p.2
  let lt := Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2
  have hunion : off = lt ∪ lt.image Prod.swap := by
    ext ⟨a, b⟩
    simp only [off, lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_image, Prod.exists, Prod.swap_prod_mk, Prod.mk.injEq]
    constructor
    · intro hab
      rcases lt_trichotomy a b with h | h | h
      · exact Or.inl h
      · exact False.elim (hab h)
      · exact Or.inr ⟨b, a, h, rfl, rfl⟩
    · rintro (h | ⟨x, y, hxy, rfl, rfl⟩)
      · exact ne_of_lt h
      · exact ne_of_gt hxy
  have hdisj : Disjoint lt (lt.image Prod.swap) := by
    rw [Finset.disjoint_left]
    rintro ⟨a, b⟩ h1 h2
    simp only [lt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image, Prod.exists,
      Prod.swap_prod_mk, Prod.mk.injEq] at h1 h2
    rcases h2 with ⟨x, y, hxy, rfl, rfl⟩
    omega
  have hswap : (lt.image Prod.swap).card = lt.card :=
    Finset.card_image_of_injective _ Prod.swap_injective
  have hcard : off.card = 2 * lt.card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj, hswap, two_mul]
  have hreal : (off.card : ℝ) = 2 * (lt.card : ℝ) := by exact_mod_cast hcard
  rw [← hreal]
  exact offDiag_fin_card n

private lemma diffCross_card {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    ((diffCross m n).card : ℝ) = (n : ℝ) * (n : ℝ) - (n : ℝ) := by
  have hne := (fin_five_ne (m := m) hm).1
  rw [diffCross, Finset.card_image_of_injOn]
  · exact offDiag_fin_card n
  · rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab hcd
    have ha : a = c := by
      by_contra hac
      have hv := congrFun h a
      simp only [Pi.sub_apply, unitVec_apply_self, unitVec_apply_of_ne hab,
        unitVec_apply_of_ne hac, sub_zero] at hv
      by_cases had : a = d
      · subst had
        simp only [unitVec_apply_self, zero_sub] at hv
        exact hne.2.2.2.2.1 hv
      · simp only [unitVec_apply_of_ne had, sub_zero] at hv
        exact hne.1 hv.symm
    have hb : b = d := by
      by_contra hbd
      have hv := congrFun h b
      simp only [Pi.sub_apply, unitVec_apply_of_ne hab.symm, unitVec_apply_self, zero_sub] at hv
      by_cases hbc : b = c
      · subst hbc
        simp only [unitVec_apply_self, unitVec_apply_of_ne hbd, sub_zero] at hv
        exact hne.2.2.2.2.1 hv.symm
      · simp only [unitVec_apply_of_ne hbc, unitVec_apply_of_ne hbd, sub_zero] at hv
        exact hne.2.1 hv.symm
    exact Prod.ext ha hb

private lemma unitVec_add_injOn {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    Set.InjOn (fun p : Fin n × Fin n ↦ unitVec m n p.1 + unitVec m n p.2)
      ↑(Finset.univ.filter fun p : Fin n × Fin n ↦ p.1 < p.2) := by
  have hne := (fin_five_ne (m := m) hm).1
  rintro ⟨a, b⟩ hab ⟨c, d⟩ hcd h
  simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hab hcd
  have h1 : a = c ∨ a = d := by
    by_contra hnot
    push Not at hnot
    have hv := congrFun h a
    simp only [Pi.add_apply, unitVec_apply_self, unitVec_apply_of_ne (ne_of_lt hab),
      unitVec_apply_of_ne hnot.1, unitVec_apply_of_ne hnot.2, add_zero] at hv
    exact hne.1 hv.symm
  have h2 : b = c ∨ b = d := by
    by_contra hnot
    push Not at hnot
    have hv := congrFun h b
    simp only [Pi.add_apply, unitVec_apply_of_ne (ne_of_lt hab).symm, unitVec_apply_self,
      unitVec_apply_of_ne hnot.1, unitVec_apply_of_ne hnot.2, zero_add, add_zero] at hv
    exact hne.1 hv.symm
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;> first | exact rfl | omega

private lemma diffAdd_card {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    2 * ((diffAdd m n).card : ℝ) = (n : ℝ) * (n : ℝ) - (n : ℝ) := by
  rw [diffAdd, Finset.card_image_of_injOn (unitVec_add_injOn hm)]
  exact ltDiag_fin_card n

private lemma diffSub_card {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    2 * ((diffSub m n).card : ℝ) = (n : ℝ) * (n : ℝ) - (n : ℝ) := by
  rw [diffSub, Finset.card_image_of_injOn]
  · exact ltDiag_fin_card n
  · intro p hp q hq h
    exact unitVec_add_injOn hm hp hq (neg_inj.mp h)

private lemma mem_diffTwoPos_coords {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffTwoPos m n) :
    ∃ i : Fin n, d i = 2 ∧ ∀ k ≠ i, d k = 0 := by
  rw [diffTwoPos, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  exact ⟨i, by simp [← fin_two_eq_one_add_one], fun k hk ↦ by simp [unitVec_apply_of_ne hk]⟩

private lemma mem_diffTwoNeg_coords {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffTwoNeg m n) :
    ∃ i : Fin n, d i = -2 ∧ ∀ k ≠ i, d k = 0 := by
  rw [diffTwoNeg, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  refine ⟨i, ?_, fun k hk ↦ by simp [unitVec_apply_of_ne hk]⟩
  rw [Pi.neg_apply, Pi.add_apply, unitVec_apply_self, ← fin_two_eq_one_add_one]

private lemma mem_diffCross_coords {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffCross m n) :
    ∃ i j : Fin n, i ≠ j ∧ d i = 1 ∧ d j = -1 ∧ ∀ k, k ≠ i → k ≠ j → d k = 0 := by
  rw [diffCross, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := (Finset.mem_filter.mp hij).2
  exact ⟨i, j, hne, by simp [unitVec_apply_of_ne hne], by simp [unitVec_apply_of_ne hne.symm],
    fun k hki hkj ↦ by simp [unitVec_apply_of_ne hki, unitVec_apply_of_ne hkj]⟩

private lemma mem_diffAdd_coords {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffAdd m n) :
    ∃ i j : Fin n, i ≠ j ∧ d i = 1 ∧ d j = 1 ∧ ∀ k, k ≠ i → k ≠ j → d k = 0 := by
  rw [diffAdd, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
  exact ⟨i, j, hne, by simp [unitVec_apply_of_ne hne], by simp [unitVec_apply_of_ne hne.symm],
    fun k hki hkj ↦ by simp [unitVec_apply_of_ne hki, unitVec_apply_of_ne hkj]⟩

private lemma mem_diffSub_coords {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffSub m n) :
    ∃ i j : Fin n, i ≠ j ∧ d i = -1 ∧ d j = -1 ∧ ∀ k, k ≠ i → k ≠ j → d k = 0 := by
  rw [diffSub, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
  exact ⟨i, j, hne, by simp [unitVec_apply_of_ne hne], by simp [unitVec_apply_of_ne hne.symm],
    fun k hki hkj ↦ by simp [unitVec_apply_of_ne hki, unitVec_apply_of_ne hkj]⟩

private lemma diffAdd_coord_eq {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffAdd m n) (k : Fin n) : d k = 0 ∨ d k = 1 := by
  obtain ⟨i, j, _, hi, hj, hk⟩ := mem_diffAdd_coords hd
  by_cases hki : k = i
  · exact Or.inr (hki ▸ hi)
  · by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hj)
    · exact Or.inl (hk k hki hkj)

private lemma diffSub_coord_eq {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffSub m n) (k : Fin n) : d k = 0 ∨ d k = -1 := by
  obtain ⟨i, j, _, hi, hj, hk⟩ := mem_diffSub_coords hd
  by_cases hki : k = i
  · exact Or.inr (hki ▸ hi)
  · by_cases hkj : k = j
    · exact Or.inr (hkj ▸ hj)
    · exact Or.inl (hk k hki hkj)

private lemma diffCross_coord_eq {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffCross m n) (k : Fin n) : d k = 0 ∨ d k = 1 ∨ d k = -1 := by
  obtain ⟨i, j, _, hi, hj, hk⟩ := mem_diffCross_coords hd
  by_cases hki : k = i
  · exact Or.inr (Or.inl (hki ▸ hi))
  · by_cases hkj : k = j
    · exact Or.inr (Or.inr (hkj ▸ hj))
    · exact Or.inl (hk k hki hkj)

private lemma diff_disjoint_sets {m n : ℕ} [NeZero m] (hm : 5 ≤ m) :
    Disjoint (diffTwoPos m n) (diffTwoNeg m n ∪ (diffCross m n ∪ (diffAdd m n ∪ diffSub m n))) ∧
      Disjoint (diffTwoNeg m n) (diffCross m n ∪ (diffAdd m n ∪ diffSub m n)) ∧
      Disjoint (diffCross m n) (diffAdd m n ∪ diffSub m n) ∧
      Disjoint (diffAdd m n) (diffSub m n) := by
  obtain ⟨h01, h0m1, h02, h0m2, h1m1, h12, h1m2, hm12, hm1m2, h2m2⟩ := (fin_five_ne (m := m) hm).1
  have hne_01m1 : ∀ x : Fin m, x = 0 ∨ x = 1 ∨ x = -1 → x ≠ 2 ∧ x ≠ -2 := by
    rintro x (rfl | rfl | rfl)
    · exact ⟨h02, h0m2⟩
    · exact ⟨h12, h1m2⟩
    · exact ⟨hm12, hm1m2⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨i, hi, _⟩ := mem_diffTwoPos_coords hd1
    rcases Finset.mem_union.mp hd2 with h | h
    · obtain ⟨j, hj, hk⟩ := mem_diffTwoNeg_coords h
      by_cases hij : i = j
      · exact h2m2 (hi.symm.trans (hij ▸ hj))
      · exact h02 ((hk i hij).symm.trans hi)
    · have h01m1 : d i = 0 ∨ d i = 1 ∨ d i = -1 := by
        rcases Finset.mem_union.mp h with h | h
        · exact diffCross_coord_eq h i
        · rcases Finset.mem_union.mp h with h | h
          · rcases diffAdd_coord_eq h i with h0 | h1
            · exact Or.inl h0
            · exact Or.inr (Or.inl h1)
          · rcases diffSub_coord_eq h i with h0 | hm1
            · exact Or.inl h0
            · exact Or.inr (Or.inr hm1)
      exact (hne_01m1 _ h01m1).1 hi
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨i, hi, _⟩ := mem_diffTwoNeg_coords hd1
    have h01m1 : d i = 0 ∨ d i = 1 ∨ d i = -1 := by
      rcases Finset.mem_union.mp hd2 with h | h
      · exact diffCross_coord_eq h i
      · rcases Finset.mem_union.mp h with h | h
        · rcases diffAdd_coord_eq h i with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (Or.inl h1)
        · rcases diffSub_coord_eq h i with h0 | hm1
          · exact Or.inl h0
          · exact Or.inr (Or.inr hm1)
    exact (hne_01m1 _ h01m1).2 hi
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨i, j, _, hi, hj, _⟩ := mem_diffCross_coords hd1
    rcases Finset.mem_union.mp hd2 with h | h
    · rcases diffAdd_coord_eq h j with h0 | h1
      · exact h0m1 (h0.symm.trans hj)
      · exact h1m1 (h1.symm.trans hj)
    · rcases diffSub_coord_eq h i with h0 | hm1
      · exact h01 (h0.symm.trans hi)
      · exact h1m1 (hi.symm.trans hm1)
  · rw [Finset.disjoint_left]
    intro d hd1 hd2
    obtain ⟨i, _, _, hi, _, _⟩ := mem_diffAdd_coords hd1
    rcases diffSub_coord_eq hd2 i with h0 | hm1
    · exact h01 (h0.symm.trans hi)
    · exact h1m1 (hi.symm.trans hm1)

private lemma diff_ne_zero_and_not_adj {m n : ℕ} [NeZero m] (hm : 5 ≤ m) {d : Fin n → Fin m}
    (hd : d ∈ diffTwoPos m n ∪
      (diffTwoNeg m n ∪ (diffCross m n ∪ (diffAdd m n ∪ diffSub m n))))
    (v : Fin n → Fin m) :
    v ≠ v + d ∧ ¬ (discreteTorus m n).Adj v (v + d) := by
  obtain ⟨h01, h0m1, h02, h0m2, _, h12, h1m2, hm12, hm1m2, _⟩ := (fin_five_ne (m := m) hm).1
  have hnz : d ≠ 0 := by
    intro h0
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨i, hi, _⟩ := mem_diffTwoPos_coords h; rw [h0] at hi; exact h02 hi
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi, _⟩ := mem_diffTwoNeg_coords h; rw [h0] at hi; exact h0m2 hi
      · rcases Finset.mem_union.mp h with h | h
        · obtain ⟨i, _, _, hi, _, _⟩ := mem_diffCross_coords h; rw [h0] at hi; exact h01 hi
        · rcases Finset.mem_union.mp h with h | h
          · obtain ⟨i, _, _, hi, _, _⟩ := mem_diffAdd_coords h; rw [h0] at hi; exact h01 hi
          · obtain ⟨i, _, _, hi, _, _⟩ := mem_diffSub_coords h; rw [h0] at hi; exact h0m1 hi
  have hndir : ∀ p : Fin n × Bool, d ≠ unitDir m n p := by
    intro ⟨k, b⟩ hdir
    rcases Finset.mem_union.mp hd with h | h
    · obtain ⟨i, hi, _⟩ := mem_diffTwoPos_coords h
      rw [hdir, unitDir_apply] at hi
      split_ifs at hi
      · exact h12 hi
      · exact hm12 hi
      · exact h02 hi
    · rcases Finset.mem_union.mp h with h | h
      · obtain ⟨i, hi, _⟩ := mem_diffTwoNeg_coords h
        rw [hdir, unitDir_apply] at hi
        split_ifs at hi
        · exact h1m2 hi
        · exact hm1m2 hi
        · exact h0m2 hi
      · have htwo : ∃ i j : Fin n, i ≠ j ∧ d i ≠ 0 ∧ d j ≠ 0 := by
          rcases Finset.mem_union.mp h with h | h
          · obtain ⟨i, j, hij, hi, hj, _⟩ := mem_diffCross_coords h
            exact ⟨i, j, hij, by rw [hi]; exact h01.symm, by rw [hj]; exact h0m1.symm⟩
          · rcases Finset.mem_union.mp h with h | h
            · obtain ⟨i, j, hij, hi, hj, _⟩ := mem_diffAdd_coords h
              exact ⟨i, j, hij, by rw [hi]; exact h01.symm, by rw [hj]; exact h01.symm⟩
            · obtain ⟨i, j, hij, hi, hj, _⟩ := mem_diffSub_coords h
              exact ⟨i, j, hij, by rw [hi]; exact h0m1.symm, by rw [hj]; exact h0m1.symm⟩
        obtain ⟨i, j, hij, hi0, hj0⟩ := htwo
        by_cases hki : i = k
        · have hkj : j ≠ k := fun heq ↦ hij (hki.trans heq.symm)
          have hv := congrFun hdir j
          rw [unitDir_apply, ite_eq_right_iff.mpr (fun h' ↦ False.elim (hkj h'))] at hv
          exact hj0 hv
        · have hv := congrFun hdir i
          rw [unitDir_apply, ite_eq_right_iff.mpr (fun h' ↦ False.elim (hki h'))] at hv
          exact hi0 hv
  refine ⟨fun h ↦ hnz (add_left_cancel (by rw [add_zero]; exact h.symm)), fun hadj ↦ ?_⟩
  obtain ⟨p, hp⟩ := (discreteTorus_adj_unitDir_iff (by omega) v (v + d)).mp hadj
  exact hndir p (add_left_cancel hp)

private lemma vertexClass_diffTwoPos {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffTwoPos m n) : vertexClass d = 2 := by
  rw [diffTwoPos, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  rw [vertexClass_add, vertexClass_unitVec, ← fin_two_eq_one_add_one]

private lemma vertexClass_diffTwoNeg {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffTwoNeg m n) : vertexClass d = -2 := by
  rw [diffTwoNeg, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  rw [vertexClass_neg, vertexClass_add, vertexClass_unitVec, ← fin_two_eq_one_add_one]

private lemma vertexClass_diffCross {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffCross m n) : vertexClass d = 0 := by
  rw [diffCross, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, _, rfl⟩
  rw [vertexClass_sub, vertexClass_unitVec, vertexClass_unitVec, sub_self]

private lemma vertexClass_diffAdd {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffAdd m n) : vertexClass d = 2 := by
  rw [diffAdd, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, _, rfl⟩
  rw [vertexClass_add, vertexClass_unitVec, vertexClass_unitVec, ← fin_two_eq_one_add_one]

private lemma vertexClass_diffSub {m n : ℕ} [NeZero m] {d : Fin n → Fin m}
    (hd : d ∈ diffSub m n) : vertexClass d = -2 := by
  rw [diffSub, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, _, rfl⟩
  rw [vertexClass_neg, vertexClass_add, vertexClass_unitVec, vertexClass_unitVec,
    ← fin_two_eq_one_add_one]

private lemma unitDir_add_eq_two_unitDir {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (i : Fin n) (b : Bool)
    {p q : Fin n × Bool}
    (h : unitDir m n (i, b) + unitDir m n (i, b) = unitDir m n p + unitDir m n q) :
    p = (i, b) := by
  obtain ⟨h01, h0m1, h02, h0m2, _, _, _, _, _, h2m2⟩ := (fin_five_ne (m := m) hm).1
  have hne0 : ∀ c : Bool, (if c then (1 : Fin m) else -1) ≠ 0 := by
    intro c; cases c <;> simp [h01.symm, h0m1.symm]
  have hpq : p.1 = q.1 := by
    by_contra hpq_ne
    have hp1 : p.1 = i := by
      by_contra hpi
      have hv := congrFun h p.1
      simp only [Pi.add_apply, unitDir_apply, hpi, hpq_ne, ↓reduceIte, add_zero] at hv
      exact hne0 p.2 hv.symm
    have hq1 : q.1 = i := by
      by_contra hqi
      have hv := congrFun h q.1
      have hqp : q.1 ≠ p.1 := Ne.symm hpq_ne
      simp only [Pi.add_apply, unitDir_apply, hqi, hqp, ↓reduceIte, zero_add, add_zero] at hv
      exact hne0 q.2 hv.symm
    exact hpq_ne (hp1.trans hq1.symm)
  have hpi : p.1 = i := by
    by_contra hpi
    have hqi : i ≠ q.1 := fun h1 ↦ hpi (hpq.trans h1.symm)
    have hpi' : i ≠ p.1 := Ne.symm hpi
    have hv := congrFun h i
    simp only [Pi.add_apply, unitDir_apply, hpi', hqi, ↓reduceIte, add_zero] at hv
    cases b <;> simp only [↓reduceIte, Bool.false_eq_true] at hv
    · exact h0m2 (calc (0 : Fin m) = -1 + -1 := hv.symm
        _ = -(1 + 1) := (neg_add 1 1).symm
        _ = -2 := by rw [← fin_two_eq_one_add_one])
    · exact h02 (hv.symm.trans fin_two_eq_one_add_one.symm)
  have hqi : q.1 = i := hpq.symm.trans hpi
  have hv := congrFun h i
  simp only [Pi.add_apply, unitDir_apply, hpi, hqi, ↓reduceIte] at hv
  cases hb : b <;> cases hp2 : p.2 <;> cases hq2 : q.2 <;>
    simp only [hb, hp2, hq2, ↓reduceIte, Bool.false_eq_true] at hv
  · exact Prod.ext hpi hp2
  · exfalso; exact h0m2 (calc (0 : Fin m) = -1 + 1 := (neg_add_cancel 1).symm
      _ = -1 + -1 := hv.symm
      _ = -(1 + 1) := (neg_add 1 1).symm
      _ = -2 := by rw [← fin_two_eq_one_add_one])
  · exfalso; exact h0m2 (calc (0 : Fin m) = 1 + -1 := (add_neg_cancel 1).symm
      _ = -1 + -1 := hv.symm
      _ = -(1 + 1) := (neg_add 1 1).symm
      _ = -2 := by rw [← fin_two_eq_one_add_one])
  · exfalso; exact h2m2.symm (calc (-2 : Fin m) = -(1 + 1) := by rw [← fin_two_eq_one_add_one]
      _ = -1 + -1 := neg_add 1 1
      _ = 1 + 1 := hv
      _ = 2 := fin_two_eq_one_add_one.symm)
  · exfalso; exact h2m2 (calc (2 : Fin m) = 1 + 1 := fin_two_eq_one_add_one
      _ = -1 + -1 := hv
      _ = -(1 + 1) := (neg_add 1 1).symm
      _ = -2 := by rw [← fin_two_eq_one_add_one])
  · exfalso; exact h02 (calc (0 : Fin m) = -1 + 1 := (neg_add_cancel 1).symm
      _ = 1 + 1 := hv.symm
      _ = 2 := fin_two_eq_one_add_one.symm)
  · exfalso; exact h02 (calc (0 : Fin m) = 1 + -1 := (add_neg_cancel 1).symm
      _ = 1 + 1 := hv.symm
      _ = 2 := fin_two_eq_one_add_one.symm)
  · exact Prod.ext hpi hp2

private lemma unitDir_add_eq_unitDir_add {m n : ℕ} [NeZero m] (hm : 5 ≤ m) {i j : Fin n}
    (hij : i ≠ j) (b₁ b₂ : Bool) {p q : Fin n × Bool}
    (h : unitDir m n (i, b₁) + unitDir m n (j, b₂) = unitDir m n p + unitDir m n q) :
    p = (i, b₁) ∨ p = (j, b₂) := by
  obtain ⟨h01, h0m1, _, _, h1m1, _, _, _, _, _⟩ := (fin_five_ne (m := m) hm).1
  have hne0 : ∀ c : Bool, (if c then (1 : Fin m) else -1) ≠ 0 := by
    intro c; cases c <;> simp [h01.symm, h0m1.symm]
  have hpq : p.1 ≠ q.1 := by
    intro hpq_eq
    have hi_or : i ≠ p.1 ∨ j ≠ p.1 := by
      by_cases hi : i = p.1
      · right; exact fun hj ↦ hij (hi.trans hj.symm)
      · left; exact hi
    rcases hi_or with hi | hj
    · have hv := congrFun h i
      simp only [Pi.add_apply, unitDir_apply, hij, hi, ← hpq_eq, ↓reduceIte, add_zero] at hv
      exact hne0 b₁ hv
    · have hv := congrFun h j
      simp only [Pi.add_apply, unitDir_apply, hij.symm, hj, ← hpq_eq, ↓reduceIte, zero_add,
        add_zero] at hv
      exact hne0 b₂ hv
  have hp_mem : p.1 = i ∨ p.1 = j := by
    by_contra hnot
    push Not at hnot
    have hv := congrFun h p.1
    simp only [Pi.add_apply, unitDir_apply, hnot.1, hnot.2, hpq, ↓reduceIte, add_zero] at hv
    exact hne0 p.2 hv.symm
  rcases hp_mem with hpi | hpj
  · left
    have hqi : i ≠ q.1 := hpi ▸ hpq
    have hv := congrFun h i
    simp only [Pi.add_apply, unitDir_apply, hpi, hij, hqi, ↓reduceIte, add_zero] at hv
    cases hb₁ : b₁ <;> cases hp2 : p.2 <;>
      simp only [hb₁, hp2, ↓reduceIte, Bool.false_eq_true] at hv
    · exact Prod.ext hpi hp2
    · exact False.elim (h1m1 hv.symm)
    · exact False.elim (h1m1 hv)
    · exact Prod.ext hpi hp2
  · right
    have hqj : j ≠ q.1 := hpj ▸ hpq
    have hv := congrFun h j
    simp only [Pi.add_apply, unitDir_apply, hpj, hij.symm, hqj, ↓reduceIte, zero_add,
      add_zero] at hv
    cases hb₂ : b₂ <;> cases hp2 : p.2 <;>
      simp only [hb₂, hp2, ↓reduceIte, Bool.false_eq_true] at hv
    · exact Prod.ext hpj hp2
    · exact False.elim (h1m1 hv.symm)
    · exact False.elim (h1m1 hv)
    · exact Prod.ext hpj hp2

private lemma mem_I₀_add_unitDir_iff {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v : Fin n → Fin m} (hv : Even (vertexClass v).val) (p : Fin n × Bool) :
    v + unitDir m n p ∈ iotaFinset m n hn (1, fun _ ↦ 1) ↔
      if p.2 then vertexClass v ≠ -1 else vertexClass v ≠ 0 := by
  rw [mem_I₀_iff hodd hn, vertexClass_add_unitDir]
  cases p.2 <;> simp only [Bool.false_eq_true, ↓reduceIte]
  · exact odd_val_sub_one_iff (by omega) hodd hv
  · exact odd_val_add_one_iff (by omega) hodd hv

private lemma relNeighborFinset_inter_card_eq {m n : ℕ} [NeZero m] (hm : 5 ≤ m)
    {I₀ : Finset (Fin n → Fin m)} {v d : Fin n → Fin m} (hv : v ∉ I₀) (hvd : v + d ∉ I₀)
    (S : Finset (Fin n × Bool))
    (hS : ∀ p : Fin n × Bool, p ∈ S ↔
      v + unitDir m n p ∈ I₀ ∧ ∃ q : Fin n × Bool, d = unitDir m n p + unitDir m n q) :
    (relNeighborFinset (discreteTorus m n) {v} I₀ ∩
      relNeighborFinset (discreteTorus m n) {v + d} I₀).card = S.card := by
  let f : Fin n × Bool → Fin n → Fin m := fun p ↦ v + unitDir m n p
  have himg : relNeighborFinset (discreteTorus m n) {v} I₀ ∩
      relNeighborFinset (discreteTorus m n) {v + d} I₀ = S.image f := by
    ext u
    rw [Finset.mem_inter,
      mem_relNeighborFinset_of_disjoint _ (Finset.disjoint_singleton_left.mpr hv),
      mem_relNeighborFinset_of_disjoint _ (Finset.disjoint_singleton_left.mpr hvd),
      Finset.mem_image]
    simp only [Finset.mem_singleton, exists_eq_left]
    constructor
    · rintro ⟨⟨hadj1, huI⟩, ⟨hadj2, _⟩⟩
      obtain ⟨p, rfl⟩ := (discreteTorus_adj_unitDir_iff (by omega) v u).mp hadj1
      obtain ⟨q, hq⟩ := (discreteTorus_adj_unitDir_iff (by omega)
        (v + unitDir m n p) (v + d)).mp hadj2.symm
      have hq' : v + d = v + (unitDir m n p + unitDir m n q) := by simpa [add_assoc] using hq
      have hd : d = unitDir m n p + unitDir m n q := add_left_cancel hq'
      exact ⟨p, (hS p).mpr ⟨huI, q, hd⟩, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      obtain ⟨huI, q, hd⟩ := (hS p).mp hp
      have hadj1 : (discreteTorus m n).Adj v (v + unitDir m n p) :=
        (discreteTorus_adj_unitDir_iff (by omega) _ _).mpr ⟨p, rfl⟩
      have hadj2 : (discreteTorus m n).Adj (v + d) (v + unitDir m n p) :=
        ((discreteTorus_adj_unitDir_iff (by omega) _ _).mpr ⟨q, by rw [hd, add_assoc]⟩).symm
      exact ⟨⟨hadj1, huI⟩, ⟨hadj2, huI⟩⟩
  have hinj : Function.Injective f := fun p q h ↦ unitDir_injective (by omega) (add_left_cancel h)
  rw [himg, Finset.card_image_of_injective _ hinj]

private lemma inter_card_diffTwoPos {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v d : Fin n → Fin m} (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))
    (hd : d ∈ diffTwoPos m n) (hvd : v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) :
    (relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
      relNeighborFinset (discreteTorus m n) {v + d}
        (iotaFinset m n hn (1, fun _ ↦ 1))).card = 1 := by
  rw [diffTwoPos, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
  have hvd_even := (mem_compl_I₀_iff hodd hn _).mp hvd
  rw [vertexClass_add, vertexClass_add, vertexClass_unitVec, ← fin_two_eq_one_add_one] at hvd_even
  have hv_ne : vertexClass v ≠ -1 := (even_add_two_iff hm hodd hv_even).mp hvd_even
  have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
    (Finset.mem_sdiff.mp hvd).2 {(i, true)} fun p ↦ by
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, true)).mpr hv_ne, (i, true), by simp⟩
    · rintro ⟨_, q, hq⟩
      exact unitDir_add_eq_two_unitDir hm i true (by simpa using hq)
  simpa using hcard

private lemma inter_card_diffTwoNeg {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v d : Fin n → Fin m} (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))
    (hd : d ∈ diffTwoNeg m n) (hvd : v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) :
    (relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
      relNeighborFinset (discreteTorus m n) {v + d}
        (iotaFinset m n hn (1, fun _ ↦ 1))).card = 1 := by
  rw [diffTwoNeg, Finset.mem_image] at hd
  rcases hd with ⟨i, _, rfl⟩
  have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
  have hvd_even := (mem_compl_I₀_iff hodd hn _).mp hvd
  rw [vertexClass_add, vertexClass_neg, vertexClass_add, vertexClass_unitVec,
    ← fin_two_eq_one_add_one, ← sub_eq_add_neg] at hvd_even
  have hv_ne : vertexClass v ≠ 0 := (even_sub_two_iff hm hodd hv_even).mp hvd_even
  have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
    (Finset.mem_sdiff.mp hvd).2 {(i, false)} fun p ↦ by
    simp only [Finset.mem_singleton]
    constructor
    · rintro rfl
      refine ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, false)).mpr hv_ne, (i, false), ?_⟩
      simp [neg_add_rev]
    · rintro ⟨_, q, hq⟩
      exact unitDir_add_eq_two_unitDir hm i false (by simpa [neg_add_rev] using hq)
  simpa using hcard

private lemma inter_card_diffCross {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v d : Fin n → Fin m} (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))
    (hd : d ∈ diffCross m n) :
    v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1) ∧
      (relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
        relNeighborFinset (discreteTorus m n) {v + d}
          (iotaFinset m n hn (1, fun _ ↦ 1))).card =
        if vertexClass v = 0 ∨ vertexClass v = -1 then 1 else 2 := by
  have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
  have hcls : vertexClass (v + d) = vertexClass v := by
    rw [vertexClass_add, vertexClass_diffCross hd, add_zero]
  have hvd : v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1) :=
    (mem_compl_I₀_iff hodd hn _).mpr (by simpa [hcls] using hv_even)
  refine ⟨hvd, ?_⟩
  rw [diffCross, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := (Finset.mem_filter.mp hij).2
  have h0_ne_neg1 : (0 : Fin m) ≠ -1 := zero_ne_neg_one (by omega)
  have h1 :
      unitVec m n i - unitVec m n j = unitDir m n (i, true) + unitDir m n (j, false) := by
    simp [sub_eq_add_neg]
  have h2 :
      unitVec m n i - unitVec m n j = unitDir m n (j, false) + unitDir m n (i, true) := by
    rw [h1, add_comm]
  by_cases hv0 : vertexClass v = 0
  · have hv_ne : vertexClass v ≠ -1 := by rw [hv0]; exact h0_ne_neg1
    have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
      (Finset.mem_sdiff.mp hvd).2 {(i, true)} fun p ↦ by
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl
        exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, true)).mpr hv_ne, (j, false), h1⟩
      · rintro ⟨hpI, q, hq⟩
        rcases unitDir_add_eq_unitDir_add hm hne true false (h1.symm.trans hq) with rfl | rfl
        · rfl
        · exact False.elim ((mem_I₀_add_unitDir_iff hm hodd hn hv_even (j, false)).mp hpI hv0)
    simp [hv0, hcard]
  · by_cases hvm1 : vertexClass v = -1
    · have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
        (Finset.mem_sdiff.mp hvd).2 {(j, false)} fun p ↦ by
        simp only [Finset.mem_singleton]
        constructor
        · rintro rfl
          exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (j, false)).mpr hv0, (i, true), h2⟩
        · rintro ⟨hpI, q, hq⟩
          rcases unitDir_add_eq_unitDir_add hm hne true false (h1.symm.trans hq) with rfl | rfl
          · exact False.elim ((mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, true)).mp hpI hvm1)
          · rfl
      simp [hvm1, hcard]
    · have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
        (Finset.mem_sdiff.mp hvd).2 {(i, true), (j, false)} fun p ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro (rfl | rfl)
          · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, true)).mpr hvm1, (j, false), h1⟩
          · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (j, false)).mpr hv0, (i, true), h2⟩
        · rintro ⟨_, q, hq⟩
          exact unitDir_add_eq_unitDir_add hm hne true false (h1.symm.trans hq)
      have hne_pair : ((i, true) : Fin n × Bool) ≠ (j, false) := by simp
      simp [hv0, hvm1, hcard, Finset.card_pair hne_pair]

private lemma inter_card_diffAdd {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v d : Fin n → Fin m} (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))
    (hd : d ∈ diffAdd m n) (hvd : v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) :
    (relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
      relNeighborFinset (discreteTorus m n) {v + d}
        (iotaFinset m n hn (1, fun _ ↦ 1))).card = 2 := by
  rw [diffAdd, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
  have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
  have hvd_even := (mem_compl_I₀_iff hodd hn _).mp hvd
  rw [vertexClass_add, vertexClass_add, vertexClass_unitVec, vertexClass_unitVec,
    ← fin_two_eq_one_add_one] at hvd_even
  have hv_ne : vertexClass v ≠ -1 := (even_add_two_iff hm hodd hv_even).mp hvd_even
  have h1 : unitVec m n i + unitVec m n j = unitDir m n (i, true) + unitDir m n (j, true) := by
    simp
  have h2 : unitVec m n i + unitVec m n j = unitDir m n (j, true) + unitDir m n (i, true) := by
    rw [h1, add_comm]
  have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
    (Finset.mem_sdiff.mp hvd).2 {(i, true), (j, true)} fun p ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, true)).mpr hv_ne, (j, true), h1⟩
      · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (j, true)).mpr hv_ne, (i, true), h2⟩
    · rintro ⟨_, q, hq⟩
      exact unitDir_add_eq_unitDir_add hm hne true true (h1.symm.trans hq)
  have hne_pair : ((i, true) : Fin n × Bool) ≠ (j, true) := fun h ↦ hne (congrArg Prod.fst h)
  rw [hcard, Finset.card_pair hne_pair]

private lemma inter_card_diffSub {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {v d : Fin n → Fin m} (hv : v ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))
    (hd : d ∈ diffSub m n) (hvd : v + d ∈ Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) :
    (relNeighborFinset (discreteTorus m n) {v} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
      relNeighborFinset (discreteTorus m n) {v + d}
        (iotaFinset m n hn (1, fun _ ↦ 1))).card = 2 := by
  rw [diffSub, Finset.mem_image] at hd
  rcases hd with ⟨⟨i, j⟩, hij, rfl⟩
  have hne : i ≠ j := ne_of_lt (Finset.mem_filter.mp hij).2
  have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
  have hvd_even := (mem_compl_I₀_iff hodd hn _).mp hvd
  rw [vertexClass_add, vertexClass_neg, vertexClass_add, vertexClass_unitVec, vertexClass_unitVec,
    ← fin_two_eq_one_add_one, ← sub_eq_add_neg] at hvd_even
  have hv_ne : vertexClass v ≠ 0 := (even_sub_two_iff hm hodd hv_even).mp hvd_even
  have h1 : -(unitVec m n i + unitVec m n j) =
      unitDir m n (i, false) + unitDir m n (j, false) := by
    simp [neg_add_rev, add_comm]
  have h2 : -(unitVec m n i + unitVec m n j) =
      unitDir m n (j, false) + unitDir m n (i, false) := by
    rw [h1, add_comm]
  have hcard := relNeighborFinset_inter_card_eq hm (Finset.mem_sdiff.mp hv).2
    (Finset.mem_sdiff.mp hvd).2 {(i, false), (j, false)} fun p ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro (rfl | rfl)
      · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (i, false)).mpr hv_ne, (j, false), h1⟩
      · exact ⟨(mem_I₀_add_unitDir_iff hm hodd hn hv_even (j, false)).mpr hv_ne, (i, false), h2⟩
    · rintro ⟨_, q, hq⟩
      exact unitDir_add_eq_unitDir_add hm hne false false (h1.symm.trans hq)
  have hne_pair : ((i, false) : Fin n × Bool) ≠ (j, false) := fun h ↦ hne (congrArg Prod.fst h)
  rw [hcard, Finset.card_pair hne_pair]

private lemma sum_compl_I₀_P₂ {m n : ℕ} [NeZero m] (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n) :
    (∑ p ∈ ((Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1)) ×ˢ
        (Finset.univ \ iotaFinset m n hn (1, fun _ ↦ 1))).filter
        (fun p ↦ p.1 ≠ p.2 ∧ ¬ (discreteTorus m n).Adj p.1 p.2 ∧
          (relNeighborFinset (discreteTorus m n) {p.1} (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
            relNeighborFinset (discreteTorus m n) {p.2}
              (iotaFinset m n hn (1, fun _ ↦ 1))).Nonempty),
        ((2 : ℝ) ^ (relNeighborFinset (discreteTorus m n) {p.1}
              (iotaFinset m n hn (1, fun _ ↦ 1)) ∩
            relNeighborFinset (discreteTorus m n) {p.2}
              (iotaFinset m n hn (1, fun _ ↦ 1))).card - 1) *
          ((2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.1}
              (iotaFinset m n hn (1, fun _ ↦ 1))).card *
            (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {p.2}
              (iotaFinset m n hn (1, fun _ ↦ 1))).card)) =
      (m : ℝ) ^ (n - 1) *
        (2 * ((n : ℝ) * (n : ℝ) - (n : ℝ)) * (2 : ℝ)⁻¹ ^ (2 * n) +
          (6 * (n : ℝ) * (n : ℝ) - 2 * (n : ℝ)) * (2 : ℝ)⁻¹ ^ (3 * n) +
          ((3 * (m : ℝ) - 12) * (n : ℝ) ^ 2 + (7 - 2 * (m : ℝ)) * (n : ℝ)) *
            (2 : ℝ)⁻¹ ^ (4 * n)) := by
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  let U := Finset.univ \ I₀
  let D : Finset (Fin n → Fin m) :=
    diffTwoPos m n ∪ (diffTwoNeg m n ∪ (diffCross m n ∪ (diffAdd m n ∪ diffSub m n)))
  let P₂ := (U ×ˢ U).filter
    fun p ↦ p.1 ≠ p.2 ∧ ¬ (discreteTorus m n).Adj p.1 p.2 ∧
      (relNeighborFinset (discreteTorus m n) {p.1} I₀ ∩
        relNeighborFinset (discreteTorus m n) {p.2} I₀).Nonempty
  let term : (Fin n → Fin m) → (Fin n → Fin m) → ℝ := fun v w ↦
    ((2 : ℝ) ^ (relNeighborFinset (discreteTorus m n) {v} I₀ ∩
        relNeighborFinset (discreteTorus m n) {w} I₀).card - 1) *
      ((2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {v} I₀).card *
        (2 : ℝ)⁻¹ ^ (relNeighborFinset (discreteTorus m n) {w} I₀).card)
  have hmem_iff : ∀ v w : Fin n → Fin m,
      (v, w) ∈ P₂ ↔ v ∈ U ∧ w - v ∈ D ∧ v + (w - v) ∈ U := by
    intro v w
    constructor
    · intro hp
      obtain ⟨hpU, hne, _, hne_inter⟩ := Finset.mem_filter.mp hp
      obtain ⟨hvU, hwU⟩ := Finset.mem_product.mp hpU
      refine ⟨hvU, ?_, by simpa [add_sub_cancel] using hwU⟩
      obtain ⟨u, hu⟩ := hne_inter
      rw [Finset.mem_inter,
        mem_relNeighborFinset_of_disjoint _ (Finset.disjoint_singleton_left.mpr
          (Finset.mem_sdiff.mp hvU).2),
        mem_relNeighborFinset_of_disjoint _ (Finset.disjoint_singleton_left.mpr
          (Finset.mem_sdiff.mp hwU).2)] at hu
      simp only [Finset.mem_singleton, exists_eq_left] at hu
      obtain ⟨p, rfl⟩ := (discreteTorus_adj_unitDir_iff (by omega) v u).mp hu.1.1
      obtain ⟨q, rfl⟩ := (discreteTorus_adj_unitDir_iff (by omega) _ w).mp hu.2.1.symm
      have hsub : v + unitDir m n p + unitDir m n q - v = unitDir m n p + unitDir m n q := by abel
      rw [hsub]
      by_cases hpq : p.1 = q.1
      · rcases p with ⟨i, b₁⟩
        rcases q with ⟨j, b₂⟩
        dsimp at hpq
        subst hpq
        cases b₁ <;> cases b₂
        · refine Finset.mem_union_right _ (Finset.mem_union_left _ ?_)
          rw [diffTwoNeg, Finset.mem_image]
          exact ⟨i, Finset.mem_univ i, by simp [neg_add_rev]⟩
        · exfalso; apply hne; ext k; simp
        · exfalso; apply hne; ext k; simp
        · refine Finset.mem_union_left _ ?_
          rw [diffTwoPos, Finset.mem_image]
          exact ⟨i, Finset.mem_univ i, by simp⟩
      · rcases p with ⟨i, b₁⟩
        rcases q with ⟨j, b₂⟩
        dsimp at hpq
        cases b₁ <;> cases b₂
        · refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_right _ ?_)))
          rw [diffSub, Finset.mem_image]
          rcases lt_or_gt_of_ne hpq with hij | hji
          · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩,
              by simp [neg_add_rev, add_comm]⟩
          · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩,
              by simp [neg_add_rev, add_comm]⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          rw [diffCross, Finset.mem_image]
          exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, Ne.symm hpq⟩,
            by simp [sub_eq_add_neg, add_comm]⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_union_left _ ?_))
          rw [diffCross, Finset.mem_image]
          exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hpq⟩, by simp [sub_eq_add_neg]⟩
        · refine Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_union_right _ (Finset.mem_union_left _ ?_)))
          rw [diffAdd, Finset.mem_image]
          rcases lt_or_gt_of_ne hpq with hij | hji
          · exact ⟨(i, j), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij⟩, by simp⟩
          · exact ⟨(j, i), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hji⟩, by simp [add_comm]⟩
    · rintro ⟨hvU, hdD, hvdU⟩
      have hvw : w = v + (w - v) := (add_sub_cancel v w).symm
      obtain ⟨hne, hnadj⟩ := diff_ne_zero_and_not_adj hm hdD v
      have hne_inter : (relNeighborFinset (discreteTorus m n) {v} I₀ ∩
          relNeighborFinset (discreteTorus m n) {w} I₀).Nonempty := by
        rw [hvw, ← Finset.card_pos]
        rcases Finset.mem_union.mp hdD with h | h
        · rw [inter_card_diffTwoPos hm hodd hn hvU h hvdU]; omega
        · rcases Finset.mem_union.mp h with h | h
          · rw [inter_card_diffTwoNeg hm hodd hn hvU h hvdU]; omega
          · rcases Finset.mem_union.mp h with h | h
            · rw [(inter_card_diffCross hm hodd hn hvU h).2]; split_ifs <;> omega
            · rcases Finset.mem_union.mp h with h | h
              · rw [inter_card_diffAdd hm hodd hn hvU h hvdU]; omega
              · rw [inter_card_diffSub hm hodd hn hvU h hvdU]; omega
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvU, hvw ▸ hvdU⟩,
        hvw ▸ hne, hvw ▸ hnadj, hne_inter⟩
  have hbij : ∑ p ∈ P₂, term p.1 p.2 =
      ∑ p ∈ (U ×ˢ D).filter (fun p ↦ p.1 + p.2 ∈ U), term p.1 (p.1 + p.2) := by
    refine Finset.sum_bij (fun p _ ↦ (p.1, p.2 - p.1)) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hvU, hdD, hvdU⟩ := (hmem_iff p.1 p.2).mp hp
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hvU, hdD⟩, hvdU⟩
    · intro p₁ _ p₂ _ h
      have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
      have h2 : p₁.2 - p₁.1 = p₂.2 - p₂.1 := (Prod.mk.inj h).2
      rw [h1] at h2
      exact Prod.ext h1 (sub_left_inj.mp h2)
    · rintro ⟨v, d⟩ hvd
      obtain ⟨hvdP, hvdU⟩ := Finset.mem_filter.mp hvd
      obtain ⟨hvU, hdD⟩ := Finset.mem_product.mp hvdP
      exact ⟨(v, v + d), (hmem_iff v (v + d)).mpr ⟨hvU, by simpa using hdD, by simpa using hvdU⟩,
        by simp⟩
    · intro p _
      simp [add_sub_cancel]
  rw [hbij, Finset.sum_filter, Finset.sum_product_right]
  obtain ⟨hd1, hd2, hd3, hd4⟩ := diff_disjoint_sets (m := m) (n := n) hm
  simp only [D]
  rw [Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_union hd3, Finset.sum_union hd4]
  let tail34 : ℝ :=
    (m : ℝ) ^ (n - 1) * (2 * (2 : ℝ)⁻¹ ^ (3 * n) + ((m : ℝ) - 5) / 2 * (2 : ℝ)⁻¹ ^ (4 * n))
  have hsum_add_class : ∀ (S : Finset (Fin n → Fin m)) (k : ℕ),
      (∀ d ∈ S, vertexClass d = 2) →
      (∀ d ∈ S, ∀ v ∈ U, v + d ∈ U →
        (relNeighborFinset (discreteTorus m n) {v} I₀ ∩
          relNeighborFinset (discreteTorus m n) {v + d} I₀).card = k) →
      (∑ d ∈ S, ∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) =
        (S.card : ℝ) * (((2 : ℝ) ^ k - 1) * tail34) := by
    intro S k hcls_S hcard_S
    have hconst : ∀ d ∈ S,
        (∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) = ((2 : ℝ) ^ k - 1) * tail34 := by
      intro d hd
      have htail :
          (∑ v ∈ U, if vertexClass v = -1 then (0 : ℝ)
            else classWeight m n (vertexClass v) * classWeight m n (vertexClass v + 2)) =
            tail34 := by
        dsimp only [U, I₀]
        rw [sum_compl_I₀_classFn hodd hn
            (fun p ↦ if p = -1 then (0 : ℝ) else classWeight m n p * classWeight m n (p + 2)),
          sum_evenClasses_addTwo hm hodd]
      rw [← htail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
      have hcls_add : vertexClass (v + d) = vertexClass v + 2 := by
        rw [vertexClass_add, hcls_S d hd]
      have hmem : v + d ∈ U ↔ vertexClass v ≠ -1 := by
        rw [show (v + d ∈ U) ↔ Even (vertexClass (v + d)).val from mem_compl_I₀_iff hodd hn _,
          hcls_add]
        exact even_add_two_iff hm hodd hv_even
      by_cases hvm1 : vertexClass v = -1
      · have hnot : v + d ∉ U := fun h ↦ (hmem.mp h) hvm1
        simp [hvm1, hnot]
      · have hvdU : v + d ∈ U := hmem.mpr hvm1
        simp only [hvdU, ↓reduceIte, hvm1, term]
        rw [hcard_S d hd v hv hvdU,
          relNeighborFinset_singleton_I₀_card (by omega) hodd hn hv,
          relNeighborFinset_singleton_I₀_card (by omega) hodd hn hvdU, hcls_add]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_sub_class : ∀ (S : Finset (Fin n → Fin m)) (k : ℕ),
      (∀ d ∈ S, vertexClass d = -2) →
      (∀ d ∈ S, ∀ v ∈ U, v + d ∈ U →
        (relNeighborFinset (discreteTorus m n) {v} I₀ ∩
          relNeighborFinset (discreteTorus m n) {v + d} I₀).card = k) →
      (∑ d ∈ S, ∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) =
        (S.card : ℝ) * (((2 : ℝ) ^ k - 1) * tail34) := by
    intro S k hcls_S hcard_S
    have hconst : ∀ d ∈ S,
        (∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) = ((2 : ℝ) ^ k - 1) * tail34 := by
      intro d hd
      have htail :
          (∑ v ∈ U, if vertexClass v = 0 then (0 : ℝ)
            else classWeight m n (vertexClass v) * classWeight m n (vertexClass v - 2)) =
            tail34 := by
        dsimp only [U, I₀]
        rw [sum_compl_I₀_classFn hodd hn
            (fun p ↦ if p = 0 then (0 : ℝ) else classWeight m n p * classWeight m n (p - 2)),
          sum_evenClasses_subTwo hm hodd]
      rw [← htail, Finset.mul_sum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hv_even := (mem_compl_I₀_iff hodd hn v).mp hv
      have hcls_sub : vertexClass (v + d) = vertexClass v - 2 := by
        rw [vertexClass_add, hcls_S d hd, ← sub_eq_add_neg]
      have hmem : v + d ∈ U ↔ vertexClass v ≠ 0 := by
        rw [show (v + d ∈ U) ↔ Even (vertexClass (v + d)).val from mem_compl_I₀_iff hodd hn _,
          hcls_sub]
        exact even_sub_two_iff hm hodd hv_even
      by_cases hv0 : vertexClass v = 0
      · have hnot : v + d ∉ U := fun h ↦ (hmem.mp h) hv0
        simp [hv0, hnot]
      · have hvdU : v + d ∈ U := hmem.mpr hv0
        simp only [hvdU, ↓reduceIte, hv0, term]
        rw [hcard_S d hd v hv hvdU,
          relNeighborFinset_singleton_I₀_card (by omega) hodd hn hv,
          relNeighborFinset_singleton_I₀_card (by omega) hodd hn hvdU, hcls_sub]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
  have hsum_twoPos := hsum_add_class (diffTwoPos m n) 1
    (fun _ hd ↦ vertexClass_diffTwoPos hd)
    (fun _ hd _ hv hvdU ↦ inter_card_diffTwoPos hm hodd hn hv hd hvdU)
  have hsum_twoNeg := hsum_sub_class (diffTwoNeg m n) 1
    (fun _ hd ↦ vertexClass_diffTwoNeg hd)
    (fun _ hd _ hv hvdU ↦ inter_card_diffTwoNeg hm hodd hn hv hd hvdU)
  have hsum_add := hsum_add_class (diffAdd m n) 2
    (fun _ hd ↦ vertexClass_diffAdd hd)
    (fun _ hd _ hv hvdU ↦ inter_card_diffAdd hm hodd hn hv hd hvdU)
  have hsum_sub := hsum_sub_class (diffSub m n) 2
    (fun _ hd ↦ vertexClass_diffSub hd)
    (fun _ hd _ hv hvdU ↦ inter_card_diffSub hm hodd hn hv hd hvdU)
  have hsum_cross :
      (∑ d ∈ diffCross m n, ∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) =
        ((n : ℝ) * (n : ℝ) - (n : ℝ)) * ((m : ℝ) ^ (n - 1) *
          (2 * (2 : ℝ)⁻¹ ^ (2 * n) + 3 * ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n))) := by
    have hconst : ∀ d ∈ diffCross m n,
        (∑ v ∈ U, if v + d ∈ U then term v (v + d) else 0) =
          (m : ℝ) ^ (n - 1) *
            (2 * (2 : ℝ)⁻¹ ^ (2 * n) + 3 * ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n)) := by
      intro d hd
      have hcross_U :
          (∑ v ∈ U, (if vertexClass v = 0 ∨ vertexClass v = -1 then (1 : ℝ) else 3) *
            (classWeight m n (vertexClass v) * classWeight m n (vertexClass v))) =
            (m : ℝ) ^ (n - 1) *
              (2 * (2 : ℝ)⁻¹ ^ (2 * n) + 3 * ((m : ℝ) - 3) / 2 * (2 : ℝ)⁻¹ ^ (4 * n)) := by
        dsimp only [U, I₀]
        rw [sum_compl_I₀_classFn hodd hn
            (fun p ↦ (if p = 0 ∨ p = -1 then (1 : ℝ) else 3) *
              (classWeight m n p * classWeight m n p)),
          sum_evenClasses_cross hm hodd]
      rw [← hcross_U]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      obtain ⟨hvdU, hcard⟩ := inter_card_diffCross hm hodd hn hv hd
      have hcls : vertexClass (v + d) = vertexClass v := by
        rw [vertexClass_add, vertexClass_diffCross hd, add_zero]
      change v + d ∈ U at hvdU
      simp only [hvdU, ↓reduceIte, term]
      rw [hcard, relNeighborFinset_singleton_I₀_card (by omega) hodd hn hv,
        relNeighborFinset_singleton_I₀_card (by omega) hodd hn hvdU, hcls]
      split_ifs <;> norm_num
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul, diffCross_card hm]
  rw [hsum_twoPos, hsum_twoNeg, hsum_cross, hsum_add, hsum_sub]
  have htp_c : ((diffTwoPos m n).card : ℝ) = n := by exact_mod_cast diffTwoPos_card hm
  have htn_c : ((diffTwoNeg m n).card : ℝ) = n := by exact_mod_cast diffTwoNeg_card hm
  have hadd_c : ((diffAdd m n).card : ℝ) = ((n : ℝ) * (n : ℝ) - (n : ℝ)) / 2 := by
    linarith [diffAdd_card (m := m) (n := n) hm]
  have hsub_c : ((diffSub m n).card : ℝ) = ((n : ℝ) * (n : ℝ) - (n : ℝ)) / 2 := by
    linarith [diffSub_card (m := m) (n := n) hm]
  rw [htp_c, htn_c, hadd_c, hsub_c]
  dsimp only [tail34]
  ring

/-- Exact formula for the second cluster expansion term $L_2(\mathcal{P}(\mathbb{Z}_m^n, I))$
for odd $m \ge 5$, $n \ge 1$, and any maximum independent set $I$. -/
theorem clusterExpansionTerm_two_discreteTorus {m n : ℕ} (hm : 5 ≤ m) (hodd : Odd m) (hn : 1 ≤ n)
    {I : Finset (Fin n → Fin m)} (hI : I ∈ (discreteTorus m n).maxIndepFinsets) :
    clusterExpansionTerm (discreteTorus m n) I 2 =
      (m : ℝ) ^ (n - 1) *
        (((n : ℝ) ^ 2 - 2 * (n : ℝ) - 1) * (2 : ℝ)⁻¹ ^ (2 * n) +
          (3 * (n : ℝ) ^ 2 - (n : ℝ)) * (2 : ℝ)⁻¹ ^ (3 * n) +
          ((3 * (m : ℝ) - 12) / 2 * (n : ℝ) ^ 2 + (7 - 2 * (m : ℝ)) / 2 * (n : ℝ) -
            ((m : ℝ) - 3) / 4) * (2 : ℝ)⁻¹ ^ (4 * n)) := by
  have : NeZero m := ⟨by omega⟩
  let I₀ := iotaFinset m n hn (1, fun _ ↦ 1)
  have hI₀ : I₀ ∈ (discreteTorus m n).maxIndepFinsets :=
    iotaFinset_mem_maxIndepFinsets (by omega) hodd hn (1, fun _ ↦ 1)
  have hI₀_indep : (discreteTorus m n).IsIndepSet (I₀ : Set (Fin n → Fin m)) :=
    isIndepSet_iotaFinset (by omega) hodd hn (1, fun _ ↦ 1)
  obtain ⟨e, he⟩ := exists_torusIso_image_iota_eq (by omega) hodd hn hI hI₀
  rw [Iso.clusterExpansionTerm_eq e I 2, he, clusterExpansionTerm_two_eq _ hI₀_indep,
    sum_compl_I₀_diag hm hodd hn, sum_compl_I₀_adj hm hodd hn, sum_compl_I₀_P₂ hm hodd hn]
  ring

end SecondTerm

/-! ### 4. Asymptotic Conjecture for $\mathbb{Z}_5^n$ and $\mathbb{Z}_7^n$ -/

section ConjectureFiveSeven

/-- Conjecture predicting the asymptotic number of independent sets in $\mathbb{Z}_5^n$ and
$\mathbb{Z}_7^n$ as $n \to \infty$. -/
def indepCountFiveSevenConjecture : Prop :=
  Filter.Tendsto
      (fun n : ℕ ↦ ((discreteTorus 5 n).merrifieldSimmonsIndex : ℝ) /
        (5 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * 5 ^ (n - 1)) *
          Real.exp ((5 / 2 : ℝ) ^ (n - 1) +
            ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / 4 * (5 / 4 : ℝ) ^ (n - 1))))
      Filter.atTop (nhds 1) ∧
    Filter.Tendsto
      (fun n : ℕ ↦ ((discreteTorus 7 n).merrifieldSimmonsIndex : ℝ) /
        (7 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 * 7 ^ (n - 1)) *
          Real.exp ((7 / 2 : ℝ) ^ (n - 1) +
            ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) / 4 * (7 / 4 : ℝ) ^ (n - 1))))
      Filter.atTop (nhds 1)

/-- Definitional unfolding of `indepCountFiveSevenConjecture`. -/
lemma indepCountFiveSevenConjecture_def :
    indepCountFiveSevenConjecture =
      (Filter.Tendsto
          (fun n : ℕ ↦ ((discreteTorus 5 n).merrifieldSimmonsIndex : ℝ) /
            (5 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * 5 ^ (n - 1)) *
              Real.exp ((5 / 2 : ℝ) ^ (n - 1) +
                ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / 4 * (5 / 4 : ℝ) ^ (n - 1))))
          Filter.atTop (nhds 1) ∧
        Filter.Tendsto
          (fun n : ℕ ↦ ((discreteTorus 7 n).merrifieldSimmonsIndex : ℝ) /
            (7 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 * 7 ^ (n - 1)) *
              Real.exp ((7 / 2 : ℝ) ^ (n - 1) +
                ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) / 4 * (7 / 4 : ℝ) ^ (n - 1))))
          Filter.atTop (nhds 1)) := by rfl

private lemma tendsto_div_nhds_one_iff {f g : ℕ → ℝ} (hg : ∀ n, 0 < g n) :
    Filter.Tendsto (fun n ↦ f n / g n) Filter.atTop (nhds 1) ↔
      ∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N, (1 - ε) * g n ≤ f n ∧ f n ≤ (1 + ε) * g n := by
  rw [Metric.tendsto_atTop]
  constructor
  · intro h ε hε
    obtain ⟨N, hN⟩ := h ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist := abs_lt.mp (by simpa [Real.dist_eq] using hN n hn)
    have hgn := hg n
    constructor
    · exact (le_div_iff₀ hgn).mp (by linarith)
    · exact (div_le_iff₀ hgn).mp (by linarith)
  · intro h ε hε
    obtain ⟨N, hN⟩ := h (ε / 2) (half_pos hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hlo, hhi⟩ := hN n hn
    have hgn := hg n
    have hlo' : -(ε / 2) ≤ f n / g n - 1 := by
      have := (le_div_iff₀ hgn).mpr hlo
      linarith
    have hhi' : f n / g n - 1 ≤ ε / 2 := by
      have := (div_le_iff₀ hgn).mpr hhi
      linarith
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith

/-- Explicit $(1 \pm \varepsilon)$ asymptotic characterization of
`indepCountFiveSevenConjecture`. -/
lemma indepCountFiveSevenConjecture_iff :
    indepCountFiveSevenConjecture ↔
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
        (1 - ε) * (5 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * 5 ^ (n - 1)) *
          Real.exp ((5 / 2 : ℝ) ^ (n - 1) +
            ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / 4 * (5 / 4 : ℝ) ^ (n - 1))) ≤
          ((discreteTorus 5 n).merrifieldSimmonsIndex : ℝ) ∧
        ((discreteTorus 5 n).merrifieldSimmonsIndex : ℝ) ≤
          (1 + ε) * (5 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (2 * 5 ^ (n - 1)) *
            Real.exp ((5 / 2 : ℝ) ^ (n - 1) +
              ((n : ℝ) ^ 2 - 2 * (n : ℝ)) / 4 * (5 / 4 : ℝ) ^ (n - 1)))) ∧
      (∀ ε > (0 : ℝ), ∃ N : ℕ, ∀ n ≥ N,
        (1 - ε) * (7 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 * 7 ^ (n - 1)) *
          Real.exp ((7 / 2 : ℝ) ^ (n - 1) +
            ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) / 4 * (7 / 4 : ℝ) ^ (n - 1))) ≤
          ((discreteTorus 7 n).merrifieldSimmonsIndex : ℝ) ∧
        ((discreteTorus 7 n).merrifieldSimmonsIndex : ℝ) ≤
          (1 + ε) * (7 * (2 : ℝ) ^ (n - 1) * (2 : ℝ) ^ (3 * 7 ^ (n - 1)) *
            Real.exp ((7 / 2 : ℝ) ^ (n - 1) +
              ((n : ℝ) ^ 2 - 2 * (n : ℝ) + 1) / 4 * (7 / 4 : ℝ) ^ (n - 1)))) := by
  rw [indepCountFiveSevenConjecture_def]
  exact and_congr
    (tendsto_div_nhds_one_iff fun n ↦ by positivity)
    (tendsto_div_nhds_one_iff fun n ↦ by positivity)

end ConjectureFiveSeven

end Papers.arxiv_2310_02747
