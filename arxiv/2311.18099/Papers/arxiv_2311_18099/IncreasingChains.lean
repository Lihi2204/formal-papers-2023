module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zachary Hamaker, "Dual Schubert polynomials
   via a Cauchy identity", arXiv:2311.18099, https://arxiv.org/abs/2311.18099. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_18099.ChainSymmetries

/-!
# Label Content, Multinomial Orbit Counting, and $\prec$-Increasing Chains

This module formalizes the $\prec$-increasing labeled chain expansion of `arXiv:2311.18099`
(*Dual Schubert polynomials via a Cauchy identity*, `DualSchubNote.tex:380–390`):

1. **Label content and permutation counting**: `listContent`, `IsOrdIncreasing`, unique sorting
   `existsUnique_perm_isOrdIncreasing`, and the multinomial orbit-stabilizer identity
   `card_perm_mul_multiFactorial` ($|\{\mathbf{d}' \sim \mathbf{d}_0\}| \cdot \alpha(\mathbf{d}_0)!
   = p!$).
2. **Exact $\prec$-increasing chain expansion**: `skewDualSchubert_eq_sum_increasing` and
   `skewDualSchubert_eq_sum_increasing_lrCoeff`, showing
   $\mathfrak{D}_{u,w} = \sum_{C \in \mathcal{C}_\prec(u,w)} \frac{1}{\alpha(C)!} \prod_i X_{d_i}
   = \sum_v c_{uv}^w \mathfrak{D}_{1,v}$.

## Main declarations

* `listContent`, `IsOrdIncreasing`, `existsUnique_perm_isOrdIncreasing`,
  `finite_perm_list`, `card_perm_mul_multiFactorial`, `algebraMap_div_multiFactorial_eq_card_perm`.
* `skewDualSchubert_eq_sum_increasing`, `skewDualSchubert_eq_sum_increasing_lrCoeff`.

## Source correspondence

* `DualSchubNote.tex` (`arXiv:2311.18099`):
  * Section 3 (`DualSchubNote.tex:380–390`)
-/

public section

namespace Papers.arxiv_2311_18099

open Combinatorics.DoubleSchubert

section ContentAndPermutations

/-- Content vector $\alpha(\mathbf{d})$ of a label list `d : List ℕ`, with
`listContent d i = #{j : d_j = i}`. -/
noncomputable def listContent (d : List ℕ) : ℕ →₀ ℕ :=
  d.foldr (fun i f ↦ f + Finsupp.single i 1) 0

/-- Definitional unfolding of `listContent`. -/
lemma listContent_def (d : List ℕ) :
    listContent d = d.foldr (fun i f ↦ f + Finsupp.single i 1) 0 := (rfl)

@[simp] theorem listContent_nil : listContent [] = 0 := by rfl

@[simp] theorem listContent_cons (a : ℕ) (d : List ℕ) :
    listContent (a :: d) = listContent d + Finsupp.single a 1 := by rfl

@[simp] theorem listContent_apply (d : List ℕ) (k : ℕ) :
    listContent d k = d.count k := by
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [listContent_cons, Finsupp.add_apply, ih, Finsupp.single_apply, List.count_cons]
    by_cases hak : a = k
    · subst hak; simp
    · simp [hak]

/-- Permuting a list preserves its content vector. -/
theorem listContent_perm {d d' : List ℕ} (h : d.Perm d') :
    listContent d = listContent d' := by
  ext k
  rw [listContent_apply, listContent_apply, h.count_eq]

/-- Total degree of `listContent d` equals `d.length`. -/
theorem listContent_degree (d : List ℕ) : (listContent d).degree = d.length := by
  induction d with
  | nil => simp
  | cons a d ih =>
    rw [listContent_cons, map_add, ih, Finsupp.degree_single, List.length_cons]

/-- Monomial product formula $\prod_{i} x_{d_i} = x^{\alpha(\mathbf{d})}$. -/
theorem prod_map_X_eq_monomial_listContent (R : Type*) [CommRing R] (d : List ℕ) :
    (d.map (MvPolynomial.X : ℕ → MvPolynomial ℕ R)).prod =
      MvPolynomial.monomial (listContent d) 1 := by
  induction d with
  | nil => simp [MvPolynomial.monomial_zero']
  | cons a d ih =>
    rw [List.map_cons, List.prod_cons, ih, listContent_cons,
      ← pow_one (MvPolynomial.X a : MvPolynomial ℕ R), MvPolynomial.X_pow_eq_monomial,
      MvPolynomial.monomial_mul_monomial, one_mul, add_comm]

/-- A label list `d` is $\prec$-increasing (weakly increasing with respect to a strict total
order `lt`) if no later entry precedes an earlier entry under `lt`. -/
def IsOrdIncreasing (lt : ℕ → ℕ → Prop) (d : List ℕ) : Prop :=
  d.Pairwise (fun a b ↦ ¬ lt b a)

/-- Definitional unfolding of `IsOrdIncreasing`. -/
lemma isOrdIncreasing_def (lt : ℕ → ℕ → Prop) (d : List ℕ) :
    IsOrdIncreasing lt d ↔ d.Pairwise (fun a b ↦ ¬ lt b a) := Iff.rfl

private lemma not_lt_trans_of_isStrictTotalOrder (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ ⦃a b c : ℕ⦄, ¬ lt b a → ¬ lt c b → ¬ lt c a := by
  intro a b c hba hcb hca
  rcases trichotomous_of lt a b with hab | rfl | hab
  · rcases trichotomous_of lt b c with hbc | rfl | hbc
    · exact irrefl_of lt a (trans_of lt (trans_of lt hab hbc) hca)
    · exact hba hca
    · exact hcb hbc
  · exact hcb hca
  · exact hba hab

private lemma eq_of_not_lt_of_not_lt (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ ⦃a b : ℕ⦄, ¬ lt b a → ¬ lt a b → a = b := by
  intro a b hba hab
  rcases trichotomous_of lt a b with h | rfl | h
  · exact absurd h hab
  · rfl
  · exact absurd h hba

private lemma pairwise_eq_of_perm (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] :
    ∀ {d₁ d₂ : List ℕ},
      d₁.Pairwise (fun a b ↦ ¬ lt b a) → d₂.Pairwise (fun a b ↦ ¬ lt b a) →
      d₁.Perm d₂ → d₁ = d₂
  | [], [], _, _, _ => rfl
  | [], _ :: _, _, _, h => by simp at h
  | _ :: _, [], _, _, h => by simp at h
  | a :: l₁, b :: l₂, hp₁, hp₂, hperm => by
    have ha : a ∈ b :: l₂ := hperm.mem_iff.mp (List.mem_cons_self ..)
    have hb : b ∈ a :: l₁ := hperm.mem_iff.mpr (List.mem_cons_self ..)
    have hab : ¬ lt a b := by
      rcases List.mem_cons.mp ha with rfl | hal₂
      · exact irrefl_of lt _
      · exact (List.pairwise_cons.mp hp₂).1 a hal₂
    have hba : ¬ lt b a := by
      rcases List.mem_cons.mp hb with rfl | hbl₁
      · exact irrefl_of lt _
      · exact (List.pairwise_cons.mp hp₁).1 b hbl₁
    obtain rfl : a = b := eq_of_not_lt_of_not_lt lt hba hab
    congr 1
    exact pairwise_eq_of_perm lt (List.pairwise_cons.mp hp₁).2 (List.pairwise_cons.mp hp₂).2
      hperm.cons_inv

/-- Every label list `d` has a unique permutation that is $\prec$-increasing. -/
theorem existsUnique_perm_isOrdIncreasing (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt]
    (d : List ℕ) :
    ∃! d₀ : List ℕ, d₀.Perm d ∧ IsOrdIncreasing lt d₀ := by
  classical
  let r : ℕ → ℕ → Prop := fun a b ↦ ¬ lt b a
  have hr_total : ∀ a b, r a b ∨ r b a := fun a b ↦ by
    rcases trichotomous_of lt a b with h | rfl | h
    · left; exact fun h' ↦ irrefl_of lt a (trans_of lt h h')
    · left; exact irrefl_of lt a
    · right; exact fun h' ↦ irrefl_of lt b (trans_of lt h h')
  have hr_trans : ∀ {a b c}, r a b → r b c → r a c :=
    fun hab hbc ↦ not_lt_trans_of_isStrictTotalOrder lt hab hbc
  have : Std.Total r := ⟨hr_total⟩
  have : IsTrans ℕ r := ⟨fun _ _ _ ↦ hr_trans⟩
  refine ⟨d.insertionSort r, ⟨d.perm_insertionSort r, ?_⟩, fun d₁ ⟨hp₁, hi₁⟩ ↦ ?_⟩
  · simpa [isOrdIncreasing_def, r] using List.pairwise_insertionSort r d
  · refine pairwise_eq_of_perm lt hi₁ ?_ (hp₁.trans (d.perm_insertionSort r).symm)
    simpa [isOrdIncreasing_def, r] using List.pairwise_insertionSort r d

private lemma list_mem_le_foldr_max : ∀ (l : List ℕ) {a : ℕ}, a ∈ l → a ≤ l.foldr max 0
  | [], _, ha => by simp at ha
  | _ :: l, a, ha => by
    rcases List.mem_cons.mp ha with rfl | hal
    · exact le_max_left _ _
    · exact (list_mem_le_foldr_max l hal).trans (le_max_right _ _)

/-- Finiteness of the set of permutations of a fixed `List ℕ`. -/
theorem finite_perm_list (d₀ : List ℕ) : Finite {d : List ℕ // d.Perm d₀} := by
  let hfin := (finite_lists_of_bounded (d₀.foldr max 0 + 1) d₀.length).to_subtype
  refine @Finite.of_injective {d : List ℕ // d.Perm d₀}
    {d : List ℕ | d.length = d₀.length ∧ ∀ r ∈ d, r < d₀.foldr max 0 + 1}
    hfin
    (fun d ↦ ⟨d.1, d.2.length_eq, fun r hr ↦
      Nat.lt_succ_of_le (list_mem_le_foldr_max d₀ (d.2.mem_iff.mp hr))⟩)
    fun a b h ↦ by simpa [Subtype.ext_iff] using h

private lemma sum_toFinset_count : ∀ (l : List ℕ), ∑ a ∈ l.toFinset, l.count a = l.length
  | [] => by simp
  | a :: l => by
    classical
    by_cases ha : a ∈ l
    · have hto : (a :: l).toFinset = l.toFinset := by
        ext x; simp [List.mem_toFinset, ha]
      rw [hto, List.length_cons]
      have hsplit : ∑ x ∈ l.toFinset, (a :: l).count x =
          (a :: l).count a + ∑ x ∈ l.toFinset.erase a, (a :: l).count x := by
        rw [← Finset.add_sum_erase l.toFinset (fun x ↦ (a :: l).count x)
          (List.mem_toFinset.mpr ha)]
      have htail : ∑ x ∈ l.toFinset, l.count x =
          l.count a + ∑ x ∈ l.toFinset.erase a, l.count x := by
        rw [← Finset.add_sum_erase l.toFinset (fun x ↦ l.count x) (List.mem_toFinset.mpr ha)]
      have her : ∑ x ∈ l.toFinset.erase a, (a :: l).count x =
          ∑ x ∈ l.toFinset.erase a, l.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : a ≠ x := (Finset.mem_erase.mp hx).1.symm
        simp [hne]
      rw [hsplit, her, List.count_cons_self]
      have := sum_toFinset_count l
      omega
    · have hto : (a :: l).toFinset = insert a l.toFinset := by
        ext x; simp
      have hnot : a ∉ l.toFinset := by simpa [List.mem_toFinset] using ha
      rw [hto, Finset.sum_insert hnot, List.count_cons_self, List.count_eq_zero.mpr ha,
        Nat.zero_add, List.length_cons]
      have her : ∑ x ∈ l.toFinset, (a :: l).count x = ∑ x ∈ l.toFinset, l.count x := by
        refine Finset.sum_congr rfl fun x hx ↦ ?_
        have hne : a ≠ x := fun h ↦ ha (h ▸ List.mem_toFinset.mp hx)
        simp [hne]
      rw [her, sum_toFinset_count l]
      omega

/-- **Multinomial orbit-stabilizer count** (`DualSchubNote.tex:384`):
$|\{\mathbf{d}' \sim \mathbf{d}_0\}| \cdot \alpha(\mathbf{d}_0)! = p!$. -/
theorem card_perm_mul_multiFactorial (d₀ : List ℕ) :
    Nat.card {d : List ℕ // d.Perm d₀} * MvPolynomial.multiFactorial (listContent d₀) =
      d₀.length.factorial := by
  classical
  let : ∀ d : List ℕ, Fintype {x : List ℕ // x.Perm d} :=
    fun d ↦ @Fintype.ofFinite _ (finite_perm_list d)
  obtain ⟨n, hn⟩ : ∃ n, d₀.length = n := ⟨d₀.length, rfl⟩
  induction n generalizing d₀ with
  | zero =>
    obtain rfl : d₀ = [] := List.length_eq_zero_iff.mp hn
    rw [Nat.card_eq_fintype_card]
    simp [MvPolynomial.multiFactorial_zero]
  | succ n ih =>
    have hne : d₀ ≠ [] := List.ne_nil_of_length_pos (by omega)
    let e : {d : List ℕ // d.Perm d₀} ≃
        Σ a : ↥d₀.toFinset, {ds : List ℕ // ds.Perm (d₀.erase a.1)} :=
      { toFun := fun ⟨d, hd⟩ ↦
          match d with
          | [] => absurd (by have h := hd.length_eq; rw [List.length_nil] at h; exact h) (by omega)
          | a :: ds =>
            ⟨⟨a, List.mem_toFinset.mpr (hd.mem_iff.mp (List.mem_cons_self ..))⟩,
              ⟨ds, (hd.trans (List.perm_cons_erase
                (hd.mem_iff.mp (List.mem_cons_self ..)))).cons_inv⟩⟩
        invFun := fun ⟨a, ⟨ds, hds⟩⟩ ↦
          ⟨a.1 :: ds, (hds.cons a.1).trans
            (List.perm_cons_erase (List.mem_toFinset.mp a.2)).symm⟩
        left_inv := fun ⟨d, hd⟩ ↦ by
          rcases d with _ | ⟨a, ds⟩
          · have h := hd.length_eq; rw [List.length_nil] at h; omega
          · rfl
        right_inv := fun ⟨⟨a, ha⟩, ⟨ds, hds⟩⟩ ↦ rfl }
    have hcard : Nat.card {d : List ℕ // d.Perm d₀} =
        ∑ a ∈ d₀.toFinset, Nat.card {ds : List ℕ // ds.Perm (d₀.erase a)} := by
      rw [Nat.card_eq_fintype_card, Fintype.card_congr e, Fintype.card_sigma,
        Finset.sum_coe_sort d₀.toFinset
          (fun a ↦ Fintype.card {ds : List ℕ // ds.Perm (d₀.erase a)})]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      rw [Nat.card_eq_fintype_card]
    rw [hcard, Finset.sum_mul]
    have hterm : ∀ a ∈ d₀.toFinset,
        Nat.card {ds : List ℕ // ds.Perm (d₀.erase a)} *
          MvPolynomial.multiFactorial (listContent d₀) =
        d₀.count a * n.factorial := fun a ha ↦ by
      have ha_mem : a ∈ d₀ := List.mem_toFinset.mp ha
      have hperm : d₀.Perm (a :: d₀.erase a) := List.perm_cons_erase ha_mem
      have hcont : listContent d₀ = listContent (d₀.erase a) + Finsupp.single a 1 := by
        rw [listContent_perm hperm, listContent_cons]
      have hmf : MvPolynomial.multiFactorial (listContent d₀) =
          d₀.count a * MvPolynomial.multiFactorial (listContent (d₀.erase a)) := by
        rw [hcont, MvPolynomial.multiFactorial_add_single, listContent_apply,
          List.count_erase_self, Nat.sub_add_cancel (List.count_pos_iff.mpr ha_mem)]
      have hlen_er : (d₀.erase a).length = n := by
        rw [List.length_erase_of_mem ha_mem, hn, Nat.add_sub_cancel]
      rw [hmf, mul_left_comm _ (d₀.count a), ih (d₀.erase a) hlen_er, hlen_er]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, sum_toFinset_count, hn,
      Nat.factorial_succ]

/-- In any $\mathbb{Q}$-algebra `A`, $p! / \alpha(\mathbf{d}_0)! = |\{\mathbf{d} \sim
\mathbf{d}_0\}|$ (`DualSchubNote.tex:384`). -/
theorem algebraMap_div_multiFactorial_eq_card_perm (A : Type*) [CommRing A] [Algebra ℚ A]
    (d₀ : List ℕ) :
    algebraMap ℚ A ((d₀.length.factorial : ℚ) /
        (MvPolynomial.multiFactorial (listContent d₀) : ℚ)) =
      (Nat.card {d : List ℕ // d.Perm d₀} : A) := by
  have hmf : (MvPolynomial.multiFactorial (listContent d₀) : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (MvPolynomial.multiFactorial_ne_zero _)
  have hq : (d₀.length.factorial : ℚ) / (MvPolynomial.multiFactorial (listContent d₀) : ℚ) =
      (Nat.card {d : List ℕ // d.Perm d₀} : ℚ) := by
    rw [div_eq_iff hmf]
    exact_mod_cast (card_perm_mul_multiFactorial d₀).symm
  rw [hq, map_natCast]

end ContentAndPermutations

section IncreasingChainExpansion

/-- Canonical `Fintype` instance on $\prec$-increasing labeled chains `LabeledChain u w`. -/
noncomputable instance instFintypeOrdIncreasingLabeledChain (lt : ℕ → ℕ → Prop) (u w : SymmInf) :
    Fintype {C : LabeledChain u w // IsOrdIncreasing lt C.labels} :=
  @Subtype.fintype _ _ (Classical.decPred _) (instFintypeLabeledChain u w)

private lemma sortedSublist_mem_bounded {N p : ℕ} {d : List ℕ}
    (hd : d ∈ (finite_lists_of_bounded N p).toFinset) {d₀ : List ℕ} (hp : d₀.Perm d) :
    d₀ ∈ (finite_lists_of_bounded N p).toFinset := by
  rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hd ⊢
  exact ⟨hp.length_eq.trans hd.1, fun r hr ↦ hd.2 r (hp.mem_iff.mp hr)⟩

/-- **Exact $\prec$-increasing chain expansion** (`DualSchubNote.tex:388–390`):
$\mathfrak{D}_{u,w} = \sum_{C \in \mathcal{C}_\prec(u,w)} \frac{1}{\alpha(C)!} \prod_i X_{d_i}$. -/
theorem skewDualSchubert_eq_sum_increasing (A : Type*) [CommRing A] [Algebra ℚ A]
    (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (u w : SymmInf) :
    skewDualSchubert A u w =
      ∑ C : {C : LabeledChain u w // IsOrdIncreasing lt C.labels},
        algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
          (C.1.labels.map (xDiff A)).prod := by
  classical
  let : ∀ d₀ : List ℕ, Fintype {d : List ℕ // d.Perm d₀} :=
    fun d₀ ↦ @Fintype.ofFinite _ (finite_perm_list d₀)
  obtain ⟨N, hw⟩ := exists_mem_symmSubgroup w
  set p := coxeterLength w - coxeterLength u
  let B : Finset (List ℕ) := (finite_lists_of_bounded N p).toFinset
  let Binc : Finset (List ℕ) := B.filter fun d₀ ↦ IsOrdIncreasing lt d₀
  have hex_inc : ∀ d ∈ B, ∃! d₀ : List ℕ, d₀ ∈ Binc ∧ d.Perm d₀ := fun d hd ↦ by
    obtain ⟨d₀, ⟨hpd, hinc⟩, huniq⟩ := existsUnique_perm_isOrdIncreasing lt d
    refine ⟨d₀, ⟨Finset.mem_filter.mpr ⟨sortedSublist_mem_bounded hd hpd, hinc⟩, hpd.symm⟩,
      fun d₁ ⟨hd₁_mem, hd₁_perm⟩ ↦ huniq d₁ ⟨hd₁_perm.symm, (Finset.mem_filter.mp hd₁_mem).2⟩⟩
  have hpart_list :
      (∑ d ∈ B, (labeledChainCount d u w : A) • (d.map (xDiff A)).prod) =
      ∑ d₀ ∈ Binc, (Nat.card {d : List ℕ // d.Perm d₀} : A) •
        ((labeledChainCount d₀ u w : A) • (d₀.map (xDiff A)).prod) := by
    let e : ↥B ≃ Σ d₀ : ↥Binc, {d : List ℕ // d.Perm d₀.1} :=
      { toFun := fun d ↦
          let h := Classical.choose_spec (hex_inc d.1 d.2).exists
          ⟨⟨_, h.1⟩, ⟨d.1, h.2⟩⟩
        invFun := fun ⟨d₀, ⟨d, hd⟩⟩ ↦
          ⟨d, sortedSublist_mem_bounded (Finset.mem_filter.mp d₀.2).1 hd⟩
        left_inv := fun ⟨_, _⟩ ↦ rfl
        right_inv := fun ⟨⟨d₀, hd₀⟩, ⟨d, hd⟩⟩ ↦ by
          have hd_B : d ∈ B := sortedSublist_mem_bounded (Finset.mem_filter.mp hd₀).1 hd
          have heq : Classical.choose (hex_inc d hd_B).exists = d₀ :=
            (hex_inc d hd_B).unique (Classical.choose_spec (hex_inc d hd_B).exists) ⟨hd₀, hd⟩
          have hpair : ∀ {a₁ a₂ : ↥Binc} (ha : a₁ = a₂)
              {x₁ : {d' : List ℕ // d'.Perm a₁.1}} {x₂ : {d' : List ℕ // d'.Perm a₂.1}},
              x₁.1 = x₂.1 → (⟨a₁, x₁⟩ : Σ a : ↥Binc, {d' : List ℕ // d'.Perm a.1}) = ⟨a₂, x₂⟩ := by
            rintro a₁ a₂ rfl x₁ x₂ hx
            have : x₁ = x₂ := Subtype.ext hx
            subst this; rfl
          exact hpair (Subtype.ext heq) rfl }
    rw [← Finset.sum_coe_sort B,
      Fintype.sum_equiv e (fun d ↦ (labeledChainCount d.1 u w : A) • (d.1.map (xDiff A)).prod)
        (fun q ↦ (labeledChainCount q.2.1 u w : A) • (q.2.1.map (xDiff A)).prod) fun _ ↦ rfl,
      Fintype.sum_sigma, ← Finset.sum_coe_sort Binc]
    refine Fintype.sum_congr _ _ fun d₀ ↦ ?_
    dsimp only
    have hconst : ∀ q : {d : List ℕ // d.Perm d₀.1},
        (labeledChainCount q.1 u w : A) • (q.1.map (xDiff A)).prod =
          (labeledChainCount d₀.1 u w : A) • (d₀.1.map (xDiff A)).prod := fun ⟨d, hd⟩ ↦ by
      rw [labeledChainCount_perm hd, (hd.map (xDiff A)).prod_eq]
    simp_rw [hconst, Finset.sum_const, Finset.card_univ, ← Nat.card_eq_fintype_card,
      ← Nat.cast_smul_eq_nsmul A]
  rw [skewDualSchubert_eq_sum_labeledChainCount A u w N hw]
  change algebraMap ℚ A (1 / (p.factorial : ℚ)) •
      (∑ d ∈ B, (labeledChainCount d u w : A) • (d.map (xDiff A)).prod) = _
  rw [hpart_list, Finset.smul_sum]
  have hterm : ∀ d₀ ∈ Binc,
      algebraMap ℚ A (1 / (p.factorial : ℚ)) •
        ((Nat.card {d : List ℕ // d.Perm d₀} : A) •
          ((labeledChainCount d₀ u w : A) • (d₀.map (xDiff A)).prod)) =
      (labeledChainCount d₀ u w : A) •
        (algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent d₀) : ℚ)) •
          (d₀.map (xDiff A)).prod) := fun d₀ hd₀ ↦ by
    have hd₀_len : d₀.length = p :=
      ((Set.Finite.mem_toFinset _).mp (Finset.mem_filter.mp hd₀).1).1
    have hq_eq : algebraMap ℚ A (1 / (p.factorial : ℚ)) *
        (Nat.card {d : List ℕ // d.Perm d₀} : A) =
        algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent d₀) : ℚ)) := by
      rw [← algebraMap_div_multiFactorial_eq_card_perm A d₀, hd₀_len, ← map_mul]
      congr 1
      have hp_ne : (p.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero p)
      field_simp
    rw [smul_smul, hq_eq, smul_comm]
  rw [Finset.sum_congr rfl hterm]
  let eC : {C : LabeledChain u w // IsOrdIncreasing lt C.labels} ≃
      Σ d₀ : ↥Binc, {C : LabeledChain u w // C.labels = d₀.1} :=
    { toFun := fun ⟨C, hC⟩ ↦
        ⟨⟨C.labels, Finset.mem_filter.mpr
          ⟨(finite_lists_of_bounded N p).mem_toFinset.mpr ⟨C.labels_length, C.mem_labels_lt hw⟩,
            hC⟩⟩, ⟨C, rfl⟩⟩
      invFun := fun ⟨d₀, ⟨C, hC⟩⟩ ↦ ⟨C, hC.symm ▸ (Finset.mem_filter.mp d₀.2).2⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨d₀, ⟨C, hC⟩⟩ ↦ by
        have hpair : ∀ {a₁ a₂ : ↥Binc} (ha : a₁ = a₂)
            {C₁ : {C' : LabeledChain u w // C'.labels = a₁.1}}
            {C₂ : {C' : LabeledChain u w // C'.labels = a₂.1}},
            C₁.1 = C₂.1 →
            (⟨a₁, C₁⟩ : Σ a : ↥Binc, {C' : LabeledChain u w // C'.labels = a.1}) = ⟨a₂, C₂⟩ := by
          rintro a₁ a₂ rfl C₁ C₂ hCeq
          have : C₁ = C₂ := Subtype.ext hCeq
          subst this; rfl
        exact hpair (Subtype.ext hC) rfl }
  symm
  rw [Fintype.sum_equiv eC
      (fun C ↦ algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
        (C.1.labels.map (xDiff A)).prod)
      (fun q ↦ algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent q.1.1) : ℚ)) •
        (q.1.1.map (xDiff A)).prod) fun ⟨_, _⟩ ↦ rfl,
    Fintype.sum_sigma, ← Finset.sum_coe_sort Binc]
  refine Fintype.sum_congr _ _ fun d₀ ↦ ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, card_labeledChain_eq_labeledChainCount d₀.1 u w,
    ← Nat.cast_smul_eq_nsmul A]

/-- Littlewood–Richardson expansion for $\prec$-increasing chains (`DualSchubNote.tex:390`). -/
theorem skewDualSchubert_eq_sum_increasing_lrCoeff (A : Type*) [CommRing A] [Algebra ℚ A]
    (lt : ℕ → ℕ → Prop) [IsStrictTotalOrder ℕ lt] (u w : SymmInf) :
    (∑ C : {C : LabeledChain u w // IsOrdIncreasing lt C.labels},
        algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
          (C.1.labels.map (xDiff A)).prod) =
      ∑ v ∈ (finite_support_lrCoeff_middle (R := A) u w).toFinset,
        lrCoeff A u v w •
          ∑ C : {C : LabeledChain 1 v // IsOrdIncreasing lt C.labels},
            algebraMap ℚ A (1 / (MvPolynomial.multiFactorial (listContent C.1.labels) : ℚ)) •
              (C.1.labels.map (xDiff A)).prod := by
  simp_rw [← skewDualSchubert_eq_sum_increasing A lt]
  exact skewDualSchubert_eq_sum_lrCoeff A u w

end IncreasingChainExpansion

end Papers.arxiv_2311_18099
