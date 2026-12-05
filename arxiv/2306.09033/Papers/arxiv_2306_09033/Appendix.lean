module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shoham Letzter, Natasha Morrison, "Directed
   cycles with zero weight in Zpk", arXiv:2306.09033, https://arxiv.org/abs/2306.09033, DOI:
   https://doi.org/10.1016/j.jctb.2024.05.002. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Real.Basic
public import Papers.arxiv_2306_09033.Defs
import Mathlib.Combinatorics.Nullstellensatz
import Mathlib.Data.Fintype.Perm
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.FieldTheory.Finite.Basic

/-!
# Polynomial Method Lemma and Upper Bound for $h_p(2)$

Formalization of Lemma 5.2 and Appendix A of Letzter and Morrison, *Directed cycles with zero
weight in $\mathbb{Z}_p^k$* (`arXiv:2306.09033`), using standard Lean axioms only.

## Main declarations

- `equipartitions`: the finset of ordered equipartitions of `Fin (k * (p - 1))` into `k` parts of
  size `p - 1`.
- `subsumFinset_eq_univ_of_equipartition_sum_ne_zero`: the Combinatorial Nullstellensatz criterion
  for a multiset of $k(p-1)$ vectors in $\mathbb{Z}_p^k$ to have full subset-sum set.
- `lineMultiset`, `card_lineMultiset_le`: the submultiset of vectors lying in a 1-dimensional
  subspace and its cardinality bound for reduced multisets.
- `partialEquipartitionSum`: the two-dimensional partial equipartition sum used in the inductive
  construction.
- `two_mul_hp_two_lt`, `hp_two_dim_lt`: the upper bound $h_p(2) < \frac{5}{2}(p - 1)$ for every
  prime $p \ge 7$.

## Source correspondence

- Section 5 (`sec:conc`), `zero-cycle4.tex:628-630`: `lem:reduced-upper-2`
  (`hp_two_dim_lt`, `two_mul_hp_two_lt`).
- Appendix A (`sec:appendix-a`), `zero-cycle4.tex:650-751`: `lem:polynomial`
  (`subsumFinset_eq_univ_of_equipartition_sum_ne_zero`), `cl:m-bound` (greedy line-count bound),
  `cl:non-zero` (inductive nonzero partial equipartition sum), and proof of `lem:reduced-upper-2`.
-/

namespace Papers.arxiv_2306_09033

public section

section EquipartitionPolynomial

/-- The collection of ordered equipartitions of `Fin (k * (p - 1))` into `k` disjoint subsets of
size `p - 1` covering all of `Fin (k * (p - 1))`. -/
def equipartitions (p k : ℕ) : Finset (Fin k → Finset (Fin (k * (p - 1)))) :=
  Finset.univ.filter fun I ↦
    (∀ i, (I i).card = p - 1) ∧
    (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (I i₁) (I i₂)) ∧
    Finset.univ.biUnion I = Finset.univ

lemma equipartitions_def (p k : ℕ) :
    equipartitions p k =
      Finset.univ.filter fun I ↦
        (∀ i, (I i).card = p - 1) ∧
        (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (I i₁) (I i₂)) ∧
        Finset.univ.biUnion I = Finset.univ := by rfl

@[simp]
theorem mem_equipartitions {p k : ℕ} {I : Fin k → Finset (Fin (k * (p - 1)))} :
    I ∈ equipartitions p k ↔
      (∀ i, (I i).card = p - 1) ∧
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (I i₁) (I i₂)) ∧
      Finset.univ.biUnion I = Finset.univ := by
  simp [equipartitions_def]

private lemma coeff_eq_zero_of_totalDegree_lt {σ R : Type*} [CommSemiring R]
    {f : MvPolynomial σ R} {u : σ →₀ ℕ} (h : f.totalDegree < u.degree) :
    f.coeff u = 0 := by
  by_contra hne
  have hmem : u ∈ f.support := MvPolynomial.mem_support_iff.mpr hne
  have hle : u.degree ≤ f.totalDegree := by
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : σ →₀ ℕ ↦ s.sum fun _ e ↦ e) hmem
  omega

private lemma coeff_mul_eq_of_coeff_eq_top {σ R : Type*} [CommSemiring R]
    {a₁ a₂ b₁ b₂ : MvPolynomial σ R} {d₁ d₂ : ℕ}
    (ha₁ : a₁.totalDegree ≤ d₁) (ha₂ : a₂.totalDegree ≤ d₁)
    (hb₁ : b₁.totalDegree ≤ d₂) (hb₂ : b₂.totalDegree ≤ d₂)
    (ha : ∀ u : σ →₀ ℕ, u.degree = d₁ → a₁.coeff u = a₂.coeff u)
    (hb : ∀ u : σ →₀ ℕ, u.degree = d₂ → b₁.coeff u = b₂.coeff u)
    {u : σ →₀ ℕ} (hu : u.degree = d₁ + d₂) :
    (a₁ * b₁).coeff u = (a₂ * b₂).coeff u := by
  classical
  rw [MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hsum : x.1 + x.2 = u := Finset.mem_antidiagonal.mp hx
  have hdeg : x.1.degree + x.2.degree = d₁ + d₂ := by
    rw [← hu, ← hsum, map_add]
  by_cases h1 : x.1.degree = d₁
  · have h2 : x.2.degree = d₂ := by omega
    rw [ha x.1 h1, hb x.2 h2]
  · rcases lt_or_gt_of_ne h1 with hlt | hgt
    · have h2gt : d₂ < x.2.degree := by omega
      rw [coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hb₁ h2gt),
        coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt hb₂ h2gt), mul_zero, mul_zero]
    · rw [coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt ha₁ hgt),
        coeff_eq_zero_of_totalDegree_lt (lt_of_le_of_lt ha₂ hgt), zero_mul, zero_mul]

private lemma totalDegree_sum_le {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∑ i ∈ s, f i).totalDegree ≤ d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (MvPolynomial.totalDegree_add _ _).trans
      (max_le (hf a (Finset.mem_insert_self a s))
        (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)))

private lemma totalDegree_C_mul_le' {σ R : Type*} [CommSemiring R]
    (c : R) (f : MvPolynomial σ R) :
    (MvPolynomial.C c * f).totalDegree ≤ f.totalDegree := by
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  rw [MvPolynomial.totalDegree_C, zero_add]

private lemma totalDegree_prod_le_card_mul {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) :
    (∏ i ∈ s, f i).totalDegree ≤ s.card * d := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, add_comm]
    have h1 := hf a (Finset.mem_insert_self a s)
    have h2 := ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    exact (MvPolynomial.totalDegree_mul _ _).trans (Nat.add_le_add h1 h2)

private lemma coeff_prod_eq_of_coeff_eq_top {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f g : ι → MvPolynomial σ R) (d : ℕ)
    (hf : ∀ i ∈ s, (f i).totalDegree ≤ d) (hg : ∀ i ∈ s, (g i).totalDegree ≤ d)
    (hfg : ∀ i ∈ s, ∀ u : σ →₀ ℕ, u.degree = d → (f i).coeff u = (g i).coeff u) :
    ∀ u : σ →₀ ℕ, u.degree = s.card * d → (∏ i ∈ s, f i).coeff u = (∏ i ∈ s, g i).coeff u := by
  classical
  induction s using Finset.induction with
  | empty =>
    intro u _
    simp
  | insert a s ha ih =>
    intro u hu
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    rw [Finset.card_insert_of_notMem ha, Nat.add_mul, one_mul, add_comm] at hu
    exact coeff_mul_eq_of_coeff_eq_top
      (hf a (Finset.mem_insert_self a s))
      (hg a (Finset.mem_insert_self a s))
      (totalDegree_prod_le_card_mul s f d fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      (totalDegree_prod_le_card_mul s g d fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
      (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      hu

private lemma totalDegree_linear_le_one {m : ℕ} {R : Type*} [CommSemiring R] (c : Fin m → R) :
    (∑ j : Fin m, MvPolynomial.C (c j) * MvPolynomial.X j).totalDegree ≤ 1 := by
  refine totalDegree_sum_le Finset.univ _ 1 fun j _ ↦ ?_
  rw [MvPolynomial.X, MvPolynomial.C_mul_monomial, mul_one]
  refine (MvPolynomial.totalDegree_monomial_le _ _).trans ?_
  simp

private lemma totalDegree_sub_const_le_one {m : ℕ} {R : Type*} [CommRing R]
    (L : MvPolynomial (Fin m) R) (hL : L.totalDegree ≤ 1) (c : R) :
    (L - MvPolynomial.C c).totalDegree ≤ 1 := by
  rw [sub_eq_add_neg, ← map_neg]
  refine (MvPolynomial.totalDegree_add _ _).trans (max_le hL ?_)
  rw [MvPolynomial.totalDegree_C]
  exact Nat.zero_le 1

private lemma totalDegree_pow_sub_one_sub_pow_lt {m : ℕ} {R : Type*} [CommRing R]
    (L : MvPolynomial (Fin m) R) (hL : L.totalDegree ≤ 1) (c : R) {d : ℕ} (hd : 1 ≤ d) :
    (((L - MvPolynomial.C c) ^ d - 1) - L ^ d).totalDegree < d := by
  have hsub : ((L - MvPolynomial.C c) ^ d - 1) - L ^ d =
      ((L - MvPolynomial.C c) ^ d - L ^ d) - 1 := by ring
  rw [hsub]
  have hgeom : (L - MvPolynomial.C c) ^ d - L ^ d =
      MvPolynomial.C (-c) *
        ∑ r ∈ Finset.range d, (L - MvPolynomial.C c) ^ r * L ^ (d - 1 - r) := by
    have h := geom_sum₂_mul (L - MvPolynomial.C c) L d
    have hdiff : (L - MvPolynomial.C c) - L = MvPolynomial.C (-c) := by
      rw [map_neg]; ring
    rw [hdiff, mul_comm] at h
    exact h.symm
  have h1 : ((L - MvPolynomial.C c) ^ d - L ^ d).totalDegree ≤ d - 1 := by
    rw [hgeom]
    refine (totalDegree_C_mul_le' _ _).trans ?_
    refine totalDegree_sum_le (Finset.range d) _ (d - 1) fun r hr ↦ ?_
    rw [Finset.mem_range] at hr
    have hA : ((L - MvPolynomial.C c) ^ r).totalDegree ≤ r := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left r (totalDegree_sub_const_le_one L hL c)
    have hB : (L ^ (d - 1 - r)).totalDegree ≤ d - 1 - r := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (d - 1 - r) hL
    have hsum : r + (d - 1 - r) = d - 1 := by omega
    exact (MvPolynomial.totalDegree_mul _ _).trans ((Nat.add_le_add hA hB).trans_eq hsum)
  have h2 : (((L - MvPolynomial.C c) ^ d - L ^ d) - 1).totalDegree ≤ d - 1 := by
    rw [sub_eq_add_neg]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le h1 ?_)
    have hneg1 : (-1 : MvPolynomial (Fin m) R) = MvPolynomial.C (-1) := by simp
    rw [hneg1, MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  omega

private lemma prod_monomial_one {ι σ R : Type*} [CommSemiring R]
    (s : Finset ι) (f : ι → (σ →₀ ℕ)) :
    (∏ i ∈ s, (MvPolynomial.monomial (f i) (1 : R))) =
      MvPolynomial.monomial (∑ i ∈ s, f i) (1 : R) := by
  classical
  induction s using Finset.induction with
  | empty => simp [MvPolynomial.monomial_zero']
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih,
      MvPolynomial.monomial_mul_monomial, one_mul]

private lemma coeff_prod_pow_linear {p k : ℕ} [Fact p.Prime]
    (v : Fin (k * (p - 1)) → (Fin k → ZMod p)) :
    (∏ i : Fin k, (∑ j : Fin (k * (p - 1)),
        MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (p - 1)).coeff
      (Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)) =
      (((p - 1).factorial : ZMod p) ^ k) *
        ∑ I ∈ equipartitions p k, ∏ i : Fin k, ∏ j ∈ I i, v j i := by
  classical
  let t : Fin (k * (p - 1)) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have hpow : ∀ i : Fin k,
      (∑ j : Fin (k * (p - 1)), MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (p - 1) =
        ∑ f : Fin (p - 1) → Fin (k * (p - 1)),
          ∏ r : Fin (p - 1), MvPolynomial.C (v (f r) i) * MvPolynomial.X (f r) := by
    intro i
    have h1 : (∑ j : Fin (k * (p - 1)), MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (p - 1) =
        ∏ _ : Fin (p - 1), ∑ j : Fin (k * (p - 1)), MvPolynomial.C (v j i) * MvPolynomial.X j := by
      simp
    rw [h1]
    exact Fintype.prod_sum fun (_ : Fin (p - 1)) (j : Fin (k * (p - 1))) ↦
      MvPolynomial.C (v j i) * MvPolynomial.X j
  have hexpand :
      (∏ i : Fin k, (∑ j : Fin (k * (p - 1)),
          MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (p - 1)) =
        ∑ F : Fin k → Fin (p - 1) → Fin (k * (p - 1)),
          MvPolynomial.monomial
            (∑ i : Fin k, ∑ r : Fin (p - 1), Finsupp.single (F i r) 1)
            (∏ i : Fin k, ∏ r : Fin (p - 1), v (F i r) i) := by
    simp_rw [hpow]
    rw [Fintype.prod_sum]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp_rw [Finset.prod_mul_distrib, ← map_prod]
    have hX : ∀ g : Fin (p - 1) → Fin (k * (p - 1)),
        (∏ r : Fin (p - 1),
          (MvPolynomial.X (g r) : MvPolynomial (Fin (k * (p - 1))) (ZMod p))) =
          MvPolynomial.monomial (∑ r : Fin (p - 1), Finsupp.single (g r) 1) 1 := fun g ↦ by
      simp_rw [MvPolynomial.X]
      exact prod_monomial_one Finset.univ (fun r ↦ Finsupp.single (g r) 1)
    simp_rw [hX]
    rw [prod_monomial_one Finset.univ _, MvPolynomial.C_mul_monomial, mul_one]
  change (∏ i : Fin k, (∑ j : Fin (k * (p - 1)),
      MvPolynomial.C (v j i) * MvPolynomial.X j) ^ (p - 1)).coeff t = _
  rw [hexpand, MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  have hdeg_iff : ∀ F : Fin k → Fin (p - 1) → Fin (k * (p - 1)),
      (∑ i : Fin k, ∑ r : Fin (p - 1), Finsupp.single (F i r) 1) = t ↔
        Function.Bijective (Function.uncurry F) := by
    intro F
    have hval : ∀ j : Fin (k * (p - 1)),
        (∑ i : Fin k, ∑ r : Fin (p - 1), Finsupp.single (F i r) (1 : ℕ)) j =
          (Finset.univ.filter fun q : Fin k × Fin (p - 1) ↦ Function.uncurry F q = j).card := by
      intro j
      simp only [Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.single_apply]
      rw [← Fintype.sum_prod_type']
      rw [Finset.card_filter]; rfl
    constructor
    · intro heq
      have hcard_eq : ∀ j : Fin (k * (p - 1)),
          (Finset.univ.filter fun q : Fin k × Fin (p - 1) ↦ Function.uncurry F q = j).card = 1 :=
        fun j ↦ by
          have := DFunLike.congr_fun heq j
          rw [hval j] at this
          simpa [t] using this
      have hsurj : Function.Surjective (Function.uncurry F) := by
        intro j
        have hpos : 0 < (Finset.univ.filter fun q : Fin k × Fin (p - 1) ↦
            Function.uncurry F q = j).card := by rw [hcard_eq j]; omega
        obtain ⟨q, hq⟩ := Finset.card_pos.mp hpos
        exact ⟨q, (Finset.mem_filter.mp hq).2⟩
      exact (Fintype.bijective_iff_surjective_and_card (Function.uncurry F)).mpr
        ⟨hsurj, by simp⟩
    · intro hbij
      ext j
      rw [hval j]
      obtain ⟨q₀, hq₀⟩ := hbij.2 j
      have hfilt : (Finset.univ.filter fun q : Fin k × Fin (p - 1) ↦
          Function.uncurry F q = j) = {q₀} := by
        ext q
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun hq ↦ hbij.1 (hq.trans hq₀.symm), fun hq ↦ hq ▸ hq₀⟩
      rw [hfilt, Finset.card_singleton]
      simp [t]
  set B : Finset (Fin k → Fin (p - 1) → Fin (k * (p - 1))) :=
    Finset.univ.filter fun F ↦ Function.Bijective (Function.uncurry F)
  have hsumB : (∑ F : Fin k → Fin (p - 1) → Fin (k * (p - 1)),
      if (∑ i : Fin k, ∑ r : Fin (p - 1), Finsupp.single (F i r) 1) = t
      then ∏ i : Fin k, ∏ r : Fin (p - 1), v (F i r) i else 0) =
      ∑ F ∈ B, ∏ i : Fin k, ∏ r : Fin (p - 1), v (F i r) i := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun F _ ↦ ?_
    simp [hdeg_iff]
  rw [hsumB]
  let Φ : (Fin k → Fin (p - 1) → Fin (k * (p - 1))) → (Fin k → Finset (Fin (k * (p - 1)))) :=
    fun F i ↦ Finset.univ.image (F i)
  have hΦ_maps : ∀ F ∈ B, Φ F ∈ equipartitions p k := by
    intro F hF
    have hbij : Function.Bijective (Function.uncurry F) := (Finset.mem_filter.mp hF).2
    rw [mem_equipartitions]
    refine ⟨?_, ?_, ?_⟩
    · intro i
      have hinj : Function.Injective (F i) := fun r₁ r₂ h ↦ by
        have := hbij.1 (a₁ := (i, r₁)) (a₂ := (i, r₂)) h
        exact (Prod.mk.inj this).2
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_fin]
    · intro i₁ i₂ hne
      rw [Finset.disjoint_left]
      intro j hj₁ hj₂
      obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp hj₁
      obtain ⟨r₂, _, hr₂⟩ := Finset.mem_image.mp hj₂
      have := hbij.1 (a₁ := (i₂, r₂)) (a₂ := (i₁, r₁)) hr₂
      exact hne (Prod.mk.inj this).1.symm
    · ext j
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image, Φ, iff_true]
      obtain ⟨⟨i, r⟩, hir⟩ := hbij.2 j
      exact ⟨i, r, hir⟩
  rw [← Finset.sum_fiberwise_of_maps_to hΦ_maps]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun I hI ↦ ?_
  have hterm : ∀ F ∈ B.filter (fun F ↦ Φ F = I),
      (∏ i : Fin k, ∏ r : Fin (p - 1), v (F i r) i) =
        ∏ i : Fin k, ∏ j ∈ I i, v j i := by
    intro F hF
    obtain ⟨hFB, hFI⟩ := Finset.mem_filter.mp hF
    have hbij : Function.Bijective (Function.uncurry F) := (Finset.mem_filter.mp hFB).2
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    have hinj : Function.Injective (F i) := fun r₁ r₂ h ↦
      (Prod.mk.inj (hbij.1 (a₁ := (i, r₁)) (a₂ := (i, r₂)) h)).2
    have hIi : I i = Finset.univ.image (F i) := by rw [← hFI]
    rw [hIi, Finset.prod_image (fun r₁ _ r₂ _ h ↦ hinj h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul]
  congr 1
  obtain ⟨hcardI, hdisjI, _⟩ := mem_equipartitions.mp hI
  have hfiber_card : (B.filter (fun F ↦ Φ F = I)).card = ((p - 1).factorial) ^ k := by
    let e : {F // F ∈ B.filter (fun F ↦ Φ F = I)} ≃ ∀ i : Fin k, (Fin (p - 1) ≃ I i) :=
      { toFun := fun ⟨F, hF⟩ i ↦
          let hbij : Function.Bijective (Function.uncurry F) :=
            (Finset.mem_filter.mp (Finset.mem_filter.mp hF).1).2
          let hFI : Φ F = I := (Finset.mem_filter.mp hF).2
          Equiv.ofBijective
            (fun r ↦ ⟨F i r, by
              have : F i r ∈ Φ F i := Finset.mem_image_of_mem _ (Finset.mem_univ r)
              rwa [hFI] at this⟩)
            ⟨fun r₁ r₂ h ↦ by
              have hval : F i r₁ = F i r₂ := congrArg Subtype.val h
              exact (Prod.mk.inj (hbij.1 (a₁ := (i, r₁)) (a₂ := (i, r₂)) hval)).2,
             fun ⟨j, hj⟩ ↦ by
              rw [← hFI] at hj
              obtain ⟨r, _, hr⟩ := Finset.mem_image.mp hj
              exact ⟨r, Subtype.ext hr⟩⟩
        invFun := fun g ↦
          ⟨fun i r ↦ (g i r).1, by
            rw [Finset.mem_filter]
            have hΦg : Φ (fun i r ↦ (g i r).1) = I := by
              ext i j
              simp only [Φ, Finset.mem_image, Finset.mem_univ, true_and]
              constructor
              · rintro ⟨r, rfl⟩; exact (g i r).2
              · intro hj; exact ⟨(g i).symm ⟨j, hj⟩, by simp⟩
            refine ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, hΦg⟩
            rw [Fintype.bijective_iff_injective_and_card]
            refine ⟨?_, by simp⟩
            rintro ⟨i₁, r₁⟩ ⟨i₂, r₂⟩ heq
            simp only [Function.uncurry] at heq
            have hi : i₁ = i₂ := by
              by_contra hne
              have hd := hdisjI i₁ i₂ hne
              exact Finset.disjoint_left.mp hd (g i₁ r₁).2 (heq ▸ (g i₂ r₂).2)
            subst hi
            have hr : r₁ = r₂ := (g i₁).injective (Subtype.ext heq)
            rw [hr]⟩
        left_inv := fun ⟨F, _⟩ ↦ by ext i r; rfl
        right_inv := fun g ↦ by ext i r; rfl }
    have h1 : (B.filter (fun F ↦ Φ F = I)).card =
        Fintype.card {F // F ∈ B.filter (fun F ↦ Φ F = I)} := (Fintype.card_coe _).symm
    rw [h1, Fintype.card_congr e, Fintype.card_pi]
    have hpart : ∀ i : Fin k, Fintype.card (Fin (p - 1) ≃ I i) = (p - 1).factorial := by
      intro i
      have heq : Fintype.card (I i) = Fintype.card (Fin (p - 1)) := by
        rw [Fintype.card_coe, hcardI i, Fintype.card_fin]
      let eqv : I i ≃ Fin (p - 1) := Fintype.equivOfCardEq heq
      rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin (p - 1))) eqv),
        Fintype.card_perm, Fintype.card_fin]
    simp [hpart]
  rw [hfiber_card]
  push_cast
  rfl

/-- If the equipartition sum over a sequence of `k * (p - 1)` vectors in $\mathbb{Z}_p^k$ is
nonzero, then the subset sums of the sequence cover all of $\mathbb{Z}_p^k$. -/
theorem subsumFinset_eq_univ_of_equipartition_sum_ne_zero {p k : ℕ} [Fact p.Prime]
    (v : Fin (k * (p - 1)) → (Fin k → ZMod p))
    (hv : (∑ I ∈ equipartitions p k, ∏ i : Fin k, ∏ j ∈ I i, v j i) ≠ 0) :
    (Finset.univ.val.map v).subsumFinset = Finset.univ := by
  classical
  have hp_prime : p.Prime := Fact.out
  have hp1 : 1 ≤ p - 1 := by have := hp_prime.two_le; omega
  ext w
  simp only [Finset.mem_univ, iff_true]
  let L : Fin k → MvPolynomial (Fin (k * (p - 1))) (ZMod p) :=
    fun i ↦ ∑ j : Fin (k * (p - 1)), MvPolynomial.C (v j i) * MvPolynomial.X j
  let Q : Fin k → MvPolynomial (Fin (k * (p - 1))) (ZMod p) :=
    fun i ↦ (L i - MvPolynomial.C (w i)) ^ (p - 1) - 1
  let P : MvPolynomial (Fin (k * (p - 1))) (ZMod p) := ∏ i : Fin k, Q i
  let t : Fin (k * (p - 1)) →₀ ℕ := Finsupp.equivFunOnFinite.symm (fun _ ↦ 1)
  have ht_deg : t.degree = k * (p - 1) := by
    change ∑ j ∈ t.support, t j = k * (p - 1)
    have hsupp : t.support = Finset.univ := by
      ext j
      simp [t]
    rw [hsupp]
    simp [t]
  have hLdeg : ∀ i : Fin k, (L i).totalDegree ≤ 1 :=
    fun i ↦ totalDegree_linear_le_one (fun j ↦ v j i)
  have hQdeg : ∀ i : Fin k, (Q i).totalDegree ≤ p - 1 := by
    intro i
    have h1 : ((L i - MvPolynomial.C (w i)) ^ (p - 1)).totalDegree ≤ p - 1 := by
      refine (MvPolynomial.totalDegree_pow _ _).trans ?_
      simpa using Nat.mul_le_mul_left (p - 1) (totalDegree_sub_const_le_one (L i) (hLdeg i) (w i))
    rw [show Q i = (L i - MvPolynomial.C (w i)) ^ (p - 1) + MvPolynomial.C (-1) by
      simp [Q, sub_eq_add_neg]]
    refine (MvPolynomial.totalDegree_add _ _).trans (max_le h1 ?_)
    rw [MvPolynomial.totalDegree_C]
    exact Nat.zero_le _
  have hLpowdeg : ∀ i : Fin k, ((L i) ^ (p - 1)).totalDegree ≤ p - 1 := by
    intro i
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simpa using Nat.mul_le_mul_left (p - 1) (hLdeg i)
  have hPdeg_le : P.totalDegree ≤ k * (p - 1) := by
    have h := totalDegree_prod_le_card_mul Finset.univ Q (p - 1) fun i _ ↦ hQdeg i
    simpa using h
  have hcoeff_eq : P.coeff t = (∏ i : Fin k, (L i) ^ (p - 1)).coeff t := by
    refine coeff_prod_eq_of_coeff_eq_top Finset.univ Q (fun i ↦ (L i) ^ (p - 1)) (p - 1)
      (fun i _ ↦ hQdeg i) (fun i _ ↦ hLpowdeg i) ?_ t (by simpa using ht_deg)
    intro i _ u hu
    have hlt := totalDegree_pow_sub_one_sub_pow_lt (L i) (hLdeg i) (w i) hp1
    have hzero : (Q i - (L i) ^ (p - 1)).coeff u = 0 :=
      coeff_eq_zero_of_totalDegree_lt (lt_of_lt_of_eq hlt hu.symm)
    rw [MvPolynomial.coeff_sub] at hzero
    exact sub_eq_zero.mp hzero
  have hcoeff_ne : P.coeff t ≠ 0 := by
    rw [hcoeff_eq, coeff_prod_pow_linear]
    have hnotdvd : ∀ n < p, ¬ p ∣ n.factorial := by
      intro n
      induction n with
      | zero => intro _; exact hp_prime.not_dvd_one
      | succ n ih =>
        intro hn hdvd
        rw [Nat.factorial_succ] at hdvd
        rcases hp_prime.dvd_mul.mp hdvd with h1 | h2
        · have := Nat.le_of_dvd (Nat.succ_pos n) h1; omega
        · exact ih (by omega) h2
    have hfac_ne : ((p - 1).factorial : ZMod p) ≠ 0 := by
      rw [Ne, ZMod.natCast_eq_zero_iff]
      exact hnotdvd (p - 1) (by have := hp_prime.two_le; omega)
    exact mul_ne_zero (pow_ne_zero k hfac_ne) hv
  have hPdeg : P.totalDegree = t.degree := by
    refine le_antisymm (ht_deg.symm ▸ hPdeg_le) ?_
    rw [MvPolynomial.totalDegree]
    exact Finset.le_sup (f := fun s : Fin (k * (p - 1)) →₀ ℕ ↦ s.sum fun _ e ↦ e)
      (MvPolynomial.mem_support_iff.mpr hcoeff_ne)
  have hS : ∀ j : Fin (k * (p - 1)), t j < ({0, 1} : Finset (ZMod p)).card := by
    intro j
    have h01 : (0 : ZMod p) ≠ 1 := zero_ne_one
    rw [Finset.card_pair h01]
    simp [t]
  obtain ⟨y, hy_mem, hy_eval⟩ := MvPolynomial.combinatorial_nullstellensatz_exists_eval_ne_zero
    P t hcoeff_ne hPdeg (fun _ ↦ ({0, 1} : Finset (ZMod p))) hS
  have heval_i : ∀ i : Fin k, (∑ j : Fin (k * (p - 1)), v j i * y j) = w i := by
    intro i
    have hprod : (∏ r : Fin k, MvPolynomial.eval y (Q r)) ≠ 0 := by
      simpa [P, map_prod] using hy_eval
    have hQi : MvPolynomial.eval y (Q i) ≠ 0 :=
      fun h0 ↦ hprod (Finset.prod_eq_zero (Finset.mem_univ i) h0)
    have hQi' : ((∑ j : Fin (k * (p - 1)), v j i * y j) - w i) ^ (p - 1) - 1 ≠ 0 := by
      simpa [Q, L, map_sub, map_pow, map_sum, map_mul, map_one, MvPolynomial.eval_C,
        MvPolynomial.eval_X] using hQi
    by_contra hne
    have hsub_ne : (∑ j : Fin (k * (p - 1)), v j i * y j) - w i ≠ 0 := sub_ne_zero.mpr hne
    have hflt := ZMod.pow_card_sub_one_eq_one hsub_ne
    exact hQi' (sub_eq_zero.mpr hflt)
  let J : Finset (Fin (k * (p - 1))) := Finset.univ.filter fun j ↦ y j = 1
  rw [Multiset.mem_subsumFinset]
  refine ⟨J.val.map v, Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.subset_univ J)), ?_⟩
  ext i
  rw [← heval_i i]
  have hsumJ : (J.val.map v).sum = ∑ j ∈ J, v j := rfl
  rw [hsumJ, Finset.sum_apply, Finset.sum_filter]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj := hy_mem j
  simp only [Finset.mem_insert, Finset.mem_singleton] at hj
  rcases hj with h0 | h1
  · simp [h0, zero_ne_one]
  · simp [h1]

end EquipartitionPolynomial

section TwoDimUpperBound

/-- The submultiset of `S` consisting of all vectors lying in the 1-dimensional subspace spanned
by `v`. -/
def lineMultiset {p : ℕ} [Fact p.Prime] (S : Multiset (Fin 2 → ZMod p))
    (v : Fin 2 → ZMod p) : Multiset (Fin 2 → ZMod p) :=
  S.filter fun x ↦ ∃ c : ZMod p, c • v = x

lemma lineMultiset_def {p : ℕ} [Fact p.Prime] (S : Multiset (Fin 2 → ZMod p))
    (v : Fin 2 → ZMod p) :
    lineMultiset S v = S.filter (fun x ↦ ∃ c : ZMod p, c • v = x) := by rfl

@[simp]
theorem mem_lineMultiset {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    {v x : Fin 2 → ZMod p} :
    x ∈ lineMultiset S v ↔ x ∈ S ∧ x ∈ Submodule.span (ZMod p) ({v} : Set (Fin 2 → ZMod p)) := by
  simp [lineMultiset_def, Submodule.mem_span_singleton]

theorem lineMultiset_le {p : ℕ} [Fact p.Prime] (S : Multiset (Fin 2 → ZMod p))
    (v : Fin 2 → ZMod p) : lineMultiset S v ≤ S := by
  rw [lineMultiset_def]
  exact Multiset.filter_le _ S

theorem lineMultiset_mono {p : ℕ} [Fact p.Prime] {S T : Multiset (Fin 2 → ZMod p)} (h : S ≤ T)
    (v : Fin 2 → ZMod p) : lineMultiset S v ≤ lineMultiset T v := by
  rw [lineMultiset_def, lineMultiset_def]
  exact Multiset.filter_le_filter _ h

private lemma lineMultiset_add {p : ℕ} [Fact p.Prime] (S T : Multiset (Fin 2 → ZMod p))
    (v : Fin 2 → ZMod p) :
    lineMultiset (S + T) v = lineMultiset S v + lineMultiset T v := by
  simp [lineMultiset_def, Multiset.filter_add]

private lemma lineMultiset_cons_of_mem {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    {v x : Fin 2 → ZMod p} (hx : ∃ c : ZMod p, c • v = x) :
    lineMultiset (x ::ₘ S) v = x ::ₘ lineMultiset S v := by
  simp [lineMultiset_def, Multiset.filter_cons_of_pos, hx]

private lemma lineMultiset_cons_of_notMem {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    {v x : Fin 2 → ZMod p} (hx : ¬ ∃ c : ZMod p, c • v = x) :
    lineMultiset (x ::ₘ S) v = lineMultiset S v := by
  simp [lineMultiset_def, Multiset.filter_cons_of_neg, hx]

private lemma lineMultiset_zero {p : ℕ} [Fact p.Prime] (v : Fin 2 → ZMod p) :
    lineMultiset (0 : Multiset (Fin 2 → ZMod p)) v = 0 := by
  simp [lineMultiset_def]

/-- Every reduced multiset in $\mathbb{Z}_p^2$ intersects any 1-dimensional subspace in at most
`p - 1` vectors. -/
theorem card_lineMultiset_le {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    (hS : IsReduced S) {v : Fin 2 → ZMod p} (hv : v ≠ 0) :
    (lineMultiset S v).card ≤ p - 1 := by
  set L := lineMultiset S v
  have hLred : IsReduced L := hS.mono (lineMultiset_le S v)
  let φ : ZMod p →+ (Fin 2 → ZMod p) :=
    { toFun := fun c ↦ c • v
      map_zero' := zero_smul _ _
      map_add' := fun a b ↦ add_smul a b v }
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    have h0 : (a - b) • v = 0 := by
      rw [sub_smul]
      exact sub_eq_zero.mpr hab
    rcases smul_eq_zero.mp h0 with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hv
  have hL_range : ∀ x ∈ L, ∃ c : ZMod p, φ c = x := fun x hx ↦ by
    have := (mem_lineMultiset.mp hx).2
    simpa [φ, Submodule.mem_span_singleton] using this
  have hexists : ∀ M : Multiset (Fin 2 → ZMod p), (∀ x ∈ M, ∃ c : ZMod p, φ c = x) →
      ∃ R : Multiset (ZMod p), R.map φ = M := by
    intro M
    induction M using Multiset.induction with
    | empty => intro _; exact ⟨0, rfl⟩
    | cons a M ih =>
      intro hM
      obtain ⟨c, rfl⟩ := hM a (Multiset.mem_cons_self a M)
      obtain ⟨R, rfl⟩ := ih fun x hx ↦ hM x (Multiset.mem_cons_of_mem hx)
      exact ⟨c ::ₘ R, Multiset.map_cons φ c R⟩
  obtain ⟨R, hR⟩ := hexists L hL_range
  have hRred : IsReduced R := (isReduced_map_iff_of_injective φ hφ_inj).mp (hR.symm ▸ hLred)
  have hlt := hRred.card_lt_fintype_card
  rw [ZMod.card p] at hlt
  rw [← hR, Multiset.card_map]
  omega

/-- Canonical direction vectors in $\mathbb{Z}_p^2$: `none ↦ ![0, 1]` and `some t ↦ ![1, t]`. -/
private def dirVec {p : ℕ} : Option (ZMod p) → (Fin 2 → ZMod p)
  | none => ![0, 1]
  | some t => ![1, t]

private lemma dirVec_ne_zero {p : ℕ} [Fact p.Prime] (d : Option (ZMod p)) :
    dirVec d ≠ (0 : Fin 2 → ZMod p) := by
  cases d with
  | none =>
    intro h
    have := congrFun h 1
    simp [dirVec] at this
  | some t =>
    intro h
    have := congrFun h 0
    simp [dirVec] at this

private lemma existsUnique_dirVec {p : ℕ} [Fact p.Prime] {x : Fin 2 → ZMod p} (hx : x ≠ 0) :
    ∃! d : Option (ZMod p), ∃ c : ZMod p, c • dirVec d = x := by
  by_cases h0 : x 0 = 0
  · refine ⟨none, ⟨x 1, ?_⟩, ?_⟩
    · ext i; fin_cases i <;> simp [dirVec, h0]
    · rintro d ⟨c, rfl⟩
      cases d with
      | none => rfl
      | some t =>
        have hc : c = 0 := by simpa [dirVec] using h0
        exfalso; apply hx; ext i; fin_cases i <;> simp [dirVec, hc]
  · refine ⟨some ((x 0)⁻¹ * x 1), ⟨x 0, ?_⟩, ?_⟩
    · ext i; fin_cases i
      · simp [dirVec]
      · simp [dirVec, mul_inv_cancel_left₀ h0]
    · rintro d ⟨c, hcx⟩
      cases d with
      | none =>
        exfalso; apply h0
        rw [← hcx]; simp [dirVec]
      | some t =>
        have hc0 : c = x 0 := by
          have := congrFun hcx 0
          simpa [dirVec] using this
        have hc1 : c * t = x 1 := by
          have := congrFun hcx 1
          simpa [dirVec] using this
        congr 1
        rw [← hc1, hc0, inv_mul_cancel_left₀ h0]

private lemma existsUnique_slope_of_fst_ne_zero {p : ℕ} [Fact p.Prime]
    {x : Fin 2 → ZMod p} (hx : x 0 ≠ 0) :
    ∃! t : ZMod p, ∃ c : ZMod p, c • (![1, t] : Fin 2 → ZMod p) = x := by
  have hxne : x ≠ 0 := fun h ↦ hx (by simp [h])
  obtain ⟨d, hd, huniq⟩ := existsUnique_dirVec hxne
  cases d with
  | none =>
    obtain ⟨c, rfl⟩ := hd
    simp [dirVec] at hx
  | some t =>
    exact ⟨t, hd, fun u hu ↦ Option.some.inj (huniq (some u) hu)⟩

private lemma card_eq_sum_dirVec {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    (h0 : (0 : Fin 2 → ZMod p) ∉ S) :
    S.card = ∑ d : Option (ZMod p), (lineMultiset S (dirVec d)).card := by
  induction S using Multiset.induction with
  | empty => simp [lineMultiset_zero]
  | cons x S ih =>
    have hx : x ≠ 0 := fun h ↦ h0 (h ▸ Multiset.mem_cons_self 0 S)
    have h0S : (0 : Fin 2 → ZMod p) ∉ S := fun h ↦ h0 (Multiset.mem_cons_of_mem h)
    obtain ⟨d₀, hd₀, huniq⟩ := existsUnique_dirVec hx
    have hstep : ∀ d : Option (ZMod p),
        (lineMultiset (x ::ₘ S) (dirVec d)).card =
          (lineMultiset S (dirVec d)).card + if d = d₀ then 1 else 0 := by
      intro d
      by_cases hdd : d = d₀
      · subst hdd
        simp [lineMultiset_cons_of_mem hd₀]
      · have hnot : ¬ ∃ c : ZMod p, c • dirVec d = x := fun h ↦ hdd (huniq d h)
        simp [lineMultiset_cons_of_notMem hnot, hdd]
    simp_rw [hstep]
    rw [Finset.sum_add_distrib, ← ih h0S, Multiset.card_cons]
    simp

private lemma card_eq_sum_slopes {p : ℕ} [Fact p.Prime] {S : Multiset (Fin 2 → ZMod p)}
    (hS : ∀ x ∈ S, x 0 ≠ 0) :
    S.card = ∑ t : ZMod p, (lineMultiset S ![1, t]).card := by
  have h0 : (0 : Fin 2 → ZMod p) ∉ S := fun h ↦ hS 0 h rfl
  have hnone : lineMultiset S ![0, 1] = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    obtain ⟨hxS, hxspan⟩ := mem_lineMultiset.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hxspan
    exact hS _ hxS (by simp)
  rw [card_eq_sum_dirVec h0, Fintype.sum_option]
  simp [dirVec, hnone]

private lemma lineMultiset_eq_of_mem_span_ne_zero {p : ℕ} [Fact p.Prime]
    (S : Multiset (Fin 2 → ZMod p)) {u v : Fin 2 → ZMod p}
    (hu : u ≠ 0) (h : ∃ c : ZMod p, c • v = u) :
    lineMultiset S u = lineMultiset S v := by
  obtain ⟨c, rfl⟩ := h
  have hc : c ≠ 0 := fun h0 ↦ hu (by simp [h0])
  rw [lineMultiset_def, lineMultiset_def]
  refine Multiset.filter_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨a, rfl⟩; exact ⟨a * c, by rw [mul_smul]⟩
  · rintro ⟨a, rfl⟩; exact ⟨a * c⁻¹, by rw [mul_smul, inv_smul_smul₀ hc]⟩

private lemma exists_linearEquiv_dirVec {p : ℕ} [Fact p.Prime] (d : Option (ZMod p)) :
    ∃ e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p), e (dirVec d) = ![0, 1] := by
  cases d with
  | none => exact ⟨LinearEquiv.refl _ _, rfl⟩
  | some t =>
    refine ⟨{
      toFun := fun x ↦ ![x 1 - t * x 0, x 0]
      map_add' := fun x y ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      map_smul' := fun c x ↦ by
        ext i; fin_cases i
        · simp; ring
        · simp
      invFun := fun y ↦ ![y 1, y 0 + t * y 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp
    }, ?_⟩
    ext i; fin_cases i <;> simp [dirVec]

private lemma card_lineMultiset_map_linearEquiv {p : ℕ} [Fact p.Prime]
    (S : Multiset (Fin 2 → ZMod p)) (e : (Fin 2 → ZMod p) ≃ₗ[ZMod p] (Fin 2 → ZMod p))
    (v : Fin 2 → ZMod p) :
    (lineMultiset (S.map e) (e v)).card = (lineMultiset S v).card := by
  rw [lineMultiset_def, lineMultiset_def, Multiset.filter_map, Multiset.card_map]
  congr 1
  refine Multiset.filter_congr fun x _ ↦ ?_
  constructor
  · rintro ⟨c, hc⟩
    exact ⟨c, e.injective (by simpa [map_smul] using hc)⟩
  · rintro ⟨c, rfl⟩
    exact ⟨c, by simp [map_smul]⟩

/-- Greedy extraction of `n` vectors from `S₀` (whose elements all have nonzero first coordinate)
such that every touched direction remains within `1` of the maximum remaining line count. -/
private lemma exists_greedy_submultiset {p : ℕ} [Fact p.Prime]
    (S₀ : Multiset (Fin 2 → ZMod p)) (hS₀ : ∀ x ∈ S₀, x 0 ≠ 0) :
    ∀ n ≤ S₀.card, ∃ V ≤ S₀, V.card = n ∧
      ∀ t : ZMod p, (lineMultiset V ![1, t]).card ≠ 0 →
        ∀ u : ZMod p, (lineMultiset (S₀ - V) ![1, u]).card ≤
          (lineMultiset (S₀ - V) ![1, t]).card + 1 := by
  intro n
  induction n with
  | zero =>
    intro _
    exact ⟨0, Multiset.zero_le S₀, rfl, fun t ht ↦ by simp [lineMultiset_zero] at ht⟩
  | succ n ih =>
    intro hle
    obtain ⟨V, hVle, hVcard, hinv⟩ := ih (Nat.le_of_succ_le hle)
    set R := S₀ - V
    have hRcard : R.card = S₀.card - n := by
      rw [Multiset.card_sub hVle, hVcard]
    have hRpos : 0 < R.card := by omega
    have hR0 : ∀ x ∈ R, x 0 ≠ 0 := fun x hx ↦
      hS₀ x (Multiset.mem_of_le (Multiset.sub_le_self S₀ V) hx)
    obtain ⟨t₀, _, ht₀_max⟩ := Finset.exists_max_image (Finset.univ : Finset (ZMod p))
      (fun t ↦ (lineMultiset R ![1, t]).card) Finset.univ_nonempty
    have ht₀_pos : 0 < (lineMultiset R ![1, t₀]).card := by
      by_contra h0
      have hall0 : ∀ t : ZMod p, (lineMultiset R ![1, t]).card = 0 := fun t ↦ by
        have h1 := ht₀_max t (Finset.mem_univ t)
        omega
      have hsum := card_eq_sum_slopes hR0
      simp only [hall0, Finset.sum_const_zero] at hsum
      omega
    obtain ⟨v, hv⟩ := Multiset.card_pos_iff_exists_mem.mp ht₀_pos
    obtain ⟨hvR, hvspan⟩ := mem_lineMultiset.mp hv
    have hv_dir : ∃ c : ZMod p, c • (![1, t₀] : Fin 2 → ZMod p) = v :=
      Submodule.mem_span_singleton.mp hvspan
    have hv0 : v 0 ≠ 0 := hR0 v hvR
    have hv_not_other : ∀ t : ZMod p, t ≠ t₀ →
        ¬ ∃ c : ZMod p, c • (![1, t] : Fin 2 → ZMod p) = v :=
      fun t hne h ↦ hne ((existsUnique_slope_of_fst_ne_zero hv0).unique h hv_dir)
    have hV'le : v ::ₘ V ≤ S₀ := by
      have h1 : v ::ₘ 0 ≤ R := Multiset.singleton_le.mpr hvR
      have h2 : (v ::ₘ 0) + V ≤ R + V := add_le_add_left h1 V
      rw [Multiset.cons_add, zero_add, Multiset.sub_add_cancel hVle] at h2
      exact h2
    have hR' : S₀ - (v ::ₘ V) = R.erase v := by
      have heq : (v ::ₘ V) + R.erase v = S₀ := by
        rw [Multiset.cons_add, add_comm V, ← Multiset.cons_add, Multiset.cons_erase hvR]
        dsimp only [R]
        exact Multiset.sub_add_cancel hVle
      rw [← heq, add_tsub_cancel_left]
    have hcount_drop : ∀ u : ZMod p,
        (lineMultiset (S₀ - (v ::ₘ V)) ![1, u]).card =
          (lineMultiset R ![1, u]).card - if u = t₀ then 1 else 0 := by
      intro u
      have hcons : R = v ::ₘ R.erase v := (Multiset.cons_erase hvR).symm
      rw [hR']
      by_cases hu : u = t₀
      · subst hu
        have h := congrArg Multiset.card (lineMultiset_cons_of_mem (S := R.erase v) hv_dir)
        rw [← hcons, Multiset.card_cons] at h
        simp [h]
      · have h := congrArg Multiset.card
          (lineMultiset_cons_of_notMem (S := R.erase v) (hv_not_other u hu))
        rw [← hcons] at h
        simp [hu, h]
    refine ⟨v ::ₘ V, hV'le, by rw [Multiset.card_cons, hVcard], fun t ht u ↦ ?_⟩
    rw [hcount_drop u, hcount_drop t]
    by_cases htt : t = t₀
    · subst htt
      have hmax := ht₀_max u (Finset.mem_univ u)
      split_ifs <;> omega
    · have ht_old : (lineMultiset V ![1, t]).card ≠ 0 := by
        rwa [lineMultiset_cons_of_notMem (hv_not_other t htt)] at ht
      have h1 := hinv t ht_old u
      split_ifs <;> omega

/-- After the greedy extraction of `p - 1` vectors from `S₀`, every 1-dimensional subspace
intersects `S₁ - V` in at most `(p - 1) / 2` vectors. -/
private lemma claim_m_bound {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    {S₁ V : Multiset (Fin 2 → ZMod p)} (hS₁red : IsReduced S₁)
    (hS₁card : 2 * S₁.card = 5 * (p - 1))
    (hvert : (lineMultiset S₁ ![0, 1]).card ≤ 2)
    (hVle : V ≤ S₁) (hVcard : V.card = p - 1) (hV0 : ∀ x ∈ V, x 0 ≠ 0)
    (hinv : ∀ t : ZMod p, (lineMultiset V ![1, t]).card ≠ 0 →
      ∀ u : ZMod p, (lineMultiset (S₁ - V) ![1, u]).card ≤
        (lineMultiset (S₁ - V) ![1, t]).card + 1) :
    ∀ v : Fin 2 → ZMod p, v ≠ 0 → 2 * (lineMultiset (S₁ - V) v).card ≤ p - 1 := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  have hslope : ∀ u₀ : ZMod p, 2 * (lineMultiset (S₁ - V) ![1, u₀]).card ≤ p - 1 := by
    intro u₀
    set a : ZMod p → ℕ := fun t ↦ (lineMultiset S₁ ![1, t]).card
    set b : ZMod p → ℕ := fun t ↦ (lineMultiset (S₁ - V) ![1, t]).card
    set d : ZMod p → ℕ := fun t ↦ (lineMultiset V ![1, t]).card
    have habd : ∀ t : ZMod p, a t = b t + d t := fun t ↦ by
      have h1 := congrArg Multiset.card (lineMultiset_add (S₁ - V) V ![1, t])
      rw [Multiset.sub_add_cancel hVle, Multiset.card_add] at h1
      exact h1
    have ha_le : ∀ t : ZMod p, a t ≤ p - 1 := fun t ↦
      card_lineMultiset_le hS₁red (dirVec_ne_zero (some t))
    have hsum_a_le : ∀ U : Finset (ZMod p), ∑ t ∈ U, a t ≤ S₁.card := fun U ↦ by
      have hfull := card_eq_sum_dirVec hS₁red.zero_notMem
      rw [Fintype.sum_option] at hfull
      have hsub : ∑ t ∈ U, a t ≤ ∑ t : ZMod p, a t :=
        Finset.sum_le_univ_sum_of_nonneg fun _ ↦ Nat.zero_le _
      have : ∑ t : ZMod p, a t ≤ S₁.card := by
        rw [hfull]
        exact Nat.le_add_left _ _
      exact hsub.trans this
    set T : Finset (ZMod p) := Finset.univ.filter fun t ↦ d t ≠ 0
    have hsum_d : ∑ t ∈ T, d t = p - 1 := by
      have hfull : ∑ t : ZMod p, d t = p - 1 := by
        simpa [d, hVcard] using (card_eq_sum_slopes hV0).symm
      rw [← hfull]
      exact Finset.sum_filter_ne_zero (s := Finset.univ) (f := d)
    have hTne : T.Nonempty := by
      by_contra hempty
      rw [Finset.not_nonempty_iff_eq_empty] at hempty
      rw [hempty, Finset.sum_empty] at hsum_d
      omega
    have hgreedy : ∀ t ∈ T, b u₀ ≤ b t + 1 := fun t ht ↦
      hinv t (Finset.mem_filter.mp ht).2 u₀
    set M := b u₀
    change 2 * M ≤ p - 1
    by_cases hM0 : M = 0
    · omega
    by_cases huT : u₀ ∈ T
    · by_cases hT1 : T.card = 1
      · obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.mp hT1
        have hu_eq : u₀ = t₁ := Finset.mem_singleton.mp (ht₁ ▸ huT)
        subst hu_eq
        rw [ht₁, Finset.sum_singleton] at hsum_d
        have := habd u₀
        have := ha_le u₀
        omega
      · by_cases hT2 : T.card = 2
        · obtain ⟨t₁, t₂, hne, hTpair⟩ := Finset.card_eq_two.mp hT2
          have hsum_a_ub : ∑ t ∈ T, a t ≤ 2 * (p - 1) := by
            rw [hTpair, Finset.sum_pair hne]
            have := ha_le t₁; have := ha_le t₂; omega
          have hsum_a_lb : ∑ t ∈ T, a t = (p - 1) + ∑ t ∈ T, b t := by
            have : ∑ t ∈ T, a t = ∑ t ∈ T, b t + ∑ t ∈ T, d t := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ ↦ habd t
            omega
          have hsum_b : 2 * M - 1 ≤ ∑ t ∈ T, b t := by
            rw [hTpair, Finset.sum_pair hne]
            have hu_mem : u₀ = t₁ ∨ u₀ = t₂ := by
              simpa [hTpair] using huT
            rcases hu_mem with rfl | rfl
            · have := hgreedy t₂ (by simp [hTpair]); omega
            · have := hgreedy t₁ (by simp [hTpair]); omega
          omega
        · have hTcard_pos : 1 ≤ T.card := Finset.one_le_card.mpr hTne
          have hT3 : 3 ≤ T.card := by omega
          have hsum_a_ub : ∑ t ∈ T, a t ≤ S₁.card := hsum_a_le T
          have hsum_a_eq : ∑ t ∈ T, a t = (p - 1) + ∑ t ∈ T, b t := by
            have : ∑ t ∈ T, a t = ∑ t ∈ T, b t + ∑ t ∈ T, d t := by
              rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun t _ ↦ habd t
            omega
          have hsum_b : M + (T.card - 1) * (M - 1) ≤ ∑ t ∈ T, b t := by
            rw [← Finset.add_sum_erase _ _ huT]
            have hbound : ∑ t ∈ T.erase u₀, (M - 1) ≤ ∑ t ∈ T.erase u₀, b t :=
              Finset.sum_le_sum fun t ht ↦ by
                have := hgreedy t (Finset.mem_of_mem_erase ht)
                omega
            rw [Finset.sum_const, Finset.card_erase_of_mem huT, smul_eq_mul] at hbound
            exact Nat.add_le_add_left hbound M
          have hmul : 2 * (M - 1) ≤ (T.card - 1) * (M - 1) :=
            Nat.mul_le_mul_right (M - 1) (by omega)
          omega
    · by_cases hT1 : T.card = 1
      · obtain ⟨t₁, ht₁⟩ := Finset.card_eq_one.mp hT1
        rw [ht₁, Finset.sum_singleton] at hsum_d
        have h1 := habd t₁
        have h2 := ha_le t₁
        have h3 := hgreedy t₁ (by simp [ht₁])
        omega
      · have hT2 : 2 ≤ T.card := by
          have := Finset.one_le_card.mpr hTne
          omega
        have hsum_ub : ∑ t ∈ insert u₀ T, a t ≤ S₁.card := hsum_a_le (insert u₀ T)
        rw [Finset.sum_insert huT] at hsum_ub
        have hau₀ : a u₀ = M := by
          have hd0 : d u₀ = 0 := by
            by_contra hne
            exact huT (Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, hne⟩)
          have := habd u₀
          omega
        have hsum_T : ∑ t ∈ T, a t = (p - 1) + ∑ t ∈ T, b t := by
          have : ∑ t ∈ T, a t = ∑ t ∈ T, b t + ∑ t ∈ T, d t := by
            rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun t _ ↦ habd t
          omega
        have hsum_b : T.card * (M - 1) ≤ ∑ t ∈ T, b t := by
          have hbound : ∑ t ∈ T, (M - 1) ≤ ∑ t ∈ T, b t :=
            Finset.sum_le_sum fun t ht ↦ by have := hgreedy t ht; omega
          simpa [Finset.sum_const, smul_eq_mul] using hbound
        have hmul : 2 * (M - 1) ≤ T.card * (M - 1) :=
          Nat.mul_le_mul_right (M - 1) hT2
        omega
  intro v hv
  obtain ⟨d, hd, _⟩ := existsUnique_dirVec hv
  rw [lineMultiset_eq_of_mem_span_ne_zero (S₁ - V) hv hd]
  cases d with
  | none =>
    have hle : (lineMultiset (S₁ - V) ![0, 1]).card ≤ (lineMultiset S₁ ![0, 1]).card :=
      Multiset.card_le_card (lineMultiset_mono (Multiset.sub_le_self S₁ V) ![0, 1])
    simp only [dirVec]
    omega
  | some t =>
    exact hslope t

/-- The partial equipartition sum for `p - 1 + t` vectors in $\mathbb{Z}_p^2$, summing over all
`(p - 1)`-subsets `I` of `Fin (p - 1 + t)`. -/
def partialEquipartitionSum (p t : ℕ) (w : Fin (p - 1 + t) → (Fin 2 → ZMod p)) : ZMod p :=
  ∑ I ∈ (Finset.univ : Finset (Fin (p - 1 + t))).powersetCard (p - 1),
    (∏ j ∈ I, w j 0) * (∏ j ∈ Finset.univ \ I, w j 1)

lemma partialEquipartitionSum_def (p t : ℕ) (w : Fin (p - 1 + t) → (Fin 2 → ZMod p)) :
    partialEquipartitionSum p t w =
      ∑ I ∈ (Finset.univ : Finset (Fin (p - 1 + t))).powersetCard (p - 1),
        (∏ j ∈ I, w j 0) * (∏ j ∈ Finset.univ \ I, w j 1) := by rfl

private def snocSeq {n : ℕ} {α : Type*} (w : Fin n → α) (u : α) : Fin (n + 1) → α :=
  Fin.snoc (α := fun _ ↦ α) w u

private lemma snocSeq_castSucc {n : ℕ} {α : Type*} (w : Fin n → α) (u : α) (k : Fin n) :
    snocSeq w u k.castSucc = w k :=
  Fin.snoc_castSucc (α := fun _ ↦ α) u w k

private lemma snocSeq_last {n : ℕ} {α : Type*} (w : Fin n → α) (u : α) :
    snocSeq w u (Fin.last n) = u :=
  Fin.snoc_last (α := fun _ ↦ α) u w

private lemma partialEquipartitionSum_zero (p : ℕ) (w : Fin (p - 1 + 0) → (Fin 2 → ZMod p)) :
    partialEquipartitionSum p 0 w = ∏ j : Fin (p - 1 + 0), w j 0 := by
  rw [partialEquipartitionSum_def]
  have hpc : (Finset.univ : Finset (Fin (p - 1 + 0))).powersetCard (p - 1) = {Finset.univ} := by
    ext I
    simp only [Finset.mem_powersetCard, Finset.subset_univ, true_and, Finset.mem_singleton]
    constructor
    · intro hcard
      exact Finset.eq_univ_of_card I (by simp [hcard])
    · rintro rfl; simp
  rw [hpc, Finset.sum_singleton, Finset.sdiff_self, Finset.prod_empty, mul_one]

private lemma partialEquipartitionSum_snoc {p t : ℕ}
    (w : Fin (p - 1 + t) → (Fin 2 → ZMod p)) :
    ∃ s₁ : ZMod p, ∀ u : Fin 2 → ZMod p,
      partialEquipartitionSum p (t + 1) (snocSeq w u) =
        u 0 * s₁ + u 1 * partialEquipartitionSum p t w := by
  classical
  let P₁ := ((Finset.univ : Finset (Fin (p - 1 + t + 1))).powersetCard (p - 1)).filter
    (fun I ↦ Fin.last (p - 1 + t) ∈ I)
  refine ⟨∑ I ∈ P₁,
      (∏ j ∈ I.erase (Fin.last (p - 1 + t)), snocSeq w (0 : Fin 2 → ZMod p) j 0) *
        (∏ j ∈ Finset.univ \ I, snocSeq w (0 : Fin 2 → ZMod p) j 1), fun u ↦ ?_⟩
  rw [partialEquipartitionSum_def,
    ← Finset.sum_filter_add_sum_filter_not _ (fun I ↦ Fin.last (p - 1 + t) ∈ I)]
  have hsnoc_ne : ∀ {j : Fin (p - 1 + t + 1)}, j ≠ Fin.last (p - 1 + t) →
      snocSeq w u j = snocSeq w (0 : Fin 2 → ZMod p) j := by
    intro j hj
    obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
    rw [snocSeq_castSucc, snocSeq_castSucc]
  congr 1
  · rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun I hI ↦ ?_
    have hmem : Fin.last (p - 1 + t) ∈ I := (Finset.mem_filter.mp hI).2
    rw [← Finset.mul_prod_erase I _ hmem]
    have hlast : snocSeq w u (Fin.last (p - 1 + t)) = u := snocSeq_last w u
    rw [hlast, mul_assoc]
    congr 1
    congr 1
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      rw [hsnoc_ne (Finset.ne_of_mem_erase hj)]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      have hne : j ≠ Fin.last (p - 1 + t) := fun h ↦ (Finset.mem_sdiff.mp hj).2 (h ▸ hmem)
      rw [hsnoc_ne hne]
  · rw [partialEquipartitionSum_def, Finset.mul_sum]
    refine Finset.sum_nbij
      (fun I ↦ I.preimage Fin.castSucc (Fin.castSucc_injective (p - 1 + t)).injOn)
      ?_ ?_ ?_ ?_
    · intro I hI
      obtain ⟨hIpc, hnot⟩ := Finset.mem_filter.mp hI
      obtain ⟨_, hIcard⟩ := Finset.mem_powersetCard.mp hIpc
      rw [Finset.mem_powersetCard]
      refine ⟨Finset.subset_univ _, ?_⟩
      have hmap : (I.preimage Fin.castSucc (Fin.castSucc_injective (p - 1 + t)).injOn).map
          Fin.castSuccEmb = I := by
        ext j
        simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hj
          have hne : j ≠ Fin.last (p - 1 + t) := fun h ↦ hnot (h ▸ hj)
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          exact ⟨k, hj, rfl⟩
      rw [← Finset.card_map Fin.castSuccEmb, hmap, hIcard]
    · intro I₁ hI₁ I₂ hI₂ heq
      have hnot₁ : Fin.last (p - 1 + t) ∉ I₁ := (Finset.mem_filter.mp hI₁).2
      have hnot₂ : Fin.last (p - 1 + t) ∉ I₂ := (Finset.mem_filter.mp hI₂).2
      ext j
      by_cases hj : j = Fin.last (p - 1 + t)
      · subst hj; simp [hnot₁, hnot₂]
      · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
        have := Finset.ext_iff.mp heq k
        simpa [Finset.mem_preimage] using this
    · intro J hJ
      obtain ⟨_, hJcard⟩ := Finset.mem_powersetCard.mp hJ
      refine ⟨J.map Fin.castSuccEmb, ?_, ?_⟩
      · rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_powersetCard]
        refine ⟨⟨Finset.subset_univ _, by rw [Finset.card_map, hJcard]⟩, ?_⟩
        simp [Fin.castSucc_ne_last]
      · ext k
        simp [Finset.mem_preimage]
    · intro I hI
      have hnot : Fin.last (p - 1 + t) ∉ I := (Finset.mem_filter.mp hI).2
      let J : Finset (Fin (p - 1 + t)) :=
        I.preimage Fin.castSucc (Fin.castSucc_injective (p - 1 + t)).injOn
      have hImap : J.map Fin.castSuccEmb = I := by
        ext j
        simp only [Finset.mem_map, Finset.mem_preimage, Fin.castSuccEmb_apply, J]
        constructor
        · rintro ⟨k, hk, rfl⟩; exact hk
        · intro hj
          have hne : j ≠ Fin.last (p - 1 + t) := fun h ↦ hnot (h ▸ hj)
          obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hne
          exact ⟨k, hj, rfl⟩
      have hprod0 : (∏ j ∈ I, snocSeq w u j 0) = ∏ k ∈ J, w k 0 := by
        rw [← hImap, Finset.prod_map]
        simp [snocSeq_castSucc]
      have hsdiff : Finset.univ \ I =
          insert (Fin.last (p - 1 + t)) ((Finset.univ \ J).map Fin.castSuccEmb) := by
        ext j
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_map, Fin.castSuccEmb_apply]
        by_cases hj : j = Fin.last (p - 1 + t)
        · subst hj; simp [hnot]
        · obtain ⟨k, rfl⟩ := Fin.exists_castSucc_eq.mpr hj
          simp [Fin.castSucc_ne_last, ← hImap]
      have hnot_in : Fin.last (p - 1 + t) ∉ (Finset.univ \ J).map Fin.castSuccEmb := by
        simp [Fin.castSucc_ne_last]
      have hprod1 : (∏ j ∈ Finset.univ \ I, snocSeq w u j 1) =
          u 1 * ∏ k ∈ Finset.univ \ J, w k 1 := by
        rw [hsdiff]; simp [hnot_in, snocSeq_last, snocSeq_castSucc]
      change (∏ j ∈ I, snocSeq w u j 0) * (∏ j ∈ Finset.univ \ I, snocSeq w u j 1) =
        u 1 * ((∏ k ∈ J, w k 0) * (∏ k ∈ Finset.univ \ J, w k 1))
      rw [hprod0, hprod1]
      ring

private lemma multiset_map_snocSeq {n : ℕ} {α : Type*} (w : Fin n → α) (u : α) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (snocSeq w u) =
      u ::ₘ (Finset.univ : Finset (Fin n)).val.map w := by
  have huniv : (Finset.univ : Finset (Fin (n + 1))) =
      insert (Fin.last n) ((Finset.univ : Finset (Fin n)).map Fin.castSuccEmb) := by
    ext j
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_map, Fin.castSuccEmb_apply, true_and,
      true_iff]
    by_cases hj : j = Fin.last n
    · exact Or.inl hj
    · exact Or.inr (Fin.exists_castSucc_eq.mpr hj)
  have hnot : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    simp [Fin.castSucc_ne_last]
  rw [huniv, Finset.insert_val_of_notMem hnot, Multiset.map_cons, snocSeq_last]
  congr 1
  rw [Finset.map_val, Multiset.map_map]
  exact Multiset.map_congr rfl fun k _ ↦ by simp [snocSeq_castSucc]

private lemma exists_seq_of_multiset {α : Type*} (V : Multiset α) :
    ∃ w : Fin V.card → α, (Finset.univ : Finset (Fin V.card)).val.map w = V := by
  induction V using Multiset.induction with
  | empty =>
    refine ⟨fun i ↦ absurd i.2 (by simp), ?_⟩
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro x hx
    obtain ⟨i, _, _⟩ := Multiset.mem_map.mp hx
    exact absurd i.2 (by simp)
  | cons a V ih =>
    obtain ⟨w, hw⟩ := ih
    let e : Fin (a ::ₘ V).card ≃ Fin (V.card + 1) :=
      finCongr (Multiset.card_cons a V)
    refine ⟨fun i ↦ snocSeq w a (e i), ?_⟩
    have hmap : (Finset.univ : Finset (Fin (a ::ₘ V).card)).val.map (fun i ↦ snocSeq w a (e i)) =
        (Finset.univ : Finset (Fin (V.card + 1))).val.map (snocSeq w a) := by
      have : (Finset.univ : Finset (Fin (a ::ₘ V).card)).map e.toEmbedding = Finset.univ := by
        ext j; simp
      rw [← this, Finset.map_val, Multiset.map_map]
      rfl
    rw [hmap, multiset_map_snocSeq, hw]

/-- By induction on `t ≤ p - 1`, there exists a sequence of `p - 1 + t` vectors from `S₁`
extending `V` whose partial equipartition sum is nonzero. -/
private lemma claim_nonzero_partial {p : ℕ} [Fact p.Prime]
    {S₁ V : Multiset (Fin 2 → ZMod p)}
    (hS₁card : 2 * S₁.card = 5 * (p - 1))
    (hVle : V ≤ S₁) (hVcard : V.card = p - 1) (hV0 : ∀ x ∈ V, x 0 ≠ 0)
    (hm : ∀ v : Fin 2 → ZMod p, v ≠ 0 → 2 * (lineMultiset (S₁ - V) v).card ≤ p - 1) :
    ∀ t ≤ p - 1, ∃ w : Fin (p - 1 + t) → (Fin 2 → ZMod p),
      V ≤ Finset.univ.val.map w ∧
      Finset.univ.val.map w ≤ S₁ ∧
      partialEquipartitionSum p t w ≠ 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    obtain ⟨w₀, hw₀⟩ := exists_seq_of_multiset V
    let e : Fin (p - 1 + 0) ≃ Fin V.card := finCongr (by omega)
    let w : Fin (p - 1 + 0) → (Fin 2 → ZMod p) := fun j ↦ w₀ (e j)
    have hw_eq : Finset.univ.val.map w = V := by
      have : (Finset.univ : Finset (Fin (p - 1 + 0))).map e.toEmbedding = Finset.univ := by
        ext j; simp
      rw [← hw₀, ← this, Finset.map_val, Multiset.map_map]
      rfl
    refine ⟨w, hw_eq ▸ le_rfl, hw_eq ▸ hVle, ?_⟩
    rw [partialEquipartitionSum_zero]
    refine Finset.prod_ne_zero_iff.mpr fun j _ ↦ ?_
    have hmem : w j ∈ V := hw_eq ▸ Multiset.mem_map_of_mem w (Finset.mem_univ j)
    exact hV0 (w j) hmem
  | succ t ih =>
    intro hle
    obtain ⟨w, hVw, hwS₁, hne⟩ := ih (Nat.le_of_succ_le hle)
    obtain ⟨s₁, hsnoc⟩ := partialEquipartitionSum_snoc w
    set s₂ := partialEquipartitionSum p t w
    set R := S₁ - Finset.univ.val.map w
    have hRcard : 2 * R.card ≥ p + 1 := by
      have hcard : R.card = S₁.card - (p - 1 + t) := by
        rw [Multiset.card_sub hwS₁, Multiset.card_map, Finset.card_val, Finset.card_univ,
          Fintype.card_fin]
      omega
    have hRle : R ≤ S₁ - V := tsub_le_tsub_left hVw S₁
    let vker : Fin 2 → ZMod p := ![-s₂, s₁]
    have hvker_ne : vker ≠ 0 := fun h ↦ hne <| by
      simpa [vker] using congrFun h 0
    have hexists_u : ∃ u ∈ R, u 0 * s₁ + u 1 * s₂ ≠ 0 := by
      by_contra hall
      push Not at hall
      have hRsub : R = lineMultiset R vker := by
        symm
        rw [lineMultiset_def, Multiset.filter_eq_self]
        intro u hu
        refine ⟨-(u 0) * s₂⁻¹, ?_⟩
        ext i; fin_cases i
        · simp [vker, mul_assoc, inv_mul_cancel₀ hne]
        · have h0 := hall u hu
          have h1 : u 0 * s₁ = -(u 1 * s₂) := eq_neg_of_add_eq_zero_left h0
          change -(u 0) * s₂⁻¹ * s₁ = u 1
          calc -(u 0) * s₂⁻¹ * s₁ = -(u 0 * s₁) * s₂⁻¹ := by ring
            _ = (u 1 * s₂) * s₂⁻¹ := by rw [h1, neg_neg]
            _ = u 1 := mul_inv_cancel_right₀ hne (u 1)
      have hle_card : R.card ≤ (lineMultiset (S₁ - V) vker).card := by
        rw [hRsub]
        exact Multiset.card_le_card (lineMultiset_mono hRle vker)
      have hbound := hm vker hvker_ne
      omega
    obtain ⟨u, huR, hu_ne⟩ := hexists_u
    refine ⟨snocSeq w u, ?_, ?_, ?_⟩
    · rw [multiset_map_snocSeq]
      exact hVw.trans (Multiset.le_cons_self _ u)
    · rw [multiset_map_snocSeq]
      have h1 : u ::ₘ 0 ≤ R := Multiset.singleton_le.mpr huR
      have h2 : (u ::ₘ 0) + Finset.univ.val.map w ≤ R + Finset.univ.val.map w :=
        add_le_add_left h1 (Finset.univ.val.map w)
      rw [Multiset.cons_add, zero_add, Multiset.sub_add_cancel hwS₁] at h2
      exact h2
    · rw [hsnoc u]
      exact hu_ne

private lemma equipartition_sum_two_eq_partial {p : ℕ}
    (w : Fin (p - 1 + (p - 1)) → (Fin 2 → ZMod p)) :
    let v : Fin (2 * (p - 1)) → (Fin 2 → ZMod p) := fun j ↦ w (Fin.cast (two_mul (p - 1)) j)
    (∑ I ∈ equipartitions p 2, ∏ i : Fin 2, ∏ j ∈ I i, v j i) =
      partialEquipartitionSum p (p - 1) w := by
  classical
  intro v
  rw [partialEquipartitionSum_def]
  let e : Fin (2 * (p - 1)) ≃ Fin (p - 1 + (p - 1)) := finCongr (two_mul (p - 1))
  refine Finset.sum_nbij (fun I ↦ (I 0).map e.toEmbedding) ?_ ?_ ?_ ?_
  · intro I hI
    obtain ⟨hcard, _, _⟩ := mem_equipartitions.mp hI
    rw [Finset.mem_powersetCard]
    exact ⟨Finset.subset_univ _, by rw [Finset.card_map, hcard 0]⟩
  · intro I₁ hI₁ I₂ hI₂ heq
    obtain ⟨_, hdisj₁, hunion₁⟩ := mem_equipartitions.mp hI₁
    obtain ⟨_, hdisj₂, hunion₂⟩ := mem_equipartitions.mp hI₂
    have h0 : I₁ 0 = I₂ 0 := by
      ext j
      have := Finset.ext_iff.mp heq (e j)
      simpa using this
    have hcomp : ∀ I : Fin 2 → Finset (Fin (2 * (p - 1))),
        (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (I i₁) (I i₂)) →
        Finset.univ.biUnion I = Finset.univ →
        I 1 = Finset.univ \ I 0 := by
      intro I hdisj hunion
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hj1 hj0
        exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hj0 hj1
      · intro hnot0
        have hmem : j ∈ Finset.univ.biUnion I := hunion.symm ▸ Finset.mem_univ j
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
        fin_cases i
        · exact absurd hi hnot0
        · exact hi
    ext i j
    fin_cases i
    · dsimp; rw [h0]
    · dsimp; rw [hcomp I₁ hdisj₁ hunion₁, hcomp I₂ hdisj₂ hunion₂, h0]
  · intro A hA
    obtain ⟨_, hAcard⟩ := Finset.mem_powersetCard.mp hA
    set B := A.map e.symm.toEmbedding
    refine ⟨![B, Finset.univ \ B], ?_, ?_⟩
    · rw [Finset.mem_coe, mem_equipartitions]
      refine ⟨?_, ?_, ?_⟩
      · intro i; fin_cases i
        · simp [B, hAcard]
        · dsimp
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
            Finset.card_univ, Fintype.card_fin, Finset.card_map, hAcard]
          omega
      · intro i₁ i₂ hne
        fin_cases i₁ <;> fin_cases i₂
        · exact absurd rfl hne
        · exact disjoint_sdiff_self_right
        · exact disjoint_sdiff_self_left
        · exact absurd rfl hne
      · ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
        by_cases hj : j ∈ B
        · exact ⟨0, hj⟩
        · exact ⟨1, Finset.mem_sdiff.mpr ⟨Finset.mem_univ j, hj⟩⟩
    · ext k
      simp [B]
  · intro I hI
    obtain ⟨_, hdisj, hunion⟩ := mem_equipartitions.mp hI
    have hI1 : I 1 = Finset.univ \ I 0 := by
      ext j
      simp only [Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · intro hj1 hj0
        exact Finset.disjoint_left.mp (hdisj 0 1 (by decide)) hj0 hj1
      · intro hnot0
        have hmem : j ∈ Finset.univ.biUnion I := hunion.symm ▸ Finset.mem_univ j
        obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp hmem
        fin_cases i
        · exact absurd hi hnot0
        · exact hi
    rw [Fin.prod_univ_two, hI1]
    have hmap_sdiff : (Finset.univ \ I 0).map e.toEmbedding =
        Finset.univ \ (I 0).map e.toEmbedding := by
      ext k
      simp only [Finset.mem_map, Finset.mem_sdiff, Finset.mem_univ, true_and,
        Equiv.toEmbedding_apply]
      constructor
      · rintro ⟨j, hj, rfl⟩ ⟨j', hj', he⟩
        exact hj (e.injective he ▸ hj')
      · intro hnot
        refine ⟨e.symm k, fun hmem ↦ hnot ⟨e.symm k, hmem, e.apply_symm_apply k⟩,
          e.apply_symm_apply k⟩
    rw [← hmap_sdiff, Finset.prod_map, Finset.prod_map]
    rfl

private lemma not_isReduced_of_two_mul_card_eq {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p)
    {S : Multiset (Fin 2 → ZMod p)} (hScard : 2 * S.card = 5 * (p - 1)) :
    ¬ IsReduced S := by
  intro hSred
  have hsum := card_eq_sum_dirVec hSred.zero_notMem
  have hexists_d : ∃ d : Option (ZMod p), (lineMultiset S (dirVec d)).card ≤ 2 := by
    by_contra hall
    push Not at hall
    have hlb : ∑ _ : Option (ZMod p), 3 ≤
        ∑ d : Option (ZMod p), (lineMultiset S (dirVec d)).card :=
      Finset.sum_le_sum fun d _ ↦ hall d
    rw [← hsum, Finset.sum_const, Finset.card_univ, Fintype.card_option, ZMod.card p,
      smul_eq_mul] at hlb
    omega
  obtain ⟨d₀, hd₀⟩ := hexists_d
  obtain ⟨e, he⟩ := exists_linearEquiv_dirVec d₀
  set S₁ := S.map e
  have hS₁red : IsReduced S₁ := hSred.map_of_injective e.toAddMonoidHom e.injective
  have hS₁card : 2 * S₁.card = 5 * (p - 1) := by
    rw [Multiset.card_map]; exact hScard
  have hvert : (lineMultiset S₁ ![0, 1]).card ≤ 2 := by
    rw [← he, card_lineMultiset_map_linearEquiv]
    exact hd₀
  set S₀ := S₁.filter fun x ↦ x 0 ≠ 0
  have hS₀le : S₀ ≤ S₁ := Multiset.filter_le _ S₁
  have hS₀0 : ∀ x ∈ S₀, x 0 ≠ 0 := fun x hx ↦ (Multiset.mem_filter.mp hx).2
  have hS₀card : p - 1 ≤ S₀.card := by
    have hsplit : S₁.card = S₀.card + (S₁.filter fun x ↦ ¬ x 0 ≠ 0).card := by
      have := congrArg Multiset.card
        (Multiset.filter_add_not (fun x : Fin 2 → ZMod p ↦ x 0 ≠ 0) S₁)
      simpa [S₀] using this.symm
    have hcomp_eq : (S₁.filter fun x ↦ ¬ x 0 ≠ 0) = lineMultiset S₁ ![0, 1] := by
      rw [lineMultiset_def]
      refine Multiset.filter_congr fun x _ ↦ ?_
      simp only [not_not]
      constructor
      · intro h0; exact ⟨x 1, by ext i; fin_cases i <;> simp [h0]⟩
      · rintro ⟨c, rfl⟩; simp
    rw [hcomp_eq] at hsplit
    omega
  obtain ⟨V, hVle₀, hVcard, hinv₀⟩ := exists_greedy_submultiset S₀ hS₀0 (p - 1) hS₀card
  have hVle : V ≤ S₁ := hVle₀.trans hS₀le
  have hV0 : ∀ x ∈ V, x 0 ≠ 0 := fun x hx ↦ hS₀0 x (Multiset.mem_of_le hVle₀ hx)
  have hslope_eq : ∀ u : ZMod p,
      lineMultiset (S₁ - V) ![1, u] = lineMultiset (S₀ - V) ![1, u] := by
    intro u
    have hdecomp : S₁ = S₀ + lineMultiset S₁ ![0, 1] := by
      have h1 := Multiset.filter_add_not (fun x : Fin 2 → ZMod p ↦ x 0 ≠ 0) S₁
      have hcomp_eq : (S₁.filter fun x ↦ ¬ x 0 ≠ 0) = lineMultiset S₁ ![0, 1] := by
        rw [lineMultiset_def]
        refine Multiset.filter_congr fun x _ ↦ ?_
        simp only [not_not]
        constructor
        · intro h0; exact ⟨x 1, by ext i; fin_cases i <;> simp [h0]⟩
        · rintro ⟨c, rfl⟩; simp
      rw [hcomp_eq] at h1
      exact h1.symm
    have hsub_decomp : S₁ - V = (S₀ - V) + lineMultiset S₁ ![0, 1] := by
      have heq : V + ((S₀ - V) + lineMultiset S₁ ![0, 1]) = S₁ := by
        rw [← add_assoc, add_comm V, Multiset.sub_add_cancel hVle₀, ← hdecomp]
      conv_lhs => rw [← heq]
      rw [add_tsub_cancel_left]
    rw [hsub_decomp, lineMultiset_add]
    have hzero : lineMultiset (lineMultiset S₁ ![0, 1]) ![1, u] = 0 := by
      rw [Multiset.eq_zero_iff_forall_notMem]
      intro x hx
      obtain ⟨hx1, hx2⟩ := mem_lineMultiset.mp hx
      obtain ⟨hxS₁, hxvert⟩ := mem_lineMultiset.mp hx1
      obtain ⟨c₁, rfl⟩ := Submodule.mem_span_singleton.mp hxvert
      obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp hx2
      have h0 : c₂ = 0 := by
        have := congrFun hc₂ 0
        simpa using this
      have hx0 : c₁ • (![0, 1] : Fin 2 → ZMod p) = 0 := by
        rw [← hc₂, h0, zero_smul]
      exact hS₁red.zero_notMem (hx0 ▸ hxS₁)
    rw [hzero, add_zero]
  have hinv : ∀ t : ZMod p, (lineMultiset V ![1, t]).card ≠ 0 →
      ∀ u : ZMod p, (lineMultiset (S₁ - V) ![1, u]).card ≤
        (lineMultiset (S₁ - V) ![1, t]).card + 1 := fun t ht u ↦ by
    rw [hslope_eq u, hslope_eq t]
    exact hinv₀ t ht u
  have hm := claim_m_bound hp7 hS₁red hS₁card hvert hVle hVcard hV0 hinv
  obtain ⟨w, _, hwS₁, hne⟩ := claim_nonzero_partial hS₁card hVle hVcard hV0 hm (p - 1) le_rfl
  let v : Fin (2 * (p - 1)) → (Fin 2 → ZMod p) := fun j ↦ w (Fin.cast (two_mul (p - 1)) j)
  have hv_sum_ne : (∑ I ∈ equipartitions p 2, ∏ i : Fin 2, ∏ j ∈ I i, v j i) ≠ 0 := by
    rw [equipartition_sum_two_eq_partial w]
    exact hne
  have hfull := subsumFinset_eq_univ_of_equipartition_sum_ne_zero v hv_sum_ne
  set Q := Finset.univ.val.map v
  have hQeq : Q = Finset.univ.val.map w := by
    let e' : Fin (2 * (p - 1)) ≃ Fin (p - 1 + (p - 1)) := finCongr (two_mul (p - 1))
    have : (Finset.univ : Finset (Fin (2 * (p - 1)))).map e'.toEmbedding = Finset.univ := by
      ext j; simp
    rw [← this, Finset.map_val, Multiset.map_map]
    rfl
  have hQle : Q ≤ S₁ := hQeq ▸ hwS₁
  have hQlt : Q.card < S₁.card := by
    have hQcard : Q.card = 2 * (p - 1) := by
      simp [Q]
    omega
  have hdiff_pos : 0 < (S₁ - Q).card := by
    rw [Multiset.card_sub hQle]
    omega
  obtain ⟨s, hs⟩ := Multiset.card_pos_iff_exists_mem.mp hdiff_pos
  have hsS₁ : s ∈ S₁ := Multiset.mem_of_le (Multiset.sub_le_self S₁ Q) hs
  have hQ_erase : Q ≤ S₁.erase s := by
    have h1 : Q + (s ::ₘ 0) ≤ S₁ := by
      have := add_le_add_left (Multiset.singleton_le.mpr hs) Q
      simpa [add_comm Q, Multiset.sub_add_cancel hQle] using this
    rw [add_comm, Multiset.cons_add, zero_add] at h1
    have h2 := Multiset.erase_le_erase s h1
    simpa using h2
  have hcard_lt := (isReduced_iff_card_subsumFinset.mp hS₁red) s hsS₁
  have huniv_le :
      (Finset.univ : Finset (Fin 2 → ZMod p)).card ≤ (S₁.erase s).subsumFinset.card := by
    rw [← hfull]
    exact Finset.card_le_card (Multiset.subsumFinset_mono hQ_erase)
  have hle_univ : S₁.subsumFinset.card ≤ (Finset.univ : Finset (Fin 2 → ZMod p)).card :=
    Finset.card_le_univ _
  omega

private lemma exists_le_card_eq {α : Type*} {T : Multiset α} {n : ℕ} (hn : n ≤ T.card) :
    ∃ S ≤ T, S.card = n := by
  induction T using Multiset.induction generalizing n with
  | empty =>
    have hn0 : n = 0 := by simpa using hn
    exact ⟨0, le_rfl, by simp [hn0]⟩
  | cons a T ih =>
    cases n with
    | zero => exact ⟨0, Multiset.zero_le _, rfl⟩
    | succ n =>
      rw [Multiset.card_cons] at hn
      obtain ⟨S, hST, hScard⟩ := ih (Nat.le_of_succ_le_succ hn)
      exact ⟨a ::ₘ S, Multiset.cons_le_cons a hST, by rw [Multiset.card_cons, hScard]⟩

/-- Integer form of the two-dimensional upper bound: for every prime `p ≥ 7`,
`2 * hp p 2 < 5 * (p - 1)`. -/
theorem two_mul_hp_two_lt {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    2 * hp p 2 < 5 * (p - 1) := by
  have hp_prime : p.Prime := Fact.out
  have hp_odd : p % 2 = 1 := hp_prime.eq_two_or_odd.resolve_left (by omega)
  set N := 5 * (p - 1) / 2
  have h2N : 2 * N = 5 * (p - 1) := by omega
  have hle : hp p 2 ≤ N - 1 := by
    refine hp_le_of_forall fun T hT ↦ ?_
    by_contra hgt
    have hNle : N ≤ T.card := by omega
    obtain ⟨S, hST, hScard⟩ := exists_le_card_eq hNle
    exact not_isReduced_of_two_mul_card_eq hp7 (by rw [hScard, h2N]) (hT.mono hST)
  omega

/-- For every prime `p ≥ 7`, $h_p(2) < \frac{5}{2}(p - 1)$. -/
theorem hp_two_dim_lt {p : ℕ} [Fact p.Prime] (hp7 : 7 ≤ p) :
    (hp p 2 : ℝ) < (5 / 2 : ℝ) * (p - 1 : ℝ) := by
  have hnat : 2 * hp p 2 < 5 * (p - 1) := two_mul_hp_two_lt hp7
  have hreal : ((2 * hp p 2 : ℕ) : ℝ) < ((5 * (p - 1) : ℕ) : ℝ) := Nat.cast_lt.mpr hnat
  have hp1 : 1 ≤ p := by omega
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hp1, Nat.cast_ofNat, Nat.cast_ofNat,
    Nat.cast_one] at hreal
  linarith

end TwoDimUpperBound

end

end Papers.arxiv_2306_09033
