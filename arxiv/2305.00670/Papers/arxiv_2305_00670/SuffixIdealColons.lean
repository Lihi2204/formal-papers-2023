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
public import Papers.arxiv_2305_00670.LinePathIdeal
public import Papers.arxiv_2305_00670.GammaAndSplitting
public import Papers.arxiv_2305_00670.BaseCaseAndPowerColon

/-!
# Monomial Colon Distributivity, Variable Renaming, and Suffix-Adjoined Path-Power Ideals

Formalizes the monomial-ideal colon distributivity, variable-renaming lemmas, and suffix-adjoined
path-power ideal colon decomposition from Section 3 of Jiawen Shan and Dancheng Lu, *Regularity of
powers of path ideals of line graphs* (`arXiv:2305.00670v3`,
`main.tex`; published version DOI `10.1080/00927872.2024.2367170`),
verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Monomial colon distributivity and injective variable renaming**: proves that dividing a binary
   join of monomial ideals by a single monic monomial distributes over `⊔`
   (`isMonomialIdeal_sup_colon_singleton_monomial`), shows that `Ideal.map (MvPolynomial.rename f)`
   preserves monomiality (`isMonomialIdeal_map_rename`), bounds its `monomialIdealSupport` inside
   `Set.range f` (`monomialIdealSupport_map_rename_subset`), and commutes with single-monomial
   colons when `f` is injective (`isMonomialIdeal_map_rename_colon_singleton_monomial`).
2. **Suffix-adjoined path-power ideals (`pathIdealAddSuffix`)**: proves monomiality and
   homogeneity (`isMonomialIdeal_pathIdealAddSuffix`,
   `isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix`), boundary evaluations
   (`pathIdealAddSuffix_of_gt`, `pathIdealAddSuffix_sub_add_one`, `pathIdealAddSuffix_zero`,
   `pathIdealAddSuffix_one_left`), the step recurrence (`pathIdealAddSuffix_eq_sup`), and the exact
   three-summand colon decomposition (`colon_pathIdealAddSuffix_succ`) over any commutative
   semiring.

## Main declarations

* `isMonomialIdeal_sup_colon_singleton_monomial`, `isMonomialIdeal_map_rename`,
  `monomialIdealSupport_map_rename_subset`, `isMonomialIdeal_map_rename_colon_singleton_monomial`:
  monomial colon distributivity over ideal joins and behaviour under `MvPolynomial.rename`.
* `isMonomialIdeal_pathIdealAddSuffix`, `isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix`,
  `pathIdealAddSuffix_of_gt`, `pathIdealAddSuffix_sub_add_one`, `pathIdealAddSuffix_zero`,
  `pathIdealAddSuffix_one_left`, `pathIdealAddSuffix_eq_sup`, `colon_pathIdealAddSuffix_succ`:
  suffix-adjoined path-power ideals and their three-summand colon decomposition.

## Source correspondence

Source file: `main.tex` (`arXiv:2305.00670`, Section 3):

* Line 317 (monomial colon distributivity for single-monomial divisors):
  `isMonomialIdeal_sup_colon_singleton_monomial`.
* Theorem `\label{main1}` (lines 319–340), including Equations `\label{A_j}` (lines 327–329),
  `\label{A_{n-t}}` (lines 331–333), and `(3.3)` (lines 335–340):
  `pathIdealAddSuffix_eq_sup`, `pathIdealAddSuffix_zero`, `colon_pathIdealAddSuffix_succ`.

## Formalization Notes

None in this module (the non-principal colon counterexample for line 317 appears in
`Papers.«arxiv-2305.00670».ErrataAndWitnesses`).
-/

@[expose] public section

open scoped BigOperators

namespace Papers.arxiv_2305_00670

attribute [local instance] TauCeti.mvPolynomialGradedAlgebra

/-! ### 1. Monomial colon distributivity and behaviour under variable renamings -/

section MonomialColonAndRename

variable {σ τ R : Type*} [CommSemiring R]

/-- Dividing a binary join `I ⊔ J` of monomial ideals by a single monic monomial `monomial γ 1`
distributes over `⊔`:
`(I ⊔ J).colon {monomial γ 1} = I.colon {monomial γ 1} ⊔ J.colon {monomial γ 1}`. -/
theorem isMonomialIdeal_sup_colon_singleton_monomial {I J : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (hJ : MvPolynomial.IsMonomialIdeal J) (γ : σ →₀ ℕ) :
    (I ⊔ J).colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R)) =
      I.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R)) ⊔
        J.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · ext x
    exact iff_of_true (Subsingleton.elim x 0 ▸ Ideal.zero_mem _)
      (Subsingleton.elim x 0 ▸ Ideal.zero_mem _)
  · have hupper : (MvPolynomial.monomialUpperSet (I ⊔ J) : Set (σ →₀ ℕ)) =
        (MvPolynomial.monomialUpperSet I : Set (σ →₀ ℕ)) ∪
          (MvPolynomial.monomialUpperSet J : Set (σ →₀ ℕ)) := by
      ext α
      exact hI.monomial_mem_sup_iff hJ
    rw [(hI.sup hJ).colon_singleton_monomial γ, hI.colon_singleton_monomial γ,
      hJ.colon_singleton_monomial γ, hupper, Set.image_union, Ideal.span_union]

private lemma map_rename_span_monomial_image (M : Set (σ →₀ ℕ)) (f : σ → τ) :
    Ideal.map (MvPolynomial.rename (R := R) f).toRingHom
        (Ideal.span ((fun α : σ →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) '' M)) =
      Ideal.span ((fun β : τ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
        (Finsupp.mapDomain f '' M)) := by
  rw [Ideal.map_span, Set.image_image, Set.image_image]
  congr 1
  ext p
  simp only [Set.mem_image, AlgHom.toRingHom_eq_coe, RingHom.coe_coe,
    MvPolynomial.rename_monomial]

/-- Extending a monomial ideal along any variable map `f : σ → τ` produces a monomial ideal. -/
theorem isMonomialIdeal_map_rename {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (f : σ → τ) :
    MvPolynomial.IsMonomialIdeal (Ideal.map (MvPolynomial.rename f).toRingHom I) := by
  obtain ⟨M, rfl⟩ := MvPolynomial.isMonomialIdeal_iff_exists_span.mp hI
  rw [map_rename_span_monomial_image]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- For any monomial ideal `I` and variable map `f : σ → τ`, the monomial support of
`Ideal.map (MvPolynomial.rename f).toRingHom I` is contained in `Set.range f`. -/
theorem monomialIdealSupport_map_rename_subset {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) (f : σ → τ) :
    monomialIdealSupport (Ideal.map (MvPolynomial.rename f).toRingHom I) ⊆ Set.range f := by
  obtain ⟨M, rfl⟩ := MvPolynomial.isMonomialIdeal_iff_exists_span.mp hI
  have hspan := map_rename_span_monomial_image (R := R) M f
  refine (monomialIdealSupport_span_monomial_subset hspan).trans fun w hw ↦ ?_
  simp only [Set.mem_iUnion, Set.mem_image, exists_prop] at hw
  obtain ⟨_, ⟨α, _, rfl⟩, hwα⟩ := hw
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hwα
  by_contra hnot
  exact hwα (Finsupp.mapDomain_of_notMem_range α w hnot)

/-- Extending a monomial ideal along an injective variable renaming `f : σ → τ` commutes with
dividing by a single monic monomial `monomial γ 1`. -/
theorem isMonomialIdeal_map_rename_colon_singleton_monomial {I : Ideal (MvPolynomial σ R)}
    (hI : MvPolynomial.IsMonomialIdeal I) {f : σ → τ} (hf : Function.Injective f) (γ : σ →₀ ℕ) :
    (Ideal.map (MvPolynomial.rename f).toRingHom I).colon
        ({MvPolynomial.rename f (MvPolynomial.monomial γ (1 : R))} : Set (MvPolynomial τ R)) =
      Ideal.map (MvPolynomial.rename f).toRingHom
        (I.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R))) := by
  refine le_antisymm (fun h hh ↦ ?_) (Ideal.map_le_iff_le_comap.mpr fun p hp ↦ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, MvPolynomial.rename_monomial] at hh
    have hmap : Ideal.map (MvPolynomial.rename f).toRingHom I =
        Ideal.span ((fun β : τ →₀ ℕ ↦ MvPolynomial.monomial β (1 : R)) ''
          (Finsupp.mapDomain f '' (MvPolynomial.monomialUpperSet I : Set (σ →₀ ℕ)))) := by
      conv_lhs => rw [hI.eq_span_monomial]
      exact map_rename_span_monomial_image _ f
    rw [hmap, MvPolynomial.mem_ideal_span_monomial_image] at hh
    rw [h.as_sum]
    refine Ideal.sum_mem _ fun δ hδ ↦ ?_
    have hcoeff : MvPolynomial.monomial δ (h.coeff δ) =
        MvPolynomial.C (h.coeff δ) * MvPolynomial.monomial δ (1 : R) := by
      rw [MvPolynomial.C_mul_monomial, mul_one]
    rw [hcoeff]
    refine Ideal.mul_mem_left _ _ ?_
    have hsupp : Finsupp.mapDomain f γ + δ ∈
        (MvPolynomial.monomial (Finsupp.mapDomain f γ) (1 : R) * h).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hδ
    obtain ⟨_, ⟨α, hα, rfl⟩, hle⟩ := hh _ hsupp
    let δ₀ : σ →₀ ℕ := Finsupp.comapDomain f δ hf.injOn
    have hα_le : α ≤ γ + δ₀ := fun i ↦ by
      have hi := hle (f i)
      simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective hf, δ₀,
        Finsupp.comapDomain_apply] at hi ⊢
      exact hi
    have hδ₀_col : MvPolynomial.monomial δ₀ (1 : R) ∈
        I.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R)) := by
      rw [Submodule.mem_colon_singleton, smul_eq_mul, MvPolynomial.monomial_mul_monomial, one_mul,
        add_comm]
      exact MvPolynomial.monomial_one_mem_of_le hα_le hα
    have hmap_mem : MvPolynomial.monomial (Finsupp.mapDomain f δ₀) (1 : R) ∈
        Ideal.map (MvPolynomial.rename f).toRingHom
          (I.colon ({MvPolynomial.monomial γ (1 : R)} : Set (MvPolynomial σ R))) := by
      rw [← MvPolynomial.rename_monomial]
      exact Ideal.mem_map_of_mem (MvPolynomial.rename f).toRingHom hδ₀_col
    have hdom : Finsupp.mapDomain f δ₀ ≤ δ := fun w ↦ by
      by_cases hw : w ∈ Set.range f
      · obtain ⟨i, rfl⟩ := hw
        simp [δ₀, Finsupp.mapDomain_apply_of_injective hf]
      · rw [Finsupp.mapDomain_of_notMem_range _ _ hw]
        exact Nat.zero_le _
    exact MvPolynomial.monomial_one_mem_of_le hdom hmap_mem
  · rw [Ideal.mem_comap, Submodule.mem_colon_singleton, smul_eq_mul, AlgHom.toRingHom_eq_coe,
      RingHom.coe_coe, ← map_mul]
    rw [Submodule.mem_colon_singleton, smul_eq_mul] at hp
    exact Ideal.mem_map_of_mem (MvPolynomial.rename f).toRingHom hp

end MonomialColonAndRename

/-! ### 2. Suffix-adjoined path-power ideals and their colon decomposition -/

section SuffixIdeals

private lemma suffixSpan_eq_span_monomial (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (m : ℕ) :
    Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {α : Fin n →₀ ℕ |
          ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ α = SimpleGraph.pathSegmentExp ht k}) := by
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_image]
  refine ⟨fun ⟨k, hk, hp⟩ ↦ ⟨SimpleGraph.pathSegmentExp ht k, ⟨k, hk, rfl⟩, ?_⟩,
    fun ⟨α, ⟨k, hk, hα⟩, hp⟩ ↦ ⟨k, hk, ?_⟩⟩
  · rw [hp, SimpleGraph.pathSegmentMonomial_eq_monomial]
  · rw [← hp, hα, SimpleGraph.pathSegmentMonomial_eq_monomial]

private lemma isMonomialIdeal_suffixSpan (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (m : ℕ) :
    MvPolynomial.IsMonomialIdeal
      (Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k}) := by
  rw [suffixSpan_eq_span_monomial]
  exact MvPolynomial.isMonomialIdeal_span_monomial_image _

/-- Every suffix-adjoined path-power ideal `pathIdealAddSuffix R ht s m` is a monomial ideal. -/
theorem isMonomialIdeal_pathIdealAddSuffix (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (s m : ℕ) : MvPolynomial.IsMonomialIdeal (pathIdealAddSuffix R ht s m) :=
  ((SimpleGraph.isMonomialIdeal_pathIdeal R (SimpleGraph.pathGraph n) t).pow s).sup
    (isMonomialIdeal_suffixSpan R ht m)

/-- Every suffix-adjoined path-power ideal `pathIdealAddSuffix K ht s m` is homogeneous with
respect to `TauCeti.mvPolynomialGrade (Fin n) K`. -/
theorem isHomogeneous_mvPolynomialGrade_pathIdealAddSuffix (K : Type*) [CommRing K] {n t : ℕ}
    (ht : t ≤ n) (s m : ℕ) :
    (pathIdealAddSuffix K ht s m).IsHomogeneous (TauCeti.mvPolynomialGrade (Fin n) K) :=
  TauCeti.isHomogeneous_ideal_of_isMonomialIdeal (Fin n) K
    (isMonomialIdeal_pathIdealAddSuffix K ht s m)

/-- When `n - t < m`, the adjoined suffix generator set is empty, so
`pathIdealAddSuffix R ht s m = (SimpleGraph.pathGraph n).pathIdeal R t ^ s`. -/
theorem pathIdealAddSuffix_of_gt (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n) (s : ℕ)
    {m : ℕ} (hm : n - t < m) :
    pathIdealAddSuffix R ht s m = (SimpleGraph.pathGraph n).pathIdeal R t ^ s := by
  rw [pathIdealAddSuffix_def]
  have hemp : {p : MvPolynomial (Fin n) R |
      ∃ k : Fin (n - t + 1), m ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} = ∅ := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
    intro k hk _
    omega
  rw [hemp, Ideal.span_empty, sup_bot_eq]

/-- At `m = n - t + 1`, `pathIdealAddSuffix R ht s (n - t + 1)` equals
`(SimpleGraph.pathGraph n).pathIdeal R t ^ s`. -/
@[simp, grind =]
theorem pathIdealAddSuffix_sub_add_one (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n)
    (s : ℕ) :
    pathIdealAddSuffix R ht s (n - t + 1) = (SimpleGraph.pathGraph n).pathIdeal R t ^ s :=
  pathIdealAddSuffix_of_gt R ht s (Nat.lt_succ_self (n - t))

/-- At `m = 0` with `1 ≤ t` and `1 ≤ s`, adjoining all path-segment generators absorbs
`(SimpleGraph.pathGraph n).pathIdeal R t ^ s` and recovers
`(SimpleGraph.pathGraph n).pathIdeal R t`. -/
theorem pathIdealAddSuffix_zero (R : Type*) [CommSemiring R] {n t s : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (hs : 1 ≤ s) :
    pathIdealAddSuffix R ht s 0 = (SimpleGraph.pathGraph n).pathIdeal R t := by
  rw [pathIdealAddSuffix_def]
  have hspan : Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), 0 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} =
      (SimpleGraph.pathGraph n).pathIdeal R t := by
    rw [SimpleGraph.pathIdeal_pathGraph_eq_span R ht1 ht]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Nat.zero_le, true_and, Set.mem_range]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩, fun ⟨k, hk⟩ ↦ ⟨k, hk.symm⟩⟩
  rw [hspan, sup_eq_right]
  exact Ideal.pow_le_self (by omega)

/-- At `s = 1` with `1 ≤ t`, `pathIdealAddSuffix R ht 1 m` equals
`(SimpleGraph.pathGraph n).pathIdeal R t` for every cutoff `m : ℕ`. -/
theorem pathIdealAddSuffix_one_left (R : Type*) [CommSemiring R] {n t : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (m : ℕ) :
    pathIdealAddSuffix R ht 1 m = (SimpleGraph.pathGraph n).pathIdeal R t := by
  rw [pathIdealAddSuffix_def, pow_one, sup_eq_left, Ideal.span_le]
  rintro _ ⟨k, _, rfl⟩
  exact SimpleGraph.pathSegmentMonomial_mem_pathIdeal R ht1 ht k

/-- Step recurrence for `pathIdealAddSuffix`: for `m < n - t + 1`, adjoining all generators from
`m` onward equals adjoining `SimpleGraph.pathSegmentMonomial R ht ⟨m, hm⟩` to
`pathIdealAddSuffix R ht s (m + 1)`. -/
theorem pathIdealAddSuffix_eq_sup (R : Type*) [CommSemiring R] {n t : ℕ} (ht : t ≤ n) (s : ℕ)
    {m : ℕ} (hm : m < n - t + 1) :
    pathIdealAddSuffix R ht s m =
      pathIdealAddSuffix R ht s (m + 1) ⊔
        Ideal.span {SimpleGraph.pathSegmentMonomial R ht ⟨m, hm⟩} := by
  rw [pathIdealAddSuffix_def, pathIdealAddSuffix_def, sup_assoc, ← Ideal.span_union]
  congr 2
  ext p
  simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_singleton_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨k, hk, rfl⟩
    rcases eq_or_lt_of_le hk with hkeq | hklt
    · exact Or.inr (congrArg (SimpleGraph.pathSegmentMonomial R ht) (Fin.ext hkeq.symm))
    · exact Or.inl ⟨k, hklt, rfl⟩
  · rintro (⟨k, hk, rfl⟩ | rfl)
    · exact ⟨k, by omega, rfl⟩
    · exact ⟨⟨m, hm⟩, le_rfl, rfl⟩

private lemma prod_pow_mem_pow {V R : Type*} [CommSemiring R] {ι : Type*} (S : Finset ι)
    {I : Ideal (MvPolynomial V R)} (g : ι → MvPolynomial V R) (b : ι → ℕ)
    (hg : ∀ i ∈ S, g i ∈ I) :
    (∏ i ∈ S, g i ^ b i) ∈ I ^ (∑ i ∈ S, b i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [Ideal.one_eq_top]
  | insert a S ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha, pow_add]
      exact Ideal.mul_mem_mul (Ideal.pow_mem_pow (hg a (Finset.mem_insert_self a S)) (b a))
        (ih fun i hi ↦ hg i (Finset.mem_insert_of_mem hi))

private lemma pathIdealAddSuffix_succ_eq_prefix_pow_sup (R : Type*) [CommSemiring R] {n t m : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (s : ℕ) (hm : m < n - t) :
    let fPre : Fin (m + t) → Fin n := fun i ↦ ⟨i.1, by omega⟩
    pathIdealAddSuffix R ht s (m + 1) =
      Ideal.map (MvPolynomial.rename fPre).toRingHom
          ((SimpleGraph.pathGraph (m + t)).pathIdeal R t) ^ s ⊔
        Ideal.span {p : MvPolynomial (Fin n) R |
          ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} := by
  intro fPre
  let P : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.map (MvPolynomial.rename fPre).toRingHom ((SimpleGraph.pathGraph (m + t)).pathIdeal R t)
  let S : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span {p : MvPolynomial (Fin n) R |
      ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k}
  have hP_span : P = Ideal.span (Set.range fun j : Fin (m + 1) ↦
      SimpleGraph.pathSegmentMonomial R ht ⟨j.1, by omega⟩) := by
    have hshift := map_rename_pathIdeal_pathGraph_shift R (a := 0) (m := m + t) (n := n)
      ht1 (by omega : t ≤ m + t) (by omega)
    have hf_eq : (fun i : Fin (m + t) ↦ (⟨0 + i.1, by omega⟩ : Fin n)) = fPre :=
      funext fun i ↦ Fin.ext (Nat.zero_add i.1)
    rw [hf_eq] at hshift
    dsimp only [P]
    rw [hshift]
    congr 1
    ext p
    simp only [Set.mem_range, Nat.zero_add]
    exact ⟨fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, hj⟩, fun ⟨j, hj⟩ ↦ ⟨⟨j.1, by omega⟩, hj⟩⟩
  have hP_le : P ≤ (SimpleGraph.pathGraph n).pathIdeal R t := by
    rw [hP_span, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact SimpleGraph.pathSegmentMonomial_mem_pathIdeal R ht1 ht _
  rw [pathIdealAddSuffix_def]
  refine le_antisymm (sup_le ?_ le_sup_right)
    (sup_le ((Ideal.pow_right_mono hP_le s).trans le_sup_left) le_sup_right)
  rw [pathIdeal_pathGraph_pow_eq_span_prod R ht1 ht s, Ideal.span_le]
  rintro _ ⟨a, ha, rfl⟩
  rw [Finset.mem_coe, Finset.CountingToolbox.mem_weakCompositions] at ha
  by_cases hex : ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ 1 ≤ a k
  · obtain ⟨k, hk_ge, hak⟩ := hex
    apply Ideal.mem_sup_right
    have huk_S : SimpleGraph.pathSegmentMonomial R ht k ∈ S := Ideal.subset_span ⟨k, hk_ge, rfl⟩
    have hdvd_pow : SimpleGraph.pathSegmentMonomial R ht k ∣
        SimpleGraph.pathSegmentMonomial R ht k ^ a k := by
      obtain ⟨c, hc⟩ := Nat.exists_eq_add_of_le' hak
      rw [hc, pow_succ]
      exact dvd_mul_left _ _
    obtain ⟨q, hq⟩ := dvd_trans hdvd_pow
      (Finset.dvd_prod_of_mem
        (fun i : Fin (n - t + 1) ↦ SimpleGraph.pathSegmentMonomial R ht i ^ a i)
        (Finset.mem_univ k))
    dsimp only
    rw [hq]
    exact Ideal.mul_mem_right q S huk_S
  · push Not at hex
    apply Ideal.mem_sup_left
    let subFinset : Finset (Fin (n - t + 1)) := Finset.univ.filter fun k ↦ k.1 ≤ m
    have hprod_eq : (∏ i : Fin (n - t + 1), SimpleGraph.pathSegmentMonomial R ht i ^ a i) =
        ∏ i ∈ subFinset, SimpleGraph.pathSegmentMonomial R ht i ^ a i := by
      symm
      refine Finset.prod_subset (Finset.filter_subset _ _) fun k _ hknot ↦ ?_
      simp only [subFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hknot
      have hak0 : a k = 0 := by
        have hgt : m + 1 ≤ k.1 := by omega
        have hlt1 : a k < 1 := hex k hgt
        omega
      rw [hak0, pow_zero]
    have hsum_eq : (∑ i ∈ subFinset, a i) = s := by
      rw [← ha]
      refine Finset.sum_subset (Finset.filter_subset _ _) fun k _ hknot ↦ ?_
      simp only [subFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hknot
      have hgt : m + 1 ≤ k.1 := by omega
      have hlt1 : a k < 1 := hex k hgt
      omega
    dsimp only
    rw [hprod_eq, ← hsum_eq]
    refine prod_pow_mem_pow subFinset (fun i ↦ SimpleGraph.pathSegmentMonomial R ht i) a
      fun i hi ↦ ?_
    simp only [subFinset, Finset.mem_filter, Finset.mem_univ, true_and] at hi
    change SimpleGraph.pathSegmentMonomial R ht i ∈ P
    rw [hP_span]
    exact Ideal.subset_span ⟨⟨i.1, by omega⟩, rfl⟩

private lemma colon_suffixSpan_succ (R : Type*) [CommSemiring R] {n t m : ℕ} (ht1 : 1 ≤ t)
    (ht : t ≤ n) (hm : m < n - t) :
    (Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k}).colon
      {SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩} =
    Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), m + t + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} ⊔
      Ideal.span {MvPolynomial.X ⟨m + t, by omega⟩} := by
  let γm : Fin n →₀ ℕ := SimpleGraph.pathSegmentExp ht ⟨m, by omega⟩
  let vm : Fin n := ⟨m + t, by omega⟩
  have hum : SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩ = MvPolynomial.monomial γm 1 :=
    SimpleGraph.pathSegmentMonomial_eq_monomial R ht _
  have hX_span : Ideal.span {(MvPolynomial.X vm : MvPolynomial (Fin n) R)} =
      Ideal.span ((fun α : Fin n →₀ ℕ ↦ MvPolynomial.monomial α (1 : R)) ''
        {Finsupp.single vm 1}) := by
    congr 1
    simp [MvPolynomial.X]
  refine le_antisymm (fun f hf ↦ ?_) (sup_le ?_ ?_)
  · rw [Submodule.mem_colon_singleton, smul_eq_mul, mul_comm, hum,
      suffixSpan_eq_span_monomial, MvPolynomial.mem_ideal_span_monomial_image] at hf
    rw [suffixSpan_eq_span_monomial, hX_span, ← Ideal.span_union, ← Set.image_union,
      MvPolynomial.mem_ideal_span_monomial_image]
    intro β hβ
    have hsupp : γm + β ∈ (MvPolynomial.monomial γm (1 : R) * f).support := by
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_monomial_mul, one_mul]
      exact MvPolynomial.mem_support_iff.mp hβ
    obtain ⟨_, ⟨k, hk_ge, rfl⟩, hle⟩ := hf (γm + β) hsupp
    by_cases hk_far : m + t + 1 ≤ k.1
    · refine ⟨SimpleGraph.pathSegmentExp ht k, Or.inl ⟨k, hk_far, rfl⟩, fun w ↦ ?_⟩
      have hw := hle w
      simp only [Finsupp.add_apply, SimpleGraph.pathSegmentExp_apply, γm] at hw ⊢
      split_ifs at hw ⊢ with h1 h2 <;> omega
    · refine ⟨Finsupp.single vm 1, Or.inr rfl, Finsupp.single_le_iff.mpr ?_⟩
      have hvm := hle vm
      simp only [Finsupp.add_apply, SimpleGraph.pathSegmentExp_apply, γm] at hvm
      have h1 : k.1 ≤ vm.1 ∧ vm.1 < k.1 + t := by dsimp [vm]; omega
      have h2 : ¬ (m ≤ vm.1 ∧ vm.1 < m + t) := by dsimp [vm]; omega
      simp only [h1, h2, ↓reduceIte, zero_add] at hvm
      exact hvm
  · rw [Ideal.span_le]
    rintro _ ⟨k, hk, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_colon_singleton, smul_eq_mul]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨k, by omega, rfl⟩)
  · rw [Ideal.span_singleton_le_iff_mem, Submodule.mem_colon_singleton, smul_eq_mul, hum,
      MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
    have hmem_next : MvPolynomial.monomial (SimpleGraph.pathSegmentExp ht ⟨m + 1, by omega⟩)
          (1 : R) ∈
        Ideal.span {p : MvPolynomial (Fin n) R |
          ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} := by
      rw [← SimpleGraph.pathSegmentMonomial_eq_monomial]
      exact Ideal.subset_span ⟨⟨m + 1, by omega⟩, le_rfl, rfl⟩
    refine MvPolynomial.monomial_one_mem_of_le (fun w ↦ ?_) hmem_next
    by_cases hwm : (⟨m + t, by omega⟩ : Fin n) = w
    · have hw_val : w.1 = m + t := (congrArg Fin.val hwm).symm
      simp only [Finsupp.add_apply, Finsupp.single_apply, SimpleGraph.pathSegmentExp_apply, γm,
        hwm, ↓reduceIte]
      split_ifs <;> omega
    · have hw_val : w.1 ≠ m + t := fun h ↦ hwm (Fin.ext h.symm)
      simp only [Finsupp.add_apply, Finsupp.single_apply, SimpleGraph.pathSegmentExp_apply, γm,
        hwm, ↓reduceIte]
      split_ifs <;> omega

private lemma suffixSpan_eq_map_rename_shift (R : Type*) [CommSemiring R] {n t a : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (ha : a ≤ n) :
    Ideal.span {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), a ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} =
      Ideal.map (MvPolynomial.rename
          (fun j : Fin (n - a) ↦ (⟨a + j.1, by omega⟩ : Fin n))).toRingHom
        ((SimpleGraph.pathGraph (n - a)).pathIdeal R t) := by
  by_cases hsub : t ≤ n - a
  · rw [map_rename_pathIdeal_pathGraph_shift R (a := a) (m := n - a) (n := n) ht1 hsub (by omega)]
    congr 1
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_range]
    refine ⟨?_, fun ⟨j, hj⟩ ↦ ⟨⟨a + j.1, by omega⟩, by dsimp; omega, hj.symm⟩⟩
    rintro ⟨k, hk, rfl⟩
    exact ⟨⟨k.1 - a, by omega⟩,
      congrArg (SimpleGraph.pathSegmentMonomial R ht) (Fin.ext (by dsimp; omega))⟩
  · rw [SimpleGraph.pathIdeal_pathGraph_eq_bot_of_lt R (Nat.lt_of_not_ge hsub), Ideal.map_bot]
    have hemp : {p : MvPolynomial (Fin n) R |
        ∃ k : Fin (n - t + 1), a ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k} = ∅ := by
      ext p
      simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_exists, not_and]
      intro k hk _
      omega
    rw [hemp, Ideal.span_empty]

/-- **Three-summand colon decomposition for suffix-adjoined path-power ideals**: over any
commutative semiring `R`, for `1 ≤ t ≤ n`, `1 ≤ s`, and `m < n - t`, dividing
`pathIdealAddSuffix R ht s (m + 1)` by `SimpleGraph.pathSegmentMonomial R ht ⟨m, _⟩` decomposes
as the join of the embedded `(m + t)`-vertex path ideal power `I_t(L_{m + t})^{s - 1}`, the
shifted `(n - (m + t + 1))`-vertex path ideal `I_t(L_{n - (m + t + 1)})`, and the single
variable ideal `(X (m + t))`. -/
theorem colon_pathIdealAddSuffix_succ (R : Type*) [CommSemiring R] {n t s m : ℕ}
    (ht1 : 1 ≤ t) (ht : t ≤ n) (hs : 1 ≤ s) (hm : m < n - t) :
    (pathIdealAddSuffix R ht s (m + 1)).colon
        {SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩} =
      Ideal.map (MvPolynomial.rename (fun i : Fin (m + t) ↦ (⟨i.1, by omega⟩ : Fin n))).toRingHom
          ((SimpleGraph.pathGraph (m + t)).pathIdeal R t) ^ (s - 1) ⊔
        Ideal.map (MvPolynomial.rename
            (fun j : Fin (n - (m + t + 1)) ↦ (⟨m + t + 1 + j.1, by omega⟩ : Fin n))).toRingHom
          ((SimpleGraph.pathGraph (n - (m + t + 1))).pathIdeal R t) ⊔
        Ideal.span {MvPolynomial.X ⟨m + t, by omega⟩} := by
  let fPre : Fin (m + t) → Fin n := fun i ↦ ⟨i.1, by omega⟩
  have hfPre : Function.Injective fPre := fun a b hab ↦
    Fin.ext (by simpa [fPre] using congrArg Fin.val hab)
  let P : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.map (MvPolynomial.rename fPre).toRingHom ((SimpleGraph.pathGraph (m + t)).pathIdeal R t)
  let S : Ideal (MvPolynomial (Fin n) R) :=
    Ideal.span {p : MvPolynomial (Fin n) R |
      ∃ k : Fin (n - t + 1), m + 1 ≤ k.1 ∧ p = SimpleGraph.pathSegmentMonomial R ht k}
  have hP_mon : MvPolynomial.IsMonomialIdeal (P ^ s) :=
    (isMonomialIdeal_map_rename
      (SimpleGraph.isMonomialIdeal_pathIdeal R (SimpleGraph.pathGraph (m + t)) t) fPre).pow s
  have hS_mon : MvPolynomial.IsMonomialIdeal S := isMonomialIdeal_suffixSpan R ht (m + 1)
  have hum_eq : SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩ =
      MvPolynomial.monomial (SimpleGraph.pathSegmentExp ht ⟨m, by omega⟩) 1 :=
    SimpleGraph.pathSegmentMonomial_eq_monomial R ht _
  rw [pathIdealAddSuffix_succ_eq_prefix_pow_sup R ht1 ht s hm]
  change (P ^ s ⊔ S).colon {SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩} = _
  rw [hum_eq, isMonomialIdeal_sup_colon_singleton_monomial hP_mon hS_mon, ← hum_eq]
  have hren_u : SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩ =
      MvPolynomial.rename fPre
        (MvPolynomial.monomial
          (SimpleGraph.pathSegmentExp (by omega : t ≤ m + t) ⟨(m + t) - t, Nat.lt_succ_self _⟩)
          (1 : R)) := by
    rw [← SimpleGraph.pathSegmentMonomial_eq_monomial R (by omega : t ≤ m + t),
      SimpleGraph.pathSegmentMonomial_def, SimpleGraph.pathSegmentMonomial_def, map_prod]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [MvPolynomial.rename_X]
    exact congrArg MvPolynomial.X (Fin.ext (by dsimp [fPre]; omega))
  have hP_col : (P ^ s).colon {SimpleGraph.pathSegmentMonomial R ht ⟨m, by omega⟩} =
      P ^ (s - 1) := by
    have hPm := (SimpleGraph.isMonomialIdeal_pathIdeal R (SimpleGraph.pathGraph (m + t)) t).pow s
    dsimp only [P]
    rw [← Ideal.map_pow, hren_u, isMonomialIdeal_map_rename_colon_singleton_monomial hPm hfPre,
      ← SimpleGraph.pathSegmentMonomial_eq_monomial R (by omega : t ≤ m + t),
      colon_pow_pathIdeal_pathGraph_last R ht1 (by omega : t ≤ m + t) hs, Ideal.map_pow]
  rw [hP_col, colon_suffixSpan_succ R ht1 ht hm,
    suffixSpan_eq_map_rename_shift R ht1 ht (a := m + t + 1) (by omega), sup_assoc]

end SuffixIdeals

end Papers.arxiv_2305_00670

end
