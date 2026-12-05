module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Élisabeth Remy, Paul Ruet, "From
   multivalued to Boolean functions: preservation of soft nested canalization",
   arXiv:2305.13766, https://arxiv.org/abs/2305.13766, DOI:
   https://doi.org/10.1016/j.tcs.2023.114277. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13766.CanalizingBoolean
public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import PaperLib.Combinatorics.BooleanFunction.VanHam
public import Papers.arxiv_2305_13766.Canalization
public import Papers.arxiv_2305_13766.HierarchyExamples

import Mathlib.Tactic

/-!
# Van Ham Booleanization and Preservation of Soft Nested Canalization (`arXiv:2305.13766`, Sec. 3)

Formalizes Section 3 of Élisabeth Remy and Paul Ruet, *From multivalued to Boolean functions:
preservation of soft nested canalization* (`arXiv:2305.13766`):

- **Section 3.1**: Van Ham thermometer injectivity, $\ell^1$-to-Hamming
  isometry, unit-step neighbor preservation, Boolean specialization, exact characterization
  `admissibleSet k = Set.univ ↔ ∀ i, k i ≤ 2` / `range_vanHamMap_eq_univ_iff`, and asynchronous
  state-transition digraph isomorphisms `vanHamDigraphIso` and `vanHamDigraphLooplessIso`.
- **Sections 3.2–3.3**: separation between modified and
  strict Boolean nested canalization (`boolean_modified_vs_strict_nc_separation`).
- **Section 3.4**: preservation of soft nested canalization (and multivalued NC)
  under Van Ham Booleanization (`isPartialNestedCanalizing_comp_vanHamInv_of_snc`,
  `isPartialNestedCanalizing_booleanizeFun_of_snc`,
  `isPartialNestedCanalizingNet_booleanizeNet_of_snc`, `th_nc`, `th_nc_vec`,
  `th_nc_of_multivaluedNC`, `th_nc_zmod`).
- **Section 3.5**: `wncCounterexample_bool0_isPartialNC`,
  `wncCounterexample_bool1_not_isPartialNC`, and `wncCounterexampleNet_not_boolNC` showing that
  Theorem `\label{th:nc}` does not extend to WNC networks.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{sec:reduc}` (lines 273–317): `vanHam_injective`, `vanHam_isometry`,
  `vanHam_preserves_neighbors`, `vanHam_boolean_specialization`, `admissibleSet_eq_univ_iff`,
  `range_vanHamMap_eq_univ_iff`, `vanHamDigraphIso`, `vanHamDigraphIso_adj_iff`,
  `vanHamDigraphLooplessIso`, `vanHamDigraphLooplessIso_adj_iff`.
- `\label{eq:nc}` & `\label{sec:subdomains}` (lines 319–343):
  `boolean_modified_vs_strict_nc_separation`.
- `\label{sec:boolcanal}` / `\label{th:nc}` (lines 344–451):
  `isPartialNestedCanalizing_comp_vanHamInv_of_snc`,
  `isPartialNestedCanalizing_booleanizeFun_of_snc`,
  `isPartialNestedCanalizing_booleanizeFunVec_of_snc`,
  `isPartialNestedCanalizingNet_booleanizeNet_of_snc`,
  `isPartialNestedCanalizingNet_booleanizeNetVec_of_snc`,
  `isPartialNestedCanalizingNet_booleanizeNet_of_isMixedNC`,
  `isPartialNestedCanalizingNet_booleanizeNetVec_of_isMixedNC`,
  `isPartialNestedCanalizingNet_booleanizeNet_of_isMultivaluedNC`,
  `isPartialNestedCanalizingNet_booleanizeNetVec_of_isMultivaluedNC`, `th_nc`, `th_nc_vec`,
  `th_nc_of_multivaluedNC`, `th_nc_zmod`.
- `\label{contrex}` (lines 453–488): `not_isPartialNestedCanalizing_booleanize_wncCounterexample`,
  `not_isPartialNestedCanalizing_booleanizeVec_wncCounterexample`, `wncCounterexampleNet`,
  `isWeaklyNestedCanalizingNet_wncCounterexampleNet`,
  `not_isPartialNestedCanalizingNet_booleanize_wncCounterexampleNet`,
  `not_isPartialNestedCanalizingNet_booleanizeVec_wncCounterexampleNet`,
  `wncCounterexample_bool0_isPartialNC`, `wncCounterexample_bool1_not_isPartialNC`,
  `wncCounterexampleNet_not_boolNC`.

## Formalization Notes

1. Section 3.1 (line 301 of `main.tex`, `arXiv:2305.13766`): the paper writes that $\beta(\Omega)$
   is a strict subset of $\{0, 1\}^K$ unless $k_i = 2$ for all $i$. Under the standing assumption
   $k_i > 0$ permitting $k_i = 1$, equality $\beta(\Omega) = \{0, 1\}^K$ holds if and only if
   $k_i \le 2$ for every coordinate $i$ (`range_vanHamMap_eq_univ_iff`).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction PaperLib.MultivaluedFunction

/-! ### Section 3.1–3.3: Van Ham Properties and Boolean Modified vs. Strict NC -/

section VanHamProperties

/-- The Van Ham thermometer map `vanHamMap k` is injective. -/
theorem vanHam_injective {n : ℕ} (k : Fin n → ℕ) :
    Function.Injective (vanHamMap k) :=
  vanHamMap_injective k

/-- The Van Ham map is an exact isometry from discrete $\ell^1$ distance to Hamming distance. -/
theorem vanHam_isometry {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    hammingDist (vanHamMap k x) (vanHamMap k x') = l1Dist x x' :=
  hammingDist_vanHamMap x x'

/-- Two multivalued states are unit-step $\ell^1$-neighbors if and only if their Van Ham images
are Hamming-distance-$1$ neighbors. -/
theorem vanHam_preserves_neighbors {n : ℕ} {k : Fin n → ℕ} (x x' : (i : Fin n) → Fin (k i)) :
    l1Dist x x' = 1 ↔ hammingDist (vanHamMap k x) (vanHamMap k x') = 1 :=
  l1Dist_eq_one_iff_hammingDist_vanHamMap_eq_one x x'

/-- Boolean specialization ($k_i = 2$ for all $i$): the admissible set is `Set.univ` and
`booleanizeNet` recovers the original Boolean network. -/
theorem vanHam_boolean_specialization (n : ℕ) :
    admissibleSet (fun _ ↦ 2 : Fin n → ℕ) = Set.univ ∧
      ∀ (F : (Fin n → Fin 2) → (Fin n → Fin 2))
        (y : admissibleSet (fun _ ↦ 2 : Fin n → ℕ))
        (ia : VanHamIndex (fun _ ↦ 2 : Fin n → ℕ)),
        (booleanizeNet (fun _ ↦ Nat.zero_lt_two) F y).1 ia =
          decide (F (fun j ↦ if y.1 ⟨j, ⟨0, Nat.zero_lt_one⟩⟩ then 1 else 0) ia.1 = 1) :=
  ⟨admissibleSet_two_eq_univ n, fun F y ia ↦ booleanizeNet_two_eq F y ia⟩

/-- Under $k_i > 0$ for all $i$, the Van Ham admissible locus equals the entire hypercube if and
only if $k_i \le 2$ (that is, $k_i \in \{1, 2\}$) for every coordinate $i$. -/
theorem admissibleSet_eq_univ_iff {n : ℕ} (k : Fin n → ℕ) :
    admissibleSet k = Set.univ ↔ ∀ i, k i ≤ 2 := by
  constructor
  · intro huniv i
    by_contra hgt
    have hk3 : 3 ≤ k i := by omega
    let a₀ : Fin (k i - 1) := ⟨0, by omega⟩
    let b₀ : Fin (k i - 1) := ⟨1, by omega⟩
    let y : VanHamIndex k → Bool := fun p ↦ decide (p = ⟨i, b₀⟩)
    have hy : y ∈ admissibleSet k := huniv.symm ▸ Set.mem_univ y
    rw [mem_admissibleSet_iff, isAdmissible_iff] at hy
    have htrue : y ⟨i, a₀⟩ = true :=
      hy i a₀ b₀ (Fin.le_def.mpr (by dsimp [a₀, b₀]; omega)) (by simp [y])
    simp only [y, decide_eq_true_eq, Sigma.mk.inj_iff, heq_eq_eq, true_and] at htrue
    have hval : a₀.1 = b₀.1 := congrArg Fin.val htrue
    dsimp [a₀, b₀] at hval
    omega
  · intro hk
    ext y
    simp only [mem_admissibleSet_iff, isAdmissible_iff, Set.mem_univ, iff_true]
    intro i a b _ hb
    have hki := hk i
    have ha0 : a.1 = 0 := by have := a.2; omega
    have hb0 : b.1 = 0 := by have := b.2; omega
    have heq : a = b := Fin.ext (ha0.trans hb0.symm)
    rwa [heq]

/-- Under $k_i > 0$ for all $i$, the image `Set.range (vanHamMap k)` covers the full Boolean
hypercube if and only if $k_i \le 2$ (that is, $k_i \in \{1, 2\}$) for every coordinate $i$. -/
theorem range_vanHamMap_eq_univ_iff {n : ℕ} (k : Fin n → ℕ) (hk : ∀ i, 0 < k i) :
    Set.range (vanHamMap k) = Set.univ ↔ ∀ i, k i ≤ 2 := by
  rw [range_vanHamMap k hk, admissibleSet_eq_univ_iff]

/-- Isomorphism between the asynchronous state-transition digraph of `F` and that of its Van Ham
Booleanization `booleanizeNet hk F`. -/
def vanHamDigraphIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMV F).Iso (asyncDigraphBool (booleanizeNet hk F)) :=
  asyncDigraphIso hk F

/-- Asynchronous state-transition adjacency equivalence induced by `vanHamDigraphIso`. -/
theorem vanHamDigraphIso_adj_iff {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x x' : (i : Fin n) → Fin (k i)) :
    (asyncDigraphMV F).Adj x x' ↔
      (asyncDigraphBool (booleanizeNet hk F)).Adj
        (vanHamDigraphIso hk F x) (vanHamDigraphIso hk F x') :=
  (vanHamDigraphIso hk F).map_rel_iff.symm

/-- Loopless asynchronous state-transition digraph isomorphism under Van Ham Booleanization. -/
def vanHamDigraphLooplessIso {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))) :
    (asyncDigraphMVLoopless F).Iso (asyncDigraphBoolLoopless (booleanizeNet hk F)) :=
  asyncDigraphLooplessIso hk F

/-- Loopless asynchronous state-transition adjacency equivalence induced by
`vanHamDigraphLooplessIso`. -/
theorem vanHamDigraphLooplessIso_adj_iff {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    (F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i)))
    (x x' : (i : Fin n) → Fin (k i)) :
    (asyncDigraphMVLoopless F).Adj x x' ↔
      (asyncDigraphBoolLoopless (booleanizeNet hk F)).Adj
        (vanHamDigraphLooplessIso hk F x) (vanHamDigraphLooplessIso hk F x') :=
  (vanHamDigraphLooplessIso hk F).map_rel_iff.symm

/-- Separation between modified Boolean nested canalization (which omits the complementary-output
requirement on the final uncanalized state) and strict Boolean nested canalization on nonempty
domains: every constant Boolean function is modified NC but not strict NC. -/
theorem boolean_modified_vs_strict_nc_separation {ι : Type*} [Fintype ι] [Nonempty ι] (c : Bool) :
    BooleanFunction.IsNestedCanalizing (fun _ ↦ c : (ι → Bool) → Bool) ∧
      ¬ BooleanFunction.IsStrictNestedCanalizing (fun _ ↦ c : (ι → Bool) → Bool) :=
  ⟨BooleanFunction.isNestedCanalizing_const c, BooleanFunction.not_isStrictNestedCanalizing_const c⟩

end VanHamProperties

/-! ### Section 3.4: Preservation of Soft Nested Canalization -/

section SNCPreservation

private def IsIntInterval (s : Finset ℤ) : Prop :=
  s.Nonempty ∧ ∀ x y z : ℤ, x ∈ s → z ∈ s → x ≤ y → y ≤ z → y ∈ s

private lemma isIntInterval_intRange {k : ℕ} (hk : 0 < k) : IsIntInterval (intRange k) := by
  refine ⟨intRange_nonempty hk, fun x y z hx hz hxy hyz ↦ ?_⟩
  rw [mem_intRange_iff] at hx hz ⊢; omega

private lemma isIntInterval_erase_ext {s : Finset ℤ} (hs : IsIntInterval s) {a : ℤ}
    (h2 : 2 ≤ s.card) (hext : a = s.min' hs.1 ∨ a = s.max' hs.1) :
    IsIntInterval (s.erase a) := by
  have ha_mem : a ∈ s := hext.elim (fun h ↦ h ▸ Finset.min'_mem _ hs.1)
    (fun h ↦ h ▸ Finset.max'_mem _ hs.1)
  have hne : (s.erase a).Nonempty := by
    rw [← Finset.card_pos, Finset.card_erase_of_mem ha_mem]; omega
  refine ⟨hne, fun x y z hx hz hxy hyz ↦ ?_⟩
  rw [Finset.mem_erase] at hx hz ⊢
  refine ⟨fun hya ↦ ?_, hs.2 x y z hx.2 hz.2 hxy hyz⟩
  subst hya; rcases hext with hmin | hmax
  · have hle : y ≤ x := hmin ▸ Finset.min'_le _ _ hx.2; exact hx.1 (le_antisymm hxy hle)
  · have hle : z ≤ y := hmax ▸ Finset.le_max' _ _ hz.2; exact hz.1 (le_antisymm hle hyz)

private lemma mem_iff_min'_le_and_le_max' {s : Finset ℤ} (hs : IsIntInterval s) (x : ℤ) :
    x ∈ s ↔ s.min' hs.1 ≤ x ∧ x ≤ s.max' hs.1 :=
  ⟨fun hx ↦ ⟨Finset.min'_le _ _ hx, Finset.le_max' _ _ hx⟩,
    fun ⟨h1, h2⟩ ↦ hs.2 _ x _ (Finset.min'_mem _ hs.1) (Finset.max'_mem _ hs.1) h1 h2⟩

private lemma min'_lt_max'_of_two_le {s : Finset ℤ} (hs : IsIntInterval s) (h2 : 2 ≤ s.card) :
    s.min' hs.1 < s.max' hs.1 := by
  by_contra hge
  have hsub : s ⊆ {s.min' hs.1} := fun z hz ↦ Finset.mem_singleton.mpr <| by
    have h1 := Finset.min'_le _ _ hz; have h2' := Finset.le_max' _ _ hz; omega
  have hc : s.card ≤ 1 := (Finset.card_le_card hsub).trans (by simp)
  omega

private lemma isIntInterval_remPrefix {n K : ℕ} {Ω : Fin n → Finset ℤ}
    (hΩ_int : ∀ i, IsIntInterval (Ω i)) (v : Fin K → Fin n) (a : Fin K → ℤ)
    (hpeel : ∀ r : Fin K, ∃ hne : (peeledSet Ω v a r).Nonempty,
      2 ≤ (peeledSet Ω v a r).card ∧
      (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne)) :
    ∀ (t : ℕ) (_ : t ≤ K) (i : Fin n),
      IsIntInterval (Ω i \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t ∧ v j = i)).image a)
  | 0, _, i => by
      have hfilt : (Finset.univ.filter (fun j : Fin K ↦ j.1 < 0 ∧ v j = i)) = ∅ := by ext j; simp
      simpa [hfilt] using hΩ_int i
  | t + 1, ht, i => by
      have ih := isIntInterval_remPrefix hΩ_int v a hpeel t (by omega) i
      let r₀ : Fin K := ⟨t, ht⟩
      by_cases hv : v r₀ = i
      · have hpeel_eq : peeledSet Ω v a r₀ =
            Ω i \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t ∧ v j = i)).image a := by
          rw [peeledSet_def, hv]; ext z
          simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, Fin.lt_def]; rfl
        have hdiff_eq :
            Ω i \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t + 1 ∧ v j = i)).image a =
              (peeledSet Ω v a r₀).erase (a r₀) := by
          rw [hpeel_eq]; ext z
          simp only [Finset.mem_sdiff, Finset.mem_erase, Finset.mem_image, Finset.mem_filter,
            Finset.mem_univ, true_and, not_exists, not_and]
          refine ⟨fun ⟨hzΩ, hnot⟩ ↦ ⟨fun hza ↦ hnot r₀ ⟨Nat.lt_succ_self t, hv⟩ hza.symm, hzΩ,
            fun j ⟨hj, hvj⟩ hja ↦ hnot j ⟨Nat.lt_succ_of_lt hj, hvj⟩ hja⟩,
            fun ⟨hne, hzΩ, hnot⟩ ↦ ⟨hzΩ, fun j ⟨hj, hvj⟩ hja ↦ ?_⟩⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
          · exact hnot j ⟨hjlt, hvj⟩ hja
          · exact hne (hja.symm.trans (congrArg a (Fin.ext hjeq)))
        rw [← hpeel_eq] at ih
        obtain ⟨_, h2, hext⟩ := hpeel r₀
        rw [hdiff_eq]
        exact isIntInterval_erase_ext ih h2 hext
      · have hdiff_eq :
            Ω i \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t + 1 ∧ v j = i)).image a =
              Ω i \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < t ∧ v j = i)).image a := by
          ext z; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
            true_and, not_exists, not_and]
          refine and_congr_right fun _ ↦
            ⟨fun h j ⟨hj, hvj⟩ ↦ h j ⟨Nat.lt_succ_of_lt hj, hvj⟩, fun h j ⟨hj, hvj⟩ ↦ ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
          · exact h j ⟨hjlt, hvj⟩
          · exact False.elim (hv (by have hj_eq : j = r₀ := Fin.ext hjeq; rwa [← hj_eq]))
        rwa [hdiff_eq]

private lemma peeledSet_mem_of_lt {n K : ℕ} {Ω : Fin n → Finset ℤ} {v : Fin K → Fin n}
    {a : Fin K → ℤ} {r s : Fin K} (hlt : r < s) (hv : v r = v s) {z : ℤ}
    (hz : z ∈ peeledSet Ω v a s) : z ∈ peeledSet Ω v a r ∧ z ≠ a r := by
  rw [peeledSet_def, Finset.mem_sdiff] at hz ⊢
  refine ⟨⟨hv ▸ hz.1, fun hbad ↦ hz.2 ?_⟩, fun hza ↦ hz.2 ?_⟩
  · rcases Finset.mem_image.mp hbad with ⟨j, hj, rfl⟩
    rw [Finset.mem_filter] at hj
    exact Finset.mem_image.mpr
      ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt_trans hj.2.1 hlt, hj.2.2.trans hv⟩, rfl⟩
  · exact Finset.mem_image.mpr
      ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hv⟩, hza.symm⟩

/-- Van Ham preservation of soft nested canalization for Boolean-valued SNC
functions. -/
theorem isPartialNestedCanalizing_comp_vanHamInv_of_snc {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {g : ((i : Fin n) → Fin (k i)) → Bool}
    (hg : IsSoftlyNestedCanalizingFun g) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k)
      (fun y ↦ g (vanHamInv k hk y.1)) := by
  classical
  let Ω₀ : Fin n → Finset ℤ := fun i ↦ intRange (k i)
  have hΩ₀ : ∀ i, (Ω₀ i).Nonempty := fun i ↦ intRange_nonempty (hk i)
  obtain ⟨v, a, b, hpeel⟩ :=
    (isSoftlyNestedCanalizing_iff_exists_peeling hΩ₀).mp
      ((isSoftlyNestedCanalizingFun_def g).mp hg)
  have hK_eq : Fintype.card (VanHamIndex k) = peelLen Ω₀ := by
    rw [card_vanHamIndex, vanHamLen_def, peelLen_eq_sum_card_sub_one hΩ₀]; simp [Ω₀]
  let K := peelLen Ω₀
  have hS_int : ∀ r : Fin K, IsIntInterval (peeledSet Ω₀ v a r) := fun r ↦ by
    have hrem := isIntInterval_remPrefix (fun i ↦ isIntInterval_intRange (hk i)) v a
      (fun s ↦ let ⟨hne, h2, hext, _⟩ := hpeel s; ⟨hne, h2, hext⟩) r.1 (Nat.le_of_lt r.2) (v r)
    have heq : peeledSet Ω₀ v a r =
        Ω₀ (v r) \ (Finset.univ.filter (fun j : Fin K ↦ j.1 < r.1 ∧ v j = v r)).image a := by
      rw [peeledSet_def]; ext z; simp only [Finset.mem_sdiff, Finset.mem_image, Finset.mem_filter,
        Finset.mem_univ, true_and, Fin.lt_def]
    rwa [heq]
  let u : Fin K → ℤ := fun r ↦ (peeledSet Ω₀ v a r).min' (hS_int r).1
  let w : Fin K → ℤ := fun r ↦ (peeledSet Ω₀ v a r).max' (hS_int r).1
  have hu_lt_w : ∀ r : Fin K, u r < w r := fun r ↦
    min'_lt_max'_of_two_le (hS_int r) (hpeel.card_peeledSet_ge_two r)
  have hu_nonneg : ∀ r : Fin K, 0 ≤ u r := fun r ↦ by
    have hm : u r ∈ peeledSet Ω₀ v a r := Finset.min'_mem _ (hS_int r).1
    rw [peeledSet_def] at hm; exact (mem_intRange_iff.mp (Finset.sdiff_subset hm)).1
  have hw_lt : ∀ r : Fin K, w r < k (v r) := fun r ↦ by
    have hm : w r ∈ peeledSet Ω₀ v a r := Finset.max'_mem _ (hS_int r).1
    rw [peeledSet_def] at hm; exact (mem_intRange_iff.mp (Finset.sdiff_subset hm)).2
  let idxVal : Fin K → ℕ := fun r ↦ if a r = u r then (u r).toNat else (w r - 1).toNat
  have hidx_lt : ∀ r : Fin K, idxVal r < k (v r) - 1 := fun r ↦ by
    dsimp only [idxVal]; split_ifs
    · have := hu_nonneg r; have := hu_lt_w r; have := hw_lt r; omega
    · have := hu_nonneg r; have := hu_lt_w r; have := hw_lt r; omega
  let pair : Fin K → VanHamIndex k := fun r ↦ ⟨v r, ⟨idxVal r, hidx_lt r⟩⟩
  let tildeA : Fin K → Bool := fun r ↦ if a r = u r then false else true
  have hidx_u : ∀ r : Fin K, a r = u r → idxVal r = (u r).toNat := fun r h ↦ by simp [idxVal, h]
  have hidx_w : ∀ r : Fin K, a r ≠ u r → idxVal r = (w r - 1).toNat := fun r h ↦ by
    simp [idxVal, h]
  have htilde_u : ∀ r : Fin K, a r = u r → tildeA r = false := fun r h ↦ by simp [tildeA, h]
  have htilde_w : ∀ r : Fin K, a r ≠ u r → tildeA r = true := fun r h ↦ by simp [tildeA, h]
  have hpair_bounds : ∀ r : Fin K, u r < (idxVal r : ℤ) + 1 ∧ (idxVal r : ℤ) + 1 ≤ w r :=
    fun r ↦ by
      by_cases h : a r = u r
      · rw [hidx_u r h]; have := hu_nonneg r; have := hu_lt_w r; omega
      · rw [hidx_w r h]; have := hu_nonneg r; have := hu_lt_w r; omega
  have hpair_lt_ne : ∀ {r s : Fin K}, r < s → pair r ≠ pair s := by
    intro r s hlt heq
    have hv_eq : v r = v s := congrArg Sigma.fst heq
    have hval_eq : idxVal r = idxVal s := by
      have hp := congrArg (fun p : VanHamIndex k ↦ p.2.1) heq
      exact hp
    have hus := peeledSet_mem_of_lt hlt hv_eq (Finset.min'_mem _ (hS_int s).1)
    have hws := peeledSet_mem_of_lt hlt hv_eq (Finset.max'_mem _ (hS_int s).1)
    have hsb := hpair_bounds s
    by_cases har : a r = u r
    · have hpr : (idxVal r : ℤ) + 1 = u r + 1 := by
        rw [hidx_u r har]; have := hu_nonneg r; omega
      have hur_le : u r ≤ u s := Finset.min'_le _ _ hus.1
      have hur_ne : u s ≠ a r := hus.2
      omega
    · have har_w : a r = w r := (hpeel r).choose_spec.2.1.resolve_left har
      have hpr : (idxVal r : ℤ) + 1 = w r := by
        rw [hidx_w r har]; have := hu_nonneg r; have := hu_lt_w r; omega
      have hws_le : w s ≤ w r := Finset.le_max' _ _ hws.1
      have hws_ne : w s ≠ a r := hws.2
      omega
  have hpair_inj : Function.Injective pair := fun r s heq ↦ by
    rcases lt_trichotomy r s with hlt | rfl | hgt
    · exact False.elim (hpair_lt_ne hlt heq)
    · rfl
    · exact False.elim (hpair_lt_ne hgt heq.symm)
  let σ₀ : Fin K ≃ VanHamIndex k :=
    Equiv.ofBijective pair ((Fintype.bijective_iff_injective_and_card pair).mpr
      ⟨hpair_inj, by simp [K, hK_eq]⟩)
  let e : Fin (Fintype.card (VanHamIndex k)) ≃ Fin K := finCongr hK_eq
  refine ⟨e.trans σ₀, tildeA ∘ e, b ∘ e, fun r y hprev hcur ↦ ?_⟩
  let r' : Fin K := e r; let x := vanHamInv k hk y.1
  let xInt : Domain Ω₀ := fun i ↦ finEquivIntRange (x i)
  have hx_eq : y.1 = vanHamMap k x := (vanHamMap_vanHamInv k hk y.1 y.2).symm
  have hxInt_val : ∀ i, (xInt i).1 = (x i).1 := fun i ↦ finEquivIntRange_apply (x i)
  have hprev' : ∀ j : Fin K, j < r' → y.1 (pair j) ≠ tildeA j := fun j hj ↦
    hprev (e.symm j) (by simpa [e, r', Fin.lt_def] using hj)
  have hind : ∀ (t : ℕ) (_ : t ≤ r'.1) (j : Fin K), j.1 < t → (xInt (v j)).1 ≠ a j := by
    intro t; induction t with
    | zero => intro _ j hj; exact False.elim (Nat.not_lt_zero j.1 hj)
    | succ t ih =>
      intro ht j hj; rcases Nat.lt_succ_iff_lt_or_eq.mp hj with hjlt | hjeq
      · exact ih (Nat.le_of_lt ht) j hjlt
      · have hj_lt : j < r' := Fin.lt_def.mpr (by omega)
        have hprev_j : ∀ l : Fin K, l < j → (xInt (v l)).1 ≠ a l := fun l hl ↦
          ih (Nat.le_of_lt ht) l (by rw [← hjeq]; exact Fin.lt_def.mp hl)
        have hmem_S : (xInt (v j)).1 ∈ peeledSet Ω₀ v a j := by
          rw [peeledSet_def, Finset.mem_sdiff]
          refine ⟨(xInt (v j)).2, fun hbad ↦ ?_⟩
          rcases Finset.mem_image.mp hbad with ⟨l, hl, hla⟩; rw [Finset.mem_filter] at hl
          exact hprev_j l hl.2.1 (by rw [hl.2.2, hla])
        have hnot := hprev' j hj_lt; rw [hx_eq] at hnot
        by_cases haj : a j = u j
        · have hbit : vanHamMap k x (pair j) = true := by
            cases hval : vanHamMap k x (pair j)
            · exact False.elim (hnot (hval.trans (htilde_u j haj).symm))
            · rfl
          rw [vanHamMap_apply, vanHamBit_eq_true_iff] at hbit
          change idxVal j + 1 ≤ (x (v j)).1 at hbit
          rw [hidx_u j haj] at hbit
          have := hu_nonneg j; rw [haj, hxInt_val]; omega
        · have haj_w : a j = w j := (hpeel j).choose_spec.2.1.resolve_left haj
          have hbit : vanHamMap k x (pair j) = false := by
            cases hval : vanHamMap k x (pair j)
            · rfl
            · exact False.elim (hnot (hval.trans (htilde_w j haj).symm))
          rw [vanHamMap_apply, vanHamBit_eq_false_iff] at hbit
          change (x (v j)).1 ≤ idxVal j at hbit
          rw [hidx_w j haj] at hbit
          have := hu_nonneg j; have := hu_lt_w j; rw [haj_w, hxInt_val]; omega
  have hprev_r' : ∀ j : Fin K, j < r' → (xInt (v j)).1 ≠ a j := fun j hj ↦
    hind r'.1 le_rfl j (Fin.lt_def.mp hj)
  have hmem_Sr' : (xInt (v r')).1 ∈ peeledSet Ω₀ v a r' := by
    rw [peeledSet_def, Finset.mem_sdiff]
    refine ⟨(xInt (v r')).2, fun hbad ↦ ?_⟩
    rcases Finset.mem_image.mp hbad with ⟨l, hl, hla⟩; rw [Finset.mem_filter] at hl
    exact hprev_r' l hl.2.1 (by rw [hl.2.2, hla])
  have hbounds := (mem_iff_min'_le_and_le_max' (hS_int r') _).mp hmem_Sr'
  have hcur_x : (xInt (v r')).1 = a r' := by
    have hcur' : vanHamMap k x (pair r') = tildeA r' := hx_eq ▸ hcur
    by_cases har : a r' = u r'
    · rw [htilde_u r' har, vanHamMap_apply, vanHamBit_eq_false_iff] at hcur'
      change (x (v r')).1 ≤ idxVal r' at hcur'
      rw [hidx_u r' har] at hcur'
      have := hu_nonneg r'; have hx_le : (xInt (v r')).1 ≤ u r' := by rw [hxInt_val]; omega
      rw [har]; exact le_antisymm hx_le hbounds.1
    · have har_w : a r' = w r' := (hpeel r').choose_spec.2.1.resolve_left har
      rw [htilde_w r' har, vanHamMap_apply, vanHamBit_eq_true_iff] at hcur'
      change idxVal r' + 1 ≤ (x (v r')).1 at hcur'
      rw [hidx_w r' har] at hcur'
      have := hu_nonneg r'; have := hu_lt_w r'
      have hle_x : w r' ≤ (xInt (v r')).1 := by rw [hxInt_val]; omega
      rw [har_w]; exact le_antisymm hbounds.2 hle_x
  have hlhs : liftFun g xInt = g (vanHamInv k hk y.1) := by rw [liftFun_apply]; rfl
  exact hlhs.symm.trans (hpeel.eval_eq r' hprev_r' hcur_x)

/-- Van Ham preservation of soft nested canalization for Booleanized threshold
components `booleanizeFun`. -/
theorem isPartialNestedCanalizing_booleanizeFun_of_snc {n m : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin m}
    (hf : IsSoftlyNestedCanalizingFun f) (a : Fin (m - 1)) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet k) (booleanizeFun hk f a) := by
  let φ : Fin m → Bool := fun t ↦ decide (a.1 + 1 ≤ t.1)
  have hcomp : IsSoftlyNestedCanalizingFun (φ ∘ f) :=
    (isSoftlyNestedCanalizingFun_def _).mpr (((isSoftlyNestedCanalizingFun_def f).mp hf).comp φ)
  simpa [booleanizeFun_def, φ] using isPartialNestedCanalizing_comp_vanHamInv_of_snc hk hcomp

/-- Van Ham preservation for flattened Booleanized threshold components `booleanizeFunVec`. -/
theorem isPartialNestedCanalizing_booleanizeFunVec_of_snc {n m : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {f : ((i : Fin n) → Fin (k i)) → Fin m}
    (hf : IsSoftlyNestedCanalizingFun f) (a : Fin (m - 1)) :
    BooleanFunction.IsPartialNestedCanalizing (admissibleVecSet k) (booleanizeFunVec hk f a) := by
  have hfun : booleanizeFunVec hk f a = fun y : admissibleVecSet k ↦
      booleanizeFun hk f a ⟨y.1 ∘ vanHamIndexEquivFin k, y.2⟩ :=
    funext fun y ↦ booleanizeFunVec_eq_booleanizeFun hk f a y
  rw [hfun]
  exact (isPartialNestedCanalizing_booleanizeFun_of_snc hk hf a).congr_index (vanHamIndexEquivFin k)

/-- Van Ham preservation of soft nested canalization for SNC multivalued
networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNet_of_snc {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet k) (booleanizeNet hk F) := by
  rw [BooleanFunction.isPartialNestedCanalizingNet_iff]
  intro ia
  have hfun : (fun y : admissibleSet k ↦ (booleanizeNet hk F y).1 ia) =
      booleanizeFun hk (fun x ↦ F x ia.1) ia.2 :=
    funext fun y ↦ booleanizeNet_coord_eq_booleanizeFun hk F y ia
  rw [hfun]
  exact isPartialNestedCanalizing_booleanizeFun_of_snc hk
    ((isSoftlyNestedCanalizingNet_def F).mp hF ia.1) ia.2

/-- Flattened Van Ham preservation for SNC multivalued networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNetVec_of_snc {n : ℕ} {k : Fin n → ℕ}
    (hk : ∀ i, 0 < k i) {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleVecSet k) (booleanizeNetVec hk F) := by
  rw [BooleanFunction.isPartialNestedCanalizingNet_iff]
  intro j
  have hfun : (fun y : admissibleVecSet k ↦ (booleanizeNetVec hk F y).1 j) =
      booleanizeFunVec hk (fun x ↦ F x ((vanHamIndexEquivFin k).symm j).1)
        ((vanHamIndexEquivFin k).symm j).2 :=
    funext fun y ↦ booleanizeNetVec_coord_eq_booleanizeFunVec hk F y j
  rw [hfun]
  exact isPartialNestedCanalizing_booleanizeFunVec_of_snc hk
    ((isSoftlyNestedCanalizingNet_def F).mp hF ((vanHamIndexEquivFin k).symm j).1)
    ((vanHamIndexEquivFin k).symm j).2

/-- Van Ham preservation for mixed-arity NC networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNet_of_isMixedNC {n : ℕ} {k : Fin n → ℕ}
    (hn : 0 < n) (hk : ∀ i, 0 < k i)
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : ∀ i : Fin n, IsMixedNC hn (fun x ↦ F x i)) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet k) (booleanizeNet hk F) :=
  isPartialNestedCanalizingNet_booleanizeNet_of_snc hk
    ((isSoftlyNestedCanalizingNet_def F).mpr fun i ↦ isSoftlyNestedCanalizing_of_isMixedNC (hF i))

/-- Flattened Van Ham preservation for mixed-arity NC networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNetVec_of_isMixedNC {n : ℕ} {k : Fin n → ℕ}
    (hn : 0 < n) (hk : ∀ i, 0 < k i)
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : ∀ i : Fin n, IsMixedNC hn (fun x ↦ F x i)) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleVecSet k) (booleanizeNetVec hk F) :=
  isPartialNestedCanalizingNet_booleanizeNetVec_of_snc hk
    ((isSoftlyNestedCanalizingNet_def F).mpr fun i ↦ isSoftlyNestedCanalizing_of_isMixedNC (hF i))

/-- Van Ham preservation for uniform-arity NC networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNet_of_isMultivaluedNC {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) {F : (Fin n → Fin k) → (Fin n → Fin k)}
    (hF : ∀ i : Fin n, IsMultivaluedNC hn (fun x ↦ F x i)) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet (fun _ ↦ k))
      (booleanizeNet (fun _ ↦ hk) F) :=
  isPartialNestedCanalizingNet_booleanizeNet_of_snc (fun _ ↦ hk)
    ((isSoftlyNestedCanalizingNet_def F).mpr fun i ↦
      isSoftlyNestedCanalizing_of_isMultivaluedNC (hF i))

/-- Flattened Van Ham preservation for uniform-arity NC networks. -/
theorem isPartialNestedCanalizingNet_booleanizeNetVec_of_isMultivaluedNC {n k : ℕ} (hn : 0 < n)
    (hk : 0 < k) {F : (Fin n → Fin k) → (Fin n → Fin k)}
    (hF : ∀ i : Fin n, IsMultivaluedNC hn (fun x ↦ F x i)) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleVecSet (fun _ ↦ k))
      (booleanizeNetVec (fun _ ↦ hk) F) :=
  isPartialNestedCanalizingNet_booleanizeNetVec_of_snc (fun _ ↦ hk)
    ((isSoftlyNestedCanalizingNet_def F).mpr fun i ↦
      isSoftlyNestedCanalizing_of_isMultivaluedNC (hF i))

/-- The Van Ham Booleanization `booleanizeNet hk F` of any softly nested canalizing multivalued
network `F` is a partial nested canalizing Boolean network on `admissibleSet k`.
-/
theorem th_nc {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet k) (booleanizeNet hk F) :=
  isPartialNestedCanalizingNet_booleanizeNet_of_snc hk hF

/-- Flattened vector form of Van Ham preservation on `admissibleVecSet k`. -/
theorem th_nc_vec {n : ℕ} {k : Fin n → ℕ} (hk : ∀ i, 0 < k i)
    {F : ((i : Fin n) → Fin (k i)) → ((i : Fin n) → Fin (k i))}
    (hF : IsSoftlyNestedCanalizingNet F) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleVecSet k) (booleanizeNetVec hk F) :=
  isPartialNestedCanalizingNet_booleanizeNetVec_of_snc hk hF

/-- The Van Ham Booleanization of any multivalued NC network ($n > 0$, $k > 0$) is a partial
nested canalizing Boolean network on `admissibleSet`. -/
theorem th_nc_of_multivaluedNC {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {F : (Fin n → Fin k) → (Fin n → Fin k)}
    (hF : ∀ i : Fin n, IsMultivaluedNC hn (fun x ↦ F x i)) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet (fun _ ↦ k))
      (booleanizeNet (fun _ ↦ hk) F) :=
  isPartialNestedCanalizingNet_booleanizeNet_of_isMultivaluedNC hn hk hF

/-- Van Ham preservation for SNC networks over `(Fin n → ZMod k)` ($k \ge 2$). -/
theorem th_nc_zmod {n k : ℕ} (hk : 2 ≤ k)
    (F : (Fin n → ZMod k) → (Fin n → ZMod k))
    (hF : ∀ j : Fin n, IsSoftlyNestedCanalizing (fun _ ↦ intRange k)
      (@liftZModFun n k ⟨by omega⟩ _ (fun x ↦ F x j))) :
    BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet (fun _ ↦ k))
      (booleanizeNet (fun _ ↦ by omega)
        (fun x j ↦ @zmodFunToFin n k ⟨by omega⟩ (fun y ↦ F y j) x)) := by
  have : NeZero k := ⟨by omega⟩
  refine th_nc (fun _ ↦ by omega) ((isSoftlyNestedCanalizingNet_def _).mpr fun j ↦ ?_)
  rw [isSoftlyNestedCanalizingFun_def]
  refine ((hF j).comp (ZMod.finEquiv k).symm).of_fun_eq fun x ↦ ?_
  simp [Function.comp_apply, liftFun_apply, liftZModFun_apply, zmodFunToFin_apply]

end SNCPreservation

/-! ### Section 3.5: Non-Preservation for Weak Nested Canalization -/

section WNCCounterexample

private lemma not_canalizingAt_wnc_of_witnesses {ia : VanHamIndex (fun _ : Fin 2 ↦ 3)}
    {a b : Bool}
    (hcan : BooleanFunction.IsCanalizingOnAt (admissibleSet (fun _ : Fin 2 ↦ 3))
      (booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩) ia a b)
    (x₁ x₂ : Fin 2 → Fin 3)
    (h1 : vanHamMap (fun _ : Fin 2 ↦ 3) x₁ ia = a)
    (h2 : vanHamMap (fun _ : Fin 2 ↦ 3) x₂ ia = a)
    (hv1 : 2 ≤ (wncCounterexample x₁).1) (hv2 : (wncCounterexample x₂).1 < 2) : False := by
  have h1' := (BooleanFunction.isCanalizingOnAt_iff.mp hcan)
    ⟨vanHamMap _ x₁, vanHamMap_mem_admissibleSet _ _⟩ h1
  have h2' := (BooleanFunction.isCanalizingOnAt_iff.mp hcan)
    ⟨vanHamMap _ x₂, vanHamMap_mem_admissibleSet _ _⟩ h2
  simp only [booleanizeFun_apply, vanHamInv_vanHamMap] at h1' h2'
  have ht : true = b := (decide_eq_true (by omega)).symm.trans h1'
  have hf : false = b := (decide_eq_false (by omega)).symm.trans h2'
  cases b <;> contradiction

/-- Non-preservation of weak nested canalization: the second Booleanized
threshold component of `wncCounterexample` is not partial nested canalizing on
`admissibleSet (fun _ : Fin 2 ↦ 3)`. -/
theorem not_isPartialNestedCanalizing_booleanize_wncCounterexample :
    ¬ BooleanFunction.IsPartialNestedCanalizing (admissibleSet (fun _ : Fin 2 ↦ 3))
      (booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩) := by
  intro hpnc
  have _ : Nonempty (VanHamIndex (fun _ : Fin 2 ↦ 3)) := ⟨⟨0, ⟨0, by decide⟩⟩⟩
  obtain ⟨ia, a, b, hcan⟩ := BooleanFunction.isCanalizingOn_iff.mp hpnc.isCanalizingOn
  rcases ia with ⟨i, idx⟩
  fin_cases i <;> fin_cases idx <;> cases a
  · exact not_canalizingAt_wnc_of_witnesses hcan ![0, 0] ![0, 1]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![2, 0] ![1, 0]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![0, 0] ![1, 0]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![2, 0] ![2, 1]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![0, 0] ![1, 0]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![2, 2] ![2, 1]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![0, 0] ![0, 1]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)
  · exact not_canalizingAt_wnc_of_witnesses hcan ![2, 2] ![1, 2]
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [vanHamMap_apply, vanHamBit_def]; decide)
      (by rw [wncCounterexample_def]; decide) (by rw [wncCounterexample_def]; decide)

/-- Flattened WNC counterexample: the second Booleanized threshold component of `wncCounterexample`
is not partial nested canalizing on `admissibleVecSet (fun _ : Fin 2 ↦ 3)`. -/
theorem not_isPartialNestedCanalizing_booleanizeVec_wncCounterexample :
    ¬ BooleanFunction.IsPartialNestedCanalizing (admissibleVecSet (fun _ : Fin 2 ↦ 3))
      (booleanizeFunVec (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩) := by
  intro hvec
  have hfun : booleanizeFunVec (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩ =
      fun y : admissibleVecSet (fun _ : Fin 2 ↦ 3) ↦
        booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩
          ⟨y.1 ∘ vanHamIndexEquivFin (fun _ : Fin 2 ↦ 3), y.2⟩ :=
    funext fun y ↦ booleanizeFunVec_eq_booleanizeFun _ _ _ y
  rw [hfun] at hvec
  have hset : BooleanFunction.IsPartialNestedCanalizing (admissibleSet (fun _ : Fin 2 ↦ 3))
      (booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩) :=
    (BooleanFunction.isPartialNestedCanalizing_congr_index_iff
      (admissibleSet (fun _ : Fin 2 ↦ 3))
      (booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩)
      (vanHamIndexEquivFin (fun _ : Fin 2 ↦ 3))).mp hvec
  exact not_isPartialNestedCanalizing_booleanize_wncCounterexample hset

/-- Two-variable ternary network `x ↦ ![wncCounterexample x, 0]` separating WNC networks from
Booleanized partial nested canalizing networks. -/
def wncCounterexampleNet : (Fin 2 → Fin 3) → (Fin 2 → Fin 3) :=
  fun x ↦ ![wncCounterexample x, 0]

/-- Definitional unfolding of `wncCounterexampleNet`. -/
lemma wncCounterexampleNet_def : wncCounterexampleNet = fun x ↦ ![wncCounterexample x, 0] := rfl

@[simp, grind =]
lemma wncCounterexampleNet_apply (x : Fin 2 → Fin 3) :
    wncCounterexampleNet x = ![wncCounterexample x, 0] := rfl

/-- `wncCounterexampleNet` is a weakly nested canalizing multivalued network. -/
theorem isWeaklyNestedCanalizingNet_wncCounterexampleNet :
    IsWeaklyNestedCanalizingNet wncCounterexampleNet := by
  rw [isWeaklyNestedCanalizingNet_def]; intro j; fin_cases j
  · simpa [wncCounterexampleNet_apply] using isWeaklyNestedCanalizing_wncCounterexample
  · simpa [wncCounterexampleNet_apply] using
      (isSoftlyNestedCanalizingFun_const (k := fun _ : Fin 2 ↦ 3) (fun _ ↦ by decide)
        (0 : Fin 3)).isWeaklyNestedCanalizingFun

/-- The Van Ham Booleanization of `wncCounterexampleNet` is not a nested canalizing partial
Boolean network on `admissibleSet (fun _ : Fin 2 ↦ 3)`. -/
theorem not_isPartialNestedCanalizingNet_booleanize_wncCounterexampleNet :
    ¬ BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet (fun _ : Fin 2 ↦ 3))
      (booleanizeNet (fun _ : Fin 2 ↦ by decide) wncCounterexampleNet) := by
  intro hnet
  have hpnc := (BooleanFunction.isPartialNestedCanalizingNet_iff.mp hnet) ⟨0, ⟨1, by decide⟩⟩
  have heq : (fun y : admissibleSet (fun _ : Fin 2 ↦ 3) ↦
        (booleanizeNet (fun _ : Fin 2 ↦ by decide) wncCounterexampleNet y).1
          ⟨0, ⟨1, by decide⟩⟩) =
      booleanizeFun (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩ := by
    funext y
    rw [booleanizeNet_coord_eq_booleanizeFun]
    rfl
  rw [heq] at hpnc
  exact not_isPartialNestedCanalizing_booleanize_wncCounterexample hpnc

/-- The flattened Van Ham Booleanization of `wncCounterexampleNet` is not a nested canalizing
partial Boolean network on `admissibleVecSet (fun _ : Fin 2 ↦ 3)`. -/
theorem not_isPartialNestedCanalizingNet_booleanizeVec_wncCounterexampleNet :
    ¬ BooleanFunction.IsPartialNestedCanalizingNet (admissibleVecSet (fun _ : Fin 2 ↦ 3))
      (booleanizeNetVec (fun _ : Fin 2 ↦ by decide) wncCounterexampleNet) := by
  intro hnet
  have hpnc := (BooleanFunction.isPartialNestedCanalizingNet_iff.mp hnet)
    (vanHamIndexEquivFin (fun _ : Fin 2 ↦ 3) ⟨0, ⟨1, by decide⟩⟩)
  have heq :
      (fun y : admissibleVecSet (fun _ : Fin 2 ↦ 3) ↦
        (booleanizeNetVec (fun _ : Fin 2 ↦ by decide) wncCounterexampleNet y).1
          (vanHamIndexEquivFin (fun _ : Fin 2 ↦ 3) ⟨0, ⟨1, by decide⟩⟩)) =
        booleanizeFunVec (fun _ : Fin 2 ↦ by decide) wncCounterexample ⟨1, by decide⟩ := by
    ext y; rw [booleanizeNetVec_coord_eq_booleanizeFunVec]; simp [booleanizeFunVec_apply]
  rw [heq] at hpnc
  exact not_isPartialNestedCanalizing_booleanizeVec_wncCounterexample hpnc

private def contrexPerm : Fin 4 ≃ VanHamIndex (fun _ ↦ 3 : Fin 2 → ℕ) where
  toFun
    | 0 => ⟨1, ⟨0, by decide⟩⟩
    | 1 => ⟨0, ⟨0, by decide⟩⟩
    | 2 => ⟨0, ⟨1, by decide⟩⟩
    | 3 => ⟨1, ⟨1, by decide⟩⟩
  invFun
    | ⟨0, ⟨0, _⟩⟩ => 1
    | ⟨0, ⟨1, _⟩⟩ => 2
    | ⟨1, ⟨0, _⟩⟩ => 0
    | ⟨1, ⟨1, _⟩⟩ => 3
  left_inv r := by fin_cases r <;> rfl
  right_inv p := by rcases p with ⟨i, a⟩; fin_cases i <;> fin_cases a <;> rfl

/-- The first Booleanized threshold component of `wncCounterexample` IS partial nested canalizing
on `admissibleSet (fun _ : Fin 2 ↦ 3)`. -/
theorem wncCounterexample_bool0_isPartialNC :
    BooleanFunction.IsPartialNestedCanalizing (admissibleSet (fun _ ↦ 3))
      (booleanizeFun (fun _ ↦ by decide) wncCounterexample ⟨0, by decide⟩) := by
  rw [BooleanFunction.isPartialNestedCanalizing_iff]
  let e4 : Fin (Fintype.card (VanHamIndex (fun _ : Fin 2 ↦ 3))) ≃ Fin 4 :=
    finCongr (by rw [card_vanHamIndex]; decide)
  let σ : Fin (Fintype.card (VanHamIndex (fun _ : Fin 2 ↦ 3))) ≃
      VanHamIndex (fun _ : Fin 2 ↦ 3) :=
    e4.trans contrexPerm
  let a : Fin (Fintype.card (VanHamIndex (fun _ : Fin 2 ↦ 3))) → Bool := fun _ ↦ false
  let b : Fin (Fintype.card (VanHamIndex (fun _ : Fin 2 ↦ 3))) → Bool :=
    fun r ↦ decide ((e4 r).1 % 2 = 0)
  refine ⟨σ, a, b, ?_⟩
  rw [BooleanFunction.isPartialNestedCanalizingWith_iff]
  intro r y hprev hcur
  obtain ⟨x, hx_inv⟩ : ∃ x, x = vanHamInv (fun _ ↦ 3) (fun _ ↦ by decide) y.1 := ⟨_, rfl⟩
  have hy_eq : y.1 = vanHamMap (fun _ ↦ 3) x := by
    rw [hx_inv]
    exact (vanHamMap_vanHamInv (fun _ ↦ 3) (fun _ ↦ by decide) y.1
      ((mem_admissibleSet_iff _ _).mp y.2)).symm
  have hstep : ∀ (q : Fin 4), e4.symm q < r → y.1 (contrexPerm q) ≠ false := fun q hq ↦ by
    simpa [σ, e4, a] using hprev (e4.symm q) hq
  have hr_eq : y.1 (contrexPerm (e4 r)) = false := by
    simpa [σ, a] using hcur
  obtain ⟨x0, hx0⟩ : ∃ x0 : Fin 3, x0 = x 0 := ⟨_, rfl⟩
  obtain ⟨x1, hx1⟩ : ∃ x1 : Fin 3, x1 = x 1 := ⟨_, rfl⟩
  have hx : x = ![x0, x1] := by funext i; fin_cases i <;> simp [hx0, hx1]
  rw [booleanizeFun_apply, ← hx_inv, hx]
  have hbit_f : ∀ p, vanHamMap (fun _ : Fin 2 ↦ 3) x p = false ↔ (x p.1).1 ≤ p.2.1 := by
    intro p; simp [vanHamMap_apply, vanHamBit_eq_false_iff]
  have hbit_t : ∀ p, vanHamMap (fun _ : Fin 2 ↦ 3) x p ≠ false → p.2.1 + 1 ≤ (x p.1).1 := by
    intro p hp
    have ht : vanHamMap (fun _ : Fin 2 ↦ 3) x p = true := Bool.eq_true_of_not_eq_false hp
    simpa [vanHamMap_apply, vanHamBit_eq_true_iff] using ht
  rw [hy_eq] at hr_eq hstep
  obtain ⟨r0, hr0⟩ : ∃ r0 : Fin 4, r0 = e4 r := ⟨_, rfl⟩
  have hr_symm : r = e4.symm r0 := by rw [hr0, e4.symm_apply_apply]
  have he4_lt : ∀ q0 q1 : Fin 4, q0.1 < q1.1 → e4.symm q0 < e4.symm q1 := fun q0 q1 hlt ↦ by
    rw [Fin.lt_def]
    simpa [e4] using hlt
  dsimp [b]
  rw [← hr0] at hr_eq ⊢
  fin_cases r0
  · have hx1_le : x1.1 ≤ 0 := by
      have := (hbit_f ⟨1, ⟨0, by decide⟩⟩).mp (by simpa [contrexPerm] using hr_eq)
      simpa [hx] using this
    have hx1_0 : x1 = 0 := Fin.ext (by omega)
    subst hx1_0
    fin_cases x0 <;> rw [wncCounterexample_def] <;> decide
  · have hx1_ge : 1 ≤ x1.1 := by
      have h0 : e4.symm 0 < r := hr_symm ▸ he4_lt 0 1 (by decide)
      have := hbit_t ⟨1, ⟨0, by decide⟩⟩ (by simpa [contrexPerm] using hstep 0 h0)
      simpa [hx] using this
    have hx0_le : x0.1 ≤ 0 := by
      have := (hbit_f ⟨0, ⟨0, by decide⟩⟩).mp (by simpa [contrexPerm] using hr_eq)
      simpa [hx] using this
    have hx0_0 : x0 = 0 := Fin.ext (by omega)
    subst hx0_0
    fin_cases x1
    · exfalso; dsimp at hx1_ge; omega
    · rw [wncCounterexample_def]; decide
    · rw [wncCounterexample_def]; decide
  · have hx0_ge : 1 ≤ x0.1 := by
      have h1 : e4.symm 1 < r := hr_symm ▸ he4_lt 1 2 (by decide)
      have := hbit_t ⟨0, ⟨0, by decide⟩⟩ (by simpa [contrexPerm] using hstep 1 h1)
      simpa [hx] using this
    have hx0_le : x0.1 ≤ 1 := by
      have := (hbit_f ⟨0, ⟨1, by decide⟩⟩).mp (by simpa [contrexPerm] using hr_eq)
      simpa [hx] using this
    have hx0_1 : x0 = 1 := Fin.ext (by omega)
    subst hx0_1
    fin_cases x1 <;> rw [wncCounterexample_def] <;> decide
  · have hx0_ge2 : 2 ≤ x0.1 := by
      have h2 : e4.symm 2 < r := hr_symm ▸ he4_lt 2 3 (by decide)
      have := hbit_t ⟨0, ⟨1, by decide⟩⟩ (by simpa [contrexPerm] using hstep 2 h2)
      simpa [hx] using this
    have hx1_ge : 1 ≤ x1.1 := by
      have h0 : e4.symm 0 < r := hr_symm ▸ he4_lt 0 3 (by decide)
      have := hbit_t ⟨1, ⟨0, by decide⟩⟩ (by simpa [contrexPerm] using hstep 0 h0)
      simpa [hx] using this
    have hx1_le1 : x1.1 ≤ 1 := by
      have := (hbit_f ⟨1, ⟨1, by decide⟩⟩).mp (by simpa [contrexPerm] using hr_eq)
      simpa [hx] using this
    have hx0_2 : x0 = 2 := Fin.ext (by have := x0.2; omega)
    have hx1_1 : x1 = 1 := Fin.ext (by omega)
    subst hx0_2 hx1_1
    rw [wncCounterexample_def]; decide

/-- The second Booleanized threshold component of `wncCounterexample` is NOT partial nested
canalizing on `admissibleSet (fun _ : Fin 2 ↦ 3)`. -/
theorem wncCounterexample_bool1_not_isPartialNC :
    ¬ BooleanFunction.IsPartialNestedCanalizing (admissibleSet (fun _ ↦ 3))
      (booleanizeFun (fun _ ↦ by decide) wncCounterexample ⟨1, by decide⟩) :=
  not_isPartialNestedCanalizing_booleanize_wncCounterexample

/-- Van Ham preservation fails to extend to WNC networks: `wncCounterexampleNet` is WNC, yet its
Van Ham Booleanization is not a partial nested canalizing Boolean network on `admissibleSet`. -/
theorem wncCounterexampleNet_not_boolNC :
    IsWeaklyNestedCanalizingNet wncCounterexampleNet ∧
      ¬ BooleanFunction.IsPartialNestedCanalizingNet (admissibleSet (fun _ ↦ 3))
        (booleanizeNet (fun _ ↦ by decide) wncCounterexampleNet) :=
  ⟨isWeaklyNestedCanalizingNet_wncCounterexampleNet,
    not_isPartialNestedCanalizingNet_booleanize_wncCounterexampleNet⟩

end WNCCounterexample

end Papers.arxiv_2305_13766
