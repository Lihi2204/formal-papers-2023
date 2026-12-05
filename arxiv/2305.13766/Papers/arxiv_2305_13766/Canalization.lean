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

public import Papers.arxiv_2305_13766.CanalizingMultivalued
public import Papers.arxiv_2305_13766.CanalizingSegments
public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic

/-!
# SNC Peeling Characterization and `NC → SNC` (`arXiv:2305.13766`, Section 2.1)

Formalizes the main propositions of Section 2.1 of Élisabeth Remy and Paul Ruet, *From
multivalued to Boolean functions: preservation of soft nested canalization* (`arXiv:2305.13766`):

- **Peeling characterization**:
  `isSoftlyNestedCanalizing_iff_exists_peeling`, `peelingData_count_eq_card_sub_one`,
  `peelingData_existsUnique_unpeeled`, `prop_charac`, `prop_charac_peelLen`,
  `prop_charac_unique_residual`.
- **Inclusion `NC → SNC`**: `isSoftlyNestedCanalizing_of_isMixedNC`,
  `isSoftlyNestedCanalizing_of_isMultivaluedNC`,
  `isSoftlyNestedCanalizing_liftZModFun_of_isMultivaluedNC`, `prop_ncsnc`, `prop_ncsnc_fin`,
  `prop_ncsnc_net`, `prop_ncsnc_net_zmod`.

## Source correspondence

`main.tex` (`arXiv:2305.13766`):

- `\label{secsoft}` / `\label{prop:charac}` (lines 154–193): `prop_charac`,
  `prop_charac_peelLen`, `prop_charac_unique_residual`.
- `\label{prop:ncsnc}` (lines 197–233): `prop_ncsnc`, `prop_ncsnc_fin`, `prop_ncsnc_net`,
  `prop_ncsnc_net_zmod`.

## Formalization Notes

None in Section 2.1 (see `HierarchyExamples.lean` and `VanHamPreservation.lean` for Sections 2.2
and 3.1).
-/

@[expose] public section

namespace Papers.arxiv_2305_13766

open MultivaluedFunction

/-! ### Section 2.1a: Peeling Characterization -/

section PeelingCharac

private def IsPeelingSeq {n K : ℕ} {β : Type*} (Ω : Fin n → Finset ℤ) (f : Domain Ω → β)
    (v : Fin K → Fin n) (a : Fin K → ℤ) (b : Fin K → β) : Prop :=
  ∀ r : Fin K,
    ∃ hne : (peeledSet Ω v a r).Nonempty,
      2 ≤ (peeledSet Ω v a r).card ∧
      (a r = (peeledSet Ω v a r).min' hne ∨ a r = (peeledSet Ω v a r).max' hne) ∧
      ∀ x : Domain Ω, (∀ j : Fin K, j < r → (x (v j)).1 ≠ a j) →
        (x (v r)).1 = a r → f x = b r

private lemma isPeelingSeq_cast {n K K' : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hK : K = K') {v : Fin K → Fin n} {a : Fin K → ℤ} {b : Fin K → β}
    (h : IsPeelingSeq Ω f v a b) :
    IsPeelingSeq Ω f (v ∘ finCongr hK.symm) (a ∘ finCongr hK.symm) (b ∘ finCongr hK.symm) := by
  subst hK
  simpa using h

private lemma isSoftlyNestedCanalizing_of_isPeelingSeq {n : ℕ} {β : Type*} :
    ∀ (K : ℕ) (Ω : Fin n → Finset ℤ) (f : Domain Ω → β),
      (∀ i, (Ω i).Nonempty) → peelLen Ω = K →
      ∀ (v : Fin K → Fin n) (a : Fin K → ℤ) (b : Fin K → β),
        IsPeelingSeq Ω f v a b → IsSoftlyNestedCanalizing Ω f
  | 0, Ω, f, hΩ, hK, _, _, _, _ => by
      have hsum : ∑ i : Fin n, ((Ω i).card - 1) = 0 := by
        rw [← peelLen_eq_sum_card_sub_one hΩ, hK]
      have hcard : Fintype.card (Domain Ω) = 1 := by
        rw [card_domain_eq_one_iff]
        intro i
        have hle : (Ω i).card - 1 ≤ ∑ j : Fin n, ((Ω j).card - 1) :=
          Finset.single_le_sum (f := fun j ↦ (Ω j).card - 1) (fun _ _ ↦ Nat.zero_le _)
            (Finset.mem_univ i)
        have hpos := (hΩ i).card_pos
        omega
      exact .base Ω f hΩ hcard
  | K + 1, Ω, f, hΩ, hK, v, a, b, hpeel => by
      obtain ⟨_, hcard0, hext0, hval0⟩ := hpeel 0
      have hcard0' : 2 ≤ (Ω (v 0)).card := by simpa [peeledSet_zero] using hcard0
      have hext0' : a 0 = (Ω (v 0)).min' (hΩ (v 0)) ∨ a 0 = (Ω (v 0)).max' (hΩ (v 0)) := by
        simpa [peeledSet_zero] using hext0
      have ha0 : a 0 ∈ Ω (v 0) := by
        rcases hext0' with hmin | hmax
        · exact hmin ▸ Finset.min'_mem _ (hΩ (v 0))
        · exact hmax ▸ Finset.max'_mem _ (hΩ (v 0))
      have hgt : 1 < Fintype.card (Domain Ω) :=
        (one_lt_card_domain_iff Ω hΩ).mpr ⟨v 0, hcard0'⟩
      refine .step Ω f hΩ hgt (v 0) hcard0' (a 0) ha0 hext0' (b 0) ?_ ?_
      · intro x hx
        exact hval0 x (fun j hj ↦ False.elim (Fin.not_lt_zero j hj)) hx
      · have hK' : peelLen (restrictDomain Ω (v 0) (a 0)) = K := by
          have hstep := peelLen_restrictDomain hΩ hcard0' ha0
          omega
        refine isSoftlyNestedCanalizing_of_isPeelingSeq K (restrictDomain Ω (v 0) (a 0))
          (restrictFun Ω (v 0) (a 0) f) (restrictDomain_nonempty hΩ hcard0' (a 0)) hK'
          (fun t ↦ v t.succ) (fun t ↦ a t.succ) (fun t ↦ b t.succ) ?_
        intro r
        obtain ⟨hner, hcardr, hextr, hvalr⟩ := hpeel r.succ
        have hpeel_eq := peeledSet_restrictDomain_succ Ω v a r
        have hner' :
            (peeledSet (restrictDomain Ω (v 0) (a 0)) (fun t ↦ v t.succ) (fun t ↦ a t.succ)
              r).Nonempty := hpeel_eq ▸ hner
        refine ⟨hner', ?_, ?_, fun x hprev hcur ↦ ?_⟩
        · simpa [hpeel_eq] using hcardr
        · simpa [hpeel_eq] using hextr
        · refine hvalr (restrictIncl Ω (v 0) (a 0) x) (fun j hj ↦ ?_) hcur
          refine Fin.cases ?_ (fun t ht ↦ hprev t (Fin.succ_lt_succ_iff.mp ht)) j hj
          intro _
          exact restrictIncl_ne Ω (v 0) (a 0) x

private lemma exists_isPeelingSeq_of_snc {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hf : IsSoftlyNestedCanalizing Ω f) :
    ∃ (v : Fin (peelLen Ω) → Fin n) (a : Fin (peelLen Ω) → ℤ) (b : Fin (peelLen Ω) → β),
      IsPeelingSeq Ω f v a b := by
  induction hf with
  | base Ω f hne hcard =>
      have hK : peelLen Ω = 0 := by
        rw [peelLen_eq_sum_card_sub_one hne]
        rw [card_domain_eq_one_iff] at hcard
        simp [hcard]
      refine ⟨Fin.elim0 ∘ finCongr hK, Fin.elim0 ∘ finCongr hK, Fin.elim0 ∘ finCongr hK,
        fun r ↦ Fin.elim0 (finCongr hK r)⟩
  | step Ω f hne _ i hi a ha hext b hcan _ ih =>
      obtain ⟨v', a', b', hpeel'⟩ := ih
      have hK : peelLen (restrictDomain Ω i a) + 1 = peelLen Ω :=
        (peelLen_restrictDomain hne hi ha).symm
      let v₀ : Fin (peelLen (restrictDomain Ω i a) + 1) → Fin n := Fin.cons i v'
      let a₀ : Fin (peelLen (restrictDomain Ω i a) + 1) → ℤ := Fin.cons a a'
      let b₀ : Fin (peelLen (restrictDomain Ω i a) + 1) → β := Fin.cons b b'
      have hseq : IsPeelingSeq Ω f v₀ a₀ b₀ := by
        intro r
        refine Fin.cases ?_ (fun t ↦ ?_) r
        · have hne0 : (peeledSet Ω v₀ a₀ 0).Nonempty := by simpa [peeledSet_zero, v₀] using hne i
          refine ⟨hne0, ?_, ?_, fun x _ hx ↦ hcan x hx⟩
          · simpa [peeledSet_zero, v₀] using hi
          · simpa [peeledSet_zero, v₀, a₀] using hext
        · obtain ⟨hne_t, hcard_t, hext_t, hval_t⟩ := hpeel' t
          have heq :
              peeledSet (restrictDomain Ω i a) v' a' t = peeledSet Ω v₀ a₀ t.succ := by
            simpa [v₀, a₀] using peeledSet_restrictDomain_succ Ω v₀ a₀ t
          have hne_s : (peeledSet Ω v₀ a₀ t.succ).Nonempty := heq ▸ hne_t
          refine ⟨hne_s, heq ▸ hcard_t, ?_, fun x hprev hcur ↦ ?_⟩
          · rcases hext_t with hmin | hmax
            · exact Or.inl (by simpa [a₀, heq] using hmin)
            · exact Or.inr (by simpa [a₀, heq] using hmax)
          · have hxi : (x i).1 ≠ a := hprev 0 (Fin.succ_pos t)
            let x' : Domain (restrictDomain Ω i a) := fun j ↦
              ⟨(x j).1, by
                by_cases hji : j = i
                · subst hji
                  rw [restrictDomain_same]
                  exact Finset.mem_erase.mpr ⟨hxi, (x j).2⟩
                · rw [restrictDomain_of_ne _ hji]
                  exact (x j).2⟩
            have hincl : restrictIncl Ω i a x' = x := by
              ext j
              rfl
            rw [← hincl]
            exact hval_t x' (fun s hs ↦ hprev s.succ (Fin.succ_lt_succ_iff.mpr hs)) hcur
      exact ⟨_, _, _, isPeelingSeq_cast hK hseq⟩

/-- Peeling characterization of SNC functions: on any nonempty finite product box `Ω`, `f` is SNC
if and only if there exists valid peeling data `(v, a, b)` of length `peelLen Ω`. -/
theorem isSoftlyNestedCanalizing_iff_exists_peeling {n : ℕ} {β : Type*}
    {Ω : Fin n → Finset ℤ} {f : Domain Ω → β} (hΩ : ∀ i, (Ω i).Nonempty) :
    IsSoftlyNestedCanalizing Ω f ↔ ∃ v a b, IsPeelingData Ω f v a b :=
  ⟨fun hf ↦ exists_isPeelingSeq_of_snc hf,
    fun ⟨v, a, b, h⟩ ↦ isSoftlyNestedCanalizing_of_isPeelingSeq (peelLen Ω) Ω f hΩ rfl v a b h⟩

private lemma peelingData_inj_on_coord {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b)
    {r₁ r₂ : Fin (peelLen Ω)} (hlt : r₁ < r₂) (hv : v r₁ = v r₂) :
    a r₁ ≠ a r₂ := by
  intro heq
  have hmem := h.mem_peeledSet r₂
  rw [peeledSet_def, Finset.mem_sdiff] at hmem
  apply hmem.2
  exact Finset.mem_image.mpr ⟨r₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, hv⟩, heq⟩

/-- In valid peeling data on a nonempty box `Ω`, coordinate `i` is peeled exactly `(Ω i).card - 1`
times. -/
theorem peelingData_count_eq_card_sub_one {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b)
    (hΩ : ∀ i, (Ω i).Nonempty) (i : Fin n) :
    (Finset.univ.filter (fun r ↦ v r = i)).card = (Ω i).card - 1 := by
  let S : Fin n → Finset (Fin (peelLen Ω)) := fun j ↦ Finset.univ.filter (fun r ↦ v r = j)
  have hle : ∀ j : Fin n, (S j).card ≤ (Ω j).card - 1 := by
    intro j
    by_cases hSj : (S j).Nonempty
    · let rmax := (S j).max' hSj
      have hrmax_mem : rmax ∈ S j := Finset.max'_mem _ hSj
      have hv_rmax : v rmax = j := (Finset.mem_filter.mp hrmax_mem).2
      let E := (S j).erase rmax
      have hdisj : Disjoint (peeledSet Ω v a rmax) (E.image a) := by
        rw [Finset.disjoint_left]
        intro z hz1 hz2
        rcases Finset.mem_image.mp hz2 with ⟨r, hrE, rfl⟩
        have hr_ne : r ≠ rmax := (Finset.mem_erase.mp hrE).1
        have hr_mem : r ∈ S j := (Finset.mem_erase.mp hrE).2
        have hr_le : r ≤ rmax := Finset.le_max' _ _ hr_mem
        have hr_lt : r < rmax := lt_of_le_of_ne hr_le hr_ne
        have hv_r : v r = v rmax := ((Finset.mem_filter.mp hr_mem).2).trans hv_rmax.symm
        rw [peeledSet_def, Finset.mem_sdiff] at hz1
        exact hz1.2 (Finset.mem_image.mpr
          ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr_lt, hv_r⟩, rfl⟩)
      have hsub1 : peeledSet Ω v a rmax ⊆ Ω j :=
        hv_rmax ▸ peeledSet_subset Ω v a rmax
      have hsub2 : E.image a ⊆ Ω j := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨r, hrE, rfl⟩
        have hr_mem : r ∈ S j := (Finset.mem_erase.mp hrE).2
        have hv_r : v r = j := (Finset.mem_filter.mp hr_mem).2
        exact hv_r ▸ h.mem_domain r
      have hunion : (peeledSet Ω v a rmax ∪ E.image a) ⊆ Ω j :=
        Finset.union_subset hsub1 hsub2
      have hinj : Set.InjOn a E := by
        intro r₁ hr₁ r₂ hr₂ heq
        by_contra hne
        have h1 : v r₁ = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hr₁).2).2
        have h2 : v r₂ = j := (Finset.mem_filter.mp (Finset.mem_erase.mp hr₂).2).2
        rcases lt_or_gt_of_ne hne with hlt | hlt
        · exact peelingData_inj_on_coord h hlt (h1.trans h2.symm) heq
        · exact peelingData_inj_on_coord h hlt (h2.trans h1.symm) heq.symm
      have hcard_union : (peeledSet Ω v a rmax).card + (E.image a).card ≤ (Ω j).card := by
        rw [← Finset.card_union_of_disjoint hdisj]
        exact Finset.card_le_card hunion
      rw [Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem hrmax_mem] at hcard_union
      have h2 := h.card_peeledSet_ge_two rmax
      have hpos : 1 ≤ (S j).card := hSj.card_pos
      omega
    · rw [Finset.not_nonempty_iff_eq_empty.mp hSj, Finset.card_empty]
      exact Nat.zero_le _
  have hsum_eq : ∑ j : Fin n, (S j).card = ∑ j : Fin n, ((Ω j).card - 1) := by
    rw [← peelLen_eq_sum_card_sub_one hΩ]
    have hpart : ∑ j : Fin n, (S j).card = (Finset.univ : Finset (Fin (peelLen Ω))).card := by
      rw [← Finset.card_biUnion]
      · congr 1
        ext r
        simp [S]
      · intro j₁ _ j₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro r hr1 hr2
        exact hne (((Finset.mem_filter.mp hr1).2).symm.trans (Finset.mem_filter.mp hr2).2)
    simp [hpart]
  exact (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hle j)).mp hsum_eq i (Finset.mem_univ i)

/-- Every valid peeling on a nonempty box `Ω` leaves a unique unpeeled point in `Domain Ω`. -/
theorem peelingData_existsUnique_unpeeled {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} {v : Fin (peelLen Ω) → Fin n} {a : Fin (peelLen Ω) → ℤ}
    {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b)
    (hΩ : ∀ i, (Ω i).Nonempty) :
    ∃! x : Domain Ω, ∀ r : Fin (peelLen Ω), (x (v r)).1 ≠ a r := by
  let S : Fin n → Finset (Fin (peelLen Ω)) := fun i ↦ Finset.univ.filter (fun r ↦ v r = i)
  let A : Fin n → Finset ℤ := fun i ↦ (S i).image a
  have hA_sub : ∀ i, A i ⊆ Ω i := by
    intro i z hz
    rcases Finset.mem_image.mp hz with ⟨r, hr, rfl⟩
    have hv : v r = i := (Finset.mem_filter.mp hr).2
    exact hv ▸ h.mem_domain r
  have hA_inj : ∀ i, Set.InjOn a (S i) := by
    intro i r₁ hr₁ r₂ hr₂ heq
    by_contra hne
    have h1 : v r₁ = i := (Finset.mem_filter.mp hr₁).2
    have h2 : v r₂ = i := (Finset.mem_filter.mp hr₂).2
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact peelingData_inj_on_coord h hlt (h1.trans h2.symm) heq
    · exact peelingData_inj_on_coord h hlt (h2.trans h1.symm) heq.symm
  have hdiff_one : ∀ i, (Ω i \ A i).card = 1 := by
    intro i
    rw [Finset.card_sdiff_of_subset (hA_sub i), Finset.card_image_of_injOn (hA_inj i),
      peelingData_count_eq_card_sub_one h hΩ i]
    have hpos := (hΩ i).card_pos
    omega
  have hex_coord : ∀ i : Fin n, ∃! z : {y : ℤ // y ∈ Ω i}, ∀ r, v r = i → z.1 ≠ a r := by
    intro i
    obtain ⟨u, hu⟩ := Finset.card_eq_one.mp (hdiff_one i)
    have hu_mem : u ∈ Ω i \ A i := hu ▸ Finset.mem_singleton_self u
    have hu_sdiff := Finset.mem_sdiff.mp hu_mem
    refine ⟨⟨u, hu_sdiff.1⟩, fun r hr hne ↦ ?_, fun z hz ↦ ?_⟩
    · apply hu_sdiff.2
      exact Finset.mem_image.mpr ⟨r, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hr⟩, hne.symm⟩
    · ext
      have hz_mem : z.1 ∈ Ω i \ A i := by
        rw [Finset.mem_sdiff]
        refine ⟨z.2, fun hzA ↦ ?_⟩
        rcases Finset.mem_image.mp hzA with ⟨r, hr, hzr⟩
        exact hz r (Finset.mem_filter.mp hr).2 hzr.symm
      rw [hu, Finset.mem_singleton] at hz_mem
      exact hz_mem
  refine ⟨fun i ↦ (hex_coord i).choose, fun r ↦ ?_, fun x hx ↦ ?_⟩
  · exact (hex_coord (v r)).choose_spec.1 r rfl
  · ext i
    exact congrArg Subtype.val ((hex_coord i).choose_spec.2 (x i) fun r hr ↦ hr ▸ hx r)

/-- Peeling characterization of softly nested canalizing functions: a
real-valued function on a nonempty integer box domain `Ω` is SNC if and only if there exists valid
peeling data `(v, a, b)` of length `peelLen Ω`. -/
theorem prop_charac {n : ℕ} (Ω : Fin n → Finset ℤ) (hΩ : ∀ i, (Ω i).Nonempty)
    (f : Domain Ω → ℝ) :
    IsSoftlyNestedCanalizing Ω f ↔ ∃ v a b, IsPeelingData Ω f v a b :=
  isSoftlyNestedCanalizing_iff_exists_peeling hΩ

/-- The total peeling length `peelLen Ω` of a box domain `Ω` equals `(∑ i, (Ω i).card) - n`. -/
theorem prop_charac_peelLen {n : ℕ} (Ω : Fin n → Finset ℤ) :
    peelLen Ω = (∑ i, (Ω i).card) - n :=
  peelLen_def Ω

/-- Any valid peeling of `f : Domain Ω → β` on a nonempty box domain leaves a unique unpeeled
point in `Domain Ω`. -/
theorem prop_charac_unique_residual {n : ℕ} {β : Type*} {Ω : Fin n → Finset ℤ}
    {f : Domain Ω → β} (hΩ : ∀ i, (Ω i).Nonempty) {v : Fin (peelLen Ω) → Fin n}
    {a : Fin (peelLen Ω) → ℤ} {b : Fin (peelLen Ω) → β} (h : IsPeelingData Ω f v a b) :
    ∃! x : Domain Ω, ∀ r : Fin (peelLen Ω), (x (v r)).1 ≠ a r :=
  peelingData_existsUnique_unpeeled h hΩ

end PeelingCharac

/-! ### Section 2.1b: Multivalued NC Implies SNC -/

section NCImpliesSNC

private lemma isSoftlyNestedCanalizing_of_peel_lower {n : ℕ} {β : Type*} (i : Fin n) (u : ℤ)
    (b : β) :
    ∀ (m : ℕ) (Ω : Fin n → Finset ℤ) (f : Domain Ω → β),
      (∀ j, (Ω j).Nonempty) → ((Ω i).filter (· ≤ u)).card = m →
      (Ω i \ (Ω i).filter (· ≤ u)).Nonempty →
      (∀ x : Domain Ω, (x i).1 ≤ u → f x = b) →
      (∀ hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)) j ⊆ Ω j,
        IsSoftlyNestedCanalizing (Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)))
          (subsetFun hsub f)) →
      IsSoftlyNestedCanalizing Ω f
  | 0, Ω, f, _, hm, _, _, hrest => by
      have hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)) j ⊆ Ω j := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [Finset.sdiff_subset]
        · simp [hji]
      have hzero : (Ω i).filter (· ≤ u) = ∅ := Finset.card_eq_zero.mp hm
      have heq : Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)) = Ω := by
        ext j x
        by_cases hji : j = i
        · subst hji; simp [hzero]
        · simp [hji]
      exact (hrest hsub).congr_domain heq fun x₁ x₂ hx ↦
        congrArg f (by ext j; exact hx j)
  | m + 1, Ω, f, hΩ, hm, hrem, hval, hrest => by
      have hS_ne : ((Ω i).filter (· ≤ u)).Nonempty :=
        Finset.card_pos.mp (by omega)
      let a := (Ω i).min' (hΩ i)
      have ha_mem : a ∈ Ω i := Finset.min'_mem _ (hΩ i)
      have ha_S : a ∈ (Ω i).filter (· ≤ u) := by
        obtain ⟨s, hs⟩ := hS_ne
        have hs' := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨ha_mem, le_trans (Finset.min'_le _ _ hs'.1) hs'.2⟩
      have hrem_w : (Ω i \ (Ω i).filter (· ≤ u)).Nonempty := hrem
      obtain ⟨w, hw⟩ := hrem
      have hw' := Finset.mem_sdiff.mp hw
      have hwa : w ≠ a := fun h ↦ hw'.2 (h ▸ ha_S)
      have hi2 : 2 ≤ (Ω i).card :=
        Finset.one_lt_card.mpr ⟨a, ha_mem, w, hw'.1, hwa.symm⟩
      have hgt : 1 < Fintype.card (Domain Ω) := (one_lt_card_domain_iff Ω hΩ).mpr ⟨i, hi2⟩
      refine .step Ω f hΩ hgt i hi2 a ha_mem (Or.inl rfl) b
        (fun x hx ↦ hval x (hx ▸ (Finset.mem_filter.mp ha_S).2)) ?_
      let Ω' := restrictDomain Ω i a
      have hm' : ((Ω' i).filter (· ≤ u)).card = m := by
        have hfilt : (Ω' i).filter (· ≤ u) = ((Ω i).filter (· ≤ u)).erase a := by
          ext z
          simp only [Ω', restrictDomain_same, Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt, Finset.card_erase_of_mem ha_S, hm]
        simp
      have hsdiff_eq : Ω' i \ (Ω' i).filter (· ≤ u) = Ω i \ (Ω i).filter (· ≤ u) := by
        ext z
        by_cases hza : z = a
        · subst hza
          simp [Ω', restrictDomain_same, ha_S]
        · simp [Ω', restrictDomain_same, hza]
      have hupd_eq : Function.update Ω' i (Ω' i \ (Ω' i).filter (· ≤ u)) =
          Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)) := by
        ext j z
        by_cases hji : j = i
        · subst hji; simp [hsdiff_eq]
        · simp [Ω', hji]
      refine isSoftlyNestedCanalizing_of_peel_lower i u b m Ω' (restrictFun Ω i a f)
        (restrictDomain_nonempty hΩ hi2 a) hm' (hsdiff_eq ▸ hrem_w)
        (fun x hx ↦ hval (restrictIncl Ω i a x) hx) (fun hsub' ↦ ?_)
      have hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (· ≤ u)) j ⊆ Ω j := by
        intro j
        rw [← hupd_eq]
        exact subset_trans (hsub' j) (restrictDomain_subset Ω i a j)
      exact (hrest hsub).congr_domain hupd_eq.symm fun x₁ x₂ hx ↦ by
        simp only [subsetFun_apply, restrictFun_apply]
        exact congrArg f (by ext j; exact hx j)

private lemma isSoftlyNestedCanalizing_of_peel_upper {n : ℕ} {β : Type*} (i : Fin n) (l : ℤ)
    (b : β) :
    ∀ (m : ℕ) (Ω : Fin n → Finset ℤ) (f : Domain Ω → β),
      (∀ j, (Ω j).Nonempty) → ((Ω i).filter (l ≤ ·)).card = m →
      (Ω i \ (Ω i).filter (l ≤ ·)).Nonempty →
      (∀ x : Domain Ω, l ≤ (x i).1 → f x = b) →
      (∀ hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)) j ⊆ Ω j,
        IsSoftlyNestedCanalizing (Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)))
          (subsetFun hsub f)) →
      IsSoftlyNestedCanalizing Ω f
  | 0, Ω, f, _, hm, _, _, hrest => by
      have hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)) j ⊆ Ω j := by
        intro j
        by_cases hji : j = i
        · subst hji; simp [Finset.sdiff_subset]
        · simp [hji]
      have hzero : (Ω i).filter (l ≤ ·) = ∅ := Finset.card_eq_zero.mp hm
      have heq : Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)) = Ω := by
        ext j x
        by_cases hji : j = i
        · subst hji; simp [hzero]
        · simp [hji]
      exact (hrest hsub).congr_domain heq fun x₁ x₂ hx ↦
        congrArg f (by ext j; exact hx j)
  | m + 1, Ω, f, hΩ, hm, hrem, hval, hrest => by
      have hS_ne : ((Ω i).filter (l ≤ ·)).Nonempty :=
        Finset.card_pos.mp (by omega)
      let a := (Ω i).max' (hΩ i)
      have ha_mem : a ∈ Ω i := Finset.max'_mem _ (hΩ i)
      have ha_S : a ∈ (Ω i).filter (l ≤ ·) := by
        obtain ⟨s, hs⟩ := hS_ne
        have hs' := Finset.mem_filter.mp hs
        exact Finset.mem_filter.mpr ⟨ha_mem, le_trans hs'.2 (Finset.le_max' _ _ hs'.1)⟩
      have hrem_w : (Ω i \ (Ω i).filter (l ≤ ·)).Nonempty := hrem
      obtain ⟨w, hw⟩ := hrem
      have hw' := Finset.mem_sdiff.mp hw
      have hwa : w ≠ a := fun h ↦ hw'.2 (h ▸ ha_S)
      have hi2 : 2 ≤ (Ω i).card :=
        Finset.one_lt_card.mpr ⟨a, ha_mem, w, hw'.1, hwa.symm⟩
      have hgt : 1 < Fintype.card (Domain Ω) := (one_lt_card_domain_iff Ω hΩ).mpr ⟨i, hi2⟩
      refine .step Ω f hΩ hgt i hi2 a ha_mem (Or.inr rfl) b
        (fun x hx ↦ hval x (hx ▸ (Finset.mem_filter.mp ha_S).2)) ?_
      let Ω' := restrictDomain Ω i a
      have hm' : ((Ω' i).filter (l ≤ ·)).card = m := by
        have hfilt : (Ω' i).filter (l ≤ ·) = ((Ω i).filter (l ≤ ·)).erase a := by
          ext z
          simp only [Ω', restrictDomain_same, Finset.mem_filter, Finset.mem_erase]
          tauto
        rw [hfilt, Finset.card_erase_of_mem ha_S, hm]
        simp
      have hsdiff_eq : Ω' i \ (Ω' i).filter (l ≤ ·) = Ω i \ (Ω i).filter (l ≤ ·) := by
        ext z
        by_cases hza : z = a
        · subst hza
          simp [Ω', restrictDomain_same, ha_S]
        · simp [Ω', restrictDomain_same, hza]
      have hupd_eq : Function.update Ω' i (Ω' i \ (Ω' i).filter (l ≤ ·)) =
          Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)) := by
        ext j z
        by_cases hji : j = i
        · subst hji; simp [hsdiff_eq]
        · simp [Ω', hji]
      refine isSoftlyNestedCanalizing_of_peel_upper i l b m Ω' (restrictFun Ω i a f)
        (restrictDomain_nonempty hΩ hi2 a) hm' (hsdiff_eq ▸ hrem_w)
        (fun x hx ↦ hval (restrictIncl Ω i a x) hx) (fun hsub' ↦ ?_)
      have hsub : ∀ j, Function.update Ω i (Ω i \ (Ω i).filter (l ≤ ·)) j ⊆ Ω j := by
        intro j
        rw [← hupd_eq]
        exact subset_trans (hsub' j) (restrictDomain_subset Ω i a j)
      exact (hrest hsub).congr_domain hupd_eq.symm fun x₁ x₂ hx ↦ by
        simp only [subsetFun_apply, restrictFun_apply]
        exact congrArg f (by ext j; exact hx j)

/-- Every mixed-arity NC function is SNC. -/
theorem isSoftlyNestedCanalizing_of_isMixedNC {n m : ℕ} {k : Fin n → ℕ} {hn : 0 < n}
    {f : ((i : Fin n) → Fin (k i)) → Fin m} (hnc : IsMixedNC hn f) :
    IsSoftlyNestedCanalizingFun f := by
  have hk2 : ∀ i, 2 ≤ k i := hnc.two_le_arity
  obtain ⟨σ, A, c, hseg, _, heval⟩ := hnc
  let AInt : (r : Fin n) → Finset ℤ := fun r ↦ (A r).image (fun y : Fin (k (σ r)) ↦ (y : ℤ))
  let stage : ℕ → Fin n → Finset ℤ := fun t i ↦
    if (σ.symm i : ℕ) < t then intRange (k i) \ AInt (σ.symm i) else intRange (k i)
  have hstage_sub : ∀ t i, stage t i ⊆ intRange (k i) := by
    intro t i
    dsimp only [stage]
    split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.Subset.rfl
  have hstage_ne : ∀ t i, (stage t i).Nonempty := by
    intro t i
    dsimp only [stage]
    split_ifs
    · obtain ⟨y, hy⟩ := isSegment_compl_nonempty (hseg (σ.symm i))
      have hlt : (y : ℕ) < k i := by simpa using y.isLt
      refine ⟨(y : ℤ), Finset.mem_sdiff.mpr ⟨?_, fun hyA ↦ ?_⟩⟩
      · exact mem_intRange_iff.mpr ⟨Int.natCast_nonneg y, Int.ofNat_lt.mpr hlt⟩
      · rcases Finset.mem_image.mp hyA with ⟨y', hy', heq⟩
        have hyy' : y' = y := by ext; omega
        exact hy (hyy' ▸ hy')
    · exact intRange_nonempty (by have := hk2 i; omega)
  suffices h : ∀ d t : ℕ, t + d = n →
      IsSoftlyNestedCanalizing (stage t) (subsetFun (hstage_sub t) (liftFun f)) by
    have h0 := h n 0 (zero_add n)
    have hstage0 : stage 0 = fun i ↦ intRange (k i) := by
      ext i z
      simp [stage]
    refine (isSoftlyNestedCanalizingFun_def f).mpr ?_
    exact h0.congr_domain hstage0 fun x₁ x₂ hx ↦ by
      simp only [subsetFun_apply]
      exact congrArg (liftFun f) (by ext j; exact hx j)
  intro d
  induction d with
  | zero =>
      intro t ht
      have htn : t = n := by omega
      have hconst : subsetFun (hstage_sub t) (liftFun f) = fun _ ↦ c ⟨n, by omega⟩ := by
        funext x
        simp only [subsetFun_apply, liftFun_apply]
        refine (heval _).2 fun j hj ↦ ?_
        have hlt : (j : ℕ) < t := by rw [htn]; exact j.isLt
        have hstage_j : stage t (σ j) = intRange (k (σ j)) \ AInt j := by
          dsimp only [stage]
          simp [hlt]
        have hmem : (x (σ j)).1 ∈ intRange (k (σ j)) \ AInt j := hstage_j ▸ (x (σ j)).2
        rw [Finset.mem_sdiff] at hmem
        apply hmem.2
        refine Finset.mem_image.mpr ⟨_, hj, ?_⟩
        exact coe_finEquivIntRange_symm (subsetIncl (hstage_sub t) x (σ j))
      rw [hconst]
      exact isSoftlyNestedCanalizing_const (stage t) (hstage_ne t) (c ⟨n, by omega⟩)
  | succ d ih =>
      intro t ht
      have htn : t < n := by omega
      let r₀ : Fin n := ⟨t, htn⟩
      let i₀ := σ r₀
      have hstage_i₀ : stage t i₀ = intRange (k i₀) := by
        dsimp only [stage, i₀]
        rw [σ.symm_apply_apply]
        simp [r₀]
      have hcompl_ne : (stage t i₀ \ AInt r₀).Nonempty := by
        rw [hstage_i₀]
        obtain ⟨y, hy⟩ := isSegment_compl_nonempty (hseg r₀)
        refine ⟨(y : ℤ), Finset.mem_sdiff.mpr ⟨?_, fun hyA ↦ ?_⟩⟩
        · exact mem_intRange_iff.mpr ⟨Int.natCast_nonneg y, Int.ofNat_lt.mpr y.isLt⟩
        · rcases Finset.mem_image.mp hyA with ⟨y', hy', heq'⟩
          have hyy' : y' = y := by ext; omega
          exact hy (hyy' ▸ hy')
      have hupd_stage :
          Function.update (stage t) i₀ (stage t i₀ \ AInt r₀) = stage (t + 1) := by
        ext j
        by_cases hji : j = i₀
        · subst hji
          rw [Function.update_self, hstage_i₀]
          dsimp only [stage]
          rw [σ.symm_apply_apply]
          simp [r₀]
        · rw [Function.update_of_ne hji]
          dsimp only [stage]
          have hne_symm : (σ.symm j : ℕ) ≠ t := by
            intro heq
            apply hji
            have hjr : σ.symm j = r₀ := Fin.ext heq
            simpa [i₀] using congrArg σ hjr
          have hiff : (σ.symm j : ℕ) < t ↔ (σ.symm j : ℕ) < t + 1 := by omega
          simp [hiff]
      have hcan_seg : ∀ x : Domain (stage t), (x i₀).1 ∈ AInt r₀ →
          subsetFun (hstage_sub t) (liftFun f) x = c r₀.castSucc := by
        intro x hxA
        simp only [subsetFun_apply, liftFun_apply]
        refine (heval _).1 r₀ (fun j hj hmiss ↦ ?_) ?_
        · have hj_lt : (j : ℕ) < t := Fin.lt_def.mp hj
          have hstage_j : stage t (σ j) = intRange (k (σ j)) \ AInt j := by
            dsimp only [stage]
            simp [hj_lt]
          have hmem : (x (σ j)).1 ∈ intRange (k (σ j)) \ AInt j := hstage_j ▸ (x (σ j)).2
          rw [Finset.mem_sdiff] at hmem
          apply hmem.2
          refine Finset.mem_image.mpr ⟨_, hmiss, ?_⟩
          exact coe_finEquivIntRange_symm (subsetIncl (hstage_sub t) x (σ j))
        · rcases Finset.mem_image.mp hxA with ⟨y, hy, hyx⟩
          have heq : y = finEquivIntRange.symm (subsetIncl (hstage_sub t) x i₀) := by
            ext
            have hcoe := coe_finEquivIntRange_symm (subsetIncl (hstage_sub t) x i₀)
            simp only [subsetIncl_apply_coe] at hcoe
            omega
          simpa [i₀] using heq ▸ hy
      have ih_next := ih (t + 1) (by omega)
      have hki₀ : k (σ r₀) = k i₀ := rfl
      rcases (hseg r₀).2.2 with ⟨u, hu⟩ | ⟨l, hl⟩
      · have hfilt : AInt r₀ = (stage t i₀).filter (· ≤ (u : ℤ)) := by
          rw [hstage_i₀]
          ext z
          simp only [AInt, hu, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_intRange_iff]
          refine ⟨?_, fun ⟨⟨hz0, hzk⟩, hzu⟩ ↦
              ⟨⟨z.toNat, by rw [hki₀]; omega⟩, ?_, Int.toNat_of_nonneg hz0⟩⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨⟨Int.natCast_nonneg y, Int.ofNat_lt.mpr y.isLt⟩, Int.ofNat_le.mpr hy⟩
          · change z.toNat ≤ (u : ℕ)
            omega
        rw [hfilt] at hcompl_ne hupd_stage
        refine isSoftlyNestedCanalizing_of_peel_lower i₀ (u : ℤ) (c r₀.castSucc) _ (stage t)
          (subsetFun (hstage_sub t) (liftFun f)) (hstage_ne t) rfl hcompl_ne
          (fun x hx ↦ hcan_seg x (hfilt ▸ Finset.mem_filter.mpr ⟨(x i₀).2, hx⟩)) ?_
        intro _
        exact ih_next.congr_domain hupd_stage.symm fun x₁ x₂ hx ↦ by
          simp only [subsetFun_apply]
          exact congrArg (liftFun f) (by ext j; exact hx j)
      · have hfilt : AInt r₀ = (stage t i₀).filter ((l : ℤ) ≤ ·) := by
          rw [hstage_i₀]
          ext z
          simp only [AInt, hl, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and,
            mem_intRange_iff]
          refine ⟨?_, fun ⟨⟨hz0, hzk⟩, hlz⟩ ↦
              ⟨⟨z.toNat, by rw [hki₀]; omega⟩, ?_, Int.toNat_of_nonneg hz0⟩⟩
          · rintro ⟨y, hy, rfl⟩
            exact ⟨⟨Int.natCast_nonneg y, Int.ofNat_lt.mpr y.isLt⟩, Int.ofNat_le.mpr hy⟩
          · change (l : ℕ) ≤ z.toNat
            omega
        rw [hfilt] at hcompl_ne hupd_stage
        refine isSoftlyNestedCanalizing_of_peel_upper i₀ (l : ℤ) (c r₀.castSucc) _ (stage t)
          (subsetFun (hstage_sub t) (liftFun f)) (hstage_ne t) rfl hcompl_ne
          (fun x hx ↦ hcan_seg x (hfilt ▸ Finset.mem_filter.mpr ⟨(x i₀).2, hx⟩)) ?_
        intro _
        exact ih_next.congr_domain hupd_stage.symm fun x₁ x₂ hx ↦ by
          simp only [subsetFun_apply]
          exact congrArg (liftFun f) (by ext j; exact hx j)

/-- Every uniform-arity multivalued NC function is SNC. -/
theorem isSoftlyNestedCanalizing_of_isMultivaluedNC {n k : ℕ} {hn : 0 < n}
    {f : (Fin n → Fin k) → Fin k} (hnc : IsMultivaluedNC hn f) :
    IsSoftlyNestedCanalizingFun f :=
  isSoftlyNestedCanalizing_of_isMixedNC hnc.isMixedNC

/-- If `zmodFunToFin f` is multivalued NC, then `liftZModFun f` is SNC. -/
theorem isSoftlyNestedCanalizing_liftZModFun_of_isMultivaluedNC {n k : ℕ} [NeZero k] {hn : 0 < n}
    {f : (Fin n → ZMod k) → ZMod k} (hnc : IsMultivaluedNC hn (zmodFunToFin f)) :
    IsSoftlyNestedCanalizing (fun _ : Fin n ↦ intRange k) (liftZModFun f) := by
  have hsnc := ((isSoftlyNestedCanalizingFun_def _).mp
    (isSoftlyNestedCanalizing_of_isMultivaluedNC hnc)).comp (ZMod.finEquiv k)
  refine hsnc.of_fun_eq fun x ↦ ?_
  simp only [Function.comp_apply, liftFun_apply, zmodFunToFin_apply, liftZModFun_apply,
    RingEquiv.apply_symm_apply]

/-- Every multivalued nested canalizing function `f : (Fin n → ZMod k) → ZMod k` ($n > 0$,
$k \ge 2$) lifts to a softly nested canalizing function on `intRange k`. -/
theorem prop_ncsnc {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (f : (Fin n → ZMod k) → ZMod k)
    (hnc : IsMultivaluedNC hn (@zmodFunToFin n k ⟨by omega⟩ f)) :
    IsSoftlyNestedCanalizing (fun _ ↦ intRange k) (@liftZModFun n k ⟨by omega⟩ _ f) := by
  have : NeZero k := ⟨by omega⟩
  exact isSoftlyNestedCanalizing_liftZModFun_of_isMultivaluedNC hnc

/-- Every multivalued nested canalizing function `f : (Fin n → Fin k) → Fin k` ($n > 0$) is
softly nested canalizing. -/
theorem prop_ncsnc_fin {n k : ℕ} {hn : 0 < n} {f : (Fin n → Fin k) → Fin k}
    (hnc : IsMultivaluedNC hn f) :
    IsSoftlyNestedCanalizingFun f :=
  isSoftlyNestedCanalizing_of_isMultivaluedNC hnc

/-- Every multivalued NC network `F : (Fin n → Fin k) → (Fin n → Fin k)` ($n > 0$) is SNC. -/
theorem prop_ncsnc_net {n k : ℕ} {hn : 0 < n} {F : (Fin n → Fin k) → (Fin n → Fin k)}
    (hF : ∀ j : Fin n, IsMultivaluedNC hn (fun x ↦ F x j)) :
    IsSoftlyNestedCanalizingNet F :=
  (isSoftlyNestedCanalizingNet_def F).mpr fun j ↦
    isSoftlyNestedCanalizing_of_isMultivaluedNC (hF j)

/-- Every multivalued NC network on `(Fin n → ZMod k)` ($n > 0$, $k \ge 2$) transports to an SNC
network on `(Fin n → Fin k)`. -/
theorem prop_ncsnc_net_zmod {n k : ℕ} (hn : 0 < n) (hk : 2 ≤ k)
    (F : (Fin n → ZMod k) → (Fin n → ZMod k))
    (hF : ∀ j : Fin n, IsMultivaluedNC hn (@zmodFunToFin n k ⟨by omega⟩ (fun x ↦ F x j))) :
    IsSoftlyNestedCanalizingNet (fun x j ↦ @zmodFunToFin n k ⟨by omega⟩ (fun y ↦ F y j) x) := by
  have : NeZero k := ⟨by omega⟩
  exact (isSoftlyNestedCanalizingNet_def _).mpr fun j ↦
    isSoftlyNestedCanalizing_of_isMultivaluedNC (hF j)

end NCImpliesSNC

end Papers.arxiv_2305_13766
