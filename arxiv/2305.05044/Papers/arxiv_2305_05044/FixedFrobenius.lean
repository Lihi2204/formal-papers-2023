module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juan Ignacio García-García, Daniel
   Marín-Aragón, Adrián Sánchez-Loureiro, Alberto Vigneron-Tenorio, "Some properties of affine
   $\mathcal C$-semigroups", arXiv:2305.05044, https://arxiv.org/abs/2305.05044. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_05044.Defs
public import Papers.arxiv_2305_05044.Orders
public import Papers.arxiv_2305_05044.FundamentalGaps

/-!
# Computing All $\mathcal{C}$-Semigroups with a Given Frobenius Vector

This module formalizes Section 6 of García-García, Marín-Aragón, Sánchez-Loureiro, and
Vigneron-Tenorio (*Some properties of affine $\mathcal{C}$-semigroups*, `arXiv:2305.05044`),
corresponding to `\label{sec:CsemigroupsGivenFrobenius}` and Algorithm 4:

- Adjoining the Frobenius vector $F(S)$ to a $\mathcal{C}$-semigroup $S$ yields a
  $\mathcal{C}$-semigroup $S \cup \{F(S)\}$ of which $F(S)$ is a minimal generator
  (`isCSemigroup_adjoin_frobenius`, `frobeniusVector_mem_minGens_adjoin`).
- Every $\mathcal{C}$-semigroup $S$ with Frobenius vector $\mathbf{f} = F(S)$ admits an
  ascending/descending chain $\mathcal{C} = S_0 \supsetneq S_1 \supsetneq \cdots \supsetneq S_t = S$
  obtained by iteratively removing minimal generators $\mathbf{s}_i \preceq \mathbf{f}$ with
  $\mathbf{s}_t = \mathbf{f}$ (`exists_ascending_chain_to_cone`).
- Soundness, completeness, and finiteness of Algorithm 4 (`IsFixedFrobeniusOutput`,
  `isFixedFrobeniusOutput_sound`, `isFixedFrobeniusOutput_complete`,
  `finite_cSemigroups_with_frobeniusVector`, `finite_fixedFrobeniusOutput`).
-/

namespace Papers.arxiv_2305_05044

private lemma isCSemigroup_self {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) : IsCSemigroup C C where
  cone := hC
  le := le_rfl
  finite_gaps := by simp

private lemma minGens_congr {p : ℕ} {S₁ S₂ : AddSubmonoid (Fin p → ℕ)}
    (h : S₁ = S₂) (h₁ : S₁.FG) (h₂ : S₂.FG) :
    minGens S₁ h₁ = minGens S₂ h₂ := by
  subst h
  rfl

private lemma removeMinGen_congr {p : ℕ} {S₁ S₂ : AddSubmonoid (Fin p → ℕ)}
    (h : S₁ = S₂) (h₁ : S₁.FG) (h₂ : S₂.FG) {x : Fin p → ℕ}
    (hx₁ : x ∈ minGens S₁ h₁) (hx₂ : x ∈ minGens S₂ h₂) :
    removeMinGen S₁ h₁ x hx₁ = removeMinGen S₂ h₂ x hx₂ := by
  subst h
  rfl

@[expose] public section

/-! ### Adjoining the Frobenius vector and the chain to the cone -/

/-- The Frobenius vector `f = F(S)` is always a special gap of `S`. -/
lemma frobeniusVector_mem_specialGapSet {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    f ∈ specialGapSet C S := by
  refine ⟨⟨hf.1, fun s hsS hs0 ↦ ?_⟩, ?_⟩
  · by_contra hnotS
    have hgap : f + s ∈ gapSet C S := ⟨add_mem hf.1.1 (hS.le hsS), hnotS⟩
    have hle := hf.2 (f + s) hgap
    have hlt : ordSyn m f < ordSyn m (f + s) := by
      rw [map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m s).mpr hs0)
    exact not_lt_of_ge hle hlt
  · by_contra hnotS
    have hgap : 2 • f ∈ gapSet C S := ⟨nsmul_mem hf.1.1 2, hnotS⟩
    have hle := hf.2 (2 • f) hgap
    have hlt : ordSyn m f < ordSyn m (2 • f) := by
      rw [two_nsmul, map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m f).mpr hf.ne_zero)
    exact not_lt_of_ge hle hlt

/-- Adjoining the Frobenius vector `f` to `S` forms the submonoid `S ∪ {f}`. -/
def adjoinFrobenius {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) : AddSubmonoid (Fin p → ℕ) :=
  insertSpecialGap C S f (frobeniusVector_mem_specialGapSet hS hf)

/-- Carrier of `adjoinFrobenius`. -/
@[simp]
lemma coe_adjoinFrobenius {p : ℕ} (C S : AddSubmonoid (Fin p → ℕ))
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    (adjoinFrobenius C S hS hf : Set (Fin p → ℕ)) = insert f (S : Set (Fin p → ℕ)) :=
  rfl

/-- `adjoinFrobenius C S hS hf` is a `C`-semigroup. -/
theorem isCSemigroup_adjoinFrobenius {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    IsCSemigroup C (adjoinFrobenius C S hS hf) :=
  isCSemigroup_insertSpecialGap hS f (frobeniusVector_mem_specialGapSet hS hf)

/-- The Frobenius vector `f` is a minimal generator of `S ∪ {f}`. -/
theorem frobeniusVector_mem_minGens_adjoin {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    f ∈ minGens (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf).fg := by
  rw [mem_minGens_iff]
  refine ⟨Set.mem_insert f _, hf.ne_zero, fun a ha b hb hab ↦ ?_⟩
  rcases Set.mem_insert_iff.mp ha with ha_eq | haS <;>
    rcases Set.mem_insert_iff.mp hb with hb_eq | hbS
  · exfalso
    rw [ha_eq, hb_eq] at hab
    have hlt : ordSyn m f < ordSyn m (f + f) := by
      rw [map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m f).mpr hf.ne_zero)
    rw [hab] at hlt
    exact (lt_irrefl _) hlt
  · right
    by_contra hb0
    rw [ha_eq] at hab
    have hlt : ordSyn m f < ordSyn m (f + b) := by
      rw [map_add]
      exact lt_add_of_pos_right _ ((zero_lt_ordSyn_iff m b).mpr hb0)
    rw [hab] at hlt
    exact (lt_irrefl _) hlt
  · left
    by_contra ha0
    rw [hb_eq] at hab
    have hlt : ordSyn m f < ordSyn m (a + f) := by
      rw [map_add]
      exact lt_add_of_pos_left _ ((zero_lt_ordSyn_iff m a).mpr ha0)
    rw [hab] at hlt
    exact (lt_irrefl _) hlt
  · exact (hf.1.2 (hab ▸ add_mem haS hbS)).elim

/-- Removing `f` from `S ∪ {f}` recovers `S`. -/
lemma removeMinGen_adjoinFrobenius {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    removeMinGen (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf).fg f
      (frobeniusVector_mem_minGens_adjoin hS hf) = S := by
  ext y
  simp only [mem_removeMinGen_iff]
  change (y ∈ insert f (S : Set (Fin p → ℕ)) ∧ y ≠ f) ↔ y ∈ S
  constructor
  · rintro ⟨hy_eq | hyS, hne⟩
    · exact (hne hy_eq).elim
    · exact hyS
  · intro hyS
    exact ⟨Or.inr hyS, fun hyf ↦ hf.1.2 (hyf ▸ hyS)⟩

/-- Gap set of `S ∪ {f}` is `gapSet C S \ {f}`. -/
lemma gapSet_adjoinFrobenius {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    gapSet C (adjoinFrobenius C S hS hf) = gapSet C S \ {f} := by
  ext y
  rw [Set.mem_sdiff, mem_gapSet_iff, mem_gapSet_iff]
  change (y ∈ C ∧ y ∉ (adjoinFrobenius C S hS hf : Set (Fin p → ℕ))) ↔
    (y ∈ C ∧ y ∉ S) ∧ y ∉ ({f} : Set (Fin p → ℕ))
  rw [coe_adjoinFrobenius, Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
  tauto

/-- Genus of `S ∪ {f}` is `genus C S hS - 1`. -/
lemma genus_adjoinFrobenius {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hS : IsCSemigroup C S) {m : MonomialOrder (Fin p)} {f : Fin p → ℕ}
    (hf : IsFrobeniusVector C S m f) :
    genus C (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf) + 1 =
      genus C S hS := by
  have hgaps : gaps C S hS =
      insert f (gaps C (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf)) := by
    ext y
    simp only [mem_gaps_iff, Finset.mem_insert, gapSet_adjoinFrobenius, Set.mem_sdiff,
      Set.mem_singleton_iff]
    by_cases hyf : y = f
    · subst hyf; simp [hf.1]
    · simp [hyf]
  have hf_not : f ∉ gaps C (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf) := by
    simp [mem_gaps_iff, gapSet_adjoinFrobenius]
  rw [genus_def, genus_def, hgaps, Finset.card_insert_of_notMem hf_not]

end

private lemma exists_chain_to_cone_aux {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (m : MonomialOrder (Fin p)) :
    ∀ (g : ℕ) (S : AddSubmonoid (Fin p → ℕ)) (hS : IsCSemigroup C S)
      (f : Fin p → ℕ) (hf : IsFrobeniusVector C S m f), genus C S hS = g + 1 →
      ∃ ys : List (Fin p → ℕ),
        ys.length = g ∧
        (∀ y ∈ ys, ordSyn m y ≤ ordSyn m f) ∧
        ∀ k ≤ ys.length,
          ∃ (S_k : AddSubmonoid (Fin p → ℕ)) (hS_k : IsCSemigroup C S_k),
            (S_k : Set (Fin p → ℕ)) = removeList C (ys.take k) ∧
            (k = ys.length → S_k = adjoinFrobenius C S hS hf) ∧
            ∀ hk : k < ys.length,
              ∃ hy : ys[k] ∈ minGens S_k hS_k.fg,
                (removeMinGen S_k hS_k.fg ys[k] hy : Set (Fin p → ℕ)) =
                  removeList C (ys.take (k + 1))
  | 0, S, hS, f, hf, hg => by
    let S' := adjoinFrobenius C S hS hf
    have hS' : IsCSemigroup C S' := isCSemigroup_adjoinFrobenius hS hf
    have h1 := genus_adjoinFrobenius hS hf
    have hg0 : genus C S' hS' = 0 := by
      change genus C (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf) = 0
      omega
    have hS'_eq_C : S' = C := by
      ext y
      refine ⟨fun hy ↦ hS'.le hy, fun hyC ↦ ?_⟩
      by_contra hyS'
      have hy_gap : y ∈ gaps C S' hS' := mem_gaps_iff.mpr ⟨hyC, hyS'⟩
      have hpos : 0 < (gaps C S' hS').card := Finset.card_pos.mpr ⟨y, hy_gap⟩
      rw [← genus_def, hg0] at hpos
      exact (Nat.lt_irrefl 0) hpos
    refine ⟨[], rfl, fun _ hy ↦ by simp at hy, fun k hk ↦ ?_⟩
    have hk0 : k = 0 := Nat.eq_zero_of_le_zero hk
    subst hk0
    refine ⟨C, isCSemigroup_self hC, by rw [removeList_def]; simp, fun _ ↦ hS'_eq_C.symm,
      fun hk_lt ↦ by simp at hk_lt⟩
  | g + 1, S, hS, f, hf, hg => by
    let S' := adjoinFrobenius C S hS hf
    have hS' : IsCSemigroup C S' := isCSemigroup_adjoinFrobenius hS hf
    have h1 := genus_adjoinFrobenius hS hf
    have hg' : genus C S' hS' = g + 1 := by
      change genus C (adjoinFrobenius C S hS hf) (isCSemigroup_adjoinFrobenius hS hf) = g + 1
      omega
    have hne' : (gaps C S' hS').Nonempty := by
      rw [← Finset.card_pos, ← genus_def, hg']
      exact Nat.succ_pos g
    let f' := frobeniusVector C S' hS' m hne'
    have hf' : IsFrobeniusVector C S' m f' := isFrobeniusVector_frobeniusVector C S' hS' m hne'
    have hf'_le_f : ordSyn m f' ≤ ordSyn m f := by
      have hf'_gap : f' ∈ gapSet C S := by
        have h := hf'.1
        rw [gapSet_adjoinFrobenius] at h
        exact h.1
      exact hf.2 f' hf'_gap
    obtain ⟨ys, hlen, hys_le, hchain⟩ := exists_chain_to_cone_aux hC m g S' hS' f' hf' hg'
    let S'' := adjoinFrobenius C S' hS' hf'
    have hS'' : IsCSemigroup C S'' := isCSemigroup_adjoinFrobenius hS' hf'
    have hf'_min : f' ∈ minGens S'' hS''.fg := frobeniusVector_mem_minGens_adjoin hS' hf'
    refine ⟨ys ++ [f'], by simp [hlen], fun y hy ↦ ?_, fun k hk ↦ ?_⟩
    · rcases List.mem_append.mp hy with hy_ys | hy_last
      · exact (hys_le y hy_ys).trans hf'_le_f
      · rw [List.mem_singleton] at hy_last
        subst hy_last
        exact hf'_le_f
    · simp only [List.length_append, List.length_singleton] at hk
      rcases Nat.of_le_succ hk with hk_le | rfl
      · obtain ⟨S_k, hS_k, hSk_eq, hSk_end, hSk_step⟩ := hchain k hk_le
        have htake_k : (ys ++ [f']).take k = ys.take k := List.take_append_of_le_length hk_le
        refine ⟨S_k, hS_k, by rw [htake_k]; exact hSk_eq,
          fun h_eq ↦ by simp [hlen] at h_eq; omega, fun hk_lt ↦ ?_⟩
        simp only [List.length_append, List.length_singleton] at hk_lt
        rcases Nat.lt_succ_iff_lt_or_eq.mp hk_lt with hk_lt_ys | rfl
        · obtain ⟨hy, hstep_eq⟩ := hSk_step hk_lt_ys
          have hget : (ys ++ [f'])[k] = ys[k] := List.getElem_append_left hk_lt_ys
          have htake_k1 : (ys ++ [f']).take (k + 1) = ys.take (k + 1) :=
            List.take_append_of_le_length hk_lt_ys
          have hy' : (ys ++ [f'])[k] ∈ minGens S_k hS_k.fg := by rwa [hget]
          refine ⟨hy', ?_⟩
          have hrem_eq : removeMinGen S_k hS_k.fg (ys ++ [f'])[k] hy' =
              removeMinGen S_k hS_k.fg ys[k] hy := by
            ext w
            simp only [mem_removeMinGen_iff, hget]
          rw [hrem_eq, htake_k1, hstep_eq]
        · obtain ⟨S_end, hS_end, hEnd_eq, hEnd_is, _⟩ := hchain ys.length le_rfl
          have hSk_eq_End : S_k = S_end := SetLike.coe_injective (hSk_eq.trans hEnd_eq.symm)
          have hEnd_S'' : S_end = S'' := hEnd_is rfl
          have hSk_S'' : S_k = S'' := hSk_eq_End.trans hEnd_S''
          have hget : (ys ++ [f'])[ys.length] = f' := by simp
          have hy : (ys ++ [f'])[ys.length] ∈ minGens S_k hS_k.fg := by
            rw [hget]
            subst hSk_S''
            exact hf'_min
          refine ⟨hy, ?_⟩
          have hrem : removeMinGen S_k hS_k.fg (ys ++ [f'])[ys.length] hy = S' := by
            subst hSk_S''
            simp only [hget]
            exact removeMinGen_adjoinFrobenius hS' hf'
          have htake_ys1 : (ys ++ [f']).take (ys.length + 1) = ys ++ [f'] := by
            rw [← List.length_singleton (a := f'), ← List.length_append, List.take_length]
          rw [hrem, htake_ys1]
          ext w
          rw [mem_removeList_iff]
          have hw_end : w ∈ (S'' : Set (Fin p → ℕ)) ↔ w ∈ removeList C (ys.take ys.length) := by
            rw [← hEnd_S'', hEnd_eq]
          rw [List.take_length] at hw_end
          simp only [S'', coe_adjoinFrobenius, Set.mem_insert_iff, List.mem_append,
            List.mem_singleton, not_or] at hw_end ⊢
          constructor
          · intro hwS'
            have hw_rem := hw_end.mp (Or.inr hwS')
            rw [mem_removeList_iff] at hw_rem
            exact ⟨hw_rem.1, hw_rem.2, fun hwf' ↦ hf'.1.2 (hwf' ▸ hwS')⟩
          · rintro ⟨hwC, hw_not_ys, hwf'⟩
            rcases hw_end.mpr (mem_removeList_iff.mpr ⟨hwC, hw_not_ys⟩) with rfl | hwS'
            · exact (hwf' rfl).elim
            · exact hwS'
      · refine ⟨S', hS', ?_, fun _ ↦ rfl, fun hk_lt ↦ ?_⟩
        · have htake_all : (ys ++ [f']).take (ys.length + 1) = ys ++ [f'] := by
            rw [← List.length_singleton (a := f'), ← List.length_append, List.take_length]
          rw [htake_all]
          ext w
          rw [mem_removeList_iff]
          obtain ⟨S_end, hS_end, hEnd_eq, hEnd_is, _⟩ := hchain ys.length le_rfl
          have hEnd_S'' : S_end = S'' := hEnd_is rfl
          have hw_end : w ∈ (S'' : Set (Fin p → ℕ)) ↔ w ∈ removeList C (ys.take ys.length) := by
            rw [← hEnd_S'', hEnd_eq]
          rw [List.take_length] at hw_end
          simp only [S'', coe_adjoinFrobenius, Set.mem_insert_iff, List.mem_append,
            List.mem_singleton, not_or] at hw_end ⊢
          constructor
          · intro hwS'
            have hw_rem := hw_end.mp (Or.inr hwS')
            rw [mem_removeList_iff] at hw_rem
            exact ⟨hw_rem.1, hw_rem.2, fun hwf' ↦ hf'.1.2 (hwf' ▸ hwS')⟩
          · rintro ⟨hwC, hw_not_ys, hwf'⟩
            rcases hw_end.mpr (mem_removeList_iff.mpr ⟨hwC, hw_not_ys⟩) with rfl | hwS'
            · exact (hwf' rfl).elim
            · exact hwS'
        · exfalso
          simp at hk_lt

@[expose] public section

/-- **Ascending/descending chain to the cone** (`arXiv:2305.05044`, Section 6, lines 596–600):
for any `C`-semigroup `S` with Frobenius vector `f = F(S)`, there exists a list `ys` of elements
`y ≼ f` (of length `genus C S hS - 1`) such that starting from `S_0 = C` and iteratively
removing minimal generators `ys[k]` yields `S' = S ∪ {f}`, and removing `f ∈ minGens S'` yields
`S`. -/
theorem exists_ascending_chain_to_cone {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) :
    ∃ ys : List (Fin p → ℕ),
      ys.length + 1 = genus C S hS ∧
      (∀ y ∈ ys, ordSyn m y ≤ ordSyn m f) ∧
      ∀ k ≤ ys.length,
        ∃ (S_k : AddSubmonoid (Fin p → ℕ)) (hS_k : IsCSemigroup C S_k),
          (S_k : Set (Fin p → ℕ)) = removeList C (ys.take k) ∧
          (k = ys.length →
            ∃ hf_min : f ∈ minGens S_k hS_k.fg,
              removeMinGen S_k hS_k.fg f hf_min = S) ∧
          ∀ hk : k < ys.length,
            ∃ hy : ys[k] ∈ minGens S_k hS_k.fg,
              (removeMinGen S_k hS_k.fg ys[k] hy : Set (Fin p → ℕ)) =
                removeList C (ys.take (k + 1)) := by
  have hg_pos : 0 < genus C S hS := by
    rw [genus_def, Finset.card_pos]
    exact ⟨f, mem_gaps_iff.mpr hf.1⟩
  obtain ⟨g, hg⟩ := Nat.exists_eq_succ_of_ne_zero hg_pos.ne'
  obtain ⟨ys, hlen, hys_le, hchain⟩ := exists_chain_to_cone_aux hC m g S hS f hf hg
  refine ⟨ys, by omega, hys_le, fun k hk ↦ ?_⟩
  obtain ⟨S_k, hS_k, hSk_eq, hSk_end, hSk_step⟩ := hchain k hk
  refine ⟨S_k, hS_k, hSk_eq, fun h_eq ↦ ?_, hSk_step⟩
  have hSk_S' : S_k = adjoinFrobenius C S hS hf := hSk_end h_eq
  refine ⟨?_, ?_⟩
  · subst hSk_S'
    exact frobeniusVector_mem_minGens_adjoin hS hf
  · subst hSk_S'
    exact removeMinGen_adjoinFrobenius hS hf

/-! ### Algorithm 4: computing all $\mathcal{C}$-semigroups with fixed Frobenius vector -/

/-- Single generator-removal transition of Algorithm 4:
from a finite generating set `Λ` of `S = closure Λ`, choose `s ∈ Λ` with `s ≼ f` and form the
minimal generating set `Λ''` of `S \ {s}`. -/
def fixedFrobeniusStep {p : ℕ} (m : MonomialOrder (Fin p)) (f : Fin p → ℕ)
    (Λ Λ'' : Finset (Fin p → ℕ)) : Prop :=
  ∃ s ∈ Λ, ordSyn m s ≤ ordSyn m f ∧
    ∃ (hS : (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))).FG)
      (hs : s ∈ minGens (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))) hS),
      Λ'' = minGens (removeMinGen (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))) hS s hs)
        (removeMinGen_fg hS hs)

/-- Reachable minimal generating sets in the search queue `T` of Algorithm 4 starting from
`Λ_C = minGens C hC.fg`. -/
inductive FixedFrobeniusReachable {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) : Finset (Fin p → ℕ) → Prop
  | root : FixedFrobeniusReachable C hC m f (minGens C hC.fg)
  | step {Λ Λ'' : Finset (Fin p → ℕ)} :
      FixedFrobeniusReachable C hC m f Λ →
      fixedFrobeniusStep m f Λ Λ'' →
      FixedFrobeniusReachable C hC m f Λ''

/-- Output predicate of Algorithm 4: minimal generating sets `Λ''` emitted into `G` when `s = f`
is removed from a reachable generating set `Λ`. -/
def IsFixedFrobeniusOutput {p : ℕ} (C : AddSubmonoid (Fin p → ℕ)) (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) (Λ'' : Finset (Fin p → ℕ)) : Prop :=
  ∃ Λ, FixedFrobeniusReachable C hC m f Λ ∧
    ∃ (hS : (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))).FG)
      (hf_min : f ∈ minGens (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))) hS),
      Λ'' = minGens (removeMinGen (AddSubmonoid.closure (Λ : Set (Fin p → ℕ))) hS f hf_min)
        (removeMinGen_fg hS hf_min)

/-- Every reachable generating set in Algorithm 4 is the minimal generating set of a
`C`-semigroup whose gaps are bounded above by `f` under `m`. -/
lemma fixedFrobeniusReachable_spec {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) {Λ : Finset (Fin p → ℕ)}
    (hreach : FixedFrobeniusReachable C hC m f Λ) :
    ∃ (S : AddSubmonoid (Fin p → ℕ)) (hS : IsCSemigroup C S),
      Λ = minGens S hS.fg ∧
      ∀ x ∈ gapSet C S, ordSyn m x ≤ ordSyn m f := by
  induction hreach with
  | root =>
    refine ⟨C, isCSemigroup_self hC, rfl, fun x hx ↦ ?_⟩
    rw [mem_gapSet_iff] at hx
    exact (hx.2 hx.1).elim
  | @step Λ Λ'' _ hstep ih =>
    obtain ⟨S, hS, rfl, hgaps_le⟩ := ih
    obtain ⟨s, _, hs_le, hCl_fg, hs_min, rfl⟩ := hstep
    let S_cl := AddSubmonoid.closure ((minGens S hS.fg : Finset (Fin p → ℕ)) : Set (Fin p → ℕ))
    have hCl_eq : S_cl = S := closure_minGens hS.fg
    have hS_cl_C : IsCSemigroup C S_cl := by
      rw [hCl_eq]
      exact hS
    let S' := removeMinGen S_cl hCl_fg s hs_min
    have hS' : IsCSemigroup C S' := isCSemigroup_removeMinGen hS_cl_C s hs_min
    refine ⟨S', hS', rfl, fun x hx ↦ ?_⟩
    have hx_eq : x = s ∨ x ∈ gapSet C S_cl := by
      rw [mem_gapSet_iff] at hx ⊢
      simp only [S', mem_removeMinGen_iff, not_and_or, not_ne_iff] at hx
      by_cases hxs : x = s
      · exact Or.inl hxs
      · exact Or.inr ⟨hx.1, fun hmem ↦ hx.2.elim (fun hnot ↦ hnot hmem) hxs⟩
    rcases hx_eq with rfl | hx_old
    · exact hs_le
    · rw [hCl_eq] at hx_old
      exact hgaps_le x hx_old

/-- **Soundness of Algorithm 4** (`arXiv:2305.05044`, Section 6, `\ref{C_semigruop_fixed_Frob}`):
every minimal generating set `Λ''` output by Algorithm 4 generates a `C`-semigroup `S` with
Frobenius vector `f` and minimal generating set `Λ''`. -/
theorem isFixedFrobeniusOutput_sound {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) (f : Fin p → ℕ) {Λ'' : Finset (Fin p → ℕ)}
    (hout : IsFixedFrobeniusOutput C hC m f Λ'') :
    ∃ (S : AddSubmonoid (Fin p → ℕ)) (hS : IsCSemigroup C S),
      IsFrobeniusVector C S m f ∧ Λ'' = minGens S hS.fg := by
  obtain ⟨Λ, hreach, hCl_fg, hf_min, rfl⟩ := hout
  obtain ⟨S₀, hS₀, rfl, hgaps_le⟩ := fixedFrobeniusReachable_spec hC m f hreach
  let S_cl :=
    AddSubmonoid.closure ((minGens S₀ hS₀.fg : Finset (Fin p → ℕ)) : Set (Fin p → ℕ))
  have hCl_eq : S_cl = S₀ := closure_minGens hS₀.fg
  have hS_cl_C : IsCSemigroup C S_cl := by
    rw [hCl_eq]
    exact hS₀
  let S := removeMinGen S_cl hCl_fg f hf_min
  have hS : IsCSemigroup C S := isCSemigroup_removeMinGen hS_cl_C f hf_min
  have hf_in_Scl : f ∈ S_cl := ((mem_minGens_iff hCl_fg).mp hf_min).1
  refine ⟨S, hS, ⟨?_, fun x hx ↦ ?_⟩, rfl⟩
  · rw [mem_gapSet_iff]
    simp only [S, mem_removeMinGen_iff, ne_eq, not_true_eq_false, and_false,
      not_false_eq_true, and_true]
    exact hS_cl_C.le hf_in_Scl
  · have hx_eq : x = f ∨ x ∈ gapSet C S_cl := by
      rw [mem_gapSet_iff] at hx ⊢
      simp only [S, mem_removeMinGen_iff, not_and_or, not_ne_iff] at hx
      by_cases hxf : x = f
      · exact Or.inl hxf
      · exact Or.inr ⟨hx.1, fun hmem ↦ hx.2.elim (fun hnot ↦ hnot hmem) hxf⟩
    rcases hx_eq with rfl | hx_old
    · exact le_rfl
    · rw [hCl_eq] at hx_old
      exact hgaps_le x hx_old

/-- **Completeness of Algorithm 4** (`arXiv:2305.05044`, Section 6, `\ref{C_semigruop_fixed_Frob}`):
for every `C`-semigroup `S` with Frobenius vector `f`, its minimal generating set `minGens S hS.fg`
is produced by Algorithm 4. -/
theorem isFixedFrobeniusOutput_complete {p : ℕ} {C S : AddSubmonoid (Fin p → ℕ)}
    (hC : IsIntegerCone C) (hS : IsCSemigroup C S) (m : MonomialOrder (Fin p))
    {f : Fin p → ℕ} (hf : IsFrobeniusVector C S m f) :
    IsFixedFrobeniusOutput C hC m f (minGens S hS.fg) := by
  obtain ⟨ys, _, hys_le, hchain⟩ := exists_ascending_chain_to_cone hC hS m hf
  have hreach_prefix : ∀ k ≤ ys.length,
      ∃ (S_k : AddSubmonoid (Fin p → ℕ)) (hS_k : IsCSemigroup C S_k),
        (S_k : Set (Fin p → ℕ)) = removeList C (ys.take k) ∧
        FixedFrobeniusReachable C hC m f (minGens S_k hS_k.fg) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨C, isCSemigroup_self hC, by rw [removeList_def]; simp, .root⟩
    | succ k ih =>
      intro hk_succ
      obtain ⟨S_k, hS_k, hSk_eq, hreach_k⟩ := ih (Nat.le_of_succ_le hk_succ)
      obtain ⟨S_k', hS_k', hSk'_eq, _, hSk'_step⟩ := hchain k (Nat.le_of_succ_le hk_succ)
      have hSk_eq' : S_k' = S_k := SetLike.coe_injective (hSk'_eq.trans hSk_eq.symm)
      obtain ⟨hy_min, hrem_eq⟩ := hSk'_step hk_succ
      have hy_min_k : ys[k] ∈ minGens S_k hS_k.fg := by
        subst hSk_eq'; exact hy_min
      let S_next := removeMinGen S_k hS_k.fg ys[k] hy_min_k
      have hS_next : IsCSemigroup C S_next := isCSemigroup_removeMinGen hS_k ys[k] hy_min_k
      have hS_next_eq : (S_next : Set (Fin p → ℕ)) = removeList C (ys.take (k + 1)) := by
        have hrem' : (removeMinGen S_k hS_k.fg ys[k] hy_min_k : Set (Fin p → ℕ)) =
            removeList C (ys.take (k + 1)) := by
          subst hSk_eq'; exact hrem_eq
        exact hrem'
      refine ⟨S_next, hS_next, hS_next_eq, .step hreach_k ?_⟩
      let S_cl :=
        AddSubmonoid.closure ((minGens S_k hS_k.fg : Finset (Fin p → ℕ)) : Set (Fin p → ℕ))
      have hCl_fg : S_cl.FG := AddSubmonoid.isAddFG_iff.mpr ⟨minGens S_k hS_k.fg, rfl⟩
      have hCl_eq : S_cl = S_k := closure_minGens hS_k.fg
      have hy_min_cl : ys[k] ∈ minGens S_cl hCl_fg := by
        rw [minGens_congr hCl_eq hCl_fg hS_k.fg]
        exact hy_min_k
      refine ⟨ys[k], hy_min_k, hys_le ys[k] (List.getElem_mem hk_succ), hCl_fg, hy_min_cl, ?_⟩
      exact (minGens_congr
        (removeMinGen_congr hCl_eq hCl_fg hS_k.fg hy_min_cl hy_min_k)
        (removeMinGen_fg hCl_fg hy_min_cl)
        (removeMinGen_fg hS_k.fg hy_min_k)).symm
  obtain ⟨S_end, hS_end, hEnd_eq, hreach_end⟩ := hreach_prefix ys.length le_rfl
  obtain ⟨S_end', hS_end', hEnd'_eq, hEnd'_is, _⟩ := hchain ys.length le_rfl
  have hEnd_eq' : S_end' = S_end := SetLike.coe_injective (hEnd'_eq.trans hEnd_eq.symm)
  obtain ⟨hf_min', hrem_S'⟩ := hEnd'_is rfl
  have hf_min_end : f ∈ minGens S_end hS_end.fg := by
    subst hEnd_eq'; exact hf_min'
  have hrem_S : removeMinGen S_end hS_end.fg f hf_min_end = S := by
    subst hEnd_eq'; exact hrem_S'
  let S_cl :=
    AddSubmonoid.closure ((minGens S_end hS_end.fg : Finset (Fin p → ℕ)) : Set (Fin p → ℕ))
  have hCl_fg : S_cl.FG := AddSubmonoid.isAddFG_iff.mpr ⟨minGens S_end hS_end.fg, rfl⟩
  have hCl_eq : S_cl = S_end := closure_minGens hS_end.fg
  have hf_min_cl : f ∈ minGens S_cl hCl_fg := by
    rw [minGens_congr hCl_eq hCl_fg hS_end.fg]
    exact hf_min_end
  refine ⟨minGens S_end hS_end.fg, hreach_end, hCl_fg, hf_min_cl, ?_⟩
  have hrem_cl : removeMinGen S_cl hCl_fg f hf_min_cl = S :=
    (removeMinGen_congr hCl_eq hCl_fg hS_end.fg hf_min_cl hf_min_end).trans hrem_S
  exact (minGens_congr hrem_cl (removeMinGen_fg hCl_fg hf_min_cl) hS.fg).symm

/-- Under `HasFiniteInitialSegments m`, there are only finitely many `C`-semigroups with
Frobenius vector `f` (and finitely many minimal generating sets produced by Algorithm 4). -/
theorem finite_cSemigroups_with_frobeniusVector {p : ℕ} (C : AddSubmonoid (Fin p → ℕ))
    (m : MonomialOrder (Fin p)) (hfin : HasFiniteInitialSegments m) (f : Fin p → ℕ) :
    {S : AddSubmonoid (Fin p → ℕ) | IsCSemigroup C S ∧ IsFrobeniusVector C S m f}.Finite := by
  let I : Set (Fin p → ℕ) := {x ∈ C | ordSyn m x ≤ ordSyn m f}
  have hI_fin : I.Finite := (hfin f).subset fun _ hx ↦ hx.2
  have hinj : Set.InjOn (gapSet C)
      {S : AddSubmonoid (Fin p → ℕ) | IsCSemigroup C S ∧ IsFrobeniusVector C S m f} := by
    intro S₁ hS₁ S₂ hS₂ hgap_eq
    ext x
    constructor
    · intro hxS₁
      by_contra hxS₂
      have hx_gap₂ : x ∈ gapSet C S₂ := ⟨hS₁.1.le hxS₁, hxS₂⟩
      rw [← hgap_eq] at hx_gap₂
      exact hx_gap₂.2 hxS₁
    · intro hxS₂
      by_contra hxS₁
      have hx_gap₁ : x ∈ gapSet C S₁ := ⟨hS₂.1.le hxS₂, hxS₁⟩
      rw [hgap_eq] at hx_gap₁
      exact hx_gap₁.2 hxS₂
  have hmaps : Set.MapsTo (gapSet C)
      {S : AddSubmonoid (Fin p → ℕ) | IsCSemigroup C S ∧ IsFrobeniusVector C S m f}
      (Set.powerset I) := by
    intro S hS x hx
    exact ⟨hx.1, hS.2.2 x hx⟩
  exact (hI_fin.powerset.subset (Set.image_subset_iff.mpr hmaps)).of_finite_image hinj

/-- Under `HasFiniteInitialSegments m`, the set of minimal generating sets emitted by Algorithm 4
is finite. -/
theorem finite_fixedFrobeniusOutput {p : ℕ} {C : AddSubmonoid (Fin p → ℕ)} (hC : IsIntegerCone C)
    (m : MonomialOrder (Fin p)) (hfin : HasFiniteInitialSegments m) (f : Fin p → ℕ) :
    {Λ : Finset (Fin p → ℕ) | IsFixedFrobeniusOutput C hC m f Λ}.Finite := by
  let Semis := {S : AddSubmonoid (Fin p → ℕ) | IsCSemigroup C S ∧ IsFrobeniusVector C S m f}
  have hSemis_fin : Semis.Finite := finite_cSemigroups_with_frobeniusVector C m hfin f
  let toMinGens : Semis → Finset (Fin p → ℕ) := fun S ↦ minGens S.1 S.2.1.fg
  have hrange : {Λ : Finset (Fin p → ℕ) | IsFixedFrobeniusOutput C hC m f Λ} ⊆
      Set.range toMinGens := by
    intro Λ hΛ
    obtain ⟨S, hS, hf, rfl⟩ := isFixedFrobeniusOutput_sound hC m f hΛ
    exact ⟨⟨S, hS, hf⟩, rfl⟩
  have : Finite Semis := hSemis_fin.to_subtype
  exact (Set.finite_range toMinGens).subset hrange

end

end Papers.arxiv_2305_05044
