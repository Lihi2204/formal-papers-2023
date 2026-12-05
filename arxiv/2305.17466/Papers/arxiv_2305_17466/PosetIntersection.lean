module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vyacheslav Yu. Shaprynskiǐ, "Semiring
   identities in the semigroup $B_0$", arXiv:2305.17466v1, https://arxiv.org/abs/2305.17466v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_17466.RareOrder

/-!
# Chain–Antichain Intersection in the Rare-Letter Poset (Lemma 5)

This module formalizes Lemma 5 (`\label{finite poset}`) from Section 2 of Vyacheslav Yu.
Shaprynskiǐ, *Semiring identities in the semigroup $B_0$* (`arXiv:2305.17466`): for any
non-degenerate polynomial $\mathbf{p}$ ($R(\mathbf{p}) \ne \varnothing$), every maximal chain
$C$ and every maximal antichain $A$ in $(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$
have nonempty intersection (`maxChain_inter_maxAntichain_nonempty`), together with a compiling
counterexample showing that non-degeneracy is necessary (`lemma5_counterexample_degenerate`).

## Main declarations

- `lemma5_counterexample_degenerate`: degenerate polynomial $\mathbf{p} = x_0^2$ where $C = A =
  \varnothing$ have empty intersection.
- `maxChain_inter_maxAntichain_nonempty`: repaired Lemma 5 for non-degenerate polynomials.

## Source correspondence

- Source: `main.tex` (`arXiv:2305.17466`).
- Lemma 5 (`\label{finite poset}`, lines 242–255): `lemma5_counterexample_degenerate`,
  `maxChain_inter_maxAntichain_nonempty`.

## Formalization notes

- **Lemma 5 (`\label{finite poset}`, line 243)**: Stated in `arXiv:2305.17466` without the
  hypothesis that $\mathbf{p}$ is non-degenerate ($R(\mathbf{p}) \ne \varnothing$). When
  $R(\mathbf{p}) = \varnothing$ (e.g., $\mathbf{p} = x_0^2$), the empty set is both a maximal chain
  and a maximal antichain of $R(\mathbf{p})$ with empty intersection
  (`lemma5_counterexample_degenerate`). Adding `¬ IsDegenerate p` repairs the statement
  (`maxChain_inter_maxAntichain_nonempty`). See `Papers/arxiv-2305.17466/README.md`
  (`## Formalization Notes`).
-/

@[expose] public section

universe u

open FirstOrder FirstOrder.Language AddIdempSemiring

namespace Papers.arxiv_2305_17466

section PosetIntersection

variable {α : Type u}

private lemma finset_chain_min' {P : Type*} [PartialOrder P] (S : Finset P) (hne : S.Nonempty)
    (hch : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ S, ∀ a ∈ S, m ≤ a := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, Finset.mem_singleton_self x, fun a ha ↦ le_of_eq (Finset.mem_singleton.mp ha).symm⟩
    · obtain ⟨m, hmS, hm⟩ := ih hs fun a ha b hb ↦
        hch a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hch x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hmS) with hxm | hmx
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact le_rfl
        · exact le_trans hxm (hm a has)
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hmx
        · exact hm a has

private lemma finset_chain_max' {P : Type*} [PartialOrder P] (S : Finset P) (hne : S.Nonempty)
    (hch : ∀ a ∈ S, ∀ b ∈ S, a ≤ b ∨ b ≤ a) :
    ∃ m ∈ S, ∀ a ∈ S, a ≤ m := by
  classical
  induction S using Finset.induction_on with
  | empty => exact (Finset.not_nonempty_empty hne).elim
  | @insert x s hx ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨x, Finset.mem_singleton_self x, fun a ha ↦ le_of_eq (Finset.mem_singleton.mp ha)⟩
    · obtain ⟨m, hmS, hm⟩ := ih hs fun a ha b hb ↦
        hch a (Finset.mem_insert_of_mem ha) b (Finset.mem_insert_of_mem hb)
      rcases hch x (Finset.mem_insert_self x s) m (Finset.mem_insert_of_mem hmS) with hxm | hmx
      · refine ⟨m, Finset.mem_insert_of_mem hmS, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact hxm
        · exact hm a has
      · refine ⟨x, Finset.mem_insert_self x s, fun a ha ↦ ?_⟩
        rcases Finset.mem_insert.mp ha with rfl | has
        · exact le_rfl
        · exact le_trans (hm a has) hmx

/-- **Counterexample to unguarded Lemma 5** (`\label{finite poset}`, line 243): for the
degenerate polynomial $\mathbf{p} = x_0^2$, the rare-letter set $R(\mathbf{p})$ is empty, so
$C = \varnothing$ is a maximal chain and $A = \varnothing$ is a maximal antichain in
$(R(\mathbf{p}), \xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$, yet $C \cap A = \varnothing$. -/
theorem lemma5_counterexample_degenerate :
    let p : addIdempSemiring.Term (Fin 1) := powSuccTerm (.var 0) 1
    IsDegenerate p ∧
      IsMaxChain (fun a b : RarePoset p ↦ a ≤ b) (∅ : Set (RarePoset p)) ∧
      IsMaxAntichain (fun a b : RarePoset p ↦ a ≤ b) (∅ : Set (RarePoset p)) ∧
      ((∅ : Set (RarePoset p)) ∩ ∅ = ∅) := by
  intro p
  have hdeg : IsDegenerate p := by
    rw [isDegenerate_def, Finset.eq_empty_iff_forall_notMem]
    intro x hx
    fin_cases x
    have hw : SigmaLe p (FreeSemigroup.of (0 : Fin 1) * FreeSemigroup.of 0).toTerm :=
      sigmaLe_of_mem_wordSupport (by simp [p, Term.wordSupport_mulTerm])
    exact (mem_rareLetters.mp hx).2 _ hw ⟨[], [], [], rfl⟩
  have hemp : IsEmpty (RarePoset p) :=
    ⟨fun a ↦ (Finset.eq_empty_iff_forall_notMem.mp hdeg) a.1 a.2⟩
  refine ⟨hdeg, ⟨fun _ h ↦ False.elim h, fun t _ _ ↦ Set.eq_empty_of_isEmpty t |>.symm⟩,
    ⟨fun _ h ↦ False.elim h, fun t _ _ ↦ Set.eq_empty_of_isEmpty t |>.symm⟩, Set.empty_inter _⟩

/-- **Repaired Lemma 5** (`\label{finite poset}`): For any non-degenerate polynomial $\mathbf{p}$,
every maximal chain $C$ and every maximal antichain $A$ in $(R(\mathbf{p}),
\xrightarrow{\mathbf{p}}|_{R(\mathbf{p})})$ have nonempty intersection. -/
theorem maxChain_inter_maxAntichain_nonempty [DecidableEq α] {p : addIdempSemiring.Term α}
    (hnd : ¬ IsDegenerate p) {C A : Set (RarePoset p)}
    (hC : IsMaxChain (fun a b : RarePoset p ↦ a ≤ b) C)
    (hA : IsMaxAntichain (fun a b : RarePoset p ↦ a ≤ b) A) :
    (C ∩ A).Nonempty := by
  classical
  by_contra hdisj
  rw [Set.not_nonempty_iff_eq_empty] at hdisj
  have hdisj' : ∀ a, a ∈ C → a ∈ A → False := fun a haC haA ↦ by
    have hmem : a ∈ C ∩ A := ⟨haC, haA⟩
    rw [hdisj] at hmem; exact hmem
  have hR_ne : (rareLetters p).Nonempty := Finset.nonempty_iff_ne_empty.mpr hnd
  rcases hR_ne with ⟨r₀, hr₀⟩
  have hC_ne : C.Nonempty := by
    by_contra hCe
    rw [Set.not_nonempty_iff_eq_empty] at hCe
    have heq := hC.2 (Set.subsingleton_singleton (a := (⟨r₀, hr₀⟩ : RarePoset p))).isChain
      (by rw [hCe]; exact Set.empty_subset _)
    have hmem : (⟨r₀, hr₀⟩ : RarePoset p) ∈ C := heq ▸ Set.mem_singleton _
    rw [hCe] at hmem; exact hmem
  let Cfin : Finset (RarePoset p) := C.toFinset
  have hCfin_ne : Cfin.Nonempty := Set.toFinset_nonempty.mpr hC_ne
  obtain ⟨x₀, hx₀Cfin, hx₀_min_fin⟩ := finset_chain_min' Cfin hCfin_ne fun a ha b hb ↦ by
    by_cases hab : a = b
    · exact Or.inl (le_of_eq hab)
    · exact hC.1 (Set.mem_toFinset.mp ha) (Set.mem_toFinset.mp hb) hab
  have hx₀C : x₀ ∈ C := Set.mem_toFinset.mp hx₀Cfin
  have hx₀_min : ∀ c ∈ C, x₀ ≤ c := fun c hc ↦ hx₀_min_fin c (Set.mem_toFinset.mpr hc)
  have hno_below_x₀ : ∀ y ∈ A, ¬ (y ≤ x₀) := by
    intro y hyA hyx₀
    have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b) (insert y C) := by
      refine hC.1.insert fun c hc _ ↦ Or.inl (le_trans hyx₀ (hx₀_min c hc))
    have heq := hC.2 hch (Set.subset_insert _ _)
    exact hdisj' y (heq ▸ Set.mem_insert _ _) hyA
  have hex_above_x₀ : ∃ y₀ ∈ A, x₀ ≤ y₀ := by
    by_contra hno
    push Not at hno
    have hanti : IsAntichain (fun a b : RarePoset p ↦ a ≤ b) (insert x₀ A) := by
      intro a ha b hb hab hle
      rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
      · exact hab (ha_eq.trans hb_eq.symm)
      · exact hno b hb (ha_eq ▸ hle)
      · exact hno_below_x₀ a ha (hb_eq ▸ hle)
      · exact hA.1 ha hb hab hle
    have heq := hA.2 hanti (Set.subset_insert _ _)
    exact hdisj' x₀ hx₀C (heq ▸ Set.mem_insert _ _)
  let Sfin : Finset (RarePoset p) := Cfin.filter fun c ↦ ∃ y ∈ A, c ≤ y
  have hx₀S : x₀ ∈ Sfin := Finset.mem_filter.mpr ⟨hx₀Cfin, hex_above_x₀⟩
  obtain ⟨x, hxS, hx_max_Sfin⟩ := finset_chain_max' Sfin ⟨x₀, hx₀S⟩ fun a ha b hb ↦ by
    by_cases hab : a = b
    · exact Or.inl (le_of_eq hab)
    · exact hC.1 (Set.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        (Set.mem_toFinset.mp (Finset.mem_filter.mp hb).1) hab
  have hxC : x ∈ C := Set.mem_toFinset.mp (Finset.mem_filter.mp hxS).1
  rcases (Finset.mem_filter.mp hxS).2 with ⟨y, hyA, hxy⟩
  have hx_max_S : ∀ c ∈ C, (∃ y' ∈ A, c ≤ y') → c ≤ x := fun c hc hex ↦
    hx_max_Sfin c (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hc, hex⟩)
  have hex_gt_x : ∃ c ∈ C, x < c := by
    by_contra hno
    push Not at hno
    have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b) (insert y C) := by
      refine hC.1.insert fun c hc _ ↦ Or.inr ?_
      have hcx : c ≤ x := by
        by_cases hxc_eq : x = c
        · exact le_of_eq hxc_eq.symm
        · rcases hC.1 hxC hc hxc_eq with hxc | hcx
          · exact (hno c hc (lt_of_le_of_ne hxc hxc_eq)).elim
          · exact hcx
      exact le_trans hcx hxy
    have heq := hC.2 hch (Set.subset_insert _ _)
    exact hdisj' y (heq ▸ Set.mem_insert _ _) hyA
  let Ufin : Finset (RarePoset p) := Cfin.filter fun c ↦ x < c
  have hUfin_ne : Ufin.Nonempty := by
    rcases hex_gt_x with ⟨c, hcC, hxc⟩
    exact ⟨c, Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hcC, hxc⟩⟩
  obtain ⟨z, hzU, hz_min_Ufin⟩ := finset_chain_min' Ufin hUfin_ne fun a ha b hb ↦ by
    by_cases hab : a = b
    · exact Or.inl (le_of_eq hab)
    · exact hC.1 (Set.mem_toFinset.mp (Finset.mem_filter.mp ha).1)
        (Set.mem_toFinset.mp (Finset.mem_filter.mp hb).1) hab
  have hzC : z ∈ C := Set.mem_toFinset.mp (Finset.mem_filter.mp hzU).1
  have hxz_lt : x < z := (Finset.mem_filter.mp hzU).2
  have hcov : ∀ r : RarePoset p, ¬ (x < r ∧ r < z) := by
    rintro r ⟨hxr, hrz⟩
    have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b) (insert r C) := by
      refine hC.1.insert fun c hcC _ ↦ ?_
      by_cases hxc_eq : x = c
      · subst c; exact Or.inr (le_of_lt hxr)
      · rcases hC.1 hxC hcC hxc_eq with hxc | hcx
        · have hz_le_c : z ≤ c :=
            hz_min_Ufin c (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hcC,
              lt_of_le_of_ne hxc hxc_eq⟩)
          exact Or.inl (le_trans (le_of_lt hrz) hz_le_c)
        · exact Or.inr (le_trans hcx (le_of_lt hxr))
    have heq := hC.2 hch (Set.subset_insert _ _)
    have hrC : r ∈ C := heq ▸ Set.mem_insert _ _
    have hz_le_r : z ≤ r :=
      hz_min_Ufin r (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hrC, hxr⟩)
    exact not_lt_of_ge hz_le_r hrz
  have hex_comp_z : ∃ t ∈ A, t ≤ z := by
    by_contra hno
    push Not at hno
    have hanti : IsAntichain (fun a b : RarePoset p ↦ a ≤ b) (insert z A) := by
      intro a ha b hb hab hle
      rcases ha with ha_eq | ha <;> rcases hb with hb_eq | hb
      · exact hab (ha_eq.trans hb_eq.symm)
      · exact not_lt_of_ge (hx_max_S z hzC ⟨b, hb, ha_eq ▸ hle⟩) hxz_lt
      · exact hno a ha (hb_eq ▸ hle)
      · exact hA.1 ha hb hab hle
    have heq := hA.2 hanti (Set.subset_insert _ _)
    exact hdisj' z hzC (heq ▸ Set.mem_insert _ _)
  rcases hex_comp_z with ⟨t, htA, htz⟩
  have hxy_ne : x.1 ≠ y.1 := fun h ↦ hdisj' x hxC (Subtype.ext h ▸ hyA)
  have hxz_ne : x.1 ≠ z.1 := fun h ↦ ne_of_lt hxz_lt (Subtype.ext h)
  have htz_ne : t.1 ≠ z.1 := fun h ↦ hdisj' z hzC (Subtype.ext h ▸ htA)
  have hxy_le : x ≤ y := hxy
  have htz_le : t ≤ z := htz
  rcases hxy with heq1 | ⟨u, hu, u₁, u₂, u₃, hu_eq⟩
  · exact hxy_ne heq1
  · rcases le_of_lt hxz_lt with heq2 | ⟨v, hv, v₁, v₂, v₃, hv_eq⟩
    · exact hxz_ne heq2
    · rcases htz with heq3 | ⟨w, hw, w₁, w₂, w₃, hw_eq⟩
      · exact htz_ne heq3
      · have hv2_no : ∀ r ∈ v₂, ¬ IsRare p r := by
          intro r hr hrr
          let rc : RarePoset p := ⟨r, mem_rareLetters.mpr hrr⟩
          rcases List.append_of_mem hr with ⟨s₁, s₂, hv2_eq⟩
          have hxr : x ≤ rc := by
            dsimp [rc]
            exact Or.inr ⟨v, hv, v₁, s₁, s₂ ++ [z.1] ++ v₃,
              by simp [hv_eq, hv2_eq, List.append_assoc]⟩
          have hrz : rc ≤ z := by
            dsimp [rc]
            exact Or.inr ⟨v, hv, v₁ ++ [x.1] ++ s₁, s₂, v₃,
              by simp [hv_eq, hv2_eq, List.append_assoc]⟩
          have hxr_ne : x ≠ rc := fun h ↦ by
            have h1 : x.1 = r := congrArg Subtype.val h
            exact (mem_rareLetters.mp x.2).2 v hv
              ⟨v₁, s₁, s₂ ++ [z.1] ++ v₃, by simp [hv_eq, hv2_eq, h1, List.append_assoc]⟩
          have hrz_ne : rc ≠ z := fun h ↦ by
            have h1 : r = z.1 := congrArg Subtype.val h
            exact (mem_rareLetters.mp z.2).2 v hv
              ⟨v₁ ++ [x.1] ++ s₁, s₂, v₃, by simp [hv_eq, hv2_eq, h1, List.append_assoc]⟩
          exact hcov rc ⟨lt_of_le_of_ne hxr hxr_ne, lt_of_le_of_ne hrz hrz_ne⟩
        have hv_sq := squaring_lemma (v₁ ++ [x.1]) v₂ ([z.1] ++ v₃) (by simp) (by simp)
          (by have heq : FreeSemigroup.ofList ((v₁ ++ [x.1]) ++ v₂ ++ ([z.1] ++ v₃))
                (by simp) = v :=
                FreeSemigroup.toList_injective (by simp [hv_eq, List.append_assoc])
              rw [heq]; exact hv)
          hv2_no
        have hv_xz : SigmaLe p
            (FreeSemigroup.ofList ((v₁ ++ [x.1]) ++ ([z.1] ++ v₃)) (by simp)).toTerm :=
          sigmaLe_trans hv_sq
            (sigmaLe_sqList_infix (v₁ ++ [x.1]) v₂ ([z.1] ++ v₃) (by simp) (by simp))
        have hu_wrap : u = FreeSemigroup.wrapList u₁ (FreeSemigroup.of x.1) (u₂ ++ [y.1] ++ u₃) :=
          FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hu_eq)
        have hv_wrap_x : FreeSemigroup.ofList ((v₁ ++ [x.1]) ++ ([z.1] ++ v₃)) (by simp) =
            FreeSemigroup.wrapList v₁ (FreeSemigroup.of x.1) ([z.1] ++ v₃) :=
          FreeSemigroup.toList_injective (by simp [List.append_assoc])
        have hcross_x := sigmaLe_crossing_list u₁ (FreeSemigroup.of x.1) (u₂ ++ [y.1] ++ u₃)
          v₁ ([z.1] ++ v₃)
        have huxz : SigmaLe p
            (FreeSemigroup.wrapList u₁ (FreeSemigroup.of x.1) ([z.1] ++ v₃)).toTerm :=
          sigmaLe_trans (sigmaLe_add_of_sigmaLe (hu_wrap ▸ hu) (hv_wrap_x ▸ hv_xz)) hcross_x
        have huxz_wrap_z : FreeSemigroup.wrapList u₁ (FreeSemigroup.of x.1) ([z.1] ++ v₃) =
            FreeSemigroup.wrapList (u₁ ++ [x.1]) (FreeSemigroup.of z.1) v₃ :=
          FreeSemigroup.toList_injective (by simp [List.append_assoc])
        have hw_wrap_z : w = FreeSemigroup.wrapList (w₁ ++ [t.1] ++ w₂) (FreeSemigroup.of z.1) w₃ :=
          FreeSemigroup.toList_injective (by simpa [List.append_assoc] using hw_eq)
        have hcross_z := sigmaLe_crossing_list (u₁ ++ [x.1]) (FreeSemigroup.of z.1) v₃
          (w₁ ++ [t.1] ++ w₂) w₃
        have huxzw : SigmaLe p
            (FreeSemigroup.wrapList (u₁ ++ [x.1]) (FreeSemigroup.of z.1) w₃).toTerm :=
          sigmaLe_trans (sigmaLe_add_of_sigmaLe (huxz_wrap_z ▸ huxz) (hw_wrap_z ▸ hw)) hcross_z
        let X_w : FreeSemigroup α := FreeSemigroup.ofList (w₁ ++ [t.1] ++ w₂) (by simp)
        let Y_w : FreeSemigroup α := FreeSemigroup.ofList ([z.1] ++ w₃) (by simp)
        let Z_w : FreeSemigroup α := FreeSemigroup.ofList (u₁ ++ [x.1]) (by simp)
        let T_w : FreeSemigroup α := FreeSemigroup.ofList (u₂ ++ [y.1] ++ u₃) (by simp)
        have hXY : X_w * Y_w = w :=
          FreeSemigroup.toList_injective (by simp [X_w, Y_w, hw_eq, List.append_assoc])
        have hZY : Z_w * Y_w =
            FreeSemigroup.wrapList (u₁ ++ [x.1]) (FreeSemigroup.of z.1) w₃ :=
          FreeSemigroup.toList_injective (by simp [Z_w, Y_w, List.append_assoc])
        have hZT : Z_w * T_w = u :=
          FreeSemigroup.toList_injective (by simp [Z_w, T_w, hu_eq, List.append_assoc])
        have hsum3 : SigmaLe p
            (addTerm (addTerm (X_w * Y_w).toTerm (Z_w * Y_w).toTerm) (Z_w * T_w).toTerm) :=
          sigmaLe_add_of_sigmaLe
            (sigmaLe_add_of_sigmaLe (hXY ▸ hw) (hZY ▸ huxzw)) (hZT ▸ hu)
        have hrook := sigmaLe_rookMonoid X_w.toTerm Y_w.toTerm Z_w.toTerm T_w.toTerm
        have hconv_l : SigmaEq
            (addTerm (addTerm (X_w * Y_w).toTerm (Z_w * Y_w).toTerm) (Z_w * T_w).toTerm)
            (addTerm (addTerm (mulTerm X_w.toTerm Y_w.toTerm) (mulTerm Z_w.toTerm Y_w.toTerm))
              (mulTerm Z_w.toTerm T_w.toTerm)) :=
          sigmaEq_add (sigmaEq_add (sigmaEq_toTerm_mul X_w Y_w) (sigmaEq_toTerm_mul Z_w Y_w))
            (sigmaEq_toTerm_mul Z_w T_w)
        have hXT_mul : SigmaLe p (mulTerm X_w.toTerm T_w.toTerm) :=
          sigmaLe_trans (sigmaLe_congr (sigmaEq_refl p) hconv_l hsum3) hrook
        have hXT : SigmaLe p (X_w * T_w).toTerm :=
          sigmaLe_congr (sigmaEq_refl p) (sigmaEq_toTerm_mul X_w T_w).symm hXT_mul
        have hty : t ≤ y :=
          Or.inr ⟨X_w * T_w, hXT, w₁, w₂ ++ u₂, u₃, by simp [X_w, T_w, List.append_assoc]⟩
        by_cases hty_eq : t = y
        · subst y
          have hch : IsChain (fun a b : RarePoset p ↦ a ≤ b) (insert t C) := by
            refine hC.1.insert fun c hcC _ ↦ ?_
            by_cases hxc_eq : x = c
            · subst c; exact Or.inr hxy_le
            · rcases hC.1 hxC hcC hxc_eq with hxc | hcx
              · have hz_le_c : z ≤ c :=
                  hz_min_Ufin c (Finset.mem_filter.mpr ⟨Set.mem_toFinset.mpr hcC,
                    lt_of_le_of_ne hxc hxc_eq⟩)
                exact Or.inl (le_trans htz_le hz_le_c)
              · exact Or.inr (le_trans hcx hxy_le)
          have heq := hC.2 hch (Set.subset_insert _ _)
          exact hdisj' t (heq ▸ Set.mem_insert _ _) htA
        · exact hA.1 htA hyA hty_eq hty

end PosetIntersection

end Papers.arxiv_2305_17466
