module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeev Nutov, "Extending the primal-dual
   2-approximation algorithm beyond uncrossable set families", arXiv:2307.08270,
   https://arxiv.org/abs/2307.08270. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Papers.arxiv_2307_08270.Uncrossing

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

/-!
# Laminar Charging and Core-Degree Bounds (Lemmas 3 and 5)

Formalizes Lemma `\label{l:2C}` and Lemma `\label{l:local-ratio}` of Zeev Nutov, "Extending the
primal-dual 2-approximation algorithm beyond uncrossable set families" (`arXiv:2307.08270`).

## Main results

- `sum_cutDegree_le_two_card_sub_one_of_laminar` (Lemma `\label{l:2C}`): for laminar `ℒ ∪ 𝒞`
  with nonempty minimal family `𝒞 = cores (ℒ ∪ 𝒞)` and witness family `ℒ` for `J`,
  `∑ C ∈ 𝒞, d_J(C) ≤ 2 |𝒞| - 1`.
- `sum_cutDegree_cores_le` (Lemma `\label{l:local-ratio}`): for any inclusion-minimal cover `I`
  of a nonempty semi-uncrossable family `ℱ`, `∑ C ∈ 𝒞(ℱ), d_I(C) ≤ 2 |𝒞(ℱ)| - 1`.
- `sum_cutDegree_cores_le_two_card`: subtraction-free corollary `∑ C ∈ 𝒞(ℱ), d_I(C) ≤ 2 |𝒞(ℱ)|`.
-/

public section

namespace Papers.arxiv_2307_08270

section LaminarCharging

variable {V : Type*}

/-- **Lemma `\label{l:2C}`** (`arXiv:2307.08270`, Section 3): let `ℒ, 𝒞` be finite set families
such that `ℒ ∪ 𝒞` is laminar, `𝒞` is nonempty, and `𝒞` is the family of inclusion-minimal members
of `ℒ ∪ 𝒞`. If `ℒ` is a witness family for an edge set `J`, then
`∑ C ∈ 𝒞, d_J(C) ≤ 2 |𝒞| - 1`. (Note: pairwise disjointness of `𝒞` follows from laminarity and
minimality, and the assumption that every edge of `J` covers some `C ∈ 𝒞` is not needed for the
upper bound.) -/
theorem sum_cutDegree_le_two_card_sub_one_of_laminar [DecidableEq V]
    {ℒ 𝒞 : Finset (Finset V)} {J : Finset (Sym2 V)}
    (hlam : IsLaminar (ℒ ∪ 𝒞)) (hmin : cores (ℒ ∪ 𝒞) = 𝒞)
    (h𝒞ne : 𝒞.Nonempty) (hwit : IsWitnessFamily J ℒ ℒ) :
    ∑ C ∈ 𝒞, cutDegree J C ≤ 2 * 𝒞.card - 1 := by
  classical
  -- Step 1: Handle the degenerate case ∅ ∈ 𝒞 (then 𝒞 = {∅} and LHS = 0 ≤ 1)
  by_cases hempty : (∅ : Finset V) ∈ 𝒞
  · have h𝒞eq : 𝒞 = {∅} := by
      ext C
      simp only [Finset.mem_singleton]
      constructor
      · intro hC
        have hCcore : C ∈ cores (ℒ ∪ 𝒞) := hmin.symm ▸ hC
        have h0mem : (∅ : Finset V) ∈ ℒ ∪ 𝒞 := Finset.mem_union_right ℒ hempty
        exact ((mem_cores.mp hCcore).2 ∅ h0mem (Finset.empty_subset C)).symm
      · rintro rfl; exact hempty
    rw [h𝒞eq]
    simp
  -- Step 2: Every set in 𝒯 := ℒ ∪ 𝒞 is nonempty, and 𝒞 is pairwise disjoint
  let 𝒯 : Finset (Finset V) := ℒ ∪ 𝒞
  have h𝒞disj : (𝒞 : Set (Finset V)).Pairwise Disjoint := by
    intro C₁ hC₁ C₂ hC₂ hne
    have h1 := mem_cores.mp (hmin.symm ▸ hC₁)
    have h2 := mem_cores.mp (hmin.symm ▸ hC₂)
    have hnd := isLaminar_iff.mp hlam C₁ (Finset.mem_union_right ℒ hC₁)
      C₂ (Finset.mem_union_right ℒ hC₂)
    rw [Finset.nestedOrDisjoint_def] at hnd
    rcases hnd with hsub | hsup | hdisj
    · exact absurd (h2.2 C₁ h1.1 hsub) hne
    · exact absurd (h1.2 C₂ h2.1 hsup) hne.symm
    · exact hdisj
  have h𝒯_nonempty : ∀ X ∈ 𝒯, X.Nonempty := by
    intro X hX
    obtain ⟨C, hCcore, hCX⟩ := exists_core_subset hX
    rw [hmin] at hCcore
    have hCne : C.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hempty (h ▸ hCcore)
    exact hCne.mono hCX
  -- Step 3: Bijection between S ∈ ℒ and its uniquely witnessed edge e_S ∈ J, with endpoints
  -- u_S ∈ S and v_S ∉ S.
  have huniq := hwit.forall_mem_existsUnique_edge
  let v₀ : V := (h𝒯_nonempty h𝒞ne.choose (Finset.mem_union_right ℒ h𝒞ne.choose_spec)).choose
  let edgeOf (S : Finset V) : Sym2 V :=
    if h : S ∈ ℒ then (huniq S h).choose else s(v₀, v₀)
  have hedgeOf_mem : ∀ {S : Finset V} (hS : S ∈ ℒ), edgeOf S ∈ J := by
    intro S hS; simp only [edgeOf, hS, ↓reduceDIte]; exact (huniq S hS).choose_spec.1.1
  have hedgeOf_cut : ∀ {S : Finset V} (hS : S ∈ ℒ), edgeCut J S = {edgeOf S} := by
    intro S hS; simp only [edgeOf, hS, ↓reduceDIte]; exact (huniq S hS).choose_spec.1.2
  have hedgeOf_inj : ∀ {S₁ S₂ : Finset V}, S₁ ∈ ℒ → S₂ ∈ ℒ → edgeOf S₁ = edgeOf S₂ → S₁ = S₂ := by
    intro S₁ S₂ hS₁ hS₂ heq
    exact hwit.eq_of_edgeCut_eq hS₁ hS₂ (hedgeOf_cut hS₁) (heq ▸ hedgeOf_cut hS₂)
  have hedgeOf_covers : ∀ {S : Finset V} (hS : S ∈ ℒ), coversEdge (edgeOf S) S := by
    intro S hS
    exact (mem_edgeCut.mp ((hedgeOf_cut hS) ▸ Finset.mem_singleton_self (edgeOf S))).2
  let uOf (S : Finset V) : V :=
    if h : S ∈ ℒ then (coversEdge_iff.mp (hedgeOf_covers h)).choose else v₀
  let vOf (S : Finset V) : V :=
    if h : S ∈ ℒ then (coversEdge_iff.mp (hedgeOf_covers h)).choose_spec.2.choose else v₀
  have huOf_mem : ∀ {S : Finset V} (hS : S ∈ ℒ), uOf S ∈ S := by
    intro S hS; simp only [uOf, hS, ↓reduceDIte]
    exact (coversEdge_iff.mp (hedgeOf_covers hS)).choose_spec.1
  have hvOf_notMem : ∀ {S : Finset V} (hS : S ∈ ℒ), vOf S ∉ S := by
    intro S hS; simp only [vOf, hS, ↓reduceDIte]
    exact (coversEdge_iff.mp (hedgeOf_covers hS)).choose_spec.2.choose_spec.1
  have hedgeOf_eq_mk : ∀ {S : Finset V} (hS : S ∈ ℒ), edgeOf S = s(uOf S, vOf S) := by
    intro S hS; simp only [uOf, vOf, hS, ↓reduceDIte]
    exact (coversEdge_iff.mp (hedgeOf_covers hS)).choose_spec.2.choose_spec.2
  -- Define indicators a(S), b(S) ∈ {0, 1}
  let a (S : Finset V) : ℕ := if ∃ C ∈ 𝒞, uOf S ∈ C then 1 else 0
  let b (S : Finset V) : ℕ := if ∃ C ∈ 𝒞, vOf S ∈ C then 1 else 0
  have ha_le : ∀ S, a S ≤ 1 := fun S ↦ by dsimp [a]; split_ifs <;> omega
  have hb_le : ∀ S, b S ≤ 1 := fun S ↦ by dsimp [b]; split_ifs <;> omega
  -- Step 4: Double counting: ∑ C ∈ 𝒞, d_J(C) = ∑ S ∈ ℒ, (a S + b S)
  have hcore_lam : ∀ C ∈ 𝒞, ∀ S ∈ ℒ, C ⊆ S ∨ Disjoint C S := by
    intro C hC S hS
    have hnd := isLaminar_iff.mp hlam C (Finset.mem_union_right ℒ hC)
      S (Finset.mem_union_left 𝒞 hS)
    rw [Finset.nestedOrDisjoint_def] at hnd
    rcases hnd with hsub | hsup | hdisj
    · exact Or.inl hsub
    · have heq := (mem_cores.mp (hmin.symm ▸ hC)).2 S (Finset.mem_union_left 𝒞 hS) hsup
      exact Or.inl heq.symm.subset
    · exact Or.inr hdisj
  have hedge_card_eq : ∀ S ∈ ℒ, (𝒞.filter fun C ↦ coversEdge (edgeOf S) C).card = a S + b S := by
    intro S hS
    have hfilter_eq : (𝒞.filter fun C ↦ coversEdge (edgeOf S) C) =
        (𝒞.filter fun C ↦ uOf S ∈ C) ∪ (𝒞.filter fun C ↦ vOf S ∈ C) := by
      ext C
      simp only [Finset.mem_filter, Finset.mem_union]
      constructor
      · rintro ⟨hC, hcov⟩
        rw [hedgeOf_eq_mk hS, coversEdge_mk] at hcov
        rcases hcov with ⟨hu, _⟩ | ⟨hv, _⟩
        · exact Or.inl ⟨hC, hu⟩
        · exact Or.inr ⟨hC, hv⟩
      · rintro (⟨hC, hu⟩ | ⟨hC, hv⟩)
        · refine ⟨hC, ?_⟩
          rw [hedgeOf_eq_mk hS, coversEdge_mk]
          left
          refine ⟨hu, fun hv ↦ ?_⟩
          rcases hcore_lam C hC S hS with hsub | hdisj
          · exact hvOf_notMem hS (hsub hv)
          · exact Finset.disjoint_left.mp hdisj hu (huOf_mem hS)
        · refine ⟨hC, ?_⟩
          rw [hedgeOf_eq_mk hS, coversEdge_mk]
          right
          refine ⟨hv, fun hu ↦ ?_⟩
          rcases hcore_lam C hC S hS with hsub | hdisj
          · exact hvOf_notMem hS (hsub hv)
          · exact Finset.disjoint_left.mp hdisj hu (huOf_mem hS)
    have hdisj_uv : Disjoint (𝒞.filter fun C ↦ uOf S ∈ C) (𝒞.filter fun C ↦ vOf S ∈ C) := by
      refine Finset.disjoint_left.mpr fun C hCu hCv ↦ ?_
      obtain ⟨hC, hu⟩ := Finset.mem_filter.mp hCu
      obtain ⟨_, hv⟩ := Finset.mem_filter.mp hCv
      rcases hcore_lam C hC S hS with hsub | hdisj
      · exact hvOf_notMem hS (hsub hv)
      · exact Finset.disjoint_left.mp hdisj hu (huOf_mem hS)
    have hcard_one : ∀ x : V, (𝒞.filter fun C ↦ x ∈ C).card = if ∃ C ∈ 𝒞, x ∈ C then 1 else 0 := by
      intro x
      split_ifs with hx
      · obtain ⟨C₀, hC₀, hxC₀⟩ := hx
        have heq : (𝒞.filter fun C ↦ x ∈ C) = {C₀} := by
          ext C
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hC, hxC⟩
            by_contra hne
            exact Finset.disjoint_left.mp (h𝒞disj hC hC₀ hne) hxC hxC₀
          · rintro rfl; exact ⟨hC₀, hxC₀⟩
        rw [heq, Finset.card_singleton]
      · push Not at hx
        rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun C hC ↦ hx C hC
    rw [hfilter_eq, Finset.card_union_of_disjoint hdisj_uv, hcard_one (uOf S), hcard_one (vOf S)]
  have hsum_eq : ∑ C ∈ 𝒞, cutDegree J C = ∑ S ∈ ℒ, (a S + b S) := by
    have hbij : ℒ.image edgeOf = J := by
      refine Finset.eq_of_subset_of_card_le ?_ ?_
      · intro e he
        obtain ⟨S, hS, rfl⟩ := Finset.mem_image.mp he
        exact hedgeOf_mem hS
      · rw [Finset.card_image_of_injOn (fun S₁ hS₁ S₂ hS₂ heq ↦ hedgeOf_inj hS₁ hS₂ heq),
          (isWitnessFamily_iff.mp hwit).2.1]
    calc
      ∑ C ∈ 𝒞, cutDegree J C
        = ∑ C ∈ 𝒞, ∑ e ∈ J, if coversEdge e C then 1 else 0 := by
            refine Finset.sum_congr rfl fun C _ ↦ ?_
            have hfilt : edgeCut J C = J.filter (fun e ↦ coversEdge e C) := by
              ext e; simp [mem_edgeCut]
            rw [cutDegree_eq_card, hfilt, Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ e ∈ J, ∑ C ∈ 𝒞, if coversEdge e C then 1 else 0 := Finset.sum_comm
      _ = ∑ e ∈ ℒ.image edgeOf, (𝒞.filter fun C ↦ coversEdge e C).card := by
            rw [hbij]
            refine Finset.sum_congr rfl fun e _ ↦ ?_
            rw [Finset.card_eq_sum_ones, Finset.sum_filter]
      _ = ∑ S ∈ ℒ, (𝒞.filter fun C ↦ coversEdge (edgeOf S) C).card :=
            Finset.sum_image (fun S₁ hS₁ S₂ hS₂ heq ↦ hedgeOf_inj hS₁ hS₂ heq)
      _ = ∑ S ∈ ℒ, (a S + b S) := Finset.sum_congr rfl hedge_card_eq
  rw [hsum_eq]
  -- Step 5: Subtree charging invariant by strong induction on |X|
  let sub𝒞 (X : Finset V) : Finset (Finset V) := 𝒞.filter fun C ↦ C ⊆ X
  let subℒ (X : Finset V) : Finset (Finset V) := ℒ.filter fun S ↦ S ⊆ X
  have hsub_inv : ∀ k : ℕ, ∀ X ∈ 𝒯, X.card ≤ k →
      (X ∈ ℒ → ∑ S ∈ subℒ X, (a S + b S) + 1 ≤ 2 * (sub𝒞 X).card + b X) ∧
      (X ∉ ℒ → ∑ S ∈ subℒ X, (a S + b S) = 0 ∧ (sub𝒞 X).card = 1) := by
    intro k
    induction k with
    | zero =>
      intro X hX hcard
      have hne := h𝒯_nonempty X hX
      have := Finset.card_pos.mpr hne
      omega
    | succ k ih =>
      intro X hX hXcard
      constructor
      · intro hXℒ
        by_cases hX𝒞 : X ∈ 𝒞
        · -- Base leaf in 𝒞 ∩ ℒ
          have hsubℒ_eq : subℒ X = {X} := by
            ext S
            simp only [subℒ, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hSℒ, hSX⟩
              exact (mem_cores.mp (hmin.symm ▸ hX𝒞)).2 S (Finset.mem_union_left 𝒞 hSℒ) hSX
            · rintro rfl; exact ⟨hXℒ, Finset.Subset.rfl⟩
          have hsub𝒞_eq : sub𝒞 X = {X} := by
            ext C
            simp only [sub𝒞, Finset.mem_filter, Finset.mem_singleton]
            constructor
            · rintro ⟨hC, hCX⟩
              exact (mem_cores.mp (hmin.symm ▸ hX𝒞)).2 C (Finset.mem_union_right ℒ hC) hCX
            · rintro rfl; exact ⟨hX𝒞, Finset.Subset.rfl⟩
          rw [hsubℒ_eq, hsub𝒞_eq, Finset.sum_singleton, Finset.card_singleton]
          have := ha_le X
          omega
        · -- Internal node X ∈ ℒ \ 𝒞: define children = maximal strict subsets of X in 𝒯
          let strictSub := 𝒯.filter fun Y ↦ Y ⊂ X
          let ch := strictSub.filter fun Y ↦ ∀ Z ∈ strictSub, Y ⊆ Z → Y = Z
          have hstrict_ne : strictSub.Nonempty := by
            obtain ⟨C, hCcore, hCX⟩ := exists_core_subset hX
            rw [hmin] at hCcore
            have hne : C ≠ X := fun h ↦ hX𝒞 (h ▸ hCcore)
            exact ⟨C, Finset.mem_filter.mpr
              ⟨Finset.mem_union_right ℒ hCcore, Finset.ssubset_iff_subset_ne.mpr ⟨hCX, hne⟩⟩⟩
          have hexists_ch : ∀ Z ∈ strictSub, ∃ Y ∈ ch, Z ⊆ Y := by
            intro Z hZ
            let above := strictSub.filter fun Y ↦ Z ⊆ Y
            have hab_ne : above.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hZ, Finset.Subset.rfl⟩⟩
            obtain ⟨Y, hYab, hYmax⟩ := Finset.exists_max_image above Finset.card hab_ne
            obtain ⟨hYstr, hZY⟩ := Finset.mem_filter.mp hYab
            refine ⟨Y, Finset.mem_filter.mpr ⟨hYstr, fun W hWstr hYW ↦ ?_⟩, hZY⟩
            have hWab : W ∈ above := Finset.mem_filter.mpr ⟨hWstr, hZY.trans hYW⟩
            exact Finset.eq_of_subset_of_card_le hYW (hYmax W hWab)
          have hch_ne : ch.Nonempty := by
            obtain ⟨Z, hZ⟩ := hstrict_ne
            obtain ⟨Y, hY, _⟩ := hexists_ch Z hZ
            exact ⟨Y, hY⟩
          have hch_sub_𝒯 : ch ⊆ 𝒯 := fun Y hY ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).1
          have hch_ssub : ∀ Y ∈ ch, Y ⊂ X := fun Y hY ↦
            (Finset.mem_filter.mp (Finset.mem_filter.mp hY).1).2
          have hch_disj : (ch : Set (Finset V)).Pairwise Disjoint := by
            intro Y₁ hY₁ Y₂ hY₂ hne
            have hnd := isLaminar_iff.mp hlam Y₁ (hch_sub_𝒯 hY₁) Y₂ (hch_sub_𝒯 hY₂)
            rw [Finset.nestedOrDisjoint_def] at hnd
            rcases hnd with hsub | hsup | hdisj
            · exact absurd ((Finset.mem_filter.mp hY₁).2 Y₂ (Finset.mem_filter.mp hY₂).1 hsub) hne
            · exact absurd ((Finset.mem_filter.mp hY₂).2 Y₁ (Finset.mem_filter.mp hY₁).1 hsup)
                hne.symm
            · exact hdisj
          -- Partition sub𝒞 X and subℒ X across children
          have hsub𝒞_part : sub𝒞 X = ch.biUnion sub𝒞 := by
            ext C
            simp only [sub𝒞, Finset.mem_filter, Finset.mem_biUnion]
            constructor
            · rintro ⟨hC, hCX⟩
              have hCne : C ≠ X := fun h ↦ hX𝒞 (h ▸ hC)
              have hCstr : C ∈ strictSub := Finset.mem_filter.mpr
                ⟨Finset.mem_union_right ℒ hC, Finset.ssubset_iff_subset_ne.mpr ⟨hCX, hCne⟩⟩
              obtain ⟨Y, hYch, hCY⟩ := hexists_ch C hCstr
              exact ⟨Y, hYch, hC, hCY⟩
            · rintro ⟨Y, hYch, hC, hCY⟩
              exact ⟨hC, hCY.trans (hch_ssub Y hYch).subset⟩
          have hsub𝒞_disj : (ch : Set (Finset V)).PairwiseDisjoint sub𝒞 := by
            intro Y₁ hY₁ Y₂ hY₂ hne
            refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
            obtain ⟨hC, hCY₁⟩ := Finset.mem_filter.mp hC₁
            obtain ⟨_, hCY₂⟩ := Finset.mem_filter.mp hC₂
            obtain ⟨x, hxC⟩ := h𝒯_nonempty C (Finset.mem_union_right ℒ hC)
            exact Finset.disjoint_left.mp (hch_disj hY₁ hY₂ hne) (hCY₁ hxC) (hCY₂ hxC)
          have hcard_sub𝒞 : (sub𝒞 X).card = ∑ Y ∈ ch, (sub𝒞 Y).card := by
            rw [hsub𝒞_part, Finset.card_biUnion hsub𝒞_disj]
          have hsubℒ_part : subℒ X = insert X (ch.biUnion subℒ) := by
            ext S
            simp only [subℒ, Finset.mem_filter, Finset.mem_insert, Finset.mem_biUnion]
            constructor
            · rintro ⟨hSℒ, hSX⟩
              by_cases hSXeq : S = X
              · exact Or.inl hSXeq
              · right
                have hSstr : S ∈ strictSub := Finset.mem_filter.mpr
                  ⟨Finset.mem_union_left 𝒞 hSℒ, Finset.ssubset_iff_subset_ne.mpr ⟨hSX, hSXeq⟩⟩
                obtain ⟨Y, hYch, hSY⟩ := hexists_ch S hSstr
                exact ⟨Y, hYch, hSℒ, hSY⟩
            · rintro (rfl | ⟨Y, hYch, hSℒ, hSY⟩)
              · exact ⟨hXℒ, Finset.Subset.rfl⟩
              · exact ⟨hSℒ, hSY.trans (hch_ssub Y hYch).subset⟩
          have hX_notMem_biUnion : X ∉ ch.biUnion subℒ := by
            simp only [Finset.mem_biUnion, subℒ, Finset.mem_filter, not_exists, not_and]
            intro Y hYch _ hXY
            exact (hch_ssub Y hYch).not_subset hXY
          have hsubℒ_disj : (ch : Set (Finset V)).PairwiseDisjoint subℒ := by
            intro Y₁ hY₁ Y₂ hY₂ hne
            refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
            obtain ⟨hS, hSY₁⟩ := Finset.mem_filter.mp hS₁
            obtain ⟨_, hSY₂⟩ := Finset.mem_filter.mp hS₂
            obtain ⟨x, hxS⟩ := h𝒯_nonempty S (Finset.mem_union_left 𝒞 hS)
            exact Finset.disjoint_left.mp (hch_disj hY₁ hY₂ hne) (hSY₁ hxS) (hSY₂ hxS)
          have hsum_subℒ : ∑ S ∈ subℒ X, (a S + b S) =
              (a X + b X) + ∑ Y ∈ ch, ∑ S ∈ subℒ Y, (a S + b S) := by
            rw [hsubℒ_part, Finset.sum_insert hX_notMem_biUnion,
              Finset.sum_biUnion hsubℒ_disj]
          -- Apply IH to every child Y ∈ ch
          have hch_ih : ∀ Y ∈ ch,
              (Y ∈ ℒ → ∑ S ∈ subℒ Y, (a S + b S) + 1 ≤ 2 * (sub𝒞 Y).card + b Y) ∧
              (Y ∉ ℒ → ∑ S ∈ subℒ Y, (a S + b S) = 0 ∧ (sub𝒞 Y).card = 1) := by
            intro Y hYch
            have hlt : Y.card < X.card := Finset.card_lt_card (hch_ssub Y hYch)
            exact ih Y (hch_sub_𝒯 hYch) (by omega)
          let A₁ := ch.filter fun Y ↦ Y ∈ ℒ
          let A₀ := ch.filter fun Y ↦ Y ∉ ℒ
          have hch_split : ∀ f : Finset V → ℕ,
              ∑ Y ∈ ch, f Y = ∑ Y ∈ A₁, f Y + ∑ Y ∈ A₀, f Y := by
            intro f
            exact (Finset.sum_filter_add_sum_filter_not ch (fun Y ↦ Y ∈ ℒ) f).symm
          rw [hsum_subℒ, hcard_sub𝒞, hch_split (fun Y ↦ ∑ S ∈ subℒ Y, (a S + b S)),
            hch_split (fun Y ↦ (sub𝒞 Y).card)]
          by_cases hA₀_ne : A₀.Nonempty
          · -- Subcase A₀ nonempty: every Y ∈ A₀ saves 2 tokens
            have hsum_A₁ : ∑ Y ∈ A₁, ∑ S ∈ subℒ Y, (a S + b S) ≤
                ∑ Y ∈ A₁, 2 * (sub𝒞 Y).card := by
              refine Finset.sum_le_sum fun Y hY ↦ ?_
              obtain ⟨hYch, hYℒ⟩ := Finset.mem_filter.mp hY
              have h1 := (hch_ih Y hYch).1 hYℒ
              have h2 := hb_le Y
              omega
            have hsum_A₀ : ∑ Y ∈ A₀, ∑ S ∈ subℒ Y, (a S + b S) = 0 := by
              refine Finset.sum_eq_zero fun Y hY ↦ ?_
              obtain ⟨hYch, hYnℒ⟩ := Finset.mem_filter.mp hY
              exact ((hch_ih Y hYch).2 hYnℒ).1
            have hcard_A₀ : ∑ Y ∈ A₀, (sub𝒞 Y).card = A₀.card := by
              calc
                ∑ Y ∈ A₀, (sub𝒞 Y).card = ∑ _Y ∈ A₀, 1 := by
                  refine Finset.sum_congr rfl fun Y hY ↦ ?_
                  obtain ⟨hYch, hYnℒ⟩ := Finset.mem_filter.mp hY
                  exact ((hch_ih Y hYch).2 hYnℒ).2
                _ = A₀.card := by simp
            have hA₀_pos : 1 ≤ A₀.card := Finset.one_le_card.mpr hA₀_ne
            have haX := ha_le X
            rw [← Finset.mul_sum] at hsum_A₁
            omega
          · -- Subcase A₀ = ∅: every child is in ℒ, so a(X) = 0 and b(Y) = 0 for all Y ∈ A₁
            have hA₀_eq : A₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hA₀_ne
            have hch_eq_A₁ : A₁ = ch := by
              ext Y
              simp only [A₁, Finset.mem_filter, and_iff_left_iff_imp]
              intro hYch
              by_contra hYnℒ
              have : Y ∈ A₀ := Finset.mem_filter.mpr ⟨hYch, hYnℒ⟩
              rw [hA₀_eq] at this
              exact Finset.notMem_empty Y this
            have haX0 : a X = 0 := by
              simp only [a, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
              intro C hC𝒞 huC
              have hCX : C ⊆ X := by
                rcases hcore_lam C hC𝒞 X hXℒ with hsub | hdisj
                · exact hsub
                · exact absurd (huOf_mem hXℒ) (Finset.disjoint_left.mp hdisj huC)
              have hCne : C ≠ X := fun h ↦ hX𝒞 (h ▸ hC𝒞)
              have hCstr : C ∈ strictSub := Finset.mem_filter.mpr
                ⟨Finset.mem_union_right ℒ hC𝒞, Finset.ssubset_iff_subset_ne.mpr ⟨hCX, hCne⟩⟩
              obtain ⟨Y, hYch, hCY⟩ := hexists_ch C hCstr
              have hYℒ : Y ∈ ℒ := (Finset.mem_filter.mp (hch_eq_A₁.symm ▸ hYch)).2
              have hv_notY : vOf X ∉ Y := fun hvY ↦ hvOf_notMem hXℒ ((hch_ssub Y hYch).subset hvY)
              have hcovY : coversEdge (edgeOf X) Y := by
                rw [hedgeOf_eq_mk hXℒ, coversEdge_mk]
                exact Or.inl ⟨hCY huC, hv_notY⟩
              have heq_e : edgeOf X = edgeOf Y := by
                have : edgeOf X ∈ edgeCut J Y := mem_edgeCut.mpr ⟨hedgeOf_mem hXℒ, hcovY⟩
                rwa [hedgeOf_cut hYℒ, Finset.mem_singleton] at this
              exact (hch_ssub Y hYch).ne (hedgeOf_inj hXℒ hYℒ heq_e).symm
            have hbY0 : ∀ Y ∈ A₁, b Y = 0 := by
              intro Y hY
              obtain ⟨hYch, hYℒ⟩ := Finset.mem_filter.mp hY
              simp only [b, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
              intro C hC𝒞 hvC
              have hYXne : Y ≠ X := (hch_ssub Y hYch).ne
              have hene : edgeOf Y ≠ edgeOf X := fun h ↦ hYXne (hedgeOf_inj hYℒ hXℒ h)
              have hnot_covX : ¬ coversEdge (edgeOf Y) X := by
                intro hcov
                have : edgeOf Y ∈ edgeCut J X := mem_edgeCut.mpr ⟨hedgeOf_mem hYℒ, hcov⟩
                rw [hedgeOf_cut hXℒ, Finset.mem_singleton] at this
                exact hene this
              have hvX : vOf Y ∈ X := by
                by_contra hvnotX
                apply hnot_covX
                rw [hedgeOf_eq_mk hYℒ, coversEdge_mk]
                exact Or.inl ⟨(hch_ssub Y hYch).subset (huOf_mem hYℒ), hvnotX⟩
              have hCX : C ⊆ X := by
                rcases hcore_lam C hC𝒞 X hXℒ with hsub | hdisj
                · exact hsub
                · exact absurd hvX (Finset.disjoint_left.mp hdisj hvC)
              have hCne : C ≠ X := fun h ↦ hX𝒞 (h ▸ hC𝒞)
              have hCstr : C ∈ strictSub := Finset.mem_filter.mpr
                ⟨Finset.mem_union_right ℒ hC𝒞, Finset.ssubset_iff_subset_ne.mpr ⟨hCX, hCne⟩⟩
              obtain ⟨Z, hZch, hCZ⟩ := hexists_ch C hCstr
              have hZℒ : Z ∈ ℒ := (Finset.mem_filter.mp (hch_eq_A₁.symm ▸ hZch)).2
              have hZYne : Z ≠ Y := by
                intro h
                have hvZ : vOf Y ∈ Z := hCZ hvC
                rw [h] at hvZ
                exact hvOf_notMem hYℒ hvZ
              have hu_notZ : uOf Y ∉ Z :=
                Finset.disjoint_left.mp (hch_disj hYch hZch hZYne.symm) (huOf_mem hYℒ)
              have hcovZ : coversEdge (edgeOf Y) Z := by
                rw [hedgeOf_eq_mk hYℒ, coversEdge_mk]
                exact Or.inr ⟨hCZ hvC, hu_notZ⟩
              have heq_e : edgeOf Y = edgeOf Z := by
                have : edgeOf Y ∈ edgeCut J Z := mem_edgeCut.mpr ⟨hedgeOf_mem hYℒ, hcovZ⟩
                rwa [hedgeOf_cut hZℒ, Finset.mem_singleton] at this
              exact hZYne (hedgeOf_inj hYℒ hZℒ heq_e).symm
            have hsum_A₁ : ∑ Y ∈ A₁, (∑ S ∈ subℒ Y, (a S + b S) + 1) ≤
                ∑ Y ∈ A₁, 2 * (sub𝒞 Y).card := by
              refine Finset.sum_le_sum fun Y hY ↦ ?_
              obtain ⟨hYch, hYℒ⟩ := Finset.mem_filter.mp hY
              have h1 := (hch_ih Y hYch).1 hYℒ
              rw [hbY0 Y hY, add_zero] at h1
              exact h1
            rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
              ← Finset.mul_sum] at hsum_A₁
            have hA₁_pos : 1 ≤ A₁.card := Finset.one_le_card.mpr (hch_eq_A₁.symm ▸ hch_ne)
            simp only [hA₀_eq, Finset.sum_empty, add_zero, haX0, zero_add]
            omega
      · intro hXnℒ
        have hX𝒞 : X ∈ 𝒞 := by
          rcases Finset.mem_union.mp hX with h1 | h2
          · exact absurd h1 hXnℒ
          · exact h2
        have hsubℒ_empty : subℒ X = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]
          intro S hS
          obtain ⟨hSℒ, hSX⟩ := Finset.mem_filter.mp hS
          have heq := (mem_cores.mp (hmin.symm ▸ hX𝒞)).2 S (Finset.mem_union_left 𝒞 hSℒ) hSX
          exact hXnℒ (heq ▸ hSℒ)
        have hsub𝒞_eq : sub𝒞 X = {X} := by
          ext C
          simp only [sub𝒞, Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hC, hCX⟩
            exact (mem_cores.mp (hmin.symm ▸ hX𝒞)).2 C (Finset.mem_union_right ℒ hC) hCX
          · rintro rfl; exact ⟨hX𝒞, Finset.Subset.rfl⟩
        rw [hsubℒ_empty, hsub𝒞_eq, Finset.sum_empty, Finset.card_singleton]
        exact ⟨rfl, rfl⟩
  -- Step 6: Sum over maximal elements (roots) ℳ of 𝒯
  let ℳ := 𝒯.filter fun R ↦ ∀ Z ∈ 𝒯, R ⊆ Z → R = Z
  have hexists_root : ∀ Z ∈ 𝒯, ∃ R ∈ ℳ, Z ⊆ R := by
    intro Z hZ
    let above := 𝒯.filter fun R ↦ Z ⊆ R
    have hab_ne : above.Nonempty := ⟨Z, Finset.mem_filter.mpr ⟨hZ, Finset.Subset.rfl⟩⟩
    obtain ⟨R, hRab, hRmax⟩ := Finset.exists_max_image above Finset.card hab_ne
    obtain ⟨hR𝒯, hZR⟩ := Finset.mem_filter.mp hRab
    refine ⟨R, Finset.mem_filter.mpr ⟨hR𝒯, fun W hW𝒯 hRW ↦ ?_⟩, hZR⟩
    have hWab : W ∈ above := Finset.mem_filter.mpr ⟨hW𝒯, hZR.trans hRW⟩
    exact Finset.eq_of_subset_of_card_le hRW (hRmax W hWab)
  have hℳ_sub_𝒯 : ℳ ⊆ 𝒯 := Finset.filter_subset _ _
  have hℳ_ne : ℳ.Nonempty := by
    obtain ⟨C, hC⟩ := h𝒞ne
    obtain ⟨R, hR, _⟩ := hexists_root C (Finset.mem_union_right ℒ hC)
    exact ⟨R, hR⟩
  have hℳ_disj : (ℳ : Set (Finset V)).Pairwise Disjoint := by
    intro R₁ hR₁ R₂ hR₂ hne
    have hnd := isLaminar_iff.mp hlam R₁ (hℳ_sub_𝒯 hR₁) R₂ (hℳ_sub_𝒯 hR₂)
    rw [Finset.nestedOrDisjoint_def] at hnd
    rcases hnd with hsub | hsup | hdisj
    · exact absurd ((Finset.mem_filter.mp hR₁).2 R₂ (hℳ_sub_𝒯 hR₂) hsub) hne
    · exact absurd ((Finset.mem_filter.mp hR₂).2 R₁ (hℳ_sub_𝒯 hR₁) hsup) hne.symm
    · exact hdisj
  have h𝒞_part : 𝒞 = ℳ.biUnion sub𝒞 := by
    ext C
    simp only [Finset.mem_biUnion, sub𝒞, Finset.mem_filter]
    constructor
    · intro hC
      obtain ⟨R, hR, hCR⟩ := hexists_root C (Finset.mem_union_right ℒ hC)
      exact ⟨R, hR, hC, hCR⟩
    · rintro ⟨_, _, hC, _⟩; exact hC
  have h𝒞_disj : (ℳ : Set (Finset V)).PairwiseDisjoint sub𝒞 := by
    intro R₁ hR₁ R₂ hR₂ hne
    refine Finset.disjoint_left.mpr fun C hC₁ hC₂ ↦ ?_
    obtain ⟨hC, hCR₁⟩ := Finset.mem_filter.mp hC₁
    obtain ⟨_, hCR₂⟩ := Finset.mem_filter.mp hC₂
    obtain ⟨x, hxC⟩ := h𝒯_nonempty C (Finset.mem_union_right ℒ hC)
    exact Finset.disjoint_left.mp (hℳ_disj hR₁ hR₂ hne) (hCR₁ hxC) (hCR₂ hxC)
  have hℒ_part : ℒ = ℳ.biUnion subℒ := by
    ext S
    simp only [Finset.mem_biUnion, subℒ, Finset.mem_filter]
    constructor
    · intro hS
      obtain ⟨R, hR, hSR⟩ := hexists_root S (Finset.mem_union_left 𝒞 hS)
      exact ⟨R, hR, hS, hSR⟩
    · rintro ⟨_, _, hS, _⟩; exact hS
  have hℒ_disj : (ℳ : Set (Finset V)).PairwiseDisjoint subℒ := by
    intro R₁ hR₁ R₂ hR₂ hne
    refine Finset.disjoint_left.mpr fun S hS₁ hS₂ ↦ ?_
    obtain ⟨hS, hSR₁⟩ := Finset.mem_filter.mp hS₁
    obtain ⟨_, hSR₂⟩ := Finset.mem_filter.mp hS₂
    obtain ⟨x, hxS⟩ := h𝒯_nonempty S (Finset.mem_union_left 𝒞 hS)
    exact Finset.disjoint_left.mp (hℳ_disj hR₁ hR₂ hne) (hSR₁ hxS) (hSR₂ hxS)
  have hcard_𝒞 : 𝒞.card = ∑ R ∈ ℳ, (sub𝒞 R).card := by
    rw [h𝒞_part, Finset.card_biUnion h𝒞_disj]
  have hsum_ℒ : ∑ S ∈ ℒ, (a S + b S) = ∑ R ∈ ℳ, ∑ S ∈ subℒ R, (a S + b S) := by
    rw [hℒ_part, Finset.sum_biUnion hℒ_disj]
  let M₁ := ℳ.filter fun R ↦ R ∈ ℒ
  let M₀ := ℳ.filter fun R ↦ R ∉ ℒ
  have hℳ_split : ∀ f : Finset V → ℕ,
      ∑ R ∈ ℳ, f R = ∑ R ∈ M₁, f R + ∑ R ∈ M₀, f R :=
    fun f ↦ (Finset.sum_filter_add_sum_filter_not ℳ (fun R ↦ R ∈ ℒ) f).symm
  rw [hsum_ℒ, hcard_𝒞, hℳ_split (fun R ↦ ∑ S ∈ subℒ R, (a S + b S)),
    hℳ_split (fun R ↦ (sub𝒞 R).card)]
  by_cases hM₀_ne : M₀.Nonempty
  · have hsum_M₁ : ∑ R ∈ M₁, ∑ S ∈ subℒ R, (a S + b S) ≤ ∑ R ∈ M₁, 2 * (sub𝒞 R).card := by
      refine Finset.sum_le_sum fun R hR ↦ ?_
      obtain ⟨hRℳ, hRℒ⟩ := Finset.mem_filter.mp hR
      have h1 := (hsub_inv R.card R (hℳ_sub_𝒯 hRℳ) le_rfl).1 hRℒ
      have h2 := hb_le R
      omega
    have hsum_M₀ : ∑ R ∈ M₀, ∑ S ∈ subℒ R, (a S + b S) = 0 := by
      refine Finset.sum_eq_zero fun R hR ↦ ?_
      obtain ⟨hRℳ, hRnℒ⟩ := Finset.mem_filter.mp hR
      exact ((hsub_inv R.card R (hℳ_sub_𝒯 hRℳ) le_rfl).2 hRnℒ).1
    have hcard_M₀ : ∑ R ∈ M₀, (sub𝒞 R).card = M₀.card := by
      calc
        ∑ R ∈ M₀, (sub𝒞 R).card = ∑ _R ∈ M₀, 1 := by
          refine Finset.sum_congr rfl fun R hR ↦ ?_
          obtain ⟨hRℳ, hRnℒ⟩ := Finset.mem_filter.mp hR
          exact ((hsub_inv R.card R (hℳ_sub_𝒯 hRℳ) le_rfl).2 hRnℒ).2
        _ = M₀.card := by simp
    have hM₀_pos : 1 ≤ M₀.card := Finset.one_le_card.mpr hM₀_ne
    rw [← Finset.mul_sum] at hsum_M₁
    omega
  · have hM₀_eq : M₀ = ∅ := Finset.not_nonempty_iff_eq_empty.mp hM₀_ne
    have hℳ_eq_M₁ : M₁ = ℳ := by
      ext R
      simp only [M₁, Finset.mem_filter, and_iff_left_iff_imp]
      intro hRℳ
      by_contra hRnℒ
      have : R ∈ M₀ := Finset.mem_filter.mpr ⟨hRℳ, hRnℒ⟩
      rw [hM₀_eq] at this
      exact Finset.notMem_empty R this
    have hbR0 : ∀ R ∈ M₁, b R = 0 := by
      intro R hR
      obtain ⟨hRℳ, hRℒ⟩ := Finset.mem_filter.mp hR
      simp only [b, ite_eq_right_iff, one_ne_zero, imp_false, not_exists, not_and]
      intro C hC𝒞 hvC
      obtain ⟨R', hR'ℳ, hCR'⟩ := hexists_root C (Finset.mem_union_right ℒ hC𝒞)
      have hR'ℒ : R' ∈ ℒ := (Finset.mem_filter.mp (hℳ_eq_M₁.symm ▸ hR'ℳ)).2
      have hR'ne : R' ≠ R := by
        intro h
        have hvR' : vOf R ∈ R' := hCR' hvC
        rw [h] at hvR'
        exact hvOf_notMem hRℒ hvR'
      have hu_notR' : uOf R ∉ R' :=
        Finset.disjoint_left.mp (hℳ_disj hRℳ hR'ℳ hR'ne.symm) (huOf_mem hRℒ)
      have hcovR' : coversEdge (edgeOf R) R' := by
        rw [hedgeOf_eq_mk hRℒ, coversEdge_mk]
        exact Or.inr ⟨hCR' hvC, hu_notR'⟩
      have heq_e : edgeOf R = edgeOf R' := by
        have : edgeOf R ∈ edgeCut J R' := mem_edgeCut.mpr ⟨hedgeOf_mem hRℒ, hcovR'⟩
        rwa [hedgeOf_cut hR'ℒ, Finset.mem_singleton] at this
      exact hR'ne (hedgeOf_inj hRℒ hR'ℒ heq_e).symm
    have hsum_M₁ : ∑ R ∈ M₁, (∑ S ∈ subℒ R, (a S + b S) + 1) ≤
        ∑ R ∈ M₁, 2 * (sub𝒞 R).card := by
      refine Finset.sum_le_sum fun R hR ↦ ?_
      obtain ⟨hRℳ, hRℒ⟩ := Finset.mem_filter.mp hR
      have h1 := (hsub_inv R.card R (hℳ_sub_𝒯 hRℳ) le_rfl).1 hRℒ
      rw [hbR0 R hR, add_zero] at h1
      exact h1
    rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, mul_one,
      ← Finset.mul_sum] at hsum_M₁
    have hM₁_pos : 1 ≤ M₁.card := Finset.one_le_card.mpr (hℳ_eq_M₁.symm ▸ hℳ_ne)
    simp only [hM₀_eq, Finset.sum_empty, add_zero]
    omega

/-- **Lemma `\label{l:local-ratio}`** (`arXiv:2307.08270`, Section 3): let `I` be an
inclusion-minimal cover of a nonempty semi-uncrossable set family `ℱ`, and let `𝒞 = 𝒞(ℱ)` be the
family of `ℱ`-cores. Then `∑ C ∈ 𝒞, d_I(C) ≤ 2 |𝒞| - 1`. -/
theorem sum_cutDegree_cores_le [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hℱ : IsSemiUncrossable ℱ) (hℱne : ℱ.Nonempty)
    (hmin : IsMinimalCover I ℱ) :
    ∑ C ∈ cores ℱ, cutDegree I C ≤ 2 * (cores ℱ).card - 1 := by
  classical
  let 𝒞 := cores ℱ
  let J : Finset (Sym2 V) := 𝒞.biUnion fun C ↦ edgeCut I C
  have hJI : J ⊆ I := by
    intro e he
    obtain ⟨C, _, heC⟩ := Finset.mem_biUnion.mp he
    exact (mem_edgeCut.mp heC).1
  have hcut_eq : ∀ C ∈ 𝒞, edgeCut J C = edgeCut I C := by
    intro C hC
    ext e
    simp only [mem_edgeCut]
    constructor
    · rintro ⟨heJ, hecov⟩; exact ⟨hJI heJ, hecov⟩
    · rintro ⟨heI, hecov⟩
      exact ⟨Finset.mem_biUnion.mpr ⟨C, hC, mem_edgeCut.mpr ⟨heI, hecov⟩⟩, hecov⟩
  obtain ⟨ℒ_I, hℒ_Iwf, hℒ_Ilam⟩ := exists_laminar_witnessFamily hℱ hmin
  obtain ⟨hℒ_Isub, _, hℒ_Iwit⟩ := isWitnessFamily_iff.mp hℒ_Iwf
  let ℒ := ℒ_I.filter fun S ↦ ∃ e ∈ J, edgeCut I S = {e}
  have hℒ_sub_ℒI : ℒ ⊆ ℒ_I := Finset.filter_subset _ _
  have hℒ_sub_ℱ : ℒ ⊆ ℱ := hℒ_sub_ℒI.trans hℒ_Isub
  have hℒ_lam : IsLaminar ℒ := hℒ_Ilam.subset hℒ_sub_ℒI
  have hℒ_wf : IsWitnessFamily J ℒ ℒ := by
    rw [isWitnessFamily_iff]
    refine ⟨Finset.Subset.rfl, ?_, ?_⟩
    · choose f hfℒ hfe using fun e (he : e ∈ I) ↦ hℒ_Iwit e he
      have hinj : ∀ e₁ (he₁ : e₁ ∈ J), ∀ e₂ (he₂ : e₂ ∈ J),
          f e₁ (hJI he₁) = f e₂ (hJI he₂) → e₁ = e₂ := by
        intro e₁ he₁ e₂ he₂ heq
        have h1 := hfe e₁ (hJI he₁)
        have h2 := hfe e₂ (hJI he₂)
        rw [heq] at h1
        exact Finset.singleton_injective (h1.symm.trans h2)
      have himg : (J.attach.image fun e ↦ f e.1 (hJI e.2)) = ℒ := by
        ext S
        simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists, ℒ,
          Finset.mem_filter]
        constructor
        · rintro ⟨e, heJ, rfl⟩
          exact ⟨hfℒ e (hJI heJ), e, heJ, hfe e (hJI heJ)⟩
        · rintro ⟨hSℒI, e, heJ, hcutS⟩
          refine ⟨e, heJ, ?_⟩
          exact hℒ_Iwf.eq_of_edgeCut_eq (hfℒ e (hJI heJ)) hSℒI (hfe e (hJI heJ)) hcutS
      rw [← himg, Finset.card_image_of_injective _ (fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ h ↦
        Subtype.ext (hinj e₁ he₁ e₂ he₂ h)), Finset.card_attach]
    · intro e heJ
      obtain ⟨S, hSℒI, hcutS⟩ := hℒ_Iwit e (hJI heJ)
      have hSℒ : S ∈ ℒ := Finset.mem_filter.mpr ⟨hSℒI, e, heJ, hcutS⟩
      refine ⟨S, hSℒ, ?_⟩
      ext g
      simp only [mem_edgeCut, Finset.mem_singleton]
      constructor
      · rintro ⟨hgJ, hgcov⟩
        have : g ∈ edgeCut I S := mem_edgeCut.mpr ⟨hJI hgJ, hgcov⟩
        rwa [hcutS, Finset.mem_singleton] at this
      · rintro rfl
        exact ⟨heJ, (mem_edgeCut.mp (hcutS ▸ Finset.mem_singleton_self g)).2⟩
  have hlam_union : IsLaminar (ℒ ∪ 𝒞) := by
    rw [isLaminar_iff]
    intro A hA B hB
    rcases Finset.mem_union.mp hA with hA' | hA' <;>
      rcases Finset.mem_union.mp hB with hB' | hB'
    · exact isLaminar_iff.mp hℒ_lam A hA' B hB'
    · rcases core_subset_or_disjoint_of_isSemiUncrossable hℱ hB' (hℒ_sub_ℱ hA') with hsub | hdisj
      · exact Finset.NestedOrDisjoint.of_superset hsub
      · exact Finset.NestedOrDisjoint.of_disjoint hdisj.symm
    · rcases core_subset_or_disjoint_of_isSemiUncrossable hℱ hA' (hℒ_sub_ℱ hB') with hsub | hdisj
      · exact Finset.NestedOrDisjoint.of_subset hsub
      · exact Finset.NestedOrDisjoint.of_disjoint hdisj
    · by_cases hAB : A = B
      · subst hAB; exact Finset.NestedOrDisjoint.of_subset Finset.Subset.rfl
      · exact Finset.NestedOrDisjoint.of_disjoint
          (cores_pairwise_disjoint_of_isSemiUncrossable hℱ hA' hB' hAB)
  have hcores_eq : cores (ℒ ∪ 𝒞) = 𝒞 := by
    ext X
    rw [mem_cores]
    constructor
    · rintro ⟨hXmem, hXmin⟩
      have hXℱ : X ∈ ℱ := (Finset.mem_union.mp hXmem).elim (fun h ↦ hℒ_sub_ℱ h)
        (fun h ↦ cores_subset ℱ h)
      obtain ⟨C, hC𝒞, hCX⟩ := exists_core_subset hXℱ
      have heq := hXmin C (Finset.mem_union_right ℒ hC𝒞) hCX
      exact heq ▸ hC𝒞
    · intro hX𝒞
      refine ⟨Finset.mem_union_right ℒ hX𝒞, fun S hS hSX ↦ ?_⟩
      have hSℱ : S ∈ ℱ := (Finset.mem_union.mp hS).elim (fun h ↦ hℒ_sub_ℱ h)
        (fun h ↦ cores_subset ℱ h)
      exact (mem_cores.mp hX𝒞).2 S hSℱ hSX
  have h𝒞ne : 𝒞.Nonempty := cores_nonempty_iff.mpr hℱne
  have hbound := sum_cutDegree_le_two_card_sub_one_of_laminar hlam_union hcores_eq h𝒞ne hℒ_wf
  calc
    ∑ C ∈ 𝒞, cutDegree I C = ∑ C ∈ 𝒞, cutDegree J C := by
      refine Finset.sum_congr rfl fun C hC ↦ ?_
      simp [cutDegree_eq_card, hcut_eq C hC]
    _ ≤ 2 * 𝒞.card - 1 := hbound

/-- Variant of Lemma `\label{l:local-ratio}` avoiding natural-number subtraction:
`∑ C ∈ 𝒞(ℱ), d_I(C) ≤ 2 |𝒞(ℱ)|`, valid even when `ℱ` is empty. -/
theorem sum_cutDegree_cores_le_two_card [DecidableEq V] {I : Finset (Sym2 V)}
    {ℱ : Finset (Finset V)} (hℱ : IsSemiUncrossable ℱ) (hmin : IsMinimalCover I ℱ) :
    ∑ C ∈ cores ℱ, cutDegree I C ≤ 2 * (cores ℱ).card := by
  by_cases hne : ℱ.Nonempty
  · exact (sum_cutDegree_cores_le hℱ hne hmin).trans (Nat.sub_le _ _)
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    subst hne
    rw [cores_eq_empty_iff.mpr rfl]
    simp

end LaminarCharging

end Papers.arxiv_2307_08270
