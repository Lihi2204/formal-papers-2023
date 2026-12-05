module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christine W. Bang, Vanessa Didelez, "Do we
   become wiser with time? On causal equivalence with tiered background knowledge",
   arXiv:2306.01638 (v1), https://arxiv.org/abs/2306.01638. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01638.Meek1Initial

/-!
# Theorem 2 Necessity and Repaired Sufficiency (`arXiv:2306.01638v1`, Section 4 & Supplement E)

Formalizes the unconditional necessity (`⇒`) direction of Theorem 2 and the
sharp repaired sufficiency results for Theorem 2 and Corollary 4
under the Meek-1-initial covering condition.

## Main declarations

- `isCompatibleTiered_symm`: symmetry of compatibility for tiered orderings.
- `theorem2_necessity`: unconditional necessity direction of Theorem 2.
- `theorem2_repaired_sufficiency`: sharp sufficiency direction of Theorem 2 under Meek-1-initial
  covering.
- `corollary4_repaired_sufficiency`: sharp Corollary 4 under Meek-1-initial covering.

## Source correspondence

Compiled source `main.tex` (`arXiv:2306.01638v1`):
- Section 4.1, Theorem 2 (`\label{mainthm}`, lines 363–370; proof lines 1042–1062)
- Section 4.2, Corollary 4 (`\label{corollary:informative}`, lines 418–429; proof lines 1064–1074)

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2306_01638/Errata.lean`.
-/

public section

open Function Relation

namespace Papers.arxiv_2306_01638

private lemma list_tier_le_of_step_le {V : Type*} {f : V → ℕ} {π : List V} {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length)
    (h : ∀ k, a ≤ k → (hk : k + 1 < π.length) → k < b → f (π[k]'(by omega)) ≤ f (π[k + 1]'hk)) :
    f (π[a]'(by omega)) ≤ f (π[b]'hb) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (ih (by omega) (by omega) fun k h1 hk h2 ↦ h k h1 hk (by omega)).trans
      (h (a + d) (by omega) hb (by omega))

private lemma list_tier_le_of_step_ge {V : Type*} {f : V → ℕ} {π : List V} {a b : ℕ}
    (hab : a ≤ b) (hb : b < π.length)
    (h : ∀ k, a ≤ k → (hk : k + 1 < π.length) → k < b → f (π[k + 1]'hk) ≤ f (π[k]'(by omega))) :
    f (π[b]'hb) ≤ f (π[a]'(by omega)) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact le_rfl
  | succ d ih =>
    exact (h (a + d) (by omega) hb (by omega)).trans
      (ih (by omega) (by omega) fun k h1 hk h2 ↦ h k h1 hk (by omega))

private lemma reflTransGen_of_chain {V : Type*} {R : V → V → Prop} {ξ : List V}
    (hR : ∀ k : ℕ, (hk : k + 1 < ξ.length) → R (ξ[k]'(by omega)) (ξ[k + 1]'hk))
    {a b : ℕ} (hab : a ≤ b) (hb : b < ξ.length) :
    ReflTransGen R (ξ[a]'(by omega)) (ξ[b]'hb) := by
  obtain ⟨d, hd⟩ : ∃ d, b = a + d := ⟨b - a, by omega⟩
  subst hd; induction d with
  | zero => exact .refl
  | succ d ih => exact (ih (by omega) (by omega)).tail (hR (a + d) hb)

section Theorem2AndRepairedSufficiency
variable {V : Type*}

/-- Compatibility of tiered orderings is symmetric. -/
theorem isCompatibleTiered_symm {τ₁ τ₂ : TieredOrdering V} (h : IsCompatibleTiered τ₁ τ₂) :
    IsCompatibleTiered τ₂ τ₁ := by
  rw [isCompatibleTiered_iff] at h ⊢
  exact fun u v huv ↦ not_lt.mp fun hvu ↦ not_le_of_gt huv (h v u hvu)

private lemma isEarliestPath_reverse_iff {G : MixedGraph V} {τ : TieredOrdering V}
    {π : List V} (hrev : ∀ {σ : List V}, IsSimplePath G σ → IsSimplePath G σ.reverse) :
    IsEarliestPath G τ π.reverse ↔ IsEarliestPath G τ π := by
  suffices h : ∀ {ρ : List V}, IsEarliestPath G τ ρ → IsEarliestPath G τ ρ.reverse from
    ⟨fun hr ↦ by simpa using h hr, h⟩
  intro ρ hρ; rcases isEarliestPath_iff.mp hρ with ⟨hsimp, hno⟩
  refine isEarliestPath_iff.mpr ⟨hrev hsimp, ?_⟩
  rintro ⟨π₁, sub, hπ₁, hearl, hsub2, hin1, hin2⟩
  refine hno ⟨π₁.reverse, sub.reverse, hrev hπ₁, ?_, by simpa using hsub2,
    List.reverse_infix.mpr hin1, by simpa using List.reverse_infix.mpr hin2⟩
  simpa only [isEarlierPath_iff, List.mem_reverse] using hearl

private lemma two_infix_of_getElem {ξ : List V} {i : ℕ} (hi : i + 1 < ξ.length) :
    [ξ[i]'(by omega), ξ[i + 1]'hi].IsInfix ξ := by
  refine ⟨ξ.take i, ξ.drop (i + 2), ?_⟩
  have h1 := List.take_append_drop i ξ
  rw [List.drop_eq_getElem_cons (by omega), List.drop_eq_getElem_cons hi] at h1
  simpa only [List.append_assoc, List.cons_append, List.nil_append,
    show i + 1 + 1 = i + 2 by omega] using h1

private lemma two_infix_append_singleton {γ : List V} (hne : γ ≠ []) {u w : V}
    (hu : γ[γ.length - 1]'(Nat.sub_lt (List.length_pos_of_ne_nil hne) Nat.one_pos) = u) :
    [u, w].IsInfix (γ ++ [w]) := by
  refine ⟨γ.dropLast, [], ?_⟩
  have h1 := List.dropLast_append_getLast hne
  rw [List.getLast_eq_getElem hne, hu] at h1
  conv_rhs => rw [← h1]
  simp [List.append_assoc]

private lemma simplePath_slice_of_lt {H : SimpleGraph V} {σ : List V}
    (hσ : IsSimplePath (MixedGraph.ofSimpleGraph H) σ) {iv ia : ℕ}
    (hiv_lt : iv < ia) (hia : ia < σ.length) :
    IsSimplePath (MixedGraph.ofSimpleGraph H) ((σ.take (ia + 1)).drop iv) ∧
      ∃ h : 2 ≤ ((σ.take (ia + 1)).drop iv).length,
        ((σ.take (ia + 1)).drop iv)[0]'(by omega) = σ[iv]'(by omega) ∧
        ((σ.take (ia + 1)).drop iv)[((σ.take (ia + 1)).drop iv).length - 1]'(by omega) =
          σ[ia]'hia := by
  rcases isSimplePath_iff.mp hσ with ⟨_, hnodup, hstep⟩
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
  have hlen : ((σ.take (ia + 1)).drop iv).length = ia + 1 - iv := by
    rw [List.length_drop, List.length_take_of_le (by omega)]
  have hget : ∀ k (hk : k < ((σ.take (ia + 1)).drop iv).length),
      ((σ.take (ia + 1)).drop iv)[k]'hk = σ[iv + k]'(by omega) := fun k _ ↦ by
    rw [List.getElem_drop, List.getElem_take]
  refine ⟨isSimplePath_iff.mpr ⟨List.ne_nil_of_length_pos (by omega),
      hnodup.sublist ((List.drop_sublist iv _).trans (List.take_sublist (ia + 1) σ)),
      fun k hk ↦ ?_⟩, by omega, hget 0 (by omega), ?_⟩
  · simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
    rw [hget k (by omega), hget (k + 1) hk]
    simpa only [Nat.add_assoc] using hstep (iv + k) (by omega)
  · rw [hget _ (by omega)]; congr 1; omega

private lemma exists_unshielded_to_mem {H : SimpleGraph V} {σ π : List V}
    (hσ : IsSimplePath (MixedGraph.ofSimpleGraph H) σ) {v : V} (hv : v ∈ σ) (hv_not : v ∉ π)
    (hmeet : ∃ a ∈ σ, a ∈ π) :
    ∃ ρ : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph H) ρ ∧ ∃ h : 2 ≤ ρ.length,
      ρ[0]'(by omega) = v ∧ ρ[ρ.length - 1]'(by omega) ∈ π ∧
      ∀ k : ℕ, (hk : k + 1 < ρ.length) → ρ[k]'(by omega) ∉ π := by
  classical
  obtain ⟨a, haσ, haπ⟩ := hmeet
  obtain ⟨iv, hiv, rfl⟩ := List.mem_iff_getElem.mp hv
  obtain ⟨ia, hia, rfl⟩ := List.mem_iff_getElem.mp haσ
  have hne : iv ≠ ia := fun heq ↦ hv_not (heq ▸ haπ)
  obtain ⟨ρ₀, hρ₀_simp, hρ₀_len, hρ₀_0, hρ₀_last⟩ :
      ∃ ρ₀ : List V, IsSimplePath (MixedGraph.ofSimpleGraph H) ρ₀ ∧ ∃ h : 2 ≤ ρ₀.length,
        ρ₀[0]'(by omega) = σ[iv]'hiv ∧ ρ₀[ρ₀.length - 1]'(by omega) ∈ π := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · obtain ⟨h1, h2, h3, h4⟩ := simplePath_slice_of_lt hσ hlt hia
      exact ⟨_, h1, h2, h3, h4 ▸ haπ⟩
    · have hσ_rev := isSimplePath_digon_reverse_iff.mpr hσ
      have hlt' : σ.length - 1 - iv < σ.length - 1 - ia := by omega
      have hia' : σ.length - 1 - ia < σ.reverse.length := by simp; omega
      obtain ⟨h1, h2, h3, h4⟩ := simplePath_slice_of_lt hσ_rev hlt' hia'
      have hv_rev : σ.reverse[σ.length - 1 - iv]'(by simp; omega) = σ[iv]'hiv := by
        rw [List.getElem_reverse]; congr 1; omega
      have ha_rev : σ.reverse[σ.length - 1 - ia]'hia' = σ[ia]'hia := by
        rw [List.getElem_reverse]; congr 1; omega
      exact ⟨_, h1, h2, h3.trans hv_rev, h4 ▸ ha_rev ▸ haπ⟩
  have hex : ∃ m : ℕ, ∃ hm : m < ρ₀.length, ρ₀[m]'hm ∈ π :=
    ⟨ρ₀.length - 1, by omega, hρ₀_last⟩
  let m := Nat.find hex
  obtain ⟨hm_lt, hm_mem⟩ := Nat.find_spec hex
  have hm_min : ∀ k < m, ∀ hk : k < ρ₀.length, ρ₀[k]'hk ∉ π := fun k hk _ hmem ↦
    Nat.find_min hex hk ⟨_, hmem⟩
  have hm_pos : 1 ≤ m := by
    by_contra hm0; have h0 : m = 0 := by omega
    have h0_mem : ρ₀[0]'(by omega) ∈ π := by convert hm_mem using 2; exact h0.symm
    exact hv_not (hρ₀_0 ▸ h0_mem)
  let ρ₁ := ρ₀.take (m + 1)
  have hρ₁_len : ρ₁.length = m + 1 := List.length_take_of_le (by omega)
  have hρ₁_0 : ρ₁[0]'(by omega) = σ[iv]'hiv := by
    dsimp [ρ₁]; rw [List.getElem_take]; exact hρ₀_0
  have hρ₁_last : ρ₁[ρ₁.length - 1]'(by omega) ∈ π := by
    have hidx : ρ₁.length - 1 = m := by rw [hρ₁_len]; omega
    have h1 : ρ₁[ρ₁.length - 1]'(by omega) = ρ₁[m]'(by rw [hρ₁_len]; omega) := by
      simp only [hidx]
    have h2 : ρ₁[m]'(by rw [hρ₁_len]; omega) = ρ₀[m]'hm_lt := by
      dsimp [ρ₁]; rw [List.getElem_take]
    exact (h1.trans h2) ▸ hm_mem
  have hρ₁_init : ∀ k : ℕ, (hk : k + 1 < ρ₁.length) → ρ₁[k]'(by omega) ∉ π := fun k hk ↦ by
    dsimp [ρ₁]; rw [List.getElem_take]; exact hm_min k (by rw [hρ₁_len] at hk; omega) (by omega)
  suffices key : ∀ n : ℕ, ∀ ρ : List V, ρ.length = n →
      IsSimplePath (MixedGraph.ofSimpleGraph H) ρ → ∀ (hρ2 : 2 ≤ ρ.length),
      ρ[0]'(by omega) = σ[iv]'hiv → ρ[ρ.length - 1]'(by omega) ∈ π →
      (∀ k : ℕ, (hk : k + 1 < ρ.length) → ρ[k]'(by omega) ∉ π) →
      ∃ ρ' : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph H) ρ' ∧ ∃ h : 2 ≤ ρ'.length,
        ρ'[0]'(by omega) = σ[iv]'hiv ∧ ρ'[ρ'.length - 1]'(by omega) ∈ π ∧
        ∀ k : ℕ, (hk : k + 1 < ρ'.length) → ρ'[k]'(by omega) ∉ π from
    key ρ₁.length ρ₁ rfl (isSimplePath_digon_take hρ₀_simp (by omega)) (by omega)
      hρ₁_0 hρ₁_last hρ₁_init
  intro n; induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro ρ hlen_eq hρ_simp hρ2 hρ0 hρlast hρinit
    by_cases hunsh : ∀ i : ℕ, ∀ hi : i + 2 < ρ.length, ¬ H.Adj (ρ[i]'(by omega)) (ρ[i + 2]'hi)
    · exact ⟨ρ, isUnshieldedPath_iff.mpr ⟨hρ_simp, by simpa using hunsh⟩,
        hρ2, hρ0, hρlast, hρinit⟩
    · push Not at hunsh; obtain ⟨i, hi, hadj⟩ := hunsh
      rcases isSimplePath_iff.mp hρ_simp with ⟨_, hnodup, hstep⟩
      simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hstep
      let ρ' : List V := ρ.take (i + 1) ++ ρ.drop (i + 2)
      have ht_len : (ρ.take (i + 1)).length = i + 1 := List.length_take_of_le (by omega)
      have hlen' : ρ'.length = ρ.length - 1 := by
        dsimp [ρ']; rw [List.length_append, ht_len, List.length_drop]; omega
      have hsub' : ρ'.Sublist ρ := by
        have hsplit := (List.take_append_drop (i + 1) ρ).symm
        rw [List.drop_eq_getElem_cons (by omega)] at hsplit
        conv_rhs => rw [hsplit]
        exact .append (List.Sublist.refl _) (.cons _ (List.Sublist.refl _))
      have hget_l : ∀ m (hm : m < i + 1), ρ'[m]'(by omega) = ρ[m]'(by omega) := fun m hm ↦ by
        dsimp [ρ']; rw [List.getElem_append_left (by rw [ht_len]; exact hm), List.getElem_take]
      have hget_r : ∀ m (hm1 : i + 1 ≤ m) (hm2 : m < ρ'.length),
          ρ'[m]'hm2 = ρ[m + 1]'(by omega) := fun m hm1 hm2 ↦ by
        dsimp [ρ']; rw [List.getElem_append_right (by rw [ht_len]; exact hm1), List.getElem_drop]
        congr 1; rw [ht_len]; omega
      have hρ'_simp : IsSimplePath (MixedGraph.ofSimpleGraph H) ρ' := by
        refine isSimplePath_iff.mpr ⟨List.ne_nil_of_length_pos (by omega),
          hnodup.sublist hsub', fun k hk ↦ ?_⟩
        simp only [MixedGraph.underlyingGraph_ofSimpleGraph]
        rcases Nat.lt_trichotomy k i with hlt | rfl | hgt
        · rw [hget_l k (by omega), hget_l (k + 1) (by omega)]; exact hstep k (by omega)
        · rw [hget_l k (by omega), hget_r (k + 1) (by omega) hk]; exact hadj
        · rw [hget_r k (by omega) (by omega), hget_r (k + 1) (by omega) hk]
          exact hstep (k + 1) (by omega)
      exact ih ρ'.length (by omega) ρ' rfl hρ'_simp (by omega)
        (by rw [hget_l 0 (by omega)]; exact hρ0)
        (by rw [hget_r (ρ'.length - 1) (by omega) (by omega)]
            simpa only [show ρ'.length - 1 + 1 = ρ.length - 1 by omega] using hρlast)
        (fun k hk ↦ by
          rcases lt_or_ge k (i + 1) with hlt | hge
          · rw [hget_l k hlt]; exact hρinit k (by omega)
          · rw [hget_r k hge (by omega)]; exact hρinit (k + 1) (by omega))

private lemma contradiction_of_simplePath_to_mem_earlier {C : MixedGraph V} {τ : TieredOrdering V}
    {π γ : List V} (hπ : IsSimplePath (MixedGraph.ofSimpleGraph C.digon) π) (hπ2 : 2 ≤ π.length)
    (he : IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ π)
    (hγ : IsSimplePath (MixedGraph.ofSimpleGraph C.digon) γ) (hγ1 : 1 ≤ γ.length)
    (hearlier : ∀ w ∈ π, τ (γ[0]'(by omega)) < τ w)
    (hlast : γ[γ.length - 1]'(by omega) ∈ π) : False := by
  classical
  have hex : ∃ q : ℕ, ∃ hq : q < γ.length, γ[q]'hq ∈ π := ⟨γ.length - 1, by omega, hlast⟩
  let q := Nat.find hex
  obtain ⟨hq_lt, hq_mem⟩ := Nat.find_spec hex
  have hq_min : ∀ i < q, ∀ hi : i < γ.length, γ[i]'hi ∉ π := fun i hi _ hmem ↦
    Nat.find_min hex hi ⟨_, hmem⟩
  have hq_pos : 1 ≤ q := by
    by_contra hq0; have h0 : q = 0 := by omega
    have h0_mem : γ[0]'(by omega) ∈ π := by convert hq_mem using 2; exact h0.symm
    exact lt_irrefl _ (hearlier _ h0_mem)
  let γ' := γ.take (q + 1)
  have hγ'_len : γ'.length = q + 1 := List.length_take_of_le (by omega)
  have hγ'_get : ∀ i (hi : i < γ'.length), γ'[i]'hi = γ[i]'(by omega) := fun i hi ↦ by
    dsimp [γ']; rw [List.getElem_take]
  have hγ'_simp := isSimplePath_digon_take hγ (by omega : 1 ≤ q + 1)
  have h0_mem_γ' : γ[0]'(by omega) ∈ γ' := by
    rw [← hγ'_get 0 (by omega)]; exact List.getElem_mem _
  suffices aux : ∀ {ξ : List V}, IsSimplePath (MixedGraph.ofSimpleGraph C.digon) ξ →
      IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ ξ →
      (∀ x, x ∈ ξ ↔ x ∈ π) → ∀ k : ℕ, (hk1 : k + 1 < ξ.length) → ξ[k]'(by omega) = γ[q]'hq_lt →
      False by
    obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.mp hq_mem
    rcases lt_or_eq_of_le (Nat.le_sub_one_of_lt hk_lt) with hk1 | hkl
    · exact aux hπ he (fun _ ↦ Iff.rfl) k (by omega) hk_eq
    · refine aux (isSimplePath_digon_reverse_iff.mpr hπ)
        ((isEarliestPath_reverse_iff (G := MixedGraph.ofSimpleGraph C.digon)
          (fun h ↦ isSimplePath_digon_reverse_iff.mpr h)).mpr he)
        (fun x ↦ List.mem_reverse) 0 (by simp; omega) ?_
      simpa [List.getElem_reverse, hkl] using hk_eq
  intro ξ hξ heξ hmem k hk1 hk_eq
  have hξ_nodup := (isSimplePath_iff.mp hξ).2.1
  have hξ_step := (isSimplePath_iff.mp hξ).2.2
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hξ_step
  let w' := ξ[k + 1]'hk1
  have hw'_not : w' ∉ γ' := by
    intro hmem'; obtain ⟨i, hi, hi_eq⟩ := List.mem_iff_getElem.mp hmem'
    rw [hγ'_get i hi] at hi_eq
    rcases lt_or_eq_of_le (by rw [hγ'_len] at hi; omega : i ≤ q) with hil | rfl
    · exact hq_min i hil (by omega) ((hmem _).mp (by rw [hi_eq]; exact List.getElem_mem _))
    · exact absurd (hξ_nodup.getElem_inj_iff.mp (hi_eq.symm.trans hk_eq.symm)) (by omega)
  have hlast_γ' : γ'[γ'.length - 1]'(by omega) = ξ[k]'(by omega) := by
    rw [hγ'_get (γ'.length - 1) (by omega), hk_eq]; congr 1; omega
  have hγ'_ne : γ' ≠ [] := List.ne_nil_of_length_pos (by rw [hγ'_len]; omega)
  have hπ₁_simp := isSimplePath_digon_append_singleton hγ'_simp
    hγ'_ne hw'_not (hlast_γ' ▸ hξ_step k hk1)
  exact (isEarliestPath_iff.mp heξ).2 ⟨γ' ++ [w'], [ξ[k]'(by omega), w'], hπ₁_simp,
    isEarlierPath_iff.mpr ⟨γ[0]'(by omega), List.mem_append_left _ h0_mem_γ',
      fun z hz ↦ hearlier z ((hmem z).mp hz)⟩, by simp,
    two_infix_append_singleton hγ'_ne hlast_γ',
    two_infix_of_getElem hk1⟩

private lemma digon_adj_of_arc_and_not_rev [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ))
    {D : Digraph V} (hG_rep : (essentialMPDAG C (tieredKnowledge τ)).Represents D)
    {a b c : V} (hne : a ≠ b) (hac : C.digon.Adj a c) (hbc : C.digon.Adj b c)
    (hGac : (essentialMPDAG C (tieredKnowledge τ)).arc a c)
    (hnGcb : ¬ (essentialMPDAG C (tieredKnowledge τ)).arc c b) :
    C.digon.Adj a b := by
  let G := essentialMPDAG C (tieredKnowledge τ)
  have hm1 := essentialMPDAG_tiered_isMeek1Closed hC hc
  have hG_und : G.underlyingGraph = C.underlyingGraph := essentialMPDAG_underlyingGraph C _
  have hC_rep : C.Represents D := ((essentialMPDAG_tiered_represents_iff hC hc).mp hG_rep).1
  have hC_und : C.underlyingGraph.Adj a b := by
    by_contra hno; have hG_no : ¬ G.underlyingGraph.Adj a b := hG_und.symm ▸ hno
    rcases (G.underlyingGraph_adj b c).mp (hG_und.symm ▸ C.adj_underlyingGraph_of_digon hbc) with
      hd | hGbc | hGcb
    · exact (MixedGraph.isMeek1Closed_iff).mp hm1 c b
        ((MixedGraph.meekRule1_iff).mpr ⟨hd.symm, a, hGac, hG_no⟩)
    · have himm := isImmorality_of_not_underlying hG_rep.toSimpleGraphInclusive_eq hne
        (hG_rep.adj_of_arc hGac) (hG_rep.adj_of_arc hGbc) hG_no
      exact C.disjoint_digon_arc hac (hC_rep.isVStructure_of_isImmorality himm).arc_left
    · exact hnGcb hGcb
  rcases (C.underlyingGraph_adj a b).mp hC_und with hd | ha | ha
  · exact hd
  · exact (hC.isChainGraph.not_arc_of_digon_reachable
      (hac.reachable.trans hbc.symm.reachable) ha).elim
  · exact (hC.isChainGraph.not_arc_of_digon_reachable
      (hbc.reachable.trans hac.symm.reachable) ha).elim

private lemma not_isEarliestPath_of_equiv_aux [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) (hcompat : IsCompatibleTiered τ₁ τ₂)
    (heq : essentialMPDAG C (tieredKnowledge τ₁) = essentialMPDAG C (tieredKnowledge τ₂))
    {π : List V} (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (hne₂ : ¬ IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π) :
    ¬ IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π := by
  classical
  have hπ_simp := (isUnshieldedPath_iff.mp hπ).1
  intro he₁
  rw [isEarliestPath_iff] at hne₂; push Not at hne₂
  obtain ⟨σ, sub, hσ, hearl₂, hsub2, hsubσ, hsubπ⟩ := hne₂ hπ_simp
  obtain ⟨v, hvσ, hv_lt⟩ := isEarlierPath_iff.mp hearl₂
  have hv_not : v ∉ π := fun hmem ↦ lt_irrefl _ (hv_lt v hmem)
  have hπ2 : 2 ≤ π.length := hsub2.trans hsubπ.length_le
  have hmeet : ∃ a ∈ σ, a ∈ π := by
    have hne : sub ≠ [] := List.ne_nil_of_length_pos (by omega)
    exact ⟨sub.head hne, hsubσ.subset (List.head_mem hne), hsubπ.subset (List.head_mem hne)⟩
  obtain ⟨ρ, hρ, hρ2, hρ0, hρlast, hρinit⟩ := exists_unshielded_to_mem hσ hvσ hv_not hmeet
  have hρ_step := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hρ).1).2.2
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hρ_step
  have hex_inc : ∃ p : ℕ, ∃ hp : p + 1 < ρ.length, τ₂ (ρ[p]'(by omega)) < τ₂ (ρ[p + 1]'hp) := by
    by_contra hno; push Not at hno
    exact not_le_of_gt (hρ0 ▸ hv_lt _ hρlast)
      (list_tier_le_of_step_ge (f := τ₂) (by omega : 0 ≤ ρ.length - 1) (by omega)
        fun k _ hk _ ↦ hno k hk)
  let p := Nat.find hex_inc
  obtain ⟨hp_lt, hp_inc⟩ := Nat.find_spec hex_inc
  have hp_min : ∀ k < p, ∀ hk : k + 1 < ρ.length,
      ¬ τ₂ (ρ[k]'(by omega)) < τ₂ (ρ[k + 1]'hk) := fun k hk _ hlt ↦
    Nat.find_min hex_inc hk ⟨_, hlt⟩
  have hp_le_v : τ₂ (ρ[p]'(by omega)) ≤ τ₂ v := by
    rw [← hρ0]
    exact list_tier_le_of_step_ge (f := τ₂) (Nat.zero_le p) (by omega)
      fun k _ hk hkp ↦ not_lt.mp (hp_min k hkp hk)
  have hρp_unsh := drop_unshieldedPath_digon hρ (by omega : p < ρ.length)
  have hρp_len : 2 ≤ (ρ.drop p).length := by rw [List.length_drop]; omega
  have hρp0 : (ρ.drop p)[0]'(by omega) = ρ[p]'(by omega) := by simp
  have hρp1 : (ρ.drop p)[1]'(by omega) = ρ[p + 1]'hp_lt := by simp
  have hρp_head2 :
      (essentialMPDAG C (tieredKnowledge τ₂)).arc
        ((ρ.drop p)[0]'(by omega)) ((ρ.drop p)[1]'(by omega)) := by
    rw [hρp0, hρp1]
    exact arc_essentialMPDAG_of_tieredUndirected hc₂
      ((tieredUndirected_arc C τ₂ _ _).mpr ⟨hρ_step p hp_lt, hp_inc⟩)
  have hρp_head1 :
      (essentialMPDAG C (tieredKnowledge τ₁)).arc
        ((ρ.drop p)[0]'(by omega)) ((ρ.drop p)[1]'(by omega)) :=
    heq ▸ hρp_head2
  have hf₁ : IsForcedByTieredPath C τ₁ (ρ[p]'(by omega)) (ρ[p + 1]'hp_lt) :=
    ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁ _ _).mp
      (hρp0 ▸ hρp1 ▸ hρp_head1)).resolve_left (C.disjoint_digon_arc (hρ_step p hp_lt))
  obtain ⟨α, hα, hα2, ⟨_, hα01⟩, _, hα_u, hα_v⟩ := isForcedByTieredPath_iff.mp hf₁
  have hα_step0 := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hα).1).2.2 0 (by omega)
  simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hα_step0
  have hα_arc := arc_essentialMPDAG_of_tieredUndirected hc₁
    ((tieredUndirected_arc C τ₁ _ _).mpr ⟨hα_step0, hα01⟩)
  obtain ⟨hγ_unsh, hγ_len, ⟨_, hγ0, _⟩, ⟨_, _, hγ_last⟩⟩ :=
    unshielded_splice_dropLast_tail hC hc₁ hα hα2 hα_arc hρp_unsh hρp_len hρp_head1
      (hα_u.trans hρp0.symm) (hα_v.trans hρp1.symm)
  have hγ_last' :
      (α.dropLast ++ (ρ.drop p).tail)[(α.dropLast ++ (ρ.drop p).tail).length - 1]'(by omega) =
        ρ[ρ.length - 1]'(by omega) := by
    refine hγ_last.trans ?_; rw [List.getElem_drop]; congr 1; rw [List.length_drop]; omega
  by_cases hall_earlier : ∀ w ∈ π, τ₁ (α[0]'(by omega)) < τ₁ w
  · exact contradiction_of_simplePath_to_mem_earlier hπ_simp hπ2 he₁
      (isUnshieldedPath_iff.mp hγ_unsh).1 (by omega) (by rw [hγ0]; exact hall_earlier)
      (hγ_last' ▸ hρlast)
  · push Not at hall_earlier; obtain ⟨w, hwπ, hw_le⟩ := hall_earlier
    have hα_len2 : α.length = 2 := by
      by_contra hne2
      have hlt_rp : τ₁ (α[0]'(by omega)) < τ₁ (ρ[p]'(by omega)) := by
        rw [← hα_u]
        exact tier_lt_of_unimodal_zero hC hc₁ hα (by omega) hα01
          (α.length - 2) (by omega) (by omega)
      exact not_le_of_gt (lt_of_le_of_lt hp_le_v (hv_lt w hwπ))
        ((isCompatibleTiered_iff.mp hcompat) w _ (lt_of_le_of_lt hw_le hlt_rp))
    have hα0_eq : α[0]'(by omega) = ρ[p]'(by omega) := by convert hα_u using 2; omega
    have hα1_eq : α[1]'(by omega) = ρ[p + 1]'hp_lt := by convert hα_v using 2; omega
    have hlt_p_p1 : τ₁ (ρ[p]'(by omega)) < τ₁ (ρ[p + 1]'hp_lt) := by rwa [← hα0_eq, ← hα1_eq]
    have hw_eq : τ₁ w = τ₁ (ρ[p]'(by omega)) :=
      le_antisymm (hα0_eq ▸ hw_le) (not_lt.mp fun hlt ↦
        not_le_of_gt (lt_of_le_of_lt hp_le_v (hv_lt w hwπ))
          ((isCompatibleTiered_iff.mp hcompat) w _ hlt))
    obtain ⟨D₁, hrep₁, henc₁⟩ := consistentWith_iff.mp hc₁
    have hG₁_rep : (essentialMPDAG C (tieredKnowledge τ₁)).Represents D₁ :=
      (essentialMPDAG_tiered_represents_iff hC hc₁).mpr ⟨hrep₁, henc₁⟩
    have hG₁_ρ := arc_along_unshielded_of_arc_head hC hc₁ hρp_unsh hρp_len hρp_head1
    have hρ_arc : ∀ t, p ≤ t → (ht : t + 1 < ρ.length) →
        (essentialMPDAG C (tieredKnowledge τ₁)).arc (ρ[t]'(by omega)) (ρ[t + 1]'ht) :=
      fun t hpt ht ↦ by
        have := hG₁_ρ (t - p) (by rw [List.length_drop]; omega)
        simpa only [List.getElem_drop, show p + (t - p) = t by omega,
          show p + (t - p + 1) = t + 1 by omega] using this
    have hρ_lt : ∀ t, p < t → (ht : t < ρ.length) → τ₁ (ρ[p]'(by omega)) < τ₁ (ρ[t]'ht) :=
      fun t hpt ht ↦ lt_of_lt_of_le hlt_p_p1 (list_tier_le_of_step_le (f := τ₁)
        (by omega : p + 1 ≤ t) ht fun k _ hk _ ↦
          (digraphEncodes_tieredKnowledge_iff D₁ τ₁).mp henc₁
            (hG₁_rep.adj_of_arc (hρ_arc k (by omega) hk)))
    have hlt_r : τ₁ w < τ₁ (ρ[ρ.length - 1]'(by omega)) := by
      rw [hw_eq]; exact hρ_lt (ρ.length - 1) (by omega) (by omega)
    obtain ⟨kw, hkw, hkw_eq⟩ := List.mem_iff_getElem.mp hwπ
    obtain ⟨kr, hkr, hkr_eq⟩ := List.mem_iff_getElem.mp hρlast
    have hne_wr : kw ≠ kr := fun heq ↦ by
      subst heq; exact ne_of_lt hlt_r (congrArg τ₁ (hkw_eq.symm.trans hkr_eq))
    suffices orient_case : ∀ (ξ : List V),
        IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) ξ →
        IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ ξ →
        (∀ z ∈ ξ, τ₂ (ρ[p]'(by omega)) < τ₂ z) →
        (∀ t : ℕ, (ht : t + 1 < ρ.length) → ρ[t]'(by omega) ∉ ξ) →
        ∀ kw kr : ℕ, (hkw : kw < ξ.length) → (hkr : kr < ξ.length) → kw < kr →
        τ₁ (ξ[kw]'hkw) = τ₁ (ρ[p]'(by omega)) → ξ[kr]'hkr = ρ[ρ.length - 1]'(by omega) → False by
      rcases lt_or_gt_of_ne hne_wr with hlt_idx | hgt_idx
      · exact orient_case π hπ he₁ (fun z hz ↦ lt_of_le_of_lt hp_le_v (hv_lt z hz)) hρinit
          kw kr hkw hkr hlt_idx ((congrArg τ₁ hkw_eq).trans hw_eq) hkr_eq
      · have hπ_rev := isUnshieldedPath_digon_reverse_iff.mpr hπ
        have he₁_rev := (isEarliestPath_reverse_iff (G := MixedGraph.ofSimpleGraph C.digon)
          (fun h ↦ isSimplePath_digon_reverse_iff.mpr h)).mpr he₁
        have hkw'_eq : π.reverse[π.length - 1 - kw]'(by simp; omega) = w := by
          rw [List.getElem_reverse]; simpa [show π.length - 1 - (π.length - 1 - kw) = kw by omega]
        have hkr'_eq : π.reverse[π.length - 1 - kr]'(by simp; omega) =
            ρ[ρ.length - 1]'(by omega) := by
          rw [List.getElem_reverse]; simpa [show π.length - 1 - (π.length - 1 - kr) = kr by omega]
        exact orient_case π.reverse hπ_rev he₁_rev
          (fun z hz ↦ lt_of_le_of_lt hp_le_v (hv_lt z (List.mem_reverse.mp hz)))
          (fun t ht hmem ↦ hρinit t ht (List.mem_reverse.mp hmem))
          (π.length - 1 - kw) (π.length - 1 - kr) (by simp; omega) (by simp; omega) (by omega)
          ((congrArg τ₁ hkw'_eq).trans hw_eq) hkr'_eq
    intro ξ hξ heξ hτ₂_ξ hρ_not_ξ kw kr hkw hkr hkw_kr hkw_tier hkr_eq
    have hξ_simp := (isUnshieldedPath_iff.mp hξ).1
    have hξ_step := (isSimplePath_iff.mp hξ_simp).2.2
    simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hξ_step
    have hξ2 : 2 ≤ ξ.length := by omega
    have hex_j : ∃ j : ℕ, ∃ h1 : kw ≤ j, ∃ h2 : j < kr,
        τ₁ (ξ[j]'(by omega)) < τ₁ (ξ[j + 1]'(by omega)) := by
      by_contra hno; push Not at hno
      exact not_le_of_gt
        (by rw [hkw_tier, hkr_eq]; exact hρ_lt (ρ.length - 1) (by omega) (by omega))
        (list_tier_le_of_step_ge (f := τ₁) hkw_kr.le hkr fun m hm1 _ hm2 ↦ hno m hm1 hm2)
    let j := Nat.find hex_j
    obtain ⟨hj_ge, hj_lt, hj_inc⟩ := Nat.find_spec hex_j
    have hj_len : j < ξ.length := by omega
    have hj_tier_le : τ₁ (ξ[j]'hj_len) ≤ τ₁ (ρ[p]'(by omega)) := by
      rw [← hkw_tier]
      exact list_tier_le_of_step_ge (f := τ₁) (π := ξ) hj_ge hj_len fun m hm1 _ hm2 ↦
        not_lt.mp fun hlt ↦ Nat.find_min hex_j hm2 ⟨hm1, Nat.lt_trans hm2 hj_lt, hlt⟩
    have hj_tier : τ₁ (ξ[j]'(by omega)) = τ₁ (ρ[p]'(by omega)) :=
      le_antisymm hj_tier_le (not_lt.mp fun hlt ↦
        not_le_of_gt (hτ₂_ξ (ξ[j]'(by omega)) (List.getElem_mem _))
          ((isCompatibleTiered_iff.mp hcompat) _ _ hlt))
    have hξj_unsh := drop_unshieldedPath_digon hξ (by omega : j < ξ.length)
    have hξj_len : 2 ≤ (ξ.drop j).length := by rw [List.length_drop]; omega
    have hξj_lt : ∀ m, j < m → (hm : m ≤ kr) →
        τ₁ (ρ[p]'(by omega)) < τ₁ (ξ[m]'(by omega)) := fun m hjm hm ↦ by
      rw [← hj_tier]
      have h01' : τ₁ ((ξ.drop j)[0]'(by omega)) < τ₁ ((ξ.drop j)[1]'(by omega)) := by
        dsimp only [j] at *; simpa only [List.getElem_drop, Nat.add_zero] using hj_inc
      have hres := tier_lt_of_unimodal_zero hC hc₁ hξj_unsh (by omega) h01' (m - j)
        (by omega) (by rw [List.length_drop]; omega)
      simpa only [List.getElem_drop, Nat.add_zero, show j + (m - j) = m by omega] using hres
    have hξ_arc : ∀ m, j ≤ m → (hm : m < kr) →
        (essentialMPDAG C (tieredKnowledge τ₁)).arc (ξ[m]'(by omega)) (ξ[m + 1]'(by omega)) := by
      have hhead : (essentialMPDAG C (tieredKnowledge τ₁)).arc
          ((ξ.drop j)[0]'(by omega)) ((ξ.drop j)[1]'(by omega)) := by
        simp only [List.getElem_drop, Nat.add_zero]
        exact arc_essentialMPDAG_of_tieredUndirected hc₁
          ((tieredUndirected_arc C τ₁ _ _).mpr ⟨hξ_step j (by omega), hj_inc⟩)
      have hall := arc_along_unshielded_of_arc_head hC hc₁ hξj_unsh hξj_len hhead
      intro m hjm hm; have := hall (m - j) (by rw [List.length_drop]; omega)
      simpa only [List.getElem_drop, show j + (m - j) = m by omega,
        show j + (m - j + 1) = m + 1 by omega] using this
    have step_back : ∀ {t : ℕ} {x : V}, p < t → (ht : t + 1 < ρ.length) → x ∈ ξ →
        C.digon.Adj (ρ[t]'(by omega)) x →
        (essentialMPDAG C (tieredKnowledge τ₁)).arc x (ρ[t]'(by omega)) →
        C.digon.Adj (ρ[t - 1]'(by omega)) x := fun {t x} hpt ht hx hadj harc ↦
      digon_adj_of_arc_and_not_rev hC hc₁ hG₁_rep
        (fun heq ↦ hρ_not_ξ (t - 1) (by omega) (by rw [heq]; exact hx))
        (by simpa only [show t - 1 + 1 = t by omega] using hρ_step (t - 1) (by omega))
        hadj.symm
        (by simpa only [show t - 1 + 1 = t by omega] using hρ_arc (t - 1) (by omega) (by omega))
        (fun hrev ↦ hrep₁.isAcyclic.not_transGen_self (ρ[t]'(by omega))
          (.head (hG₁_rep.adj_of_arc hrev) (.single (hG₁_rep.adj_of_arc harc))))
    have hchain_down : ∀ d : ℕ, d ≤ kr - 1 - j →
        ∃ t : ℕ, ∃ ht : p ≤ t, ∃ htl : t + 1 < ρ.length,
          C.digon.Adj (ρ[t]'(by omega)) (ξ[kr - 1 - d]'(by omega)) := by
      intro d; induction d with
      | zero =>
        intro _; refine ⟨ρ.length - 2, by omega, by omega, ?_⟩; simp only [Nat.sub_zero]
        refine digon_adj_of_arc_and_not_rev hC hc₁ hG₁_rep
          (fun heq ↦ hρ_not_ξ (ρ.length - 2) (by omega) (by rw [heq]; exact List.getElem_mem _))
          (by simpa only [show ρ.length - 2 + 1 = ρ.length - 1 by omega] using
            hρ_step (ρ.length - 2) (by omega))
          (by rw [← hkr_eq]; simpa only [show kr - 1 + 1 = kr by omega] using
            hξ_step (kr - 1) (by omega))
          (by simpa only [show ρ.length - 2 + 1 = ρ.length - 1 by omega] using
            hρ_arc (ρ.length - 2) (by omega) (by omega))
          (fun hrev ↦ by
            rw [← hkr_eq] at hrev
            have hrev' : (essentialMPDAG C (tieredKnowledge τ₁)).arc
                (ξ[kr - 1 + 1]'(by omega)) (ξ[kr - 1]'(by omega)) := by
              simpa only [show kr - 1 + 1 = kr by omega] using hrev
            exact hrep₁.isAcyclic.not_transGen_self (ξ[kr - 1]'(by omega))
              (.head (hG₁_rep.adj_of_arc (hξ_arc (kr - 1) (by omega) (by omega)))
                (.single (hG₁_rep.adj_of_arc hrev'))))
      | succ d ih =>
        intro hd; let m := kr - 1 - (d + 1)
        have hex_t : ∃ t : ℕ, ∃ ht : p ≤ t, ∃ htl : t + 1 < ρ.length,
            C.digon.Adj (ρ[t]'(by omega)) (ξ[m + 1]'(by omega)) := by
          simpa only [show kr - 1 - d = m + 1 by omega] using ih (by omega)
        let t := Nat.find hex_t
        have ht_spec : ∃ ht : p ≤ t, ∃ htl : t + 1 < ρ.length,
            C.digon.Adj (ρ[t]'(by omega)) (ξ[m + 1]'(by omega)) := Nat.find_spec hex_t
        obtain ⟨ht_ge, ht_lt, ht_adj⟩ := ht_spec
        have hn_rev : ¬ (essentialMPDAG C (tieredKnowledge τ₁)).arc
            (ξ[m + 1]'(by omega)) (ρ[t]'(by omega)) := by
          intro harc; rcases eq_or_lt_of_le ht_ge with ht_eq | hgt
          · have harc' : (essentialMPDAG C (tieredKnowledge τ₁)).arc
                (ξ[m + 1]'(by omega)) (ρ[p]'(by omega)) := by
              simpa only [← ht_eq] using harc
            exact not_le_of_gt (hξj_lt (m + 1) (by omega) (by omega))
              ((digraphEncodes_tieredKnowledge_iff D₁ τ₁).mp henc₁ (hG₁_rep.adj_of_arc harc'))
          · exact Nat.find_min hex_t (by omega : t - 1 < t)
              ⟨by omega, by omega, step_back hgt ht_lt (List.getElem_mem _) ht_adj harc⟩
        exact ⟨t, ht_ge, ht_lt, (digon_adj_of_arc_and_not_rev hC hc₁ hG₁_rep
          (fun heq ↦ hρ_not_ξ t ht_lt (by rw [← heq]; exact List.getElem_mem _))
          (hξ_step m (by omega)) ht_adj (hξ_arc m (by omega) (by omega)) hn_rev).symm⟩
    have hex_tj : ∃ t : ℕ, ∃ ht : p ≤ t, ∃ htl : t + 1 < ρ.length,
        C.digon.Adj (ρ[t]'(by omega)) (ξ[j]'(by omega)) := by
      simpa only [show kr - 1 - (kr - 1 - j) = j by omega] using hchain_down (kr - 1 - j) le_rfl
    let tj := Nat.find hex_tj
    have htj_spec : ∃ ht : p ≤ tj, ∃ htl : tj + 1 < ρ.length,
        C.digon.Adj (ρ[tj]'(by omega)) (ξ[j]'(by omega)) := Nat.find_spec hex_tj
    obtain ⟨htj_ge, htj_lt, htj_adj⟩ := htj_spec
    have htj_eq : tj = p := by
      by_contra hne_p; have hgt_p : p < tj := by omega
      have harc_j_tj := arc_essentialMPDAG_of_tieredUndirected hc₁
        ((tieredUndirected_arc C τ₁ _ _).mpr ⟨htj_adj.symm, hj_tier ▸ hρ_lt tj hgt_p (by omega)⟩)
      exact Nat.find_min hex_tj (by omega : tj - 1 < tj)
        ⟨by omega, by omega, step_back hgt_p htj_lt (List.getElem_mem _) htj_adj harc_j_tj⟩
    have hadj_pj : C.digon.Adj (ρ[p]'(by omega)) (ξ[j]'(by omega)) := by
      simpa only [← htj_eq] using htj_adj
    have harc_pj1 : (essentialMPDAG C (tieredKnowledge τ₁)).arc
        (ρ[p]'(by omega)) (ξ[j]'(by omega)) :=
      heq ▸ arc_essentialMPDAG_of_tieredUndirected hc₂
        ((tieredUndirected_arc C τ₂ _ _).mpr ⟨hadj_pj, hτ₂_ξ _ (List.getElem_mem _)⟩)
    have hf_pj := ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁ _ _).mp
      harc_pj1).resolve_left (C.disjoint_digon_arc hadj_pj)
    obtain ⟨β, hβ, hβ2, ⟨_, hβ01⟩, _, _, hβ_v⟩ := isForcedByTieredPath_iff.mp hf_pj
    have hβ_lt : τ₁ (β[0]'(by omega)) < τ₁ (ρ[p]'(by omega)) := by
      rw [← hj_tier, ← hβ_v]
      exact tier_lt_of_unimodal_zero hC hc₁ hβ (by omega) hβ01 (β.length - 1) (by omega) (by omega)
    have hβ_earlier : ∀ z ∈ ξ, τ₁ (β[0]'(by omega)) < τ₁ z := fun z hz ↦
      not_le.mp fun hle ↦ not_le_of_gt (hτ₂_ξ z hz)
        ((isCompatibleTiered_iff.mp hcompat) z _ (lt_of_le_of_lt hle hβ_lt))
    exact contradiction_of_simplePath_to_mem_earlier hξ_simp hξ2 heξ
      (isUnshieldedPath_iff.mp hβ).1 (by omega) hβ_earlier
      (hβ_v.symm ▸ List.getElem_mem (by omega : j < ξ.length))

private lemma firstCrossTierForward_imp_of_earliest_sub [Finite V] {C : MixedGraph V}
    (hC : C.IsCPDAG) {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) (hcompat : IsCompatibleTiered τ₁ τ₂)
    (hle : ∀ u v : V, (essentialMPDAG C (tieredKnowledge τ₂)).arc u v →
      (essentialMPDAG C (tieredKnowledge τ₁)).arc u v)
    {π : List V} (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (he₁ : IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π) {u v : V}
    (hf₁ : IsFirstCrossTierForward C τ₁ π u v)
    (harc₂ : (essentialMPDAG C (tieredKnowledge τ₂)).arc u v) :
    (tieredUndirected C τ₂).arc u v := by
  obtain ⟨i, hi, hu, hv, harc₁, _⟩ := isFirstCrossTierForward_iff.mp hf₁
  obtain ⟨hd_uv, hτ₁_lt⟩ := (tieredUndirected_arc C τ₁ u v).mp harc₁
  rw [tieredUndirected_arc]
  refine ⟨hd_uv, lt_of_le_of_ne ((isCompatibleTiered_iff.mp hcompat) u v hτ₁_lt) fun heq₂ ↦ ?_⟩
  have hf₂ := ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₂ u v).mp
    harc₂).resolve_left (C.disjoint_digon_arc hd_uv)
  obtain ⟨σ, hσ, hσ2, ⟨_, hσ01⟩, _, hσ_u, hσ_v⟩ := isForcedByTieredPath_iff.mp hf₂
  have hσ3 : 3 ≤ σ.length := by
    by_contra hlt; have h2 : σ.length = 2 := by omega
    rw [show u = σ[0]'(by omega) by convert hσ_u.symm using 2; omega,
      show v = σ[1]'(by omega) by convert hσ_v.symm using 2; omega] at heq₂
    rw [heq₂] at hσ01; exact lt_irrefl _ hσ01
  let w₀ := σ[σ.length - 3]'(by omega)
  have hw₀u_dig : C.digon.Adj w₀ u := by
    have hs := (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hσ).1).2.2 (σ.length - 3) (by omega)
    simp only [MixedGraph.underlyingGraph_ofSimpleGraph] at hs
    simpa only [w₀, hσ_u, show σ.length - 3 + 1 = σ.length - 2 by omega] using hs
  have hσ_head : (essentialMPDAG C (tieredKnowledge τ₂)).arc (σ[0]'(by omega)) (σ[1]'(by omega)) :=
    arc_essentialMPDAG_of_tieredUndirected hc₂ ((tieredUndirected_arc C τ₂ _ _).mpr
      ⟨by simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using
        (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hσ).1).2.2 0 (by omega), hσ01⟩)
  have hG₁_w₀u : (essentialMPDAG C (tieredKnowledge τ₁)).arc w₀ u := hle w₀ u (by
    simpa only [w₀, hσ_u, show σ.length - 3 + 1 = σ.length - 2 by omega] using
      arc_along_unshielded_of_arc_head hC hc₂ hσ hσ2 hσ_head (σ.length - 3) (by omega))
  have hf₁_w₀u := ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁ w₀ u).mp
    hG₁_w₀u).resolve_left (C.disjoint_digon_arc hw₀u_dig)
  obtain ⟨α, hα, hα2, ⟨_, hα01⟩, _, _, hα_u⟩ := isForcedByTieredPath_iff.mp hf₁_w₀u
  obtain ⟨D₁, hrep₁, henc₁⟩ := consistentWith_iff.mp hc₁
  have hG₁_rep : (essentialMPDAG C (tieredKnowledge τ₁)).Represents D₁ :=
    (essentialMPDAG_tiered_represents_iff hC hc₁).mpr ⟨hrep₁, henc₁⟩
  have hα_head := arc_essentialMPDAG_of_tieredUndirected hc₁ ((tieredUndirected_arc C τ₁ _ _).mpr
    ⟨by simpa [MixedGraph.underlyingGraph_ofSimpleGraph] using
      (isSimplePath_iff.mp (isUnshieldedPath_iff.mp hα).1).2.2 0 (by omega), hα01⟩)
  have hG₁_α := arc_along_unshielded_of_arc_head hC hc₁ hα hα2 hα_head
  have hv_not_α : v ∉ α := by
    intro hmem; obtain ⟨m, hm, hmv⟩ := List.mem_iff_getElem.mp hmem
    have htr : ReflTransGen D₁.Adj v u := by
      rw [← hmv, ← hα_u]
      exact reflTransGen_of_chain (fun j hj ↦ hG₁_rep.adj_of_arc (hG₁_α j hj))
        (by omega : m ≤ α.length - 1) (by omega)
    exact hrep₁.isAcyclic.not_transGen_self u (TransGen.head'
      (hG₁_rep.adj_of_arc (arc_essentialMPDAG_of_tieredUndirected hc₁ harc₁)) htr)
  have hπ₁_simp := isSimplePath_digon_append_singleton (isUnshieldedPath_iff.mp hα).1
    (List.ne_nil_of_length_pos (by omega)) hv_not_α (hα_u ▸ hd_uv)
  have hα0_earlier : ∀ w ∈ π, τ₁ (α[0]'(by omega)) < τ₁ w := fun w hw ↦ by
    have hlt_u : τ₁ (α[0]'(by omega)) < τ₁ u := by
      rw [← hα_u]
      exact tier_lt_of_unimodal_zero hC hc₁ hα (by omega) hα01 (α.length - 1) (by omega) (by omega)
    exact lt_of_lt_of_le hlt_u (firstCrossTierOnPath_isMin_tier hC hc₁ hπ
      (isFirstCrossTierOnPath_iff.mpr (.inl hf₁)) w hw)
  exact (isEarliestPath_iff.mp he₁).2 ⟨α ++ [v], [u, v], hπ₁_simp,
    isEarlierPath_iff.mpr ⟨α[0]'(by omega), List.mem_append_left _ (List.getElem_mem _),
      hα0_earlier⟩, by simp,
    two_infix_append_singleton (List.ne_nil_of_length_pos (by omega)) hα_u,
    by simpa only [hu, hv] using two_infix_of_getElem hi⟩

private lemma firstCrossTierForward_equiv_of_earliest [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) (hcompat : IsCompatibleTiered τ₁ τ₂)
    (heq : essentialMPDAG C (tieredKnowledge τ₁) = essentialMPDAG C (tieredKnowledge τ₂))
    {π : List V} (hπ : IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π)
    (he₁ : IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π) {u v : V}
    (hf₁ : IsFirstCrossTierForward C τ₁ π u v) : IsFirstCrossTierForward C τ₂ π u v := by
  obtain ⟨i, hi, hu, hv, harc₁, hmin₁⟩ := isFirstCrossTierForward_iff.mp hf₁
  have harc₂ := heq ▸ arc_essentialMPDAG_of_tieredUndirected hc₁ harc₁
  have ht₂ := firstCrossTierForward_imp_of_earliest_sub hC hc₁ hc₂ hcompat (fun a b h ↦ heq ▸ h)
    hπ he₁ hf₁ harc₂
  refine isFirstCrossTierForward_iff.mpr ⟨i, hi, hu, hv, ht₂, fun k hk harc₂_k ↦ ?_⟩
  have hG₁_k := heq.symm ▸ arc_essentialMPDAG_of_tieredUndirected hc₂ harc₂_k
  have hd_k := ((tieredUndirected_arc C τ₂ _ _).mp harc₂_k).1
  have hf₁_k := ((essentialMPDAG_tiered_arc_iff_isForcedByTieredPath hC hc₁ _ _).mp
    hG₁_k).resolve_left (C.disjoint_digon_arc hd_k)
  obtain ⟨β, hβ, hβ2, ⟨_, hβ01⟩, _, hβ_u, hβ_v⟩ := isForcedByTieredPath_iff.mp hf₁_k
  rcases eq_or_lt_of_le hβ2 with hβ_len2 | hβ3
  · exact hmin₁ k hk ((tieredUndirected_arc C τ₁ _ _).mpr ⟨hd_k, by
      rwa [← show β[0]'(by omega) = π[k]'(by omega) by convert hβ_u using 2; omega,
        ← show β[1]'(by omega) = π[k + 1]'(by omega) by convert hβ_v using 2; omega]⟩)
  · obtain ⟨D₁, hrep₁, henc₁⟩ := consistentWith_iff.mp hc₁
    have hG₁_rep : (essentialMPDAG C (tieredKnowledge τ₁)).Represents D₁ :=
      (essentialMPDAG_tiered_represents_iff hC hc₁).mpr ⟨hrep₁, henc₁⟩
    have hD₁_chain := digraph_adj_along_unshielded_from hC hrep₁ hπ (by omega)
      (hG₁_rep.adj_of_arc hG₁_k)
    have hτ₁_k_le_u : τ₁ (π[k]'(by omega)) ≤ τ₁ u := by
      rw [← hu]
      exact list_tier_le_of_step_le (f := τ₁) hk.le (by omega) fun m _ hm _ ↦
        (digraphEncodes_tieredKnowledge_iff D₁ τ₁).mp henc₁ (hD₁_chain m (by omega) hm)
    have hβ_lt : τ₁ (β[0]'(by omega)) < τ₁ (π[k]'(by omega)) := by
      rw [← hβ_u]
      exact tier_lt_of_unimodal_zero hC hc₁ hβ (by omega) hβ01 (β.length - 2) (by omega) (by omega)
    have hβ_earlier : ∀ w ∈ π, τ₁ (β[0]'(by omega)) < τ₁ w := fun w hw ↦
      lt_of_lt_of_le (lt_of_lt_of_le hβ_lt hτ₁_k_le_u)
        (firstCrossTierOnPath_isMin_tier hC hc₁ hπ (isFirstCrossTierOnPath_iff.mpr (.inl hf₁)) w hw)
    have hsub_inβ : [π[k]'(by omega), π[k + 1]'(by omega)].IsInfix β := by
      have hinf := two_infix_of_getElem (by omega : β.length - 2 + 1 < β.length)
      simpa only [hβ_u, show β.length - 2 + 1 = β.length - 1 by omega, hβ_v] using hinf
    exact (isEarliestPath_iff.mp he₁).2
      ⟨β, [π[k]'(by omega), π[k + 1]'(by omega)], (isUnshieldedPath_iff.mp hβ).1,
        isEarlierPath_iff.mpr ⟨β[0]'(by omega), List.getElem_mem _, hβ_earlier⟩,
        by simp, hsub_inβ, two_infix_of_getElem (by omega : k + 1 < π.length)⟩

private lemma arc_essentialMPDAG_of_firstCrossTierOnPath {C : MixedGraph V}
    {τ : TieredOrdering V} (hc : ConsistentWith C (tieredKnowledge τ)) {π : List V} {u v : V}
    (hf : IsFirstCrossTierOnPath C τ π u v) :
    (essentialMPDAG C (tieredKnowledge τ)).arc u v := by
  rcases isFirstCrossTierOnPath_iff.mp hf with h | h <;>
    · obtain ⟨_, _, _, _, harc, _⟩ := isFirstCrossTierForward_iff.mp h
      exact arc_essentialMPDAG_of_tieredUndirected hc harc

/-- **Theorem 2 Unconditional Necessity (`⇒`)**: if two consistent compatible
tiered orderings produce the same MPDAG given a CPDAG `C`, then they agree on which unshielded
paths in `C.digon` are earliest, on the first cross-tier edges on every earliest unshielded path,
and on every fully shielded cross-tier edge (both in `C` and in `C.digon`). -/
theorem theorem2_necessity {V : Type*} [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) (hcompat : IsCompatibleTiered τ₁ τ₂)
    (heq : KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂)) :
    (∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
      (IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ↔
        IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π) ∧
      (IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π →
        ∀ u v : V, IsFirstCrossTierOnPath C τ₁ π u v ↔ IsFirstCrossTierOnPath C τ₂ π u v)) ∧
    (∀ u v : V, IsFullyShieldedEdge C u v →
      ((tieredUndirected C τ₁).arc u v ↔ (tieredUndirected C τ₂).arc u v)) ∧
    (∀ u v : V, IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v →
      ((tieredUndirected C τ₁).arc u v ↔ (tieredUndirected C τ₂).arc u v)) := by
  have hG_eq := knowledgeEquiv_iff.mp heq
  have hcompat' := isCompatibleTiered_symm hcompat
  have fs_iff : ∀ {u v : V},
      (∀ τ, ConsistentWith C (tieredKnowledge τ) →
        ((essentialMPDAG C (tieredKnowledge τ)).arc u v ↔
          C.arc u v ∨ (C.digon.Adj u v ∧ τ u < τ v))) →
      ((tieredUndirected C τ₁).arc u v ↔ (tieredUndirected C τ₂).arc u v) := fun {u v} hiff ↦ by
    rw [tieredUndirected_arc, tieredUndirected_arc]
    refine ⟨fun ⟨hd, hlt⟩ ↦ ?_, fun ⟨hd, hlt⟩ ↦ ?_⟩
    · exact ((hiff τ₂ hc₂).mp (hG_eq ▸ (hiff τ₁ hc₁).mpr (.inr ⟨hd, hlt⟩))).resolve_left
        (C.disjoint_digon_arc hd)
    · exact ((hiff τ₁ hc₁).mp (hG_eq.symm ▸ (hiff τ₂ hc₂).mpr (.inr ⟨hd, hlt⟩))).resolve_left
        (C.disjoint_digon_arc hd)
  refine ⟨fun π hπ ↦ ?_,
    fun u v hfs ↦ fs_iff fun _ hc ↦ essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge hC hc hfs,
    fun u v hfs ↦ fs_iff fun _ hc ↦
      essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge_digon hC hc hfs⟩
  have hearl_iff : IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ↔
      IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π :=
    ⟨fun h1 ↦ not_not.mp fun h2 ↦ not_isEarliestPath_of_equiv_aux hC hc₁ hc₂ hcompat hG_eq hπ h2 h1,
     fun h2 ↦ not_not.mp fun h1 ↦
        not_isEarliestPath_of_equiv_aux hC hc₂ hc₁ hcompat' hG_eq.symm hπ h1 h2⟩
  refine ⟨hearl_iff, fun he₁ u v ↦ ?_⟩
  have he₂ := hearl_iff.mp he₁
  have hrev_unsh := isUnshieldedPath_digon_reverse_iff.mpr hπ
  have he₁_rev := (isEarliestPath_reverse_iff (G := MixedGraph.ofSimpleGraph C.digon)
    (fun h ↦ isSimplePath_digon_reverse_iff.mpr h)).mpr he₁
  have he₂_rev := (isEarliestPath_reverse_iff (G := MixedGraph.ofSimpleGraph C.digon)
    (fun h ↦ isSimplePath_digon_reverse_iff.mpr h)).mpr he₂
  simp only [isFirstCrossTierOnPath_iff]
  constructor
  · rintro (hf | hr)
    · exact .inl (firstCrossTierForward_equiv_of_earliest hC hc₁ hc₂ hcompat hG_eq hπ he₁ hf)
    · exact .inr (firstCrossTierForward_equiv_of_earliest hC hc₁ hc₂ hcompat hG_eq
        hrev_unsh he₁_rev hr)
  · rintro (hf | hr)
    · exact .inl (firstCrossTierForward_equiv_of_earliest hC hc₂ hc₁ hcompat' hG_eq.symm
        hπ he₂ hf)
    · exact .inr (firstCrossTierForward_equiv_of_earliest hC hc₂ hc₁ hcompat' hG_eq.symm
        hrev_unsh he₂_rev hr)

/-- **Repaired Theorem 2 Sufficiency (`⇐`)**: if every Meek-1-initial cross-tier edge of `(C, τ₁)`
(resp. `(C, τ₂)`) is either fully shielded in `C.digon` or a first cross-tier edge on some
earliest unshielded path of `τ₁` (resp. `τ₂`), then Bang–Didelez conditions (i) and (ii) imply
`KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂)`. -/
theorem theorem2_repaired_sufficiency {V : Type*} [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂))
    (hrep₁ : ∀ u v : V, IsMeek1InitialCrossTier C τ₁ u v →
      IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v ∨
      ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
        IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ∧
        IsFirstCrossTierOnPath C τ₁ π u v)
    (hrep₂ : ∀ u v : V, IsMeek1InitialCrossTier C τ₂ u v →
      IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v ∨
      ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
        IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π ∧
        IsFirstCrossTierOnPath C τ₂ π u v)
    (hi₁ : ∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
      IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π →
      ∀ u v : V, IsFirstCrossTierOnPath C τ₁ π u v → IsFirstCrossTierOnPath C τ₂ π u v)
    (hi₂ : ∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
      IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π →
      ∀ u v : V, IsFirstCrossTierOnPath C τ₂ π u v → IsFirstCrossTierOnPath C τ₁ π u v)
    (hii : ∀ u v : V, IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v →
      ((tieredUndirected C τ₁).arc u v ↔ (tieredUndirected C τ₂).arc u v)) :
    KnowledgeEquiv C (tieredKnowledge τ₁) (tieredKnowledge τ₂) := by
  have h12 : IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂) := by
    rw [isMoreInformative_tiered_iff_meek1Initial hC hc₁ hc₂]
    intro u v hinit; obtain ⟨hd, hlt, _⟩ := isMeek1InitialCrossTier_iff.mp hinit
    rcases hrep₂ u v hinit with hfs | ⟨π, hπ, he, hf⟩
    · exact arc_essentialMPDAG_of_tieredUndirected hc₁
        ((hii u v hfs).mpr ((tieredUndirected_arc C τ₂ u v).mpr ⟨hd, hlt⟩))
    · exact arc_essentialMPDAG_of_firstCrossTierOnPath hc₁ (hi₂ π hπ he u v hf)
  have h21 : IsMoreInformative C (tieredKnowledge τ₂) (tieredKnowledge τ₁) := by
    rw [isMoreInformative_tiered_iff_meek1Initial hC hc₂ hc₁]
    intro u v hinit; obtain ⟨hd, hlt, _⟩ := isMeek1InitialCrossTier_iff.mp hinit
    rcases hrep₁ u v hinit with hfs | ⟨π, hπ, he, hf⟩
    · exact arc_essentialMPDAG_of_tieredUndirected hc₂
        ((hii u v hfs).mp ((tieredUndirected_arc C τ₁ u v).mpr ⟨hd, hlt⟩))
    · exact arc_essentialMPDAG_of_firstCrossTierOnPath hc₂ (hi₁ π hπ he u v hf)
  have hle₁ := (isContainedIn_iff.mp (isMoreInformative_iff.mp h12)).2
  have hle₂ := (isContainedIn_iff.mp (isMoreInformative_iff.mp h21)).2
  exact knowledgeEquiv_of_arc_iff fun u v ↦ ⟨hle₂ u v, hle₁ u v⟩

/-- Repaired Corollary 4 sufficiency: under the Meek-1-initial covering hypothesis for `τ₂`,
inclusion of Bang–Didelez conditions (i) and (ii) yields weak informativeness, and adding an
extra earliest-path or fully shielded cross-tier edge yields strict informativeness. -/
theorem corollary4_repaired_sufficiency {V : Type*} [Finite V] {C : MixedGraph V} (hC : C.IsCPDAG)
    {τ₁ τ₂ : TieredOrdering V} (hc₁ : ConsistentWith C (tieredKnowledge τ₁))
    (hc₂ : ConsistentWith C (tieredKnowledge τ₂)) (hcompat : IsCompatibleTiered τ₁ τ₂)
    (hrep₂ : ∀ u v : V, IsMeek1InitialCrossTier C τ₂ u v →
      IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v ∨
      ∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
        IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π ∧
        IsFirstCrossTierOnPath C τ₂ π u v)
    (hi : ∀ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π →
      IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₂ π →
      ∀ u v : V, IsFirstCrossTierOnPath C τ₂ π u v → (tieredUndirected C τ₁).arc u v)
    (hii : ∀ u v : V, IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v →
      (tieredUndirected C τ₂).arc u v → (tieredUndirected C τ₁).arc u v) :
    IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂) ∧
      ((∃ π : List V, IsUnshieldedPath (MixedGraph.ofSimpleGraph C.digon) π ∧
          IsEarliestPath (MixedGraph.ofSimpleGraph C.digon) τ₁ π ∧
          ∃ u v : V, IsFirstCrossTierOnPath C τ₁ π u v ∧ ¬ (tieredUndirected C τ₂).arc u v) ∨
       (∃ u v : V, IsFullyShieldedEdge (MixedGraph.ofSimpleGraph C.digon) u v ∧
          (tieredUndirected C τ₁).arc u v ∧ ¬ (tieredUndirected C τ₂).arc u v) →
        IsStrictlyMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂)) := by
  have hmore : IsMoreInformative C (tieredKnowledge τ₁) (tieredKnowledge τ₂) := by
    rw [isMoreInformative_tiered_iff_meek1Initial hC hc₁ hc₂]
    intro u v hinit; obtain ⟨hd, hlt, _⟩ := isMeek1InitialCrossTier_iff.mp hinit
    rcases hrep₂ u v hinit with hfs | ⟨π, hπ, he, hf⟩
    · exact arc_essentialMPDAG_of_tieredUndirected hc₁
        (hii u v hfs ((tieredUndirected_arc C τ₂ u v).mpr ⟨hd, hlt⟩))
    · exact arc_essentialMPDAG_of_tieredUndirected hc₁ (hi π hπ he u v hf)
  refine ⟨hmore, fun hextra ↦ ?_⟩
  have hle := (isContainedIn_iff.mp (isMoreInformative_iff.mp hmore)).2
  rw [isStrictlyMoreInformative_iff]; refine ⟨hmore, ?_⟩
  rcases hextra with ⟨π, hπ, he₁, u, v, hf₁, hn₂⟩ | ⟨u, v, hfs, harc₁, hn₂⟩
  · intro heq
    have harc₂_G : (essentialMPDAG C (tieredKnowledge τ₂)).arc u v :=
      heq ▸ arc_essentialMPDAG_of_firstCrossTierOnPath hc₁ hf₁
    rcases isFirstCrossTierOnPath_iff.mp hf₁ with hf_fwd | hf_rev
    · exact hn₂ (firstCrossTierForward_imp_of_earliest_sub hC hc₁ hc₂ hcompat hle hπ he₁
        hf_fwd harc₂_G)
    · exact hn₂ (firstCrossTierForward_imp_of_earliest_sub hC hc₁ hc₂ hcompat hle
        (isUnshieldedPath_digon_reverse_iff.mpr hπ)
        ((isEarliestPath_reverse_iff (G := MixedGraph.ofSimpleGraph C.digon)
          (fun h ↦ isSimplePath_digon_reverse_iff.mpr h)).mpr he₁) hf_rev harc₂_G)
  · intro heq
    have harc₂_G : (essentialMPDAG C (tieredKnowledge τ₂)).arc u v :=
      heq ▸ arc_essentialMPDAG_of_tieredUndirected hc₁ harc₁
    exact hn₂ ((tieredUndirected_arc C τ₂ u v).mpr
      (((essentialMPDAG_tiered_arc_iff_of_isFullyShieldedEdge_digon hC hc₂ hfs).mp
        harc₂_G).resolve_left (C.disjoint_digon_arc ((tieredUndirected_arc C τ₁ u v).mp harc₁).1)))

end Theorem2AndRepairedSufficiency

end Papers.arxiv_2306_01638
