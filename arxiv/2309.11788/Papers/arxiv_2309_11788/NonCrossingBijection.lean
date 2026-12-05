module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Selig, Haoyue Zhu, "New
   combinatorial perspectives on MVP parking functions and their outcome map", arXiv:2309.11788,
   https://arxiv.org/abs/2309.11788. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ParkingFunction.MvpOutcome
public import PaperLib.Combinatorics.Enumerative.Motzkin
public import Papers.arxiv_2309_11788.Defs
public import Papers.arxiv_2309_11788.Subgraphs
public import Papers.arxiv_2309_11788.NonCrossing

import Mathlib.Tactic.FinCases

/-!
# Characterization of Valid 1-Subgraphs of the Decreasing Permutation

This module proves that the valid `1`-subgraphs of the decreasing permutation
`Combinatorics.decPerm n` coincide with the non-crossing matchings `nonCrossingMatchings n`,
yielding an explicit bijection `nonCrossingEquivMvpFibreDec` with the decreasing MVP outcome fibre
and an alternate proof that its cardinality is the `n`-th Motzkin number. It also formalizes the
concrete `n = 11` example and the general-permutation counterexamples showing that neither the
matching condition nor the non-crossing condition holds for arbitrary permutations.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 3.2.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788

/-! ### Prefix helpers for the decreasing-permutation characterization -/

private theorem mvpParkPrefix_congr_nc {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} (h : k₁ = k₂) :
    Combinatorics.mvpParkPrefix p k₁ hk₁ = Combinatorics.mvpParkPrefix p k₂ hk₂ := by
  subst h
  rfl

private theorem mvpParkPrefix_add_succ {n : ℕ} {p : Fin n → Fin n} {k d : ℕ}
    {hk : k + (d + 1) ≤ n} :
    Combinatorics.mvpParkPrefix p (k + (d + 1)) hk =
      (Combinatorics.mvpParkPrefix p (k + d) (Nat.le_of_succ_le hk)).bind fun spots ↦
        Combinatorics.mvpParkStep spots ⟨k + d, hk⟩ (p ⟨k + d, hk⟩) :=
  Combinatorics.mvpParkPrefix_succ p (k + d) hk

/-- If spot `s` holds car `c` at prefix `k₁` and no car arriving in `[k₁, k₂)` prefers `s`,
then spot `s` still holds `c` at prefix `k₂`. -/
private theorem mvpParkPrefix_stay {n : ℕ} {p : Fin n → Fin n} {k₁ k₂ : ℕ}
    {hk₁ : k₁ ≤ n} {hk₂ : k₂ ≤ n} {spots₁ spots₂ : Fin n → Option (Fin n)} {s c : Fin n}
    (h1 : Combinatorics.mvpParkPrefix p k₁ hk₁ = some spots₁)
    (hs : spots₁ s = some c) (hle : k₁ ≤ k₂)
    (h2 : Combinatorics.mvpParkPrefix p k₂ hk₂ = some spots₂)
    (hno : ∀ t : Fin n, k₁ ≤ t.1 → t.1 < k₂ → p t ≠ s) :
    spots₂ s = some c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hle
  induction d generalizing spots₂ with
  | zero =>
    exact Option.some.inj (h2.symm.trans h1) ▸ hs
  | succ d ih =>
    rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at h2
    obtain ⟨prev, hprev, hstep⟩ := h2
    have hprev_s := ih (Nat.le_add_right k₁ d) hprev
      (fun t ht1 ht2 ↦ hno t ht1 (Nat.lt_succ_of_lt ht2))
    exact mvpParkStep_eq_some_of_ne hstep hprev_s
      (Ne.symm (hno ⟨k₁ + d, hk₂⟩ (Nat.le_add_right k₁ d) (Nat.lt_succ_self _)))

/-! ### Theorem: `validOneSubgraphs (Combinatorics.decPerm n) = nonCrossingMatchings n` -/

/-- Matching condition for valid `1`-subgraphs of `Combinatorics.decPerm n`. -/
private theorem matching_of_isValidOneSubgraph_decPerm {n : ℕ} {Δ : Finset (Fin n × Fin n)}
    (hΔ : IsValidOneSubgraph (Combinatorics.decPerm n) Δ) :
    ∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2 := by
  have h1 : IsOneSubgraph (Combinatorics.decPerm n) Δ := hΔ.isOneSubgraph
  have hp2 : IsP2Free Δ := isP2Free_of_isValidOneSubgraph hΔ
  rw [isP2Free_iff] at hp2
  have hno_left_right : ∀ a b c : Fin n, (a, b) ∈ Δ → (b, c) ∈ Δ → False := fun a b c hab hbc ↦
    hp2 a b c (h1.lt_of_mem hab) (h1.lt_of_mem hbc) ⟨hab, hbc⟩
  intro e₁ h₁ e₂ h₂ hne
  refine ⟨?_, fun h ↦ hno_left_right e₂.1 e₂.2 e₁.2 h₂ (h ▸ h₁),
    fun h ↦ hno_left_right e₁.1 e₁.2 e₂.2 h₁ (h ▸ h₂),
    fun h ↦ hne (Prod.ext (h1.eq_of_mem h₁ (h ▸ h₂)) h)⟩
  -- Case (C): refute e₁.1 = e₂.1
  intro heq1
  set π := Combinatorics.decPerm n
  set p := subToPF π Δ
  have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF h1
  have hout : Combinatorics.mvpOutcome p hpPF = π := hΔ.mvpOutcome
  set i := e₁.1
  have hne2 : e₁.2 ≠ e₂.2 := fun h ↦ hne (Prod.ext heq1 h)
  set R := Finset.univ.filter fun v : Fin n ↦ (i, v) ∈ Δ
  have hR_ne : R.Nonempty := ⟨e₁.2, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩
  let j := R.min' hR_ne
  have hj_mem : (i, j) ∈ Δ := (Finset.mem_filter.mp (Finset.min'_mem R hR_ne)).2
  have hR'_ne : (R.erase j).Nonempty := by
    by_cases h1j : e₁.2 = j
    · refine ⟨e₂.2, Finset.mem_erase.mpr ⟨fun h ↦ hne2 (h1j.trans h.symm),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, heq1 ▸ h₂⟩⟩⟩
    · exact ⟨e₁.2, Finset.mem_erase.mpr ⟨h1j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, h₁⟩⟩⟩
  let k := (R.erase j).min' hR'_ne
  have hk_er : k ∈ R.erase j := Finset.min'_mem _ hR'_ne
  have hkj_ne : k ≠ j := (Finset.mem_erase.mp hk_er).1
  have hk_mem : (i, k) ∈ Δ := (Finset.mem_filter.mp (Finset.mem_erase.mp hk_er).2).2
  have hij : i < j := h1.lt_of_mem hj_mem
  have hjk : j < k := lt_of_le_of_ne
    (Finset.min'_le R k (Finset.mem_erase.mp hk_er).2) hkj_ne.symm
  have hmin_jk : ∀ v : Fin n, (i, v) ∈ Δ → v = j ∨ k ≤ v := fun v hv ↦ by
    by_cases hvj : v = j
    · exact Or.inl hvj
    · exact Or.inr (Finset.min'_le (R.erase j) v
        (Finset.mem_erase.mpr ⟨hvj, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hv⟩⟩))
  have hp_i : p (π i) = i :=
    subToPF_apply_of_not_mem (fun a ha ↦ hno_left_right a i j ha hj_mem)
  have hp_j : p (π j) = i := subToPF_apply_of_mem h1 hj_mem
  have hp_k : p (π k) = i := subToPF_apply_of_mem h1 hk_mem
  have hpi_kj : π k < π j := decPerm_lt_iff.mpr hjk
  have hpi_ji : π j < π i := decPerm_lt_iff.mpr hij
  -- Any car strictly between π k and π j, or strictly between π j and π i, does not prefer i
  have hno_between : ∀ c : Fin n, (π k).1 < c.1 → c.1 < (π i).1 → c ≠ π j → p c ≠ i := by
    intro c hck hci hcj hpc
    set r := π c
    have hcr : π r = c := decPerm_decPerm c
    have hri : i < r := decPerm_lt_iff.mp (hcr.symm ▸ hci)
    have hrk : r < k := decPerm_lt_iff.mp (hcr.symm ▸ hck)
    have hir : (i, r) ∈ Δ := (subToPF_apply_eq_iff h1 hri).mp (hcr.symm ▸ hpc)
    rcases hmin_jk r hir with hrj | hkr
    · exact hcj (hcr.symm.trans (congrArg π hrj))
    · exact not_lt_of_ge hkr hrk
  -- Any car strictly after π i has preference < i
  have hafter_lt : ∀ c : Fin n, (π i).1 < c.1 → p c < i := by
    intro c hci
    set r := π c
    have hcr : π r = c := decPerm_decPerm c
    have hri : r < i := decPerm_lt_iff.mp (hcr.symm ▸ hci)
    exact lt_of_le_of_lt (hcr ▸ subToPF_apply_le h1 r) hri
  -- Obtain prefix states at (π k)+1, π j, (π j)+1, π i, (π i)+1, n
  obtain ⟨sp_k1, hsp_k1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π k).1 + 1) (π k).2)
  obtain ⟨sp_j, hsp_j⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF (π j).1 (le_of_lt (π j).2))
  obtain ⟨sp_j1, hsp_j1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π j).1 + 1) (π j).2)
  obtain ⟨sp_i, hsp_i⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF (π i).1 (le_of_lt (π i).2))
  obtain ⟨sp_i1, hsp_i1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π i).1 + 1) (π i).2)
  have hsp_n : Combinatorics.mvpParkPrefix p n le_rfl = some (fun s ↦ some (π s)) := by
    have h := mvpParkPrefix_n_eq_some hpPF
    rwa [hout] at h
  -- 1. After π k arrives, sp_k1 i = some (π k)
  have hk_at_i : sp_k1 i = some (π k) := by
    rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hsp_k1
    obtain ⟨_, _, hstep⟩ := hsp_k1
    simpa [hp_k] using mvpParkStep_apply_pref hstep
  -- 2. Right before π j arrives, sp_j i = some (π k)
  have hsp_j_i : sp_j i = some (π k) :=
    mvpParkPrefix_stay hsp_k1 hk_at_i (Nat.succ_le_of_lt hpi_kj) hsp_j
      (fun t ht1 ht2 ↦ hno_between t ht1 (lt_trans ht2 hpi_ji) (Fin.ne_of_lt ht2))
  -- 3. When π j arrives, it parks at i and bumps π k to some l > i
  have hstep_j : Combinatorics.mvpParkStep sp_j (π j) i = some sp_j1 := by
    rw [Combinatorics.mvpParkPrefix_succ, hsp_j, Option.bind_some] at hsp_j1
    simpa [hp_j] using hsp_j1
  have hj_at_i : sp_j1 i = some (π j) := mvpParkStep_apply_pref hstep_j
  obtain ⟨l, hil, hsp_j_l_none, hbet_j, hsp_j1_l⟩ :
      ∃ l : Fin n, i < l ∧ sp_j l = none ∧
        (∀ t : Fin n, i < t → t < l → sp_j t ≠ none) ∧ sp_j1 l = some (π k) := by
    rw [mvpParkStep_eq_some_iff] at hstep_j
    rcases hstep_j with ⟨hnone, _⟩ | ⟨b, l, hbi, hil, hl_none, hbet, hupd⟩
    · simp [hsp_j_i] at hnone
    · have hb : b = π k := Option.some.inj (hbi.symm.trans hsp_j_i)
      subst hb
      exact ⟨l, hil, hl_none, hbet, by rw [hupd]; simp⟩
  -- 4. Right before π i arrives, sp_i i = some (π j)
  have hsp_i_i : sp_i i = some (π j) :=
    mvpParkPrefix_stay hsp_j1 hj_at_i (Nat.succ_le_of_lt hpi_ji) hsp_i
      (fun t ht1 ht2 ↦ hno_between t (lt_trans hpi_kj ht1) ht2 (Fin.ne_of_gt ht1))
  -- 5. When π i arrives, it bumps π j to some s_j > i; since no later car prefers ≥ i, s_j = j
  have hstep_i : Combinatorics.mvpParkStep sp_i (π i) i = some sp_i1 := by
    rw [Combinatorics.mvpParkPrefix_succ, hsp_i, Option.bind_some] at hsp_i1
    simpa [hp_i] using hsp_i1
  obtain ⟨s_j, his_j, hsp_i_sj_none, hsp_i1_sj⟩ :
      ∃ s_j : Fin n, i < s_j ∧ sp_i s_j = none ∧ sp_i1 s_j = some (π j) := by
    rw [mvpParkStep_eq_some_iff] at hstep_i
    rcases hstep_i with ⟨hnone, _⟩ | ⟨b, s_j, hbi, his_j, hsj_none, _, hupd⟩
    · simp [hsp_i_i] at hnone
    · have hb : b = π j := Option.some.inj (hbi.symm.trans hsp_i_i)
      subst hb
      exact ⟨s_j, his_j, hsj_none, by rw [hupd]; simp⟩
  have hsp_n_sj :=
    mvpParkPrefix_stay hsp_i1 hsp_i1_sj (π i).2 hsp_n
      (fun t ht1 _ ↦ ne_of_lt (lt_trans (hafter_lt t ht1) his_j))
  have hsj_eq : s_j = j := π.injective (Option.some.inj hsp_n_sj)
  have hsp_i_j_none : sp_i j = none := hsj_eq ▸ hsp_i_sj_none
  -- 6. Hence spot j is empty at every step m ≤ (π i).1
  have hj_empty_le : ∀ {m : ℕ} {hm : m ≤ n} {spots : Fin n → Option (Fin n)},
      m ≤ (π i).1 → Combinatorics.mvpParkPrefix p m hm = some spots → spots j = none := by
    intro m hm spots hmi hpref
    by_contra hne_none
    exact absurd hsp_i_j_none (mvpParkPrefix_occupied_mono hpref hne_none hmi hsp_i)
  -- 7. By induction from (π j).1 + 1 to (π i).1, car π k stays strictly between i and j
  have hk_lt_j : ∀ (d : ℕ) (hd : (π j).1 + 1 + d ≤ (π i).1) {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p ((π j).1 + 1 + d) (hd.trans (le_of_lt (π i).2)) = some spots →
      ∃ s : Fin n, i < s ∧ s < j ∧ spots s = some (π k) := by
    intro d
    induction d with
    | zero =>
      intro hd spots hpref
      have heq : spots = sp_j1 := Option.some.inj (hpref.symm.trans hsp_j1)
      subst heq
      have hlj : l ≤ j := by
        by_contra hnot
        exact absurd (hj_empty_le (le_of_lt hpi_ji) hsp_j) (hbet_j j hij (lt_of_not_ge hnot))
      have hlj_ne : l ≠ j := fun h ↦ by
        have hocc : spots j ≠ none := by rw [← h, hsp_j1_l]; simp
        exact hocc (hj_empty_le (Nat.succ_le_of_lt hpi_ji) hsp_j1)
      exact ⟨l, hil, lt_of_le_of_ne hlj hlj_ne, hsp_j1_l⟩
    | succ d ih =>
      intro hd spots hpref
      have hpref_orig := hpref
      have hkd : (π j).1 + 1 + d ≤ (π i).1 := Nat.le_of_succ_le hd
      rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at hpref
      obtain ⟨prev, hprev, hstep⟩ := hpref
      obtain ⟨s, his, hsj, hprev_s⟩ := ih hkd hprev
      let car : Fin n := ⟨(π j).1 + 1 + d, hd.trans (le_of_lt (π i).2)⟩
      by_cases hpc : p car = s
      · rw [hpc, mvpParkStep_eq_some_iff] at hstep
        rcases hstep with ⟨hnone, _⟩ | ⟨b, s₀, hbs, hss₀, _, hbet, hupd⟩
        · simp [hprev_s] at hnone
        · have hb : b = π k := Option.some.inj (hbs.symm.trans hprev_s)
          subst hb
          have hs₀_le : s₀ ≤ j := by
            by_contra hnot
            exact absurd (hj_empty_le hkd hprev) (hbet j hsj (lt_of_not_ge hnot))
          have hs₀_ne : s₀ ≠ j := fun h ↦ by
            have hocc : spots j ≠ none := by rw [← h, hupd]; simp
            exact hocc (hj_empty_le hd hpref_orig)
          exact ⟨s₀, lt_trans his hss₀, lt_of_le_of_ne hs₀_le hs₀_ne, by rw [hupd]; simp⟩
      · exact ⟨s, his, hsj, mvpParkStep_eq_some_of_ne hstep hprev_s (Ne.symm hpc)⟩
  -- Extract s at (π i).1, then step through π i and to n
  have hdi : (π j).1 + 1 + ((π i).1 - ((π j).1 + 1)) = (π i).1 :=
    Nat.add_sub_cancel' (Nat.succ_le_of_lt hpi_ji)
  obtain ⟨s, his, hsj, hsp_i_s⟩ :=
    hk_lt_j ((π i).1 - ((π j).1 + 1)) (le_of_eq hdi) ((mvpParkPrefix_congr_nc hdi).trans hsp_i)
  have hsp_i1_s : sp_i1 s = some (π k) :=
    mvpParkStep_eq_some_of_ne hstep_i hsp_i_s (ne_of_gt his)
  have hsp_n_s :=
    mvpParkPrefix_stay hsp_i1 hsp_i1_s (π i).2 hsp_n
      (fun t ht1 _ ↦ ne_of_lt (lt_trans (hafter_lt t ht1) his))
  have hsk : s = k := π.injective (Option.some.inj hsp_n_s)
  exact absurd (hsk ▸ hsj) (not_lt_of_ge (le_of_lt hjk))

/-- Non-crossing condition for valid `1`-subgraphs of `Combinatorics.decPerm n`. -/
private theorem nonCrossing_of_isValidOneSubgraph_decPerm {n : ℕ} {Δ : Finset (Fin n × Fin n)}
    (hΔ : IsValidOneSubgraph (Combinatorics.decPerm n) Δ)
    (hmatch : ∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, e₁ ≠ e₂ →
      e₁.1 ≠ e₂.1 ∧ e₁.1 ≠ e₂.2 ∧ e₁.2 ≠ e₂.1 ∧ e₁.2 ≠ e₂.2) :
    ∀ e₁ ∈ Δ, ∀ e₂ ∈ Δ, ¬ (e₁.1 < e₂.1 ∧ e₂.1 < e₁.2 ∧ e₁.2 < e₂.2) := by
  by_contra hnot
  push Not at hnot
  set π := Combinatorics.decPerm n
  set p := subToPF π Δ
  have h1 : IsOneSubgraph π Δ := hΔ.isOneSubgraph
  have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF h1
  have hout : Combinatorics.mvpOutcome p hpPF = π := hΔ.mvpOutcome
  -- Choose a crossing pair (i, k), (j, l) ∈ Δ minimizing k.1 - j.1
  let P : ℕ → Prop := fun d ↦
    ∃ i j k l : Fin n, i < j ∧ j < k ∧ k < l ∧ (i, k) ∈ Δ ∧ (j, l) ∈ Δ ∧ k.1 - j.1 = d
  have hexP : ∃ d : ℕ, P d := by
    obtain ⟨e₁, h₁, e₂, h₂, ha, hb, hc⟩ := hnot
    exact ⟨e₁.2.1 - e₂.1.1, e₁.1, e₂.1, e₁.2, e₂.2, ha, hb, hc, h₁, h₂, rfl⟩
  classical
  let d₀ := Nat.find hexP
  obtain ⟨i, j, k, l, hij, hjk, hkl, hik, hjl, hd₀⟩ := Nat.find_spec hexP
  have hmin : ∀ i' j' k' l' : Fin n, i' < j' → j' < k' → k' < l' →
      (i', k') ∈ Δ → (j', l') ∈ Δ → d₀ ≤ k'.1 - j'.1 := fun i' j' k' l' h1' h2' h3' h4' h5' ↦
    Nat.find_min' hexP ⟨i', j', k', l', h1', h2', h3', h4', h5', rfl⟩
  -- Preferences at i, j, k, l
  have hp_i : p (π i) = i := subToPF_apply_of_not_mem fun a ha ↦ by
    have hne : (a, i) ≠ (i, k) := fun h ↦ ne_of_lt (h1.lt_of_mem ha) (congrArg Prod.fst h)
    exact (hmatch (a, i) ha (i, k) hik hne).2.2.1 rfl
  have hp_j : p (π j) = j := subToPF_apply_of_not_mem fun a ha ↦ by
    have hne : (a, j) ≠ (j, l) := fun h ↦ ne_of_lt (h1.lt_of_mem ha) (congrArg Prod.fst h)
    exact (hmatch (a, j) ha (j, l) hjl hne).2.2.1 rfl
  have hp_k : p (π k) = i := subToPF_apply_of_mem h1 hik
  have hp_l : p (π l) = j := subToPF_apply_of_mem h1 hjl
  -- For every m with j < m < k, we have j < p (π m) < k
  have hmid_pref : ∀ m : Fin n, j < m → m < k → j < p (π m) ∧ p (π m) < k := by
    intro m hjm hmk
    refine ⟨?_, lt_of_le_of_lt (subToPF_apply_le h1 m) hmk⟩
    by_contra hle
    push Not at hle
    set a := p (π m)
    have ham : (a, m) ∈ Δ := (subToPF_apply_eq_iff h1 (lt_of_le_of_lt hle hjm)).mp rfl
    rcases eq_or_lt_of_le hle with rfl | haj
    · have hne : (a, m) ≠ (a, l) := fun h ↦
        ne_of_lt (lt_trans hmk hkl) (congrArg Prod.snd h)
      exact (hmatch (a, m) ham (a, l) hjl hne).1 rfl
    · have hle_d := hmin a j m l haj hjm (lt_trans hmk hkl) ham hjl
      have h1' : j.1 < m.1 := hjm
      have h2' : m.1 < k.1 := hmk
      omega
  -- Order of arrivals: π l < π k < π j < π i
  have hpi_lk : π l < π k := decPerm_lt_iff.mpr hkl
  have hpi_kj : π k < π j := decPerm_lt_iff.mpr hjk
  have hpi_ji : π j < π i := decPerm_lt_iff.mpr hij
  -- Obtain prefix states
  obtain ⟨sp_l1, hsp_l1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π l).1 + 1) (π l).2)
  obtain ⟨sp_k1, hsp_k1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π k).1 + 1) (π k).2)
  obtain ⟨sp_j, hsp_j⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF (π j).1 (le_of_lt (π j).2))
  obtain ⟨sp_j1, hsp_j1⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF ((π j).1 + 1) (π j).2)
  have hsp_n : Combinatorics.mvpParkPrefix p n le_rfl = some (fun s ↦ some (π s)) := by
    have h := mvpParkPrefix_n_eq_some hpPF
    rwa [hout] at h
  -- 1. Every spot t with j < t < k is occupied in sp_j (pigeonhole on cars {π m | j < m < k})
  have hmid_occ : ∀ t : Fin n, j < t → t < k → sp_j t ≠ none := by
    set I : Finset (Fin n) := Finset.univ.filter fun m : Fin n ↦ j < m ∧ m < k
    have hex_spot : ∀ m ∈ I, ∃ s ∈ I, sp_j s = some (π m) := by
      intro m hm
      rcases (Finset.mem_filter.mp hm).2 with ⟨hjm, hmk⟩
      have hmlt : (π m).1 < (π j).1 := decPerm_lt_iff.mpr hjm
      obtain ⟨s, hs, _⟩ := existsUnique_spot_of_mvpParkPrefix hsp_j hmlt
      have hjs : j < s := lt_of_lt_of_le (hmid_pref m hjm hmk).1
        (pref_le_of_mvpParkPrefix hsp_j hs)
      obtain ⟨s', hs', hss'⟩ := mvpParkPrefix_spot_le_of_le hsp_j hs (le_of_lt (π j).2) hsp_n
      have hs'm : s' = m := π.injective (Option.some.inj hs')
      have hsk : s < k := lt_of_le_of_lt (hs'm ▸ hss') hmk
      exact ⟨s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjs, hsk⟩, hs⟩
    let f : Fin n → Fin n := fun m ↦
      if hm : m ∈ I then (hex_spot m hm).choose else m
    have hf_mem : ∀ m ∈ I, f m ∈ I ∧ sp_j (f m) = some (π m) := fun m hm ↦ by
      simp only [f, dite_eq_left hm]
      exact (hex_spot m hm).choose_spec
    have hf_img_sub : I.image f ⊆ I := fun s hs ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hs
      exact (hf_mem m hm).1
    have hf_inj : Set.InjOn f I := fun m₁ hm₁ m₂ hm₂ heq ↦ by
      have h1' := (hf_mem m₁ hm₁).2
      have h2' := (hf_mem m₂ hm₂).2
      rw [heq] at h1'
      exact π.injective (Option.some.inj (h1'.symm.trans h2'))
    have hI_eq : I.image f = I :=
      Finset.eq_of_subset_of_card_le hf_img_sub (by rw [Finset.card_image_of_injOn hf_inj])
    intro t hjt htk
    have htI : t ∈ I := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjt, htk⟩
    rw [← hI_eq] at htI
    obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp htI
    rw [(hf_mem m hm).2]
    simp
  -- 2. Spot j is occupied in sp_j (since π l parked at j earlier)
  have hsp_j_j_occ : sp_j j ≠ none := by
    have hl_j : sp_l1 j = some (π l) := by
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hsp_l1
      obtain ⟨_, _, hstep⟩ := hsp_l1
      simpa [hp_l] using mvpParkStep_apply_pref hstep
    exact mvpParkPrefix_occupied_mono hsp_l1 (by rw [hl_j]; simp)
      (Nat.succ_le_of_lt (lt_trans hpi_lk hpi_kj)) hsp_j
  -- 3. Spot k is occupied in sp_j1 (after car π j arrives and bumps spot j)
  have hsp_j1_k_occ : sp_j1 k ≠ none := by
    have hstep_j : Combinatorics.mvpParkStep sp_j (π j) j = some sp_j1 := by
      rw [Combinatorics.mvpParkPrefix_succ, hsp_j, Option.bind_some] at hsp_j1
      simpa [hp_j] using hsp_j1
    by_cases hk_occ : sp_j k ≠ none
    · exact mvpParkPrefix_step_ne_none hstep_j hk_occ
    · push Not at hk_occ
      rw [mvpParkStep_eq_some_iff] at hstep_j
      rcases hstep_j with ⟨hnone, _⟩ | ⟨b, s₀, _, hjs₀, hs₀_none, hbet, hupd⟩
      · exact absurd hnone hsp_j_j_occ
      · have hs₀_eq : s₀ = k := by
          rcases lt_trichotomy s₀ k with hlt | heq | hgt
          · exact absurd hs₀_none (hmid_occ s₀ hjs₀ hlt)
          · exact heq
          · exact absurd hk_occ (hbet k hjk hgt)
        rw [hupd, hs₀_eq]
        simp
  -- 4. Car π k is still at spot i in sp_j1 (since only π k and π i prefer i)
  have hsp_j1_i : sp_j1 i = some (π k) := by
    have hk_i : sp_k1 i = some (π k) := by
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hsp_k1
      obtain ⟨_, _, hstep⟩ := hsp_k1
      simpa [hp_k] using mvpParkStep_apply_pref hstep
    refine mvpParkPrefix_stay hsp_k1 hk_i (Nat.succ_le_succ (le_of_lt hpi_kj)) hsp_j1 ?_
    intro c hc1 hc2 hpc
    set r := π c
    have hcr : π r = c := decPerm_decPerm c
    have hci : c < π i := Fin.lt_def.mpr (lt_of_lt_of_le hc2 (Nat.succ_le_of_lt hpi_ji))
    have hri : i < r := decPerm_lt_iff.mp (hcr.symm ▸ hci)
    have hrk : r < k := decPerm_lt_iff.mp (hcr.symm ▸ hc1)
    have hir : (i, r) ∈ Δ := (subToPF_apply_eq_iff h1 hri).mp (hcr.symm ▸ hpc)
    have hne : (i, r) ≠ (i, k) := fun h ↦ ne_of_lt hrk (congrArg Prod.snd h)
    exact (hmatch (i, r) hir (i, k) hik hne).1 rfl
  -- 5. Hence sp_j1 k = some c₀ with c₀ ≠ π k
  obtain ⟨c₀, hc₀, hc₀_ne⟩ : ∃ c₀ : Fin n, sp_j1 k = some c₀ ∧ c₀ ≠ π k := by
    cases hsk : sp_j1 k with
    | none => exact absurd hsk hsp_j1_k_occ
    | some c₀ =>
      refine ⟨c₀, rfl, fun heq ↦ ?_⟩
      subst heq
      obtain ⟨_, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix hsp_j1
        (Nat.lt_succ_of_lt hpi_kj)
      exact ne_of_lt (lt_trans hij hjk) ((huniq i hsp_j1_i).trans (huniq k hsk).symm)
  -- 6. For all m ≥ (π j).1 + 1, spot k stays occupied by some car ≠ π k
  have hk_never : ∀ (d : ℕ) (hd : (π j).1 + 1 + d ≤ n) {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p ((π j).1 + 1 + d) hd = some spots →
      ∃ c : Fin n, spots k = some c ∧ c ≠ π k := by
    intro d
    induction d with
    | zero =>
      intro hd spots hpref
      exact ⟨c₀, Option.some.inj (hpref.symm.trans hsp_j1) ▸ hc₀, hc₀_ne⟩
    | succ d ih =>
      intro hd spots hpref
      have hkd : (π j).1 + 1 + d ≤ n := Nat.le_of_succ_le hd
      rw [mvpParkPrefix_add_succ, Option.bind_eq_some_iff] at hpref
      obtain ⟨prev, hprev, hstep⟩ := hpref
      obtain ⟨c, hc, hne_c⟩ := ih hkd hprev
      let car : Fin n := ⟨(π j).1 + 1 + d, hd⟩
      by_cases hpc : p car = k
      · refine ⟨car, ?_, Fin.ne_of_gt (Fin.lt_def.mpr (lt_of_lt_of_le (Nat.lt_succ_of_lt hpi_kj)
          (Nat.le_add_right _ _)))⟩
        have hst := mvpParkStep_apply_pref hstep
        rwa [hpc] at hst
      · exact ⟨c, mvpParkStep_eq_some_of_ne hstep hc (Ne.symm hpc), hne_c⟩
  have hdn : (π j).1 + 1 + (n - ((π j).1 + 1)) = n := Nat.add_sub_cancel' (π j).2
  obtain ⟨c, hck, hne_c⟩ := hk_never (n - ((π j).1 + 1)) (le_of_eq hdn)
    ((mvpParkPrefix_congr_nc hdn).trans hsp_n)
  exact hne_c (Option.some.inj hck).symm

/-- Prime case of `⊇` in the decreasing-permutation characterization: if
`(0, Fin.last (m + 1)) ∈ Δ`, then `Δ` is valid given validity of the reduced non-crossing matching
on `Fin (m + 1)`. -/
private theorem isValidOneSubgraph_decPerm_prime {m : ℕ}
    {Δ : Finset (Fin (m + 2) × Fin (m + 2))} (hΔ : IsNonCrossingMatching Δ)
    (h0last : (0, Fin.last (m + 1)) ∈ Δ)
    (ih : ∀ Δ' : Finset (Fin (m + 1) × Fin (m + 1)),
      IsNonCrossingMatching Δ' → IsValidOneSubgraph (Combinatorics.decPerm (m + 1)) Δ') :
    IsValidOneSubgraph (Combinatorics.decPerm (m + 2)) Δ := by
  set last : Fin (m + 2) := Fin.last (m + 1)
  let Δ' : Finset (Fin (m + 1) × Fin (m + 1)) :=
    Finset.univ.filter fun e ↦ (e.1.castSucc, e.2.castSucc) ∈ Δ
  have hΔ' : IsNonCrossingMatching Δ' :=
    isNonCrossingMatching_preimage (f := Fin.castSucc) (fun _ _ h ↦ h) hΔ
  have hΔ'_val := ih Δ' hΔ'
  have hΔ_iff := isNonCrossingMatching_iff.mp hΔ
  have hΔ'_iff := isNonCrossingMatching_iff.mp hΔ'
  have hΔ'_no0 : ∀ e ∈ Δ', e.1 ≠ 0 ∧ e.2 ≠ 0 := by
    intro e he
    have hmem : (e.1.castSucc, e.2.castSucc) ∈ Δ := (Finset.mem_filter.mp he).2
    have hne : (e.1.castSucc, e.2.castSucc) ≠ (0, last) := fun h ↦
      Fin.castSucc_ne_last e.2 (congrArg Prod.snd h)
    have hd := hΔ_iff.2.1 _ hmem _ h0last hne
    exact ⟨fun h0 ↦ hd.1 (by simp [h0]), fun h0 ↦ hd.2.2.1 (by simp [h0])⟩
  set p := subToPF (Combinatorics.decPerm (m + 2)) Δ
  set p' := subToPF (Combinatorics.decPerm (m + 1)) Δ'
  have h1 : IsOneSubgraph (Combinatorics.decPerm (m + 2)) Δ := hΔ.isOneSubgraph_decPerm
  have h1' : IsOneSubgraph (Combinatorics.decPerm (m + 1)) Δ' := hΔ'.isOneSubgraph_decPerm
  have hp0 : p 0 = 0 := by
    have h : Combinatorics.decPerm (m + 2) last = 0 :=
      Fin.ext (by rw [Combinatorics.decPerm_apply]; simp [last])
    calc p 0 = p (Combinatorics.decPerm (m + 2) last) := by rw [h]
      _ = 0 := subToPF_apply_of_mem h1 h0last
  have hp_last : p last = 0 := by
    have h : Combinatorics.decPerm (m + 2) 0 = last :=
      Fin.ext (by rw [Combinatorics.decPerm_apply]; simp [last])
    calc p last = p (Combinatorics.decPerm (m + 2) 0) := by rw [h]
      _ = 0 := subToPF_apply_of_not_mem (fun a ha ↦ Nat.not_lt_zero a.1 (hΔ_iff.1 (a, 0) ha))
  have hp_succ : ∀ c : Fin (m + 1), p c.succ = (p' c).castSucc := by
    intro c
    set i := Combinatorics.decPerm (m + 1) c
    have hi_c : Combinatorics.decPerm (m + 1) i = c := decPerm_decPerm c
    have hi_succ : Combinatorics.decPerm (m + 2) i.castSucc = c.succ := by
      apply Fin.ext
      rw [Combinatorics.decPerm_apply, Fin.val_castSucc, Fin.val_succ]
      have hci : i.1 = m - c.1 := Combinatorics.decPerm_apply c
      have hc2 := c.2
      omega
    rw [← hi_succ, ← hi_c]
    dsimp only [p, p']
    by_cases hex : ∃ j : Fin (m + 1), (j, i) ∈ Δ'
    · obtain ⟨j, hj⟩ := hex
      have hj_mem : (j.castSucc, i.castSucc) ∈ Δ := (Finset.mem_filter.mp hj).2
      rw [subToPF_apply_of_mem h1 hj_mem, subToPF_apply_of_mem h1' hj]
    · push Not at hex
      have hno : ∀ j : Fin (m + 2), (j, i.castSucc) ∉ Δ := by
        intro j hj
        have hlt : j < i.castSucc := hΔ_iff.1 (j, i.castSucc) hj
        have hjl : j.1 < m + 1 := lt_trans hlt i.2
        exact hex ⟨j.1, hjl⟩ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hj⟩)
      rw [subToPF_apply_of_not_mem hno, subToPF_apply_of_not_mem hex]
  have hp'_ne0 : ∀ c : Fin (m + 1), c.1 < m → p' c ≠ 0 := by
    intro c hc h0
    set i := Combinatorics.decPerm (m + 1) c
    have hi_c : Combinatorics.decPerm (m + 1) i = c := decPerm_decPerm c
    have hi_pos : 0 < i := by
      simp only [Fin.lt_def, Fin.val_zero, i, Combinatorics.decPerm_apply]
      omega
    have h0i : (0, i) ∈ Δ' := (subToPF_apply_eq_iff h1' hi_pos).mp (hi_c.symm ▸ h0)
    exact (hΔ'_no0 (0, i) h0i).1 rfl
  -- In p', spot 0 remains empty through the first m cars
  have h0_empty' : ∀ (k : ℕ) (hk : k ≤ m) {spots' : Fin (m + 1) → Option (Fin (m + 1))},
      Combinatorics.mvpParkPrefix p' k (Nat.le_succ_of_le hk) = some spots' →
      spots' 0 = none := by
    intro k
    induction k with
    | zero =>
      intro _ _ h
      rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h
      subst h; rfl
    | succ k ihk =>
      intro hk spots' h
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h
      obtain ⟨prev, hprev, hstep⟩ := h
      have hprev0 := ihk (Nat.le_of_succ_le hk) hprev
      have hlt_m : k < m := Nat.lt_of_succ_le hk
      have hne0 : p' ⟨k, Nat.lt_succ_of_lt hlt_m⟩ ≠ 0 :=
        hp'_ne0 ⟨k, Nat.lt_succ_of_lt hlt_m⟩ hlt_m
      rw [mvpParkStep_eq_some_iff] at hstep
      rcases hstep with ⟨_, rfl⟩ | ⟨_, s₀, _, hlt, _, _, rfl⟩
      · rw [Function.update_of_ne hne0.symm, hprev0]
      · rw [Function.update_of_ne (ne_of_lt (lt_of_le_of_lt (Fin.zero_le _) hlt)),
          Function.update_of_ne hne0.symm, hprev0]
  -- Coupled prefix invariant for 0 ≤ k ≤ m
  have hcouple : ∀ (k : ℕ) (hk : k ≤ m) {spots' : Fin (m + 1) → Option (Fin (m + 1))},
      Combinatorics.mvpParkPrefix p' k (Nat.le_succ_of_le hk) = some spots' →
      ∃ spots : Fin (m + 2) → Option (Fin (m + 2)),
        Combinatorics.mvpParkPrefix p (k + 1) (by omega) = some spots ∧
        spots 0 = some 0 ∧
        (∀ s : Fin (m + 1), s ≠ 0 → spots s.castSucc = (spots' s).map Fin.succ) ∧
        spots last = none := by
    intro k
    induction k with
    | zero =>
      intro _ spots' h'
      rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h'
      subst h'
      refine ⟨Function.update (fun _ ↦ none) 0 (some 0), ?_, by simp, ?_, ?_⟩
      · rw [Combinatorics.mvpParkPrefix_succ, Combinatorics.mvpParkPrefix_zero, Option.bind_some]
        rw [mvpParkStep_eq_some_iff]
        exact Or.inl ⟨rfl, by simp [hp0]⟩
      · intro s hs
        rw [Function.update_of_ne (fun h ↦ hs (Fin.ext (by simpa using congrArg Fin.val h)))]
        rfl
      · rw [Function.update_of_ne (by simp [last])]
    | succ k ihk =>
      intro hk spots' h'
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h'
      obtain ⟨prev', hprev', hstep'⟩ := h'
      obtain ⟨prev, hprev, h0, hmid, hlast⟩ := ihk (Nat.le_of_succ_le hk) hprev'
      have hlt_m : k < m := Nat.lt_of_succ_le hk
      let car' : Fin (m + 1) := ⟨k, Nat.lt_succ_of_lt hlt_m⟩
      have hpc'_ne0 : p' car' ≠ 0 := hp'_ne0 car' hlt_m
      have hpc_eq : p car'.succ = (p' car').castSucc := hp_succ car'
      rw [mvpParkStep_eq_some_iff] at hstep'
      rcases hstep' with ⟨hnone', rfl⟩ | ⟨b', s₀', hsome', hlt', hs₀'_none, hbet', rfl⟩
      · let spots := Function.update prev (p' car').castSucc (some car'.succ)
        refine ⟨spots, ?_, ?_, ?_, ?_⟩
        · rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some]
          change Combinatorics.mvpParkStep prev car'.succ (p car'.succ) = some spots
          rw [hpc_eq, mvpParkStep_eq_some_iff]
          exact Or.inl ⟨by rw [hmid _ hpc'_ne0, hnone']; rfl, rfl⟩
        · dsimp only [spots]
          rw [Function.update_of_ne (fun h ↦ hpc'_ne0 (Fin.ext (by
            simpa using congrArg Fin.val h.symm))), h0]
        · intro s hs
          dsimp only [spots]
          by_cases hsp : s = p' car'
          · subst hsp; dsimp only [car']; simp
          · rw [Function.update_of_ne (fun h ↦ hsp (Fin.castSucc_injective _ h)),
              Function.update_of_ne hsp, hmid s hs]
        · dsimp only [spots]
          rw [Function.update_of_ne (Fin.castSucc_ne_last _).symm, hlast]
      · have hs₀'_ne0 : s₀' ≠ 0 := ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) hlt')
        let spots := Function.update
          (Function.update prev (p' car').castSucc (some car'.succ)) s₀'.castSucc (some b'.succ)
        refine ⟨spots, ?_, ?_, ?_, ?_⟩
        · rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some]
          change Combinatorics.mvpParkStep prev car'.succ (p car'.succ) = some spots
          rw [hpc_eq, mvpParkStep_eq_some_iff]
          refine Or.inr ⟨b'.succ, s₀'.castSucc,
            by rw [hmid _ hpc'_ne0, hsome']; rfl,
            Fin.castSucc_lt_castSucc_iff.mpr hlt',
            by rw [hmid _ hs₀'_ne0, hs₀'_none]; rfl,
            fun t ht1 ht2 ↦ ?_, rfl⟩
          let t' : Fin (m + 1) := ⟨t.1, lt_trans ht2 s₀'.2⟩
          have ht'_eq : t'.castSucc = t := Fin.ext rfl
          have ht'_gt : p' car' < t' := ht1
          have ht'_lt : t' < s₀' := ht2
          rw [← ht'_eq, hmid t' (ne_of_gt (lt_of_le_of_lt (Fin.zero_le _) ht'_gt))]
          intro hmap
          exact hbet' t' ht'_gt ht'_lt (Option.map_eq_none_iff.mp hmap)
        · dsimp only [spots]
          rw [Function.update_of_ne (fun h ↦ hs₀'_ne0 (Fin.ext (by
              simpa using congrArg Fin.val h.symm))),
            Function.update_of_ne (fun h ↦ hpc'_ne0 (Fin.ext (by
              simpa using congrArg Fin.val h.symm))), h0]
        · intro s hs
          dsimp only [spots]
          by_cases hss₀ : s = s₀'
          · subst hss₀; simp
          · rw [Function.update_of_ne (fun h ↦ hss₀ (Fin.castSucc_injective _ h)),
              Function.update_of_ne hss₀]
            by_cases hsp : s = p' car'
            · subst hsp; dsimp only [car']; simp
            · rw [Function.update_of_ne (fun h ↦ hsp (Fin.castSucc_injective _ h)),
                Function.update_of_ne hsp, hmid s hs]
        · dsimp only [spots]
          rw [Function.update_of_ne (Fin.castSucc_ne_last _).symm,
            Function.update_of_ne (Fin.castSucc_ne_last _).symm, hlast]
  -- Extract state of p' at k = m from the full outcome of p'
  have hp'PF : Combinatorics.IsParkingFunction p' := isParkingFunction_subToPF h1'
  obtain ⟨sp'_m, hsp'_m⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hp'PF m (Nat.le_succ m))
  have hsp'_final : Combinatorics.mvpParkPrefix p' (m + 1) le_rfl =
      some (fun s ↦ some (Combinatorics.decPerm (m + 1) s)) := by
    have h := mvpParkPrefix_n_eq_some hp'PF
    rw [show Combinatorics.mvpOutcome p' hp'PF = Combinatorics.decPerm (m + 1) from
      hΔ'_val.mvpOutcome] at h
    exact h
  have hsp'_m_mid : ∀ s : Fin (m + 1), s ≠ 0 →
      sp'_m s = some (Combinatorics.decPerm (m + 1) s) := by
    have hlast' : p' ⟨m, Nat.lt_succ_self m⟩ = 0 := by
      have h : Combinatorics.decPerm (m + 1) 0 = ⟨m, Nat.lt_succ_self m⟩ :=
        Fin.ext (by rw [Combinatorics.decPerm_apply]; simp)
      calc p' ⟨m, Nat.lt_succ_self m⟩ = p' (Combinatorics.decPerm (m + 1) 0) := by rw [h]
        _ = 0 := subToPF_apply_of_not_mem (fun a ha ↦ Nat.not_lt_zero a.1 (hΔ'_iff.1 (a, 0) ha))
    rw [Combinatorics.mvpParkPrefix_succ, hsp'_m, Option.bind_some] at hsp'_final
    have hsp'_0 := h0_empty' m le_rfl hsp'_m
    rw [mvpParkStep_eq_some_iff] at hsp'_final
    rcases hsp'_final with ⟨_, hupd⟩ | ⟨_, _, hcon, _⟩
    · intro s hs
      have hfun := congrFun hupd s
      rw [hlast'] at hfun
      rw [Function.update_of_ne hs] at hfun
      exact hfun.symm
    · rw [hlast'] at hcon
      simp [hsp'_0] at hcon
  -- Plug k = m into hcouple and perform the final step (car last prefers 0, bumps 0 to last)
  obtain ⟨sp_m1, hsp_m1, hsp_m1_0, hsp_m1_mid, hsp_m1_last⟩ := hcouple m le_rfl hsp'_m
  rw [isValidOneSubgraph_iff]
  refine ⟨h1, ?_⟩
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def,
    Combinatorics.mvpParkPrefix_succ, hsp_m1, Option.bind_some]
  change Combinatorics.mvpParkStep sp_m1 last (p last) =
    some (fun s ↦ some (Combinatorics.decPerm (m + 2) s))
  rw [hp_last, mvpParkStep_eq_some_iff]
  refine Or.inr ⟨0, last, hsp_m1_0,
    by simp [Fin.lt_def, last], hsp_m1_last, fun t ht1 ht2 ↦ ?_, ?_⟩
  · let t' : Fin (m + 1) := ⟨t.1, ht2⟩
    have ht'_eq : t'.castSucc = t := Fin.ext rfl
    have ht'_ne0 : t' ≠ 0 := Fin.ne_of_gt ht1
    rw [← ht'_eq, hsp_m1_mid t' ht'_ne0, hsp'_m_mid t' ht'_ne0]
    simp
  · funext s
    by_cases hsl : s = last
    · subst hsl
      simp only [Function.update_self, Option.some.injEq]
      exact Fin.ext (by rw [Combinatorics.decPerm_apply]; simp [last])
    · rw [Function.update_of_ne hsl]
      by_cases hs0 : s = 0
      · subst hs0
        simp only [Function.update_self, Option.some.injEq]
        exact Fin.ext (by rw [Combinatorics.decPerm_apply]; simp [last])
      · rw [Function.update_of_ne hs0]
        let s' : Fin (m + 1) := ⟨s.1, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ s.2)
          (fun h ↦ hsl (Fin.ext h))⟩
        have hs'_eq : s'.castSucc = s := Fin.ext rfl
        have hs'_ne0 : s' ≠ 0 := fun h ↦ hs0 (Fin.ext (by simpa [s'] using congrArg Fin.val h))
        rw [← hs'_eq, hsp_m1_mid s' hs'_ne0, hsp'_m_mid s' hs'_ne0, Option.map_some,
          Option.some.injEq]
        apply Fin.ext
        rw [Combinatorics.decPerm_apply, Fin.val_succ, Combinatorics.decPerm_apply,
          Fin.val_castSucc]
        have := s'.2
        omega

/-- Non-prime block-split case of `⊇` in the decreasing-permutation characterization: if
`a + b = n` and no arc of `Δ` crosses between `[0, a)` and `[a, n)`, then validity of the two
restrictions implies validity of `Δ`. -/
private theorem isValidOneSubgraph_decPerm_split {n a b : ℕ} (hab : a + b = n)
    {Δ : Finset (Fin n × Fin n)} (hΔ : IsNonCrossingMatching Δ)
    (hsplit : ∀ e ∈ Δ, e.2.1 < a ∨ a ≤ e.1.1)
    (hval₁ : IsValidOneSubgraph (Combinatorics.decPerm a)
      (Finset.univ.filter fun e : Fin a × Fin a ↦
        (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩) ∈ Δ))
    (hval₂ : IsValidOneSubgraph (Combinatorics.decPerm b)
      (Finset.univ.filter fun e : Fin b × Fin b ↦
        (⟨a + e.1.1, by omega⟩, ⟨a + e.2.1, by omega⟩) ∈ Δ)) :
    IsValidOneSubgraph (Combinatorics.decPerm n) Δ := by
  let embL : Fin a → Fin n := fun x ↦ ⟨x.1, by omega⟩
  let embR : Fin b → Fin n := fun y ↦ ⟨a + y.1, by omega⟩
  set Δ₁ : Finset (Fin a × Fin a) := Finset.univ.filter fun e ↦ (embL e.1, embL e.2) ∈ Δ
  set Δ₂ : Finset (Fin b × Fin b) := Finset.univ.filter fun e ↦ (embR e.1, embR e.2) ∈ Δ
  set p := subToPF (Combinatorics.decPerm n) Δ
  set p₁ := subToPF (Combinatorics.decPerm a) Δ₁
  set p₂ := subToPF (Combinatorics.decPerm b) Δ₂
  have hΔ_iff := isNonCrossingMatching_iff.mp hΔ
  have h1 : IsOneSubgraph (Combinatorics.decPerm n) Δ := hΔ.isOneSubgraph_decPerm
  have h1₁ := hval₁.isOneSubgraph
  have h1₂ := hval₂.isOneSubgraph
  -- Relate preferences p to p₂ (first b cars) and p₁ (last a cars)
  have hp_first : ∀ k : Fin b, p ⟨k.1, by omega⟩ = embR (p₂ k) := by
    intro k
    set y := Combinatorics.decPerm b k
    have hy_k : Combinatorics.decPerm b y = k := decPerm_decPerm k
    have hy_n : Combinatorics.decPerm n (embR y) = ⟨k.1, by omega⟩ := by
      apply Fin.ext
      rw [Combinatorics.decPerm_apply]
      have hy1 : y.1 = b - 1 - k.1 := Combinatorics.decPerm_apply k
      have hk2 := k.2
      simp only [embR]
      omega
    rw [← hy_n, ← hy_k]
    dsimp only [p, p₂]
    by_cases hex : ∃ x : Fin b, (x, y) ∈ Δ₂
    · obtain ⟨x, hx⟩ := hex
      have hx_mem : (embR x, embR y) ∈ Δ := (Finset.mem_filter.mp hx).2
      rw [subToPF_apply_of_mem h1 hx_mem, subToPF_apply_of_mem h1₂ hx]
    · push Not at hex
      have hno : ∀ u : Fin n, (u, embR y) ∉ Δ := by
        intro u hu
        have hu_ge : a ≤ u.1 := by
          rcases hsplit (u, embR y) hu with hlt | hge
          · simp only [embR] at hlt; omega
          · exact hge
        have hlt : u.1 < a + y.1 := hΔ_iff.1 (u, embR y) hu
        let x : Fin b := ⟨u.1 - a, by have := y.2; omega⟩
        have hx_eq : embR x = u := Fin.ext (by simp [embR, x]; omega)
        exact hex x (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx_eq.symm ▸ hu⟩)
      rw [subToPF_apply_of_not_mem hno, subToPF_apply_of_not_mem hex]
  have hp_second : ∀ k : Fin a, p ⟨b + k.1, by omega⟩ = embL (p₁ k) := by
    intro k
    set x := Combinatorics.decPerm a k
    have hx_k : Combinatorics.decPerm a x = k := decPerm_decPerm k
    have hx_n : Combinatorics.decPerm n (embL x) = ⟨b + k.1, by omega⟩ := by
      apply Fin.ext
      rw [Combinatorics.decPerm_apply]
      have hx1 : x.1 = a - 1 - k.1 := Combinatorics.decPerm_apply k
      have hk2 := k.2
      simp only [embL]
      omega
    rw [← hx_n, ← hx_k]
    dsimp only [p, p₁]
    by_cases hex : ∃ u : Fin a, (u, x) ∈ Δ₁
    · obtain ⟨u, hu⟩ := hex
      have hu_mem : (embL u, embL x) ∈ Δ := (Finset.mem_filter.mp hu).2
      rw [subToPF_apply_of_mem h1 hu_mem, subToPF_apply_of_mem h1₁ hu]
    · push Not at hex
      have hno : ∀ u : Fin n, (u, embL x) ∉ Δ := by
        intro u hu
        have hlt : u.1 < x.1 := hΔ_iff.1 (u, embL x) hu
        let u' : Fin a := ⟨u.1, lt_trans hlt x.2⟩
        have hu'_eq : embL u' = u := Fin.ext rfl
        exact hex u' (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu'_eq.symm ▸ hu⟩)
      rw [subToPF_apply_of_not_mem hno, subToPF_apply_of_not_mem hex]
  have hemb_ne : ∀ (x : Fin a) (y : Fin b), embL x ≠ embR y := fun x y h ↦ by
    have hv := congrArg Fin.val h
    dsimp [embL, embR] at hv
    omega
  -- Phase 1: first b cars follow p₂ inside [a, n)
  let carEmbR : Fin b → Fin n := fun c ↦ ⟨c.1, by omega⟩
  have hphase1 : ∀ (k : ℕ) (hk : k ≤ b) {spots₂ : Fin b → Option (Fin b)},
      Combinatorics.mvpParkPrefix p₂ k hk = some spots₂ →
      ∃ spots : Fin n → Option (Fin n),
        Combinatorics.mvpParkPrefix p k (by omega) = some spots ∧
        (∀ x : Fin a, spots (embL x) = none) ∧
        (∀ y : Fin b, spots (embR y) = (spots₂ y).map carEmbR) := by
    intro k
    induction k with
    | zero =>
      intro _ spots₂ h2
      rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h2
      subst h2
      exact ⟨fun _ ↦ none, Combinatorics.mvpParkPrefix_zero p _, fun _ ↦ rfl, fun _ ↦ rfl⟩
    | succ k ihk =>
      intro hk spots₂ h2
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h2
      obtain ⟨prev₂, hprev₂, hstep₂⟩ := h2
      obtain ⟨prev, hprev, hL, hR⟩ := ihk (Nat.le_of_succ_le hk) hprev₂
      let c₂ : Fin b := ⟨k, hk⟩
      have hpc : p ⟨k, by omega⟩ = embR (p₂ c₂) := hp_first c₂
      rw [mvpParkStep_eq_some_iff] at hstep₂
      rcases hstep₂ with ⟨hnone₂, rfl⟩ | ⟨b₂, s₀₂, hsome₂, hlt₂, hs₀₂, hbet₂, rfl⟩
      · let spots := Function.update prev (embR (p₂ c₂)) (some (carEmbR c₂))
        refine ⟨spots, ?_, ?_, ?_⟩
        · rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some, hpc,
            mvpParkStep_eq_some_iff]
          exact Or.inl ⟨by rw [hR, hnone₂]; rfl, rfl⟩
        · intro x
          dsimp only [spots]
          rw [Function.update_of_ne (hemb_ne x _), hL x]
        · intro y
          dsimp only [spots]
          by_cases hyp : y = p₂ c₂
          · subst hyp; dsimp only [c₂]; simp
          · rw [Function.update_of_ne (fun h ↦ hyp (Fin.ext (by
                have := congrArg Fin.val h; dsimp [embR] at this; omega))),
              Function.update_of_ne hyp, hR y]
      · let spots := Function.update
          (Function.update prev (embR (p₂ c₂)) (some (carEmbR c₂))) (embR s₀₂) (some (carEmbR b₂))
        refine ⟨spots, ?_, ?_, ?_⟩
        · rw [Combinatorics.mvpParkPrefix_succ, hprev, Option.bind_some, hpc,
            mvpParkStep_eq_some_iff]
          refine Or.inr ⟨carEmbR b₂, embR s₀₂,
            by rw [hR, hsome₂]; rfl,
            by change a + (p₂ c₂).1 < a + s₀₂.1; exact Nat.add_lt_add_left hlt₂ a,
            by rw [hR, hs₀₂]; rfl,
            fun t ht1 ht2 ↦ ?_, rfl⟩
          rw [Fin.lt_def] at ht1 ht2
          dsimp only [embR, c₂] at ht1 ht2
          let t₂ : Fin b := ⟨t.1 - a, by have := s₀₂.2; omega⟩
          have ht₂_eq : embR t₂ = t := Fin.ext (by dsimp [embR, t₂]; omega)
          rw [← ht₂_eq, hR t₂]
          intro hmap
          exact hbet₂ t₂ (Fin.lt_def.mpr (by dsimp [t₂]; omega))
            (Fin.lt_def.mpr (by dsimp [t₂]; omega)) (Option.map_eq_none_iff.mp hmap)
        · intro x
          dsimp only [spots]
          rw [Function.update_of_ne (hemb_ne x _), Function.update_of_ne (hemb_ne x _), hL x]
        · intro y
          dsimp only [spots]
          by_cases hy0 : y = s₀₂
          · subst hy0; simp
          · rw [Function.update_of_ne (fun h ↦ hy0 (Fin.ext (by
                have := congrArg Fin.val h; dsimp [embR] at this; omega))),
              Function.update_of_ne hy0]
            by_cases hyp : y = p₂ c₂
            · subst hyp; dsimp only [c₂]; simp
            · rw [Function.update_of_ne (fun h ↦ hyp (Fin.ext (by
                  have := congrArg Fin.val h; dsimp [embR] at this; omega))),
                Function.update_of_ne hyp, hR y]
  have hsp2_final : Combinatorics.mvpParkPrefix p₂ b le_rfl =
      some (fun y ↦ some (Combinatorics.decPerm b y)) := by
    have h := mvpParkPrefix_n_eq_some (isParkingFunction_subToPF h1₂)
    rw [show Combinatorics.mvpOutcome p₂ (isParkingFunction_subToPF h1₂) =
      Combinatorics.decPerm b from hval₂.mvpOutcome] at h
    exact h
  obtain ⟨sp_b, hsp_b, hsp_b_L, hsp_b_R⟩ := hphase1 b le_rfl hsp2_final
  -- Phase 2: last a cars follow p₁ inside [0, a) without touching [a, n)
  let carEmbL : Fin a → Fin n := fun c ↦ ⟨b + c.1, by omega⟩
  have hphase2 : ∀ (k : ℕ) (hk : k ≤ a) {spots₁ : Fin a → Option (Fin a)},
      Combinatorics.mvpParkPrefix p₁ k hk = some spots₁ →
      ∃ spots : Fin n → Option (Fin n),
        Combinatorics.mvpParkPrefix p (b + k) (by omega) = some spots ∧
        (∀ x : Fin a, spots (embL x) = (spots₁ x).map carEmbL) ∧
        (∀ y : Fin b, spots (embR y) = some (carEmbR (Combinatorics.decPerm b y))) := by
    intro k
    induction k with
    | zero =>
      intro _ spots₁ h1'
      rw [Combinatorics.mvpParkPrefix_zero, Option.some.injEq] at h1'
      subst h1'
      exact ⟨sp_b, hsp_b, fun x ↦ hsp_b_L x, fun y ↦ by simpa using hsp_b_R y⟩
    | succ k ihk =>
      intro hk spots₁ h1'
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at h1'
      obtain ⟨prev₁, hprev₁, hstep₁⟩ := h1'
      obtain ⟨prev, hprev, hL, hR⟩ := ihk (Nat.le_of_succ_le hk) hprev₁
      let c₁ : Fin a := ⟨k, hk⟩
      have hpc : p ⟨b + k, by omega⟩ = embL (p₁ c₁) := hp_second c₁
      rw [mvpParkStep_eq_some_iff] at hstep₁
      rcases hstep₁ with ⟨hnone₁, rfl⟩ | ⟨b₁, s₀₁, hsome₁, hlt₁, hs₀₁, hbet₁, rfl⟩
      · let spots := Function.update prev (embL (p₁ c₁)) (some (carEmbL c₁))
        refine ⟨spots, ?_, ?_, ?_⟩
        · rw [mvpParkPrefix_add_succ, hprev, Option.bind_some, hpc, mvpParkStep_eq_some_iff]
          exact Or.inl ⟨by rw [hL, hnone₁]; rfl, rfl⟩
        · intro x
          dsimp only [spots]
          by_cases hxp : x = p₁ c₁
          · subst hxp; dsimp only [c₁]; simp
          · rw [Function.update_of_ne (fun h ↦ hxp (Fin.ext (by
                simpa [embL] using congrArg Fin.val h))),
              Function.update_of_ne hxp, hL x]
        · intro y
          dsimp only [spots]
          rw [Function.update_of_ne (hemb_ne _ y).symm, hR y]
      · let spots := Function.update
          (Function.update prev (embL (p₁ c₁)) (some (carEmbL c₁))) (embL s₀₁) (some (carEmbL b₁))
        refine ⟨spots, ?_, ?_, ?_⟩
        · rw [mvpParkPrefix_add_succ, hprev, Option.bind_some, hpc, mvpParkStep_eq_some_iff]
          refine Or.inr ⟨carEmbL b₁, embL s₀₁,
            by rw [hL, hsome₁]; rfl, hlt₁,
            by rw [hL, hs₀₁]; rfl,
            fun t ht1 ht2 ↦ ?_, rfl⟩
          let t₁ : Fin a := ⟨t.1, lt_trans ht2 s₀₁.2⟩
          have ht₁_eq : embL t₁ = t := Fin.ext rfl
          rw [← ht₁_eq, hL t₁]
          intro hmap
          exact hbet₁ t₁ ht1 ht2 (Option.map_eq_none_iff.mp hmap)
        · intro x
          dsimp only [spots]
          by_cases hx0 : x = s₀₁
          · subst hx0; simp
          · rw [Function.update_of_ne (fun h ↦ hx0 (Fin.ext (by
                simpa [embL] using congrArg Fin.val h))),
              Function.update_of_ne hx0]
            by_cases hxp : x = p₁ c₁
            · subst hxp; dsimp only [c₁]; simp
            · rw [Function.update_of_ne (fun h ↦ hxp (Fin.ext (by
                  simpa [embL] using congrArg Fin.val h))),
                Function.update_of_ne hxp, hL x]
        · intro y
          dsimp only [spots]
          rw [Function.update_of_ne (hemb_ne _ y).symm,
            Function.update_of_ne (hemb_ne _ y).symm, hR y]
  have hsp1_final : Combinatorics.mvpParkPrefix p₁ a le_rfl =
      some (fun x ↦ some (Combinatorics.decPerm a x)) := by
    have h := mvpParkPrefix_n_eq_some (isParkingFunction_subToPF h1₁)
    rw [show Combinatorics.mvpOutcome p₁ (isParkingFunction_subToPF h1₁) =
      Combinatorics.decPerm a from hval₁.mvpOutcome] at h
    exact h
  obtain ⟨sp_n, hsp_n, hsp_n_L, hsp_n_R⟩ := hphase2 a le_rfl hsp1_final
  rw [isValidOneSubgraph_iff]
  refine ⟨h1, ?_⟩
  rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def]
  have hba : b + a = n := by omega
  rw [← mvpParkPrefix_congr_nc (hk₁ := by omega) hba, hsp_n, Option.some.injEq]
  funext s
  by_cases hsa : s.1 < a
  · let x : Fin a := ⟨s.1, hsa⟩
    have hx_eq : embL x = s := Fin.ext rfl
    rw [← hx_eq, hsp_n_L x, Option.map_some, Option.some.injEq]
    apply Fin.ext
    simp only [carEmbL, embL, x]
    rw [Combinatorics.decPerm_apply, Combinatorics.decPerm_apply]
    dsimp only
    omega
  · let y : Fin b := ⟨s.1 - a, by have := s.2; omega⟩
    have hy_eq : embR y = s := Fin.ext (by simp [embR, y]; omega)
    rw [← hy_eq, hsp_n_R y, Option.some.injEq]
    apply Fin.ext
    simp only [carEmbR, embR, y]
    rw [Combinatorics.decPerm_apply, Combinatorics.decPerm_apply]
    dsimp only
    omega

/-- Every non-crossing matching on `Fin n` is a valid `1`-subgraph of `Combinatorics.decPerm n`. -/
private theorem isValidOneSubgraph_decPerm_of_nonCrossing :
    ∀ (n : ℕ) (Δ : Finset (Fin n × Fin n)),
      IsNonCrossingMatching Δ → IsValidOneSubgraph (Combinatorics.decPerm n) Δ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro Δ hΔ
    have hΔ_iff := isNonCrossingMatching_iff.mp hΔ
    match n with
    | 0 =>
      have h0 : Δ = ∅ := by ext ⟨a, _⟩; exact Fin.elim0 a
      exact h0 ▸ isValidOneSubgraph_empty (Combinatorics.decPerm 0)
    | 1 =>
      have h0 : Δ = ∅ := by
        ext ⟨a, b⟩
        simp only [Finset.notMem_empty, iff_false]
        intro hab
        have hlt := hΔ_iff.1 (a, b) hab
        omega
      exact h0 ▸ isValidOneSubgraph_empty (Combinatorics.decPerm 1)
    | m + 2 =>
      by_cases h0last : ((0, Fin.last (m + 1)) : Fin (m + 2) × Fin (m + 2)) ∈ Δ
      · exact isValidOneSubgraph_decPerm_prime hΔ h0last
          (fun Δ' hΔ' ↦ ih (m + 1) (by omega) Δ' hΔ')
      · by_cases h0arc : ∃ r : Fin (m + 2), (0, r) ∈ Δ
        · obtain ⟨r, hr⟩ := h0arc
          have hrlast : r.1 < m + 1 :=
            Nat.lt_of_le_of_ne (Nat.le_of_lt_succ r.2) fun h ↦ by
              have hreq : r = Fin.last (m + 1) := Fin.ext h
              exact h0last (hreq ▸ hr)
          let a := r.1 + 1
          let b := m + 2 - a
          have hab : a + b = m + 2 := by omega
          have ha_lt : a < m + 2 := by omega
          have hb_lt : b < m + 2 := by
            have := hΔ_iff.1 (0, r) hr
            omega
          have hsplit : ∀ e ∈ Δ, e.2.1 < a ∨ a ≤ e.1.1 := by
            intro e he
            by_contra hnot
            push Not at hnot
            rcases hnot with ⟨he2, he1⟩
            have hene : e ≠ (0, r) := fun h ↦ by subst h; simp [a] at he2
            have hd := hΔ_iff.2.1 (0, r) hr e he hene.symm
            have he1_pos : (0 : Fin (m + 2)) < e.1 :=
              Fin.pos_of_ne_zero (fun h ↦ hd.1 h.symm)
            have he1_lt : e.1 < r := lt_of_le_of_ne (Nat.le_of_lt_succ he1)
              (fun h ↦ hd.2.2.1 h.symm)
            have hr_lt : r < e.2 := Nat.lt_of_succ_le he2
            exact hΔ_iff.2.2 (0, r) hr e he ⟨he1_pos, he1_lt, hr_lt⟩
          have hL_nc : IsNonCrossingMatching
              (Finset.univ.filter fun e : Fin a × Fin a ↦
                (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩) ∈ Δ) :=
            isNonCrossingMatching_preimage (f := fun x : Fin a ↦ (⟨x.1, by omega⟩ : Fin (m + 2)))
              (fun _ _ h ↦ h) hΔ
          have hR_nc : IsNonCrossingMatching
              (Finset.univ.filter fun e : Fin b × Fin b ↦
                (⟨a + e.1.1, by omega⟩, ⟨a + e.2.1, by omega⟩) ∈ Δ) :=
            isNonCrossingMatching_preimage
              (f := fun y : Fin b ↦ (⟨a + y.1, by omega⟩ : Fin (m + 2)))
              (fun _ _ h ↦ Nat.add_lt_add_left h a) hΔ
          exact isValidOneSubgraph_decPerm_split hab hΔ hsplit
            (ih a ha_lt _ hL_nc) (ih b hb_lt _ hR_nc)
        · push Not at h0arc
          have hsplit : ∀ e ∈ Δ, e.2.1 < 1 ∨ 1 ≤ e.1.1 := by
            intro e he
            right
            refine Nat.pos_of_ne_zero fun h0 ↦ ?_
            have he0 : e.1 = 0 := Fin.ext h0
            exact h0arc e.2 (he0 ▸ he)
          have hL_nc : IsNonCrossingMatching
              (Finset.univ.filter fun e : Fin 1 × Fin 1 ↦
                (⟨e.1.1, by omega⟩, ⟨e.2.1, by omega⟩) ∈ Δ) :=
            isNonCrossingMatching_preimage
              (f := fun x : Fin 1 ↦ (⟨x.1, by omega⟩ : Fin (m + 2)))
              (fun _ _ h ↦ h) hΔ
          have hR_nc : IsNonCrossingMatching
              (Finset.univ.filter fun e : Fin (m + 1) × Fin (m + 1) ↦
                (⟨1 + e.1.1, by omega⟩, ⟨1 + e.2.1, by omega⟩) ∈ Δ) :=
            isNonCrossingMatching_preimage
              (f := fun y : Fin (m + 1) ↦ (⟨1 + y.1, by omega⟩ : Fin (m + 2)))
              (fun _ _ h ↦ Nat.add_lt_add_left h 1) hΔ
          exact isValidOneSubgraph_decPerm_split (a := 1) (b := m + 1) (by omega) hΔ hsplit
            (ih 1 (by omega) _ hL_nc) (ih (m + 1) (by omega) _ hR_nc)

/-- Characterization of valid `1`-subgraphs of the decreasing permutation: `validOneSubgraphs
(Combinatorics.decPerm n)` coincides with `nonCrossingMatchings n`. -/
theorem validOneSubgraphs_decPerm_eq (n : ℕ) :
    validOneSubgraphs (Combinatorics.decPerm n) = nonCrossingMatchings n := by
  ext Δ
  rw [mem_validOneSubgraphs, mem_nonCrossingMatchings]
  constructor
  · intro hΔ
    have hmatch := matching_of_isValidOneSubgraph_decPerm hΔ
    exact isNonCrossingMatching_iff.mpr
      ⟨fun e he ↦ hΔ.isOneSubgraph.lt_of_mem he, hmatch,
        nonCrossing_of_isValidOneSubgraph_decPerm hΔ hmatch⟩
  · exact isValidOneSubgraph_decPerm_of_nonCrossing n Δ

/-- Bijection between non-crossing matchings `nonCrossingMatchings n` and the decreasing MVP
outcome fibre `Combinatorics.mvpFibre (Combinatorics.decPerm n)`, induced by
`subToPF (Combinatorics.decPerm n)`. Holds for all `n : ℕ` (in particular all `n ≥ 1`). -/
def nonCrossingEquivMvpFibreDec (n : ℕ) :
    nonCrossingMatchings n ≃ Combinatorics.mvpFibre (Combinatorics.decPerm n) :=
  (Equiv.subtypeEquivRight fun Δ ↦ by rw [← validOneSubgraphs_decPerm_eq n]).trans
    (mvpFibreEquivValidOneSubgraphs (Combinatorics.decPerm n)).symm

/-- Underlying parking function of `nonCrossingEquivMvpFibreDec n Δ`. -/
@[simp]
theorem nonCrossingEquivMvpFibreDec_apply (n : ℕ) (Δ : nonCrossingMatchings n) :
    (nonCrossingEquivMvpFibreDec n Δ).1 = subToPF (Combinatorics.decPerm n) Δ.1 := by
  simp only [nonCrossingEquivMvpFibreDec, Equiv.trans_apply,
    mvpFibreEquivValidOneSubgraphs_symm_apply, Equiv.subtypeEquivRight_apply_coe]

/-- Underlying non-crossing matching of `(nonCrossingEquivMvpFibreDec n).symm p`. -/
@[simp]
theorem nonCrossingEquivMvpFibreDec_symm_apply (n : ℕ)
    (p : Combinatorics.mvpFibre (Combinatorics.decPerm n)) :
    ((nonCrossingEquivMvpFibreDec n).symm p).1 = pfToSub (Combinatorics.decPerm n) p.1 := by
  simp only [nonCrossingEquivMvpFibreDec, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.subtypeEquivRight_symm_apply_coe, mvpFibreEquivValidOneSubgraphs_apply]

/-- The cardinality of the decreasing MVP outcome fibre equals the `n`-th Motzkin number. -/
theorem card_mvpFibre_decPerm (n : ℕ) :
    (Combinatorics.mvpFibre (Combinatorics.decPerm n)).card = Nat.motzkin n := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs, validOneSubgraphs_decPerm_eq,
    card_nonCrossingMatchings]

/-! ### Concrete example and general-permutation counterexamples -/

/-- Non-crossing matching on `Fin 11` with arcs `{(0, 5), (2, 4), (6, 9), (7, 8)}`, its
corresponding parking function `![10, 6, 7, 7, 6, 0, 2, 3, 2, 1, 0]`, and verification that its
MVP outcome is `Combinatorics.decPerm 11`. -/
theorem example_nonCrossing_11 :
    let Δ : Finset (Fin 11 × Fin 11) := {(0, 5), (2, 4), (6, 9), (7, 8)}
    let p : Fin 11 → Fin 11 := ![10, 6, 7, 7, 6, 0, 2, 3, 2, 1, 0]
    IsNonCrossingMatching Δ ∧
    subToPF (Combinatorics.decPerm 11) Δ = p ∧
    Combinatorics.mvpOutcome? p = some (Combinatorics.decPerm 11) := by
  intro Δ p
  have hnc : IsNonCrossingMatching Δ := by
    rw [isNonCrossingMatching_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro e he
      simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl <;> decide
    · intro e₁ h₁ e₂ h₂ hne
      simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;>
        rcases h₂ with rfl | rfl | rfl | rfl <;> first | exact absurd rfl hne | decide
    · intro e₁ h₁ e₂ h₂
      simp only [Δ, Finset.mem_insert, Finset.mem_singleton] at h₁ h₂
      rcases h₁ with rfl | rfl | rfl | rfl <;> rcases h₂ with rfl | rfl | rfl | rfl <;> decide
  have hval : IsValidOneSubgraph (Combinatorics.decPerm 11) Δ := by
    rw [← mem_validOneSubgraphs, validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings]
    exact hnc
  have hp : subToPF (Combinatorics.decPerm 11) Δ = p := by
    have h1 := hnc.isOneSubgraph_decPerm
    funext c
    fin_cases c
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 10) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_mem h1 (j := 6) (i := 9) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_mem h1 (j := 7) (i := 8) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 7) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 6) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_mem h1 (j := 0) (i := 5) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_mem h1 (j := 2) (i := 4) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 3) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 2) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 1) (by decide)
    · simpa [p, Combinatorics.decPerm_def] using
        subToPF_apply_of_not_mem (π := Combinatorics.decPerm 11) (S := Δ) (i := 0) (by decide)
  exact ⟨hnc, hp, hp ▸ hval.mvpOutcome?⟩

/-- The matching condition fails for general permutations: for `p = ![0, 0, 0, 1]` on `Fin 4`
with MVP outcome `π = 3421` (`0`-indexed `![2, 3, 1, 0]`), the valid `1`-subgraph
`S = {(0, 2), (0, 3)}` has two right-arcs incident to vertex `0`. -/
theorem remark_matching_not_general :
    ∃ π : Equiv.Perm (Fin 4),
      ⇑π = (![2, 3, 1, 0] : Fin 4 → Fin 4) ∧
      subToPF π {(0, 2), (0, 3)} = ![0, 0, 0, 1] ∧
      IsValidOneSubgraph π {(0, 2), (0, 3)} ∧
      ¬ IsNonCrossingMatching ({(0, 2), (0, 3)} : Finset (Fin 4 × Fin 4)) := by
  let π : Equiv.Perm (Fin 4) := ⟨![2, 3, 1, 0], ![3, 2, 0, 1], by decide, by decide⟩
  let S : Finset (Fin 4 × Fin 4) := {(0, 2), (0, 3)}
  have h1 : IsOneSubgraph π S := by
    rw [isOneSubgraph_iff_forall]
    refine ⟨fun e he ↦ ?_, by decide⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hpf : subToPF π S = ![0, 0, 0, 1] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_mem h1 (j := 0) (i := 3) (by decide)
    · simpa [π] using subToPF_apply_of_mem h1 (j := 0) (i := 2) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := S) (i := 0) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := S) (i := 1) (by decide)
  let g : Fin 5 → Fin 4 → Option (Fin 4) := ![
    ![none, none, none, none],
    ![some 0, none, none, none],
    ![some 1, some 0, none, none],
    ![some 2, some 0, some 1, none],
    ![some 2, some 3, some 1, some 0]
  ]
  refine ⟨π, rfl, hpf, ?_, by decide⟩
  rw [isValidOneSubgraph_iff, hpf]
  exact ⟨h1, mvpOutcome?_eq_some_of_trace g (by decide)
    (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩

/-- The non-crossing condition fails for general permutations: for `p = ![1, 0, 1, 0, 2]` on
`Fin 5` with MVP outcome `π = 43521` (`0`-indexed `![3, 2, 4, 1, 0]`), the valid `1`-subgraph
`S = {(0, 3), (1, 4)}` contains crossing arcs `(0, 3)` and `(1, 4)`. -/
theorem remark_non_crossing_not_general :
    ∃ π : Equiv.Perm (Fin 5),
      ⇑π = (![3, 2, 4, 1, 0] : Fin 5 → Fin 5) ∧
      subToPF π {(0, 3), (1, 4)} = ![1, 0, 1, 0, 2] ∧
      IsValidOneSubgraph π {(0, 3), (1, 4)} ∧
      ¬ IsNonCrossingMatching ({(0, 3), (1, 4)} : Finset (Fin 5 × Fin 5)) := by
  let π : Equiv.Perm (Fin 5) := ⟨![3, 2, 4, 1, 0], ![4, 3, 1, 0, 2], by decide, by decide⟩
  let S : Finset (Fin 5 × Fin 5) := {(0, 3), (1, 4)}
  have h1 : IsOneSubgraph π S := by
    rw [isOneSubgraph_iff_forall]
    refine ⟨fun e he ↦ ?_, by decide⟩
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  have hpf : subToPF π S = ![1, 0, 1, 0, 2] := by
    funext c
    fin_cases c
    · simpa [π] using subToPF_apply_of_mem h1 (j := 1) (i := 4) (by decide)
    · simpa [π] using subToPF_apply_of_mem h1 (j := 0) (i := 3) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := S) (i := 1) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := S) (i := 0) (by decide)
    · simpa [π] using subToPF_apply_of_not_mem (π := π) (S := S) (i := 2) (by decide)
  let g : Fin 6 → Fin 5 → Option (Fin 5) := ![
    ![none, none, none, none, none],
    ![none, some 0, none, none, none],
    ![some 1, some 0, none, none, none],
    ![some 1, some 2, some 0, none, none],
    ![some 3, some 2, some 0, some 1, none],
    ![some 3, some 2, some 4, some 1, some 0]
  ]
  refine ⟨π, rfl, hpf, ?_, by decide⟩
  rw [isValidOneSubgraph_iff, hpf]
  exact ⟨h1, mvpOutcome?_eq_some_of_trace g (by decide)
    (fun k ↦ by rw [mvpParkStep_eq_some_iff]; fin_cases k <;> decide) (by decide)⟩

end Papers.arxiv_2309_11788
