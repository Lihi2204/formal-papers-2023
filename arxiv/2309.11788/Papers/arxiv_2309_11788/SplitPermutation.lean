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
public import Papers.arxiv_2309_11788.BoundsEnumeration
public import Papers.arxiv_2309_11788.SplitPermutationMap

import Papers.arxiv_2309_11788.Subgraphs
import Papers.arxiv_2309_11788.NonCrossing
import Papers.arxiv_2309_11788.NonCrossingBijection

/-!
# Split Permutation Bijection and Motzkin Enumeration for `splitLeftTwoPerm`

This module completes Section 6 of Selig and Zhu by proving that `psiNearDec` (defined in
`Papers.arxiv_2309_11788.SplitPermutationMap`) is bijective:

* injectivity and surjectivity of `psiNearDec` onto `validOneSubgraphs (splitLeftTwoPerm n _)`
  (`n ≥ 3`);
* the equivalence `psiNearDecEquiv` and Motzkin enumeration
  `(Combinatorics.mvpFibre (splitLeftTwoPerm n _)).card = Nat.motzkin n`.

## Source correspondence

* Thomas Selig and Haoyue Zhu, *New combinatorial perspectives on MVP parking functions and their
  outcome map*, `arXiv:2309.11788` (`MVP_article.tex`):
  Section 6.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_11788
/-! ### Injectivity and surjectivity of `psiNearDec` -/

private theorem exists_left_spec_dec {n : ℕ} (hn : 3 ≤ n) {S : Finset (Fin n × Fin n)}
    (hS : IsNonCrossingMatching S) :
    ∃ i : Fin n, i ≤ ⟨n - 3, by omega⟩ ∧
      ((∀ j : Fin n, (j, ⟨n - 3, by omega⟩) ∉ S) ∧ i = ⟨n - 3, by omega⟩ ∨
        (i, ⟨n - 3, by omega⟩) ∈ S) := by
  by_cases hex : ∃ j : Fin n, (j, ⟨n - 3, by omega⟩) ∈ S
  · obtain ⟨j, hj⟩ := hex
    exact ⟨j, le_of_lt ((isNonCrossingMatching_iff.mp hS).1 _ hj), Or.inr hj⟩
  · push Not at hex
    exact ⟨⟨n - 3, by omega⟩, le_rfl, Or.inl ⟨hex, rfl⟩⟩

private theorem subset_of_psiNearDec_eq {n : ℕ} (hn : 3 ≤ n)
    {S₁ S₂ : Finset (Fin n × Fin n)}
    (hS₁ : IsNonCrossingMatching S₁) (hS₂ : IsNonCrossingMatching S₂)
    (heq : psiNearDec hn S₁ = psiNearDec hn S₂) : S₁ ⊆ S₂ := by
  have h1 := isNonCrossingMatching_iff.mp hS₁; have h2 := isNonCrossingMatching_iff.mp hS₂
  let v : Fin n := ⟨n - 2, by omega⟩; let w : Fin n := ⟨n - 1, by omega⟩
  have hne_vw : v ≠ w := Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [v, w]; omega))
  by_cases hvw₂ : (v, w) ∈ S₂
  · obtain ⟨i₂, hi₂_le, hi₂_spec⟩ := exists_left_spec_dec hn hS₂
    have hmem₂ := fun {e : Fin n × Fin n} ↦
      psiNearDec_case23_mem_iff hn hS₂ hvw₂ hi₂_le hi₂_spec (e := e)
    by_cases hvw₁ : (v, w) ∈ S₁
    · obtain ⟨i₁, hi₁_le, hi₁_spec⟩ := exists_left_spec_dec hn hS₁
      have hmem₁ := fun {e : Fin n × Fin n} ↦
        psiNearDec_case23_mem_iff hn hS₁ hvw₁ hi₁_le hi₁_spec (e := e)
      have hiv₂ : (i₁, v) ∈ psiNearDec hn S₂ := heq ▸ hmem₁.mpr (Or.inr (Or.inr (Or.inl rfl)))
      obtain rfl : i₁ = i₂ :=
        (psiNearDec_case23_isOneSubgraph hn hS₂ hvw₂ hi₂_le hi₂_spec).eq_of_mem
          hiv₂ (hmem₂.mpr (Or.inr (Or.inr (Or.inl rfl))))
      intro e he₁
      rcases psiNearDec_mem_of_lt hn hS₁ hvw₁ hi₁_spec e he₁ with rfl | rfl | hlt | ⟨ha, hb⟩
      · exact hvw₂
      · exact hi₂_spec.elim (fun h ↦ absurd (h.2 ▸ h1.1 _ he₁) (lt_irrefl i₁)) id
      · rcases hmem₂.mp (heq ▸ hmem₁.mpr (Or.inl ⟨he₁, hlt⟩)) with
          ⟨he₂, _⟩ | ⟨a, b, ha, _, hab, _, _⟩ | rfl | rfl
        · exact he₂
        · have : a.1 < b.1 := h2.1 _ hab; have : i₁.1 < a.1 := ha
          have : e.2.1 < i₁.1 := hlt; omega
        · have : n - 2 < i₁.1 := hlt; have : i₁.1 ≤ n - 3 := hi₁_le; omega
        · have : n - 1 < i₁.1 := hlt; have : i₁.1 ≤ n - 3 := hi₁_le; omega
      · have he1_lt : e.1.1 < e.2.1 := h1.1 e he₁; have hb' : e.2.1 < n - 3 := hb
        let e' : Fin n × Fin n := (⟨e.1.1 + 1, by omega⟩, ⟨e.2.1 + 1, by omega⟩)
        have he'_psi : e' ∈ psiNearDec hn S₂ :=
          heq ▸ hmem₁.mpr (Or.inr (Or.inl ⟨e.1, e.2, ha, hb, he₁, rfl, rfl⟩))
        rcases hmem₂.mp he'_psi with ⟨_, hlt⟩ | ⟨a, b, _, _, hab, h1', h2'⟩ | h | h
        · have : i₁.1 < e.1.1 := ha; have : e'.2.1 < i₁.1 := hlt; dsimp [e'] at *; omega
        · have ha_eq : a = e.1 := Fin.ext (by dsimp [e'] at h1'; omega)
          have hb_eq : b = e.2 := Fin.ext (by dsimp [e'] at h2'; omega)
          rwa [ha_eq, hb_eq] at hab
        · have := congrArg Fin.val (congrArg Prod.snd h); dsimp [e'] at this; omega
        · have := congrArg Fin.val (congrArg Prod.snd h); dsimp [e'] at this; omega
    · rw [psiNearDec_of_not_mem hn hvw₁] at heq
      have h1v : (i₂, v) ∈ S₁ := heq.symm ▸ hmem₂.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have h1w : (i₂, w) ∈ S₁ := heq.symm ▸ hmem₂.mpr (Or.inr (Or.inr (Or.inr rfl)))
      exact absurd rfl (h1.2.1 _ h1v _ h1w fun h ↦ hne_vw (congrArg Prod.snd h)).1
  · rw [psiNearDec_of_not_mem hn hvw₂] at heq
    by_cases hvw₁ : (v, w) ∈ S₁
    · obtain ⟨i₁, hi₁_le, hi₁_spec⟩ := exists_left_spec_dec hn hS₁
      have hmem₁ := fun {e : Fin n × Fin n} ↦
        psiNearDec_case23_mem_iff hn hS₁ hvw₁ hi₁_le hi₁_spec (e := e)
      have h2v : (i₁, v) ∈ S₂ := heq ▸ hmem₁.mpr (Or.inr (Or.inr (Or.inl rfl)))
      have h2w : (i₁, w) ∈ S₂ := heq ▸ hmem₁.mpr (Or.inr (Or.inr (Or.inr rfl)))
      exact absurd rfl (h2.2.1 _ h2v _ h2w fun h ↦ hne_vw (congrArg Prod.snd h)).1
    · rw [psiNearDec_of_not_mem hn hvw₁] at heq; exact heq.subset

private theorem psiNearDec_injOn {n : ℕ} (hn : 3 ≤ n) :
    Set.InjOn (psiNearDec hn)
      (validOneSubgraphs (Combinatorics.decPerm n) : Set (Finset (Fin n × Fin n))) := by
  intro S₁ hS₁ S₂ hS₂ heq
  rw [Finset.mem_coe, validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings] at hS₁ hS₂
  exact Finset.Subset.antisymm (subset_of_psiNearDec_eq hn hS₁ hS₂ heq)
    (subset_of_psiNearDec_eq hn hS₂ hS₁ heq.symm)

private theorem mvpParkPrefix_car_trail {n : ℕ} {p : Fin n → Fin n}
    {spots_init : Fin n → Option (Fin n)} {k₀ : ℕ} {hk₀ : k₀ ≤ n}
    (hinit : Combinatorics.mvpParkPrefix p k₀ hk₀ = some spots_init)
    {s_init c : Fin n} (hc : spots_init s_init = some c) :
    ∀ (d : ℕ) (hd : k₀ + d ≤ n) {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p (k₀ + d) hd = some spots →
      ∃ s : Fin n, s_init ≤ s ∧ spots s = some c ∧
        ∀ t : Fin n, s_init ≤ t → t ≤ s → spots t ≠ none
  | 0, _, spots, h0 => by
    obtain rfl : spots = spots_init := Option.some.inj (h0.symm.trans hinit)
    exact ⟨s_init, le_rfl, hc, fun t h1 h2 ↦ by rw [le_antisymm h2 h1, hc]; simp⟩
  | d + 1, hd, spots, hsucc => by
    rw [mvpParkPrefix_add_succ_sp, Option.bind_eq_some_iff] at hsucc
    obtain ⟨prev, hprev, hstep⟩ := hsucc
    obtain ⟨s₁, hs₁_ge, hprev_s₁, htrail⟩ :=
      mvpParkPrefix_car_trail hinit hc d (Nat.le_of_succ_le hd) hprev
    have hstep_orig := hstep
    rw [mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨hp_none, hupd⟩ | ⟨b, s₀, hp_b, hlt_s₀, hs₀_none, hbet, hupd⟩
    · refine ⟨s₁, hs₁_ge, ?_,
        fun t h1 h2 ↦ mvpParkPrefix_step_ne_none hstep_orig (htrail t h1 h2)⟩
      rw [hupd, Function.update_of_ne (fun h ↦ by rw [h, hp_none] at hprev_s₁; cases hprev_s₁)]
      exact hprev_s₁
    · by_cases hsp : p ⟨k₀ + d, hd⟩ = s₁
      · have hbc : b = c := Option.some.inj (hp_b.symm.trans (hsp ▸ hprev_s₁))
        refine ⟨s₀, hs₁_ge.trans (le_of_lt (hsp ▸ hlt_s₀)),
          by rw [hupd, Function.update_self, hbc], fun t h1 h2 ↦ ?_⟩
        rcases eq_or_lt_of_le h2 with rfl | ht_lt
        · rw [hupd, Function.update_self]; simp
        · rcases le_or_gt t s₁ with ht_le | hs₁_lt
          · exact mvpParkPrefix_step_ne_none hstep_orig (htrail t h1 ht_le)
          · exact mvpParkPrefix_step_ne_none hstep_orig (hbet t (hsp ▸ hs₁_lt) ht_lt)
      · refine ⟨s₁, hs₁_ge, ?_,
          fun t h1 h2 ↦ mvpParkPrefix_step_ne_none hstep_orig (htrail t h1 h2)⟩
        have hs₀_ne : s₁ ≠ s₀ := fun h ↦ by rw [h, hs₀_none] at hprev_s₁; cases hprev_s₁
        rw [hupd, Function.update_of_ne hs₀_ne, Function.update_of_ne (Ne.symm hsp)]; exact hprev_s₁

private theorem mvpParkPrefix_bump_spot_and_stay {n k : ℕ} {hk : k ≤ n} {hk1 : k + 1 ≤ n}
    {p : Fin n → Fin n} {spots₂ sp_k sp_k1 : Fin n → Option (Fin n)} {car s₀ w_t c₀ : Fin n}
    (hk2 : 2 ≤ k) (hsp2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂)
    (hsp₂_s₀ : spots₂ s₀ = some c₀)
    (hsp_k : Combinatorics.mvpParkPrefix p k hk = some sp_k)
    (hsp_k1 : Combinatorics.mvpParkPrefix p (k + 1) hk1 = some sp_k1)
    (hstep : Combinatorics.mvpParkStep sp_k car s₀ = some sp_k1)
    (hk1_w : sp_k1 w_t = some c₀) (hc₀_lt : c₀.1 < k) (hs₀_lt : s₀ < w_t)
    (hlt_wt : ∀ s : Fin n, s₀ < s → sp_k1 s ≠ none → s ≠ w_t → s < w_t) :
    sp_k s₀ = some c₀ ∧ sp_k w_t = none ∧
      ∀ s : Fin n, s ≠ s₀ → s ≠ w_t → sp_k s = sp_k1 s := by
  have hs₀_occ : sp_k s₀ ≠ none :=
    mvpParkPrefix_occupied_mono hsp2 (by rw [hsp₂_s₀]; simp) hk2 hsp_k
  have hsp_k' := hsp_k
  rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : 2 + (k - 2) = k)] at hsp_k'
  obtain ⟨s_tr, _, hk_tr, htrail⟩ := mvpParkPrefix_car_trail hsp2 hsp₂_s₀ (k - 2) (by omega) hsp_k'
  have hs₀_eq : sp_k s₀ = some c₀ := by
    cases hsp0 : sp_k s₀ with
    | none => exact absurd hsp0 hs₀_occ
    | some c =>
      by_cases hcc : c = c₀
      · subst hcc; rfl
      · rw [mvpParkStep_eq_some_iff] at hstep
        rcases hstep with ⟨hnone, _⟩ | ⟨b, s', hb, hs₀_s', hs'_none, _, hupd⟩
        · exact absurd hnone hs₀_occ
        · have hnext_s' : sp_k1 s' = some c := by
            rw [hupd, Function.update_self, Option.some.inj (hb.symm.trans hsp0)]
          have hs'_ne_w : s' ≠ w_t :=
            fun h ↦ hcc (Option.some.inj (hnext_s'.symm.trans (h ▸ hk1_w)))
          have hs'_lt_w := hlt_wt s' hs₀_s' (by rw [hnext_s']; simp) hs'_ne_w
          rw [hupd, Function.update_of_ne hs'_ne_w.symm, Function.update_of_ne (ne_of_gt hs₀_lt)]
            at hk1_w
          obtain ⟨_, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix hsp_k hc₀_lt
          exact absurd hs'_none (htrail s' (le_of_lt hs₀_s')
            (((huniq s_tr hk_tr).trans (huniq w_t hk1_w).symm) ▸ le_of_lt hs'_lt_w))
  obtain ⟨_, _, huniq1⟩ := existsUnique_spot_of_mvpParkPrefix hsp_k1 (by omega : c₀.1 < k + 1)
  rw [mvpParkStep_eq_some_iff] at hstep
  rcases hstep with ⟨hnone, _⟩ | ⟨b, t, hb, _, ht_none, _, hupd⟩
  · exact absurd hnone (by simp [hs₀_eq])
  · have hbc : b = c₀ := Option.some.inj (hb.symm.trans hs₀_eq)
    have ht_w : t = w_t :=
      (huniq1 t (by dsimp only; rw [hupd, Function.update_self, hbc])).trans (huniq1 w_t hk1_w).symm
    refine ⟨hs₀_eq, ht_w ▸ ht_none, fun s hs₀' hsw ↦ ?_⟩
    rw [hupd, Function.update_of_ne (ht_w ▸ hsw), Function.update_of_ne hs₀']

private theorem mvpParkPrefix_extract_block {n m k₀ s₀ : ℕ} (hk₀ : k₀ + m ≤ n) (hs₀ : s₀ + m ≤ n)
    {p : Fin n → Fin n} {p₀ : Fin m → Fin m} {spots_init : Fin n → Option (Fin n)}
    (hinit : Combinatorics.mvpParkPrefix p k₀ (by omega) = some spots_init)
    (hblock_empty : ∀ y : Fin m, spots_init ⟨s₀ + y.1, by omega⟩ = none)
    (hp_block : ∀ c₀ : Fin m, p ⟨k₀ + c₀.1, by omega⟩ = ⟨s₀ + (p₀ c₀).1, by omega⟩)
    (hoverflow : ∀ (k' : ℕ) (hk' : k' < m) {sp : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p (k₀ + k' + 1) (by omega) = some sp →
      ∀ t : Fin n, s₀ + m ≤ t.1 → sp t = spots_init t) :
    ∀ (k : ℕ) (hk : k ≤ m) {spots : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix p (k₀ + k) (by omega) = some spots →
      ∃ spots₀ : Fin m → Option (Fin m),
        Combinatorics.mvpParkPrefix p₀ k hk = some spots₀ ∧
        (∀ y : Fin m, spots ⟨s₀ + y.1, by omega⟩ =
          (spots₀ y).map fun c : Fin m ↦ ⟨k₀ + c.1, by omega⟩) ∧
        (∀ s : Fin n, (s.1 < s₀ ∨ s₀ + m ≤ s.1) → spots s = spots_init s)
  | 0, _, spots, h0 => by
    obtain rfl : spots = spots_init := Option.some.inj (h0.symm.trans hinit)
    exact ⟨fun _ ↦ none, Combinatorics.mvpParkPrefix_zero p₀,
      fun y ↦ by simpa using hblock_empty y, fun _ _ ↦ rfl⟩
  | k + 1, hk, spots, hsucc => by
    have hsucc_orig := hsucc
    rw [mvpParkPrefix_add_succ_sp, Option.bind_eq_some_iff] at hsucc
    obtain ⟨prev, hprev, hstep⟩ := hsucc
    obtain ⟨prev₀, hprev₀, hprev_in, hprev_out⟩ := mvpParkPrefix_extract_block
      hk₀ hs₀ hinit hblock_empty hp_block hoverflow k (Nat.le_of_succ_le hk) hprev
    let c₀ : Fin m := ⟨k, hk⟩
    rw [hp_block c₀, mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨hnone, hupd⟩ | ⟨b, t, hsome, hlt, ht_none, hbet, hupd⟩
    · refine ⟨Function.update prev₀ (p₀ c₀) (some c₀), ?_, ?_, ?_⟩
      · rw [Combinatorics.mvpParkPrefix_succ, hprev₀, Option.bind_some, mvpParkStep_eq_some_iff]
        exact Or.inl ⟨Option.map_eq_none_iff.mp ((hprev_in (p₀ c₀)).symm.trans hnone), rfl⟩
      · rw [hupd]; exact update_shift_in hk₀ hs₀ hprev_in (p₀ c₀) c₀
      · rw [hupd]; exact update_shift_out hs₀ hprev_out (p₀ c₀) _
    · obtain ⟨b₀, hb₀, hbc⟩ := Option.map_eq_some_iff.mp ((hprev_in (p₀ c₀)).symm.trans hsome)
      have hlt_s₀ : s₀ < t.1 := by have : s₀ + (p₀ c₀).1 < t.1 := hlt; omega
      have ht_lt_sm : t.1 < s₀ + m := by
        by_contra hge
        have htm : s₀ + m ≤ t.1 := le_of_not_gt hge
        have hsp_t := hoverflow k hk hsucc_orig t htm
        rw [hupd, Function.update_self, ← hprev_out t (Or.inr htm), ht_none] at hsp_t
        cases hsp_t
      let t₀ : Fin m := ⟨t.1 - s₀, by omega⟩
      have ht₀_eq : (⟨s₀ + t₀.1, by omega⟩ : Fin n) = t := Fin.ext (by dsimp [t₀]; omega)
      have ht₀_none : prev₀ t₀ = none :=
        Option.map_eq_none_iff.mp ((hprev_in t₀).symm.trans (ht₀_eq.symm ▸ ht_none))
      have hbet₀ : ∀ u : Fin m, p₀ c₀ < u → u < t₀ → prev₀ u ≠ none := fun u hu1 hu2 hu_none ↦ by
        have h1' : (⟨s₀ + (p₀ c₀).1, by omega⟩ : Fin n) < ⟨s₀ + u.1, by omega⟩ :=
          Fin.lt_def.mpr (Nat.add_lt_add_left hu1 s₀)
        have h2' : (⟨s₀ + u.1, by omega⟩ : Fin n) < t :=
          Fin.lt_def.mpr (by have hu2' : u.1 < t.1 - s₀ := hu2; dsimp only; omega)
        have hiu := hprev_in u; rw [hu_none] at hiu
        exact hbet ⟨s₀ + u.1, by omega⟩ h1' h2' (by simpa using hiu)
      refine ⟨Function.update (Function.update prev₀ (p₀ c₀) (some c₀)) t₀ (some b₀), ?_, ?_, ?_⟩
      · rw [Combinatorics.mvpParkPrefix_succ, hprev₀, Option.bind_some, mvpParkStep_eq_some_iff]
        exact Or.inr ⟨b₀, t₀, hb₀,
          Fin.lt_def.mpr
            (by have hlt' : s₀ + (p₀ c₀).1 < t.1 := hlt; dsimp [t₀, c₀] at hlt' ⊢; omega),
          ht₀_none, hbet₀, rfl⟩
      · rw [hupd, ← hbc, ← ht₀_eq]
        exact update_shift_in hk₀ hs₀ (update_shift_in hk₀ hs₀ hprev_in (p₀ c₀) c₀) t₀ b₀
      · rw [hupd, ← ht₀_eq]
        exact update_shift_out hs₀ (update_shift_out hs₀ hprev_out (p₀ c₀) _) t₀ _

private theorem extract_decPerm_block {n k₀ s₀ m : ℕ} (hn : 3 ≤ n)
    (hk₀ : k₀ + m ≤ n) (hs₀ : s₀ + m ≤ n - 2) (hsum : k₀ + s₀ + m = n)
    {T : Finset (Fin n × Fin n)} (hT1 : IsOneSubgraph (splitLeftTwoPerm n (by omega)) T)
    (hno_cross : ∀ (a : Fin n) (y : Fin m), (a, ⟨s₀ + y.1, by omega⟩) ∈ T → s₀ ≤ a.1)
    {spots_init spots_end : Fin n → Option (Fin n)}
    (hinit : Combinatorics.mvpParkPrefix (subToPF (splitLeftTwoPerm n (by omega)) T)
      k₀ (by omega) = some spots_init)
    (hend : Combinatorics.mvpParkPrefix (subToPF (splitLeftTwoPerm n (by omega)) T)
      (k₀ + m) hk₀ = some spots_end)
    (hblock_empty : ∀ y : Fin m, spots_init ⟨s₀ + y.1, by omega⟩ = none)
    (hblock_end : ∀ y : Fin m, spots_end ⟨s₀ + y.1, by omega⟩ =
      some (splitLeftTwoPerm n (by omega) ⟨s₀ + y.1, by omega⟩))
    (hoverflow : ∀ (k' : ℕ) (hk' : k' < m) {sp : Fin n → Option (Fin n)},
      Combinatorics.mvpParkPrefix (subToPF (splitLeftTwoPerm n (by omega)) T)
        (k₀ + k' + 1) (by omega) = some sp →
      ∀ t : Fin n, s₀ + m ≤ t.1 → sp t = spots_init t) :
    IsNonCrossingMatching
      (Finset.univ.filter fun e : Fin m × Fin m ↦
        ((⟨s₀ + e.1.1, by omega⟩ : Fin n), (⟨s₀ + e.2.1, by omega⟩ : Fin n)) ∈ T) := by
  let Δ := Finset.univ.filter fun e : Fin m × Fin m ↦
    ((⟨s₀ + e.1.1, by omega⟩ : Fin n), (⟨s₀ + e.2.1, by omega⟩ : Fin n)) ∈ T
  obtain ⟨hΔ1, hp_block⟩ := subToPF_splitLeftTwoPerm_block hn hk₀ hs₀ hsum hT1 hno_cross
  obtain ⟨spots₀, hsp₀, hspots₀_in, _⟩ := mvpParkPrefix_extract_block hk₀ (by omega) hinit
    hblock_empty hp_block hoverflow m le_rfl hend
  have hval : Δ ∈ validOneSubgraphs (Combinatorics.decPerm m) := by
    rw [mem_validOneSubgraphs, isValidOneSubgraph_iff]
    refine ⟨hΔ1, ?_⟩
    rw [Combinatorics.mvpOutcome?_eq_some_iff_mvpParkProcess, Combinatorics.mvpParkProcess_def,
      hsp₀, Option.some.injEq]
    funext y
    obtain ⟨d, hd, hdeq⟩ := Option.map_eq_some_iff.mp ((hspots₀_in y).symm.trans (hblock_end y))
    rw [hd, Option.some.injEq]
    have hdv := congrArg Fin.val hdeq
    rw [splitLeftTwoPerm_apply_of_lt (by omega) (by dsimp; have := y.2; omega)] at hdv
    exact Fin.ext (by rw [Combinatorics.decPerm_apply]; dsimp at hdv; omega)
  rwa [validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings] at hval

private theorem isNonCrossingMatching_image_sp {m n : ℕ} {f : Fin m → Fin n}
    (hf : StrictMono f) {Δ : Finset (Fin m × Fin m)} (hΔ : IsNonCrossingMatching Δ) :
    IsNonCrossingMatching (Δ.image (Prod.map f f)) := by
  have hΔ' := isNonCrossingMatching_iff.mp hΔ; rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ ?_, fun e₁ h₁ e₂ h₂ hne ↦ ?_, fun e₁ h₁ e₂ h₂ hcross ↦ ?_⟩
  · obtain ⟨e', he', rfl⟩ := Finset.mem_image.mp he; exact hf (hΔ'.1 e' he')
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₂
    have hd := hΔ'.2.1 a ha b hb (fun h ↦ hne (congrArg (Prod.map f f) h))
    exact ⟨fun h ↦ hd.1 (hf.injective h), fun h ↦ hd.2.1 (hf.injective h),
      fun h ↦ hd.2.2.1 (hf.injective h), fun h ↦ hd.2.2.2 (hf.injective h)⟩
  · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp h₂
    exact hΔ'.2.2 a ha b hb
      ⟨hf.lt_iff_lt.mp hcross.1, hf.lt_iff_lt.mp hcross.2.1, hf.lt_iff_lt.mp hcross.2.2⟩

private theorem isNonCrossingMatching_union_split {n : ℕ}
    {S₁ S₂ : Finset (Fin n × Fin n)} (h₁ : IsNonCrossingMatching S₁) (h₂ : IsNonCrossingMatching S₂)
    (hsep : ∀ e₁ ∈ S₁, ∀ e₂ ∈ S₂, e₁.2 < e₂.1) : IsNonCrossingMatching (S₁ ∪ S₂) := by
  have h₁' := isNonCrossingMatching_iff.mp h₁; have h₂' := isNonCrossingMatching_iff.mp h₂
  rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ (Finset.mem_union.mp he).elim (h₁'.1 e) (h₂'.1 e),
    fun e₁ h1 e₂ h2 hne ↦ ?_, fun e₁ h1 e₂ h2 hcross ↦ ?_⟩
  · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact h₁'.2.1 e₁ h1 e₂ h2 hne
    · have hs := hsep e₁ h1 e₂ h2
      exact ⟨ne_of_lt (lt_trans (h₁'.1 e₁ h1) hs),
        ne_of_lt (lt_trans (lt_trans (h₁'.1 e₁ h1) hs) (h₂'.1 e₂ h2)),
        ne_of_lt hs, ne_of_lt (lt_trans hs (h₂'.1 e₂ h2))⟩
    · have hs := hsep e₂ h2 e₁ h1
      exact ⟨ne_of_gt (lt_trans (h₁'.1 e₂ h2) hs), ne_of_gt hs,
        ne_of_gt (lt_trans (lt_trans (h₁'.1 e₂ h2) hs) (h₂'.1 e₁ h1)),
        ne_of_gt (lt_trans hs (h₂'.1 e₁ h1))⟩
    · exact h₂'.2.1 e₁ h1 e₂ h2 hne
  · rcases Finset.mem_union.mp h1 with h1 | h1 <;> rcases Finset.mem_union.mp h2 with h2 | h2
    · exact h₁'.2.2 e₁ h1 e₂ h2 hcross
    · exact absurd (lt_trans hcross.2.1 (hsep e₁ h1 e₂ h2)) (lt_irrefl _)
    · exact absurd (lt_trans hcross.1 (lt_trans (h₁'.1 e₂ h2) (hsep e₂ h2 e₁ h1))) (lt_irrefl _)
    · exact h₂'.2.2 e₁ h1 e₂ h2 hcross

private theorem isNonCrossingMatching_insert_enclosing {n : ℕ} {i u : Fin n}
    {S : Finset (Fin n × Fin n)} (hS : IsNonCrossingMatching S) (hiu : i < u)
    (hsplit : ∀ e ∈ S, e.2 < i ∨ (i < e.1 ∧ e.2 < u)) :
    IsNonCrossingMatching (insert (i, u) S) := by
  have hS' := isNonCrossingMatching_iff.mp hS; rw [isNonCrossingMatching_iff]
  refine ⟨fun e he ↦ (Finset.mem_insert.mp he).elim (· ▸ hiu) (hS'.1 e),
    fun e₁ h₁ e₂ h₂ hne ↦ ?_, fun e₁ h₁ e₂ h₂ hcross ↦ ?_⟩
  · rcases Finset.mem_insert.mp h₁ with rfl | h1 <;> rcases Finset.mem_insert.mp h₂ with rfl | h2
    · exact absurd rfl hne
    · have h2l := hS'.1 e₂ h2
      rcases hsplit e₂ h2 with hlt | ⟨h1', h2'⟩
      · exact ⟨ne_of_gt (lt_trans h2l hlt), ne_of_gt hlt,
          ne_of_gt (lt_trans (lt_trans h2l hlt) hiu), ne_of_gt (lt_trans hlt hiu)⟩
      · exact ⟨ne_of_lt h1', ne_of_lt (lt_trans h1' h2l),
          ne_of_gt (lt_trans h2l h2'), ne_of_gt h2'⟩
    · have h1l := hS'.1 e₁ h1
      rcases hsplit e₁ h1 with hlt | ⟨h1', h2'⟩
      · exact ⟨ne_of_lt (lt_trans h1l hlt), ne_of_lt (lt_trans (lt_trans h1l hlt) hiu),
          ne_of_lt hlt, ne_of_lt (lt_trans hlt hiu)⟩
      · exact ⟨ne_of_gt h1', ne_of_lt (lt_trans h1l h2'), ne_of_gt (lt_trans h1' h1l), ne_of_lt h2'⟩
    · exact hS'.2.1 e₁ h1 e₂ h2 hne
  · rcases Finset.mem_insert.mp h₁ with rfl | h1 <;> rcases Finset.mem_insert.mp h₂ with rfl | h2
    · exact lt_irrefl _ hcross.1
    · rcases hsplit e₂ h2 with hlt | ⟨_, h2'⟩
      · exact absurd (lt_trans hcross.1 (lt_trans (hS'.1 e₂ h2) hlt)) (lt_irrefl _)
      · exact absurd (lt_trans hcross.2.2 h2') (lt_irrefl _)
    · rcases hsplit e₁ h1 with hlt | ⟨h1', _⟩
      · exact absurd (lt_trans hcross.2.1 hlt) (lt_irrefl _)
      · exact absurd (lt_trans hcross.1 h1') (lt_irrefl _)
    · exact hS'.2.2 e₁ h1 e₂ h2 hcross

private theorem no_pref_eq_of_spot_eq {n : ℕ} {p : Fin n → Fin n}
    (hpPF : Combinatorics.IsParkingFunction p) {s₀ c₀ : Fin n} {k_start k_end : ℕ}
    (hk_end : k_end ≤ n) {sp_end : Fin n → Option (Fin n)}
    (h_end : Combinatorics.mvpParkPrefix p k_end hk_end = some sp_end)
    (h_spot : sp_end s₀ = some c₀) (hc₀_lt : c₀.1 < k_end)
    (h_trail : ∀ (k : ℕ) (hk : k ≤ k_end) {sp : Fin n → Option (Fin n)},
      k_start ≤ k → Combinatorics.mvpParkPrefix p k (by omega) = some sp →
      ∃ s : Fin n, s₀ ≤ s ∧ sp s = some c₀)
    {c : Fin n} (hc_ge : k_start ≤ c.1) (hc_lt : c.1 < k_end) : p c ≠ s₀ := by
  intro hpc
  obtain ⟨sp_c, hsp_c⟩ := Option.isSome_iff_exists.mp
    (isSome_mvpParkPrefix_of_isParkingFunction hpPF c.1 (by omega))
  obtain ⟨s₁, hs₁_ge, hcs₁⟩ := h_trail c.1 (by omega) hc_ge hsp_c
  obtain ⟨_, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix h_end hc₀_lt
  rcases eq_or_lt_of_le hs₁_ge with rfl | hs₀_lt
  · obtain ⟨sp_c1, hsp_c1⟩ := Option.isSome_iff_exists.mp
      (isSome_mvpParkPrefix_of_isParkingFunction hpPF (c.1 + 1) (by omega))
    have hstep : Combinatorics.mvpParkStep sp_c c s₀ = some sp_c1 := by
      have h' := hsp_c1; rw [Combinatorics.mvpParkPrefix_succ, hsp_c, Option.bind_some] at h'
      change Combinatorics.mvpParkStep sp_c c (p c) = some sp_c1 at h'; rwa [hpc] at h'
    rw [mvpParkStep_eq_some_iff] at hstep
    rcases hstep with ⟨hnone, _⟩ | ⟨b, t, hb, hlt_t, _, _, hupd⟩
    · exact absurd hnone (by simp [hcs₁])
    · have hc1_t : sp_c1 t = some c₀ := by
        rw [hupd, Function.update_self, Option.some.inj (hb.symm.trans hcs₁)]
      have h_end' := h_end
      rw [← mvpParkPrefix_congr_sp (hk₁ := by omega)
        (by omega : c.1 + 1 + (k_end - (c.1 + 1)) = k_end)] at h_end'
      obtain ⟨s', hs'_ge, hend_s', _⟩ :=
        mvpParkPrefix_car_trail hsp_c1 hc1_t (k_end - (c.1 + 1)) (by omega) h_end'
      exact absurd (((huniq s' hend_s').trans (huniq s₀ h_spot).symm) ▸
        lt_of_lt_of_le hlt_t hs'_ge) (lt_irrefl _)
  · have h_end' := h_end
    rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : c.1 + (k_end - c.1) = k_end)]
      at h_end'
    obtain ⟨s', hs'_ge, hend_s', _⟩ :=
      mvpParkPrefix_car_trail hsp_c hcs₁ (k_end - c.1) (by omega) h_end'
    exact absurd (((huniq s' hend_s').trans (huniq s₀ h_spot).symm) ▸
      lt_of_lt_of_le hs₀_lt hs'_ge) (lt_irrefl _)

private theorem psiNearDec_surjOn {n : ℕ} (hn : 3 ≤ n) :
    Set.SurjOn (psiNearDec hn)
      (validOneSubgraphs (Combinatorics.decPerm n) : Set (Finset (Fin n × Fin n)))
      (validOneSubgraphs (splitLeftTwoPerm n (by omega)) : Set (Finset (Fin n × Fin n))) := by
  have : NeZero n := ⟨by omega⟩
  have h1v : (1 : Fin n).1 = 1 := (Fin.val_one' n).trans (Nat.mod_eq_of_lt (by omega))
  let u : Fin n := ⟨n - 3, by omega⟩; let v : Fin n := ⟨n - 2, by omega⟩
  let w : Fin n := ⟨n - 1, by omega⟩; let π' := splitLeftTwoPerm n (by omega)
  have hv0 : π' v = ⟨0, by omega⟩ := splitLeftTwoPerm_apply_v hn
  have hw1 : π' w = ⟨1, by omega⟩ := (splitLeftTwoPerm_apply_w hn).trans (Fin.ext h1v)
  intro T hT
  have hT_val : IsValidOneSubgraph π' T := mem_validOneSubgraphs.mp (Finset.mem_coe.mp hT)
  have hT1 : IsOneSubgraph π' T := hT_val.isOneSubgraph
  let p := subToPF π' T
  have hpPF : Combinatorics.IsParkingFunction p := isParkingFunction_subToPF hT1
  have hsp_n : Combinatorics.mvpParkPrefix p n le_rfl = some fun s ↦ some (π' s) := by
    have h := mvpParkPrefix_n_eq_some hpPF; rwa [hT_val.mvpOutcome] at h
  have hvw_not : (v, w) ∉ T := fun h ↦
    ((invSet_splitLeftTwoPerm (by omega)).mp (hT1.subset_invSet h)).2 ⟨rfl, rfl⟩
  by_cases hp01 : p ⟨0, by omega⟩ = p ⟨1, by omega⟩
  · let i : Fin n := p ⟨0, by omega⟩
    have hp1 : p ⟨1, by omega⟩ = i := hp01.symm
    have hi_le_v : i ≤ v := by simpa [i, hv0] using subToPF_apply_le hT1 v
    have hi_ne_v : i ≠ v := fun h ↦ hvw_not <|
      (subToPF_apply_eq_iff hT1 (Fin.lt_def.mpr (by dsimp [v, w]; omega))).mp
        (by rw [hw1]; change p ⟨1, by omega⟩ = v; rw [hp1, h])
    have hi_le : i.1 ≤ n - 3 := by
      have : i.1 ≤ n - 2 := hi_le_v
      have : i.1 ≠ n - 2 := fun h ↦ hi_ne_v (Fin.ext (by dsimp [v]; omega)); omega
    have hiv : (i, v) ∈ T :=
      (subToPF_apply_eq_iff hT1 (Fin.lt_def.mpr (by dsimp [v]; omega))).mp (by rw [hv0])
    have hiw : (i, w) ∈ T :=
      (subToPF_apply_eq_iff hT1 (Fin.lt_def.mpr (by dsimp [w]; omega))).mp (by rw [hw1]; exact hp1)
    let spots₂ : Fin n → Option (Fin n) :=
      fun s ↦ if s = i then some 1 else if s = ⟨i.1 + 1, by omega⟩ then some 0 else none
    have hsp2 : Combinatorics.mvpParkPrefix p 2 (by omega) = some spots₂ :=
      mvpParkPrefix_two_of_eq hn hi_le rfl hp1
    have hspots₂_ge : ∀ t : Fin n, i.1 + 2 ≤ t.1 → spots₂ t = none := fun t ht ↦ by
      simp [spots₂, Fin.ne_of_gt (Fin.lt_def.mpr (by omega : i.1 < t.1)),
        Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega : (⟨i.1 + 1, by omega⟩ : Fin n).1 < t.1))]
    have hfuture : ∀ (k : ℕ), 2 ≤ k → ∀ (c s : Fin n), k ≤ c.1 → n - k ≤ s.1 → p c ≠ s := by
      intro k hk c s hkc hks hpc
      have hsymm := congrArg Fin.val (splitLeftTwoPerm_symm_of_two_le hn (le_trans hk hkc))
      have hle := subToPF_apply_le hT1 (π'.symm c)
      change (p (π' (π'.symm c))).1 ≤ (π'.symm c).1 at hle
      rw [π'.apply_symm_apply, hpc] at hle
      dsimp only [π'] at hle; rw [hsymm] at hle; dsimp only at hle; have := c.2; omega
    have hfreeze : ∀ {k : ℕ}, 2 ≤ k → ∀ (hkn : k ≤ n) {sp : Fin n → Option (Fin n)},
        Combinatorics.mvpParkPrefix p k hkn = some sp →
        ∀ s c : Fin n, n - k ≤ s.1 → sp s = some c → c = π' s := by
      intro k hk2 hkn sp hsp s c hks hs
      have hstay := mvpParkPrefix_stay_sp hsp hs hkn hsp_n fun t ht1 _ ↦ hfuture k hk2 t s ht1 hks
      exact (Option.some.inj hstay).symm
    have htrail : ∀ {c₀ s₀ : Fin n}, spots₂ s₀ = some c₀ →
        ∀ {k : ℕ}, 2 ≤ k → ∀ (hkn : k ≤ n) {sp : Fin n → Option (Fin n)},
          Combinatorics.mvpParkPrefix p k hkn = some sp →
          ∃ s : Fin n, s₀ ≤ s ∧ sp s = some c₀ := by
      intro c₀ s₀ hc₀ k hk2 hkn sp hsp
      rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : 2 + (k - 2) = k)] at hsp
      obtain ⟨s, hs, hs_c, _⟩ := mvpParkPrefix_car_trail hsp2 hc₀ (k - 2) (by omega) hsp
      exact ⟨s, hs, hs_c⟩
    have hsp₂_i : spots₂ i = some 1 := by simp [spots₂]
    have hsp₂_i1 : spots₂ ⟨i.1 + 1, by omega⟩ = some 0 := by
      have hne_i1 : (⟨i.1 + 1, by omega⟩ : Fin n) ≠ i :=
        Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega))
      simp [spots₂, hne_i1]
    obtain ⟨spots_ni, hsp_ni⟩ := Option.isSome_iff_exists.mp
      (isSome_mvpParkPrefix_of_isParkingFunction hpPF (n - i.1) (by omega))
    obtain ⟨s₁_ni, hs₁_ni_ge, hni_s₁, hni_trail⟩ := by
      have hsp_ni' := hsp_ni
      rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by omega : 2 + (n - i.1 - 2) = n - i.1)]
        at hsp_ni'
      exact mvpParkPrefix_car_trail hsp2 hsp₂_i (n - i.1 - 2) (by omega) hsp_ni'
    have hs₁_eq_w : s₁_ni = w := by
      have hge' : n - (n - i.1) ≤ s₁_ni.1 := by have : i.1 ≤ s₁_ni.1 := hs₁_ni_ge; omega
      exact (π'.injective ((splitLeftTwoPerm_apply_w hn).trans
        (hfreeze (by omega) (by omega) hsp_ni s₁_ni 1 hge' hni_s₁))).symm
    have hni_ge : ∀ s : Fin n, i ≤ s → spots_ni s = some (π' s) := fun s his ↦ by
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp
        (hni_trail s his (hs₁_eq_w ▸ Fin.le_def.mpr (Nat.le_pred_of_lt s.2)))
      rw [hc, hfreeze (by omega) (by omega) hsp_ni s c (by change i.1 ≤ s.1 at his; omega) hc]
    have hni_lt : ∀ s : Fin n, s < i → spots_ni s = none := fun s hs ↦ by
      by_contra hne
      obtain ⟨c, hc⟩ := Option.ne_none_iff_exists'.mp hne
      have hc_lt : c.1 < n - i.1 := car_lt_of_mvpParkPrefix hsp_ni hc
      have hit : i ≤ π'.symm c := by
        rcases (by omega : c.1 = 0 ∨ c.1 = 1 ∨ 2 ≤ c.1) with h0 | h1 | h2
        · rw [π'.symm_apply_eq.mpr ((Fin.ext h0).trans hv0.symm)]
          exact Fin.le_def.mpr (by dsimp [v]; omega)
        · rw [π'.symm_apply_eq.mpr ((Fin.ext (by dsimp; exact h1)).trans hw1.symm)]
          exact Fin.le_def.mpr (by dsimp [w]; omega)
        · have htv := congrArg Fin.val (splitLeftTwoPerm_symm_of_two_le hn h2)
          dsimp only [π']
          exact Fin.le_def.mpr (by rw [htv]; dsimp only; omega)
      obtain ⟨_, _, huniq⟩ := existsUnique_spot_of_mvpParkPrefix hsp_ni hc_lt
      have ht_ni : spots_ni (π'.symm c) = some c := by rw [hni_ge _ hit, π'.apply_symm_apply]
      exact absurd ((huniq s hc).trans (huniq (π'.symm c) ht_ni).symm ▸ hit) (not_le_of_gt hs)
    have hfuture_ge : ∀ c : Fin n, c.1 < n - i.1 → i ≤ p c := fun c hc ↦ by
      obtain ⟨sp, hsp⟩ := Option.isSome_iff_exists.mp
        (isSome_mvpParkPrefix_of_isParkingFunction hpPF (c.1 + 1) c.2)
      have hsp_orig := hsp
      rw [Combinatorics.mvpParkPrefix_succ, Option.bind_eq_some_iff] at hsp
      obtain ⟨_, _, hstep⟩ := hsp
      by_contra hnot
      exact (mvpParkPrefix_occupied_mono hsp_orig
        (by rw [show sp (p c) = some c by simpa using mvpParkStep_apply_pref hstep]; simp)
        (by omega) hsp_ni) (hni_lt (p c) (lt_of_not_ge hnot))
    have hno_cross : ∀ a b : Fin n, (a, b) ∈ T → i ≤ b → i ≤ a := fun a b hab hib ↦ by
      have hb_car : (π' b).1 < n - i.1 := by
        by_cases hbv : b.1 < n - 2
        · rw [splitLeftTwoPerm_apply_of_lt (by omega) hbv]; have : i.1 ≤ b.1 := hib; omega
        · rcases (by have := b.2; omega : b.1 = n - 2 ∨ b.1 = n - 1) with h2 | h1
          · rw [show b = v from Fin.ext h2, hv0]; simp
          · rw [show b = w from Fin.ext h1, hw1]; dsimp; omega
      simpa [p, subToPF_apply_of_mem hT1 hab] using hfuture_ge (π' b) hb_car
    have hno_end_i : ∀ a : Fin n, (a, i) ∉ T := fun a hai ↦
      (isP2Free_iff.mp (isP2Free_of_isValidOneSubgraph hT_val)) a i v (hT1.lt_of_mem hai)
        (Fin.lt_def.mpr (by dsimp [v]; omega)) ⟨hai, hiv⟩
    let emb₂ : Fin i.1 → Fin n := fun x ↦ ⟨0 + x.1, by omega⟩
    let Δ₂ : Finset (Fin i.1 × Fin i.1) := Finset.univ.filter fun e ↦ (emb₂ e.1, emb₂ e.2) ∈ T
    have hΔ₂_nc : IsNonCrossingMatching Δ₂ :=
      extract_decPerm_block hn (k₀ := n - i.1) (s₀ := 0) (m := i.1) (by omega) (by omega)
        (by omega) hT1 (fun _ _ _ ↦ Nat.zero_le _) hsp_ni
        ((mvpParkPrefix_congr_sp (by omega)).trans hsp_n)
        (fun y ↦ hni_lt ⟨0 + y.1, by omega⟩ (Fin.lt_def.mpr (by dsimp; have := y.2; omega)))
        (fun _ ↦ rfl)
        (fun k' hk' sp hsp t ht ↦ (mvpParkPrefix_stay_sp hsp_ni
          (hni_ge t (Fin.le_def.mpr (by omega))) (by omega) hsp
          (fun c hc1 _ ↦ hfuture (n - i.1) (by omega) c t hc1 (by omega))).trans
          (hni_ge t (Fin.le_def.mpr (by omega))).symm)
    let c_i : ℕ := n - 1 - i.1
    obtain ⟨spots_ci, hsp_ci⟩ := Option.isSome_iff_exists.mp
      (isSome_mvpParkPrefix_of_isParkingFunction hpPF c_i (by omega))
    have hpi_car : π' i = ⟨c_i, by omega⟩ :=
      Fin.ext (splitLeftTwoPerm_apply_of_lt (by omega) (by omega))
    have hstep_ci : Combinatorics.mvpParkStep spots_ci ⟨c_i, by omega⟩ i = some spots_ni := by
      have hsp_ni' := hsp_ni
      rw [← mvpParkPrefix_congr_sp (hk₁ := by omega) (by dsimp [c_i]; omega : c_i + 1 = n - i.1),
        Combinatorics.mvpParkPrefix_succ, hsp_ci, Option.bind_some,
        show p ⟨c_i, by omega⟩ = i by rw [← hpi_car]; exact subToPF_apply_of_not_mem hno_end_i]
        at hsp_ni'
      exact hsp_ni'
    have hni_w : spots_ni w = some 1 := by
      rw [hni_ge w (Fin.le_def.mpr (by dsimp [w]; omega)), splitLeftTwoPerm_apply_w hn]
    obtain ⟨hci_i, hci_w, hci_stay⟩ := mvpParkPrefix_bump_spot_and_stay (by dsimp [c_i]; omega) hsp2
      hsp₂_i hsp_ci ((mvpParkPrefix_congr_sp (hk₁ := by dsimp [c_i]; omega)
        (by dsimp [c_i]; omega)).trans hsp_ni) hstep_ci hni_w
      (by rw [h1v]; dsimp [c_i]; omega)
      (Fin.lt_def.mpr (by dsimp [w]; omega)) fun s _ _ hne ↦ Fin.lt_def.mpr (by
        have : s.1 ≠ n - 1 := fun h ↦ hne (Fin.ext (by dsimp [w]; omega))
        dsimp [w]; have := s.2; omega)
    have hci_mid : ∀ s : Fin n, i < s → s ≤ v → spots_ci s = some (π' s) := fun s his hsv ↦ by
      rw [hci_stay s (Fin.ne_of_gt his)
        (Fin.ne_of_lt (lt_of_le_of_lt hsv (Fin.lt_def.mpr (by dsimp [v, w]; omega)))),
        hni_ge s (le_of_lt his)]
    have hno_le : ∀ {s₀ c₀ : Fin n} {k_s : ℕ} (hk_s : k_s ≤ n) {sp_s : Fin n → Option (Fin n)},
        Combinatorics.mvpParkPrefix p k_s hk_s = some sp_s →
        sp_s s₀ = some c₀ → c₀.1 < k_s → k_s = n - 1 - s₀.1 → spots₂ s₀ = some c₀ →
        ∀ b : Fin n, b ≤ u → (s₀, b) ∉ T := by
      intro s₀ c₀ k_s hk_s sp_s hsp_s hs₀ hc₀ hks hsp₂ b hbu hsb
      have hlt : s₀ < b := hT1.lt_of_mem hsb
      have hb_lt : b.1 < n - 2 := by change b.1 ≤ n - 3 at hbu; omega
      exact no_pref_eq_of_spot_eq hpPF hk_s hsp_s hs₀ hc₀ (k_start := 2)
        (fun k hk {sp} hk2 hsp ↦ htrail hsp₂ hk2 (le_trans hk hk_s) hsp)
        (by rw [splitLeftTwoPerm_apply_of_lt (by omega) hb_lt]; omega)
        (by rw [splitLeftTwoPerm_apply_of_lt (by omega) hb_lt]; have : s₀.1 < b.1 := hlt; omega)
        (subToPF_apply_of_mem hT1 hsb)
    have hno_iu_le : ∀ b : Fin n, b ≤ u → (i, b) ∉ T :=
      hno_le (by omega) hsp_ci hci_i (by rw [h1v]; dsimp [c_i]; omega) rfl hsp₂_i
    let I₂ := Δ₂.image (Prod.map emb₂ emb₂)
    have hI₂_nc : IsNonCrossingMatching I₂ :=
      isNonCrossingMatching_image_sp (fun _ _ h ↦ Nat.add_lt_add_left h 0) hΔ₂_nc
    have hI₂_mem : ∀ e : Fin n × Fin n, e ∈ I₂ ↔ e ∈ T ∧ e.2 < i := fun e ↦ by
      refine ⟨fun he ↦ ?_, fun ⟨heT, he2⟩ ↦ ?_⟩
      · obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp he
        exact ⟨(Finset.mem_filter.mp ha).2,
          Fin.lt_def.mpr (by dsimp [emb₂]; have := a.2.2; omega)⟩
      · have he1_lt : e.1.1 < e.2.1 := hT1.lt_of_mem heT; have he2_lt : e.2.1 < i.1 := he2
        exact Finset.mem_image.mpr ⟨(⟨e.1.1, lt_trans he1_lt he2_lt⟩, ⟨e.2.1, he2_lt⟩),
          Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [emb₂] using heT⟩,
          Prod.ext (Fin.ext (by simp [emb₂])) (Fin.ext (by simp [emb₂]))⟩
    rcases eq_or_lt_of_le (show i ≤ u from Fin.le_def.mpr hi_le) with hiu_eq | hi_lt_u
    · let S := insert (v, w) I₂
      have hS_nc : IsNonCrossingMatching S :=
        isNonCrossingMatching_insert_enclosing hI₂_nc (Fin.lt_def.mpr (by dsimp [v, w]; omega))
          fun e he ↦ Or.inl (Fin.lt_def.mpr (by
            have : e.2.1 < i.1 := ((hI₂_mem e).mp he).2; dsimp [v]; omega))
      have hno_u_S : ∀ j : Fin n, (j, u) ∉ S := fun j hj ↦ by
        rcases Finset.mem_insert.mp hj with heq | hI
        · have := congrArg Fin.val (congrArg Prod.snd heq); dsimp [u, w] at this; omega
        · exact lt_irrefl _ (hiu_eq ▸ ((hI₂_mem (j, u)).mp hI).2)
      have hmem_S := fun {e : Fin n × Fin n} ↦
        psiNearDec_case23_mem_iff hn hS_nc (Finset.mem_insert_self _ _) (le_of_eq hiu_eq)
          (Or.inl ⟨hno_u_S, hiu_eq⟩) (e := e)
      refine ⟨S, Finset.mem_coe.mpr
        (by rw [validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings]; exact hS_nc), ?_⟩
      ext e; rw [hmem_S]
      refine ⟨?_, fun heT ↦ ?_⟩
      · rintro (⟨heS, hlt⟩ | ⟨a, b, ha, hb, hab, _⟩ | rfl | rfl)
        · exact ((hI₂_mem e).mp ((Finset.mem_insert.mp heS).resolve_left fun heq ↦ by
            rw [heq] at hlt; have : n - 1 < i.1 := hlt; omega)).1
        · exact absurd (hiu_eq ▸ lt_trans ha
            (lt_trans ((isNonCrossingMatching_iff.mp hS_nc).1 _ hab) hb)) (lt_irrefl _)
        · exact hiv
        · exact hiw
      · by_cases hew : e.2 = w
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (hT1.eq_of_mem heT (hew ▸ hiw)) hew)))
        · by_cases hev : e.2 = v
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (hT1.eq_of_mem heT (hev ▸ hiv)) hev)))
          · have := e.2.2; have : e.2.1 ≠ n - 1 := fun h ↦ hew (Fin.ext (by dsimp [w]; omega))
            have : e.2.1 ≠ n - 2 := fun h ↦ hev (Fin.ext (by dsimp [v]; omega))
            have hiu_v : i.1 = n - 3 := congrArg Fin.val hiu_eq
            have he2_lt_i : e.2 < i := lt_of_le_of_ne (Fin.le_def.mpr (by omega))
              fun heq ↦ hno_end_i e.1 (heq ▸ heT)
            exact Or.inl ⟨Finset.mem_insert_of_mem ((hI₂_mem e).mpr ⟨heT, he2_lt_i⟩), he2_lt_i⟩
    · have hi_lt : i.1 < n - 3 := hi_lt_u
      let c_i1 : ℕ := n - 2 - i.1
      have hno_end_i1 : ∀ a : Fin n, (a, ⟨i.1 + 1, by omega⟩) ∉ T := fun a ha ↦ by
        have : i.1 ≤ a.1 := hno_cross a ⟨i.1 + 1, by omega⟩ ha (Fin.le_def.mpr (by dsimp; omega))
        have : a.1 < i.1 + 1 := hT1.lt_of_mem ha
        exact hno_iu_le ⟨i.1 + 1, by omega⟩ (Fin.le_def.mpr (by dsimp [u]; omega))
          ((show a = i from Fin.ext (by omega)) ▸ ha)
      have hpi1_car : π' ⟨i.1 + 1, by omega⟩ = ⟨c_i1, by omega⟩ :=
        Fin.ext ((splitLeftTwoPerm_apply_of_lt (by omega) (by dsimp; omega)).trans
          (by dsimp [c_i1]; omega))
      obtain ⟨spots_ci1, hsp_ci1⟩ := Option.isSome_iff_exists.mp
        (isSome_mvpParkPrefix_of_isParkingFunction hpPF c_i1 (by omega))
      have hstep_ci1 :
          Combinatorics.mvpParkStep spots_ci1 ⟨c_i1, by omega⟩ ⟨i.1 + 1, by omega⟩ =
            some spots_ci := by
        have hsp_ci' := hsp_ci
        rw [← mvpParkPrefix_congr_sp (hk₁ := by omega)
            (by dsimp [c_i, c_i1]; omega : c_i1 + 1 = c_i),
          Combinatorics.mvpParkPrefix_succ, hsp_ci1, Option.bind_some,
          show p ⟨c_i1, by omega⟩ = ⟨i.1 + 1, by omega⟩ by
            rw [← hpi1_car]; exact subToPF_apply_of_not_mem hno_end_i1] at hsp_ci'
        exact hsp_ci'
      have hci_v : spots_ci v = some 0 := by
        rw [hci_mid v (Fin.lt_def.mpr (by dsimp [v]; omega)) le_rfl, hv0]; rfl
      obtain ⟨hci1_i1, hci1_v, hci1_stay⟩ := mvpParkPrefix_bump_spot_and_stay
        (by dsimp [c_i1]; omega) hsp2 hsp₂_i1 hsp_ci1
        ((mvpParkPrefix_congr_sp (hk₁ := by dsimp [c_i1]; omega)
          (by dsimp [c_i, c_i1]; omega)).trans hsp_ci) hstep_ci1 hci_v
        (by simp [c_i1]; omega) (Fin.lt_def.mpr (by dsimp [v]; omega)) fun s _ hs_occ hsv ↦ by
        by_contra hnot
        have : n - 2 ≤ s.1 := le_of_not_gt hnot
        have : s.1 ≠ n - 2 := fun h ↦ hsv (Fin.ext (by dsimp [v]; omega)); have := s.2
        exact hs_occ ((Fin.ext (by dsimp [w]; omega) : s = w) ▸ hci_w)
      have hci1_w : spots_ci1 w = none := by
        rw [hci1_stay w (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [w]; omega)))
          (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp [v, w]; omega))), hci_w]
      have hci1_mid : ∀ s : Fin n, i.1 + 2 ≤ s.1 → s.1 ≤ n - 3 → spots_ci1 s = some (π' s) :=
        fun s hs1 hs2 ↦ by
          rw [hci1_stay s (Fin.ne_of_gt (Fin.lt_def.mpr (by dsimp; omega)))
            (Fin.ne_of_lt (Fin.lt_def.mpr (by dsimp [v]; omega))),
            hci_mid s (Fin.lt_def.mpr (by omega)) (Fin.le_def.mpr (by dsimp [v]; omega))]
      have hno_i1_le : ∀ b : Fin n, b ≤ u → (⟨i.1 + 1, by omega⟩, b) ∉ T :=
        hno_le (by omega) hsp_ci1 hci1_i1 (by dsimp [c_i1]; omega)
          (by dsimp [c_i1]; omega) hsp₂_i1
      have hno_cross₁ : ∀ (a : Fin n) (y : Fin (n - 4 - i.1)),
          (a, ⟨i.1 + 2 + y.1, by omega⟩) ∈ T → i.1 + 2 ≤ a.1 := fun a y ha ↦ by
        have hyu : (⟨i.1 + 2 + y.1, by omega⟩ : Fin n) ≤ u :=
          Fin.le_def.mpr (by dsimp [u]; have := y.2; omega)
        have : i.1 ≤ a.1 := hno_cross a _ ha (Fin.le_def.mpr (by dsimp; omega))
        have : a.1 ≠ i.1 := fun h ↦ hno_iu_le _ hyu ((show a = i from Fin.ext h) ▸ ha)
        have : a.1 ≠ i.1 + 1 := fun h ↦
          hno_i1_le _ hyu ((show a = ⟨i.1 + 1, by omega⟩ from Fin.ext h) ▸ ha)
        omega
      let k_i : ℕ := n - 4 - i.1
      let emb₁' : Fin k_i → Fin n := fun y ↦ ⟨i.1 + 2 + y.1, by omega⟩
      let Δ₁ : Finset (Fin k_i × Fin k_i) :=
        Finset.univ.filter fun e ↦ (emb₁' e.1, emb₁' e.2) ∈ T
      have hΔ₁_nc : IsNonCrossingMatching Δ₁ :=
        extract_decPerm_block hn (k₀ := 2) (s₀ := i.1 + 2) (m := k_i)
          (by dsimp [k_i]; omega) (by dsimp [k_i]; omega) (by dsimp [k_i]; omega)
          hT1 hno_cross₁ hsp2
          ((mvpParkPrefix_congr_sp (by dsimp [k_i, c_i1]; omega)).trans hsp_ci1)
          (fun y ↦ hspots₂_ge _ (by dsimp; omega))
          (fun y ↦ hci1_mid (emb₁' y) (by dsimp [emb₁']; omega)
            (by dsimp [emb₁']; have := y.2; omega))
          (fun k' hk' sp hsp t ht ↦ by
            have := t.2; dsimp [k_i] at ht
            have ht_vw : t = v ∨ t = w := (by omega : t.1 = n - 2 ∨ t.1 = n - 1).elim
              (fun h ↦ Or.inl (Fin.ext h)) (fun h ↦ Or.inr (Fin.ext h))
            by_contra hne
            exact (mvpParkPrefix_occupied_mono hsp (hspots₂_ge t (by omega) ▸ hne)
              (by dsimp [c_i1, k_i]; omega) hsp_ci1) (ht_vw.elim (· ▸ hci1_v) (· ▸ hci1_w)))
      let emb₁ : Fin k_i → Fin n := fun y ↦ ⟨i.1 + 1 + y.1, by omega⟩
      let I₁ := Δ₁.image (Prod.map emb₁ emb₁)
      have hI₁_nc : IsNonCrossingMatching I₁ :=
        isNonCrossingMatching_image_sp (fun _ _ h ↦ Nat.add_lt_add_left h _) hΔ₁_nc
      have hI₁_rng : ∀ e ∈ I₁, i < e.1 ∧ e.2 < u := fun e he ↦ by
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp he
        exact ⟨Fin.lt_def.mpr (by dsimp [emb₁]; omega),
          Fin.lt_def.mpr (by dsimp [emb₁, u, k_i]; have := a.2.2; omega)⟩
      let S := insert (v, w) (insert (i, u) (I₂ ∪ I₁))
      have hS_nc : IsNonCrossingMatching S := by
        have hU := isNonCrossingMatching_union_split hI₂_nc hI₁_nc fun e₁ h1 e₂ h2 ↦
          lt_trans ((hI₂_mem e₁).mp h1).2 (hI₁_rng e₂ h2).1
        have hE := isNonCrossingMatching_insert_enclosing hU (i := i) (u := u) hi_lt_u
          fun e he ↦ (Finset.mem_union.mp he).elim (fun h ↦ Or.inl ((hI₂_mem e).mp h).2)
            (fun h ↦ Or.inr (hI₁_rng e h))
        exact isNonCrossingMatching_insert_enclosing hE (Fin.lt_def.mpr (by dsimp [v, w]; omega))
          fun e he ↦ Or.inl <| (Finset.mem_insert.mp he).elim
            (· ▸ Fin.lt_def.mpr (by dsimp [u, v]; omega))
            (fun heU ↦ (Finset.mem_union.mp heU).elim
              (fun h ↦ Fin.lt_def.mpr (by have := ((hI₂_mem e).mp h).2; dsimp [v]; omega))
              (fun h ↦ lt_trans (hI₁_rng e h).2 (Fin.lt_def.mpr (by dsimp [u, v]; omega))))
      have hmem_S := fun {e : Fin n × Fin n} ↦
        psiNearDec_case23_mem_iff hn hS_nc (Finset.mem_insert_self _ _)
          (Fin.le_def.mpr (by dsimp [u]; omega))
          (Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))) (e := e)
      refine ⟨S, Finset.mem_coe.mpr
        (by rw [validOneSubgraphs_decPerm_eq, mem_nonCrossingMatchings]; exact hS_nc), ?_⟩
      ext e; rw [hmem_S]
      refine ⟨?_, fun heT ↦ ?_⟩
      · rintro (⟨heS, hlt⟩ | ⟨a, b, ha, hb, hab, _⟩ | rfl | rfl)
        · rcases Finset.mem_insert.mp heS with rfl | he1'
          · have : n - 1 < i.1 := hlt; omega
          · rcases Finset.mem_insert.mp he1' with rfl | heU
            · exact absurd (lt_trans (Fin.lt_def.mpr (by dsimp [u]; omega)) hlt) (lt_irrefl _)
            · rcases Finset.mem_union.mp heU with h | h
              · exact ((hI₂_mem e).mp h).1
              · exact absurd (lt_trans (hI₁_rng e h).1
                  (lt_trans ((isNonCrossingMatching_iff.mp hI₁_nc).1 e h) hlt)) (lt_irrefl _)
        · have hab_I1 : (a, b) ∈ I₁ := by
            rcases Finset.mem_insert.mp hab with hvw' | h1'
            · have h2'' := congrArg Fin.val (congrArg Prod.snd hvw')
              dsimp [w] at h2''; have : b.1 < n - 3 := hb; omega
            · rcases Finset.mem_insert.mp h1' with hiu' | hU
              · exact absurd (congrArg Fin.val (congrArg Prod.snd hiu')) (ne_of_lt hb)
              · rcases Finset.mem_union.mp hU with h | h
                · exact absurd (lt_trans ha (lt_trans ((isNonCrossingMatching_iff.mp hI₂_nc).1
                    _ h) ((hI₂_mem _).mp h).2)) (lt_irrefl _)
                · exact h
          obtain ⟨e₀, he₀, he₀_eq⟩ := Finset.mem_image.mp hab_I1
          have h1' := congrArg Fin.val (congrArg Prod.fst he₀_eq)
          have h2' := congrArg Fin.val (congrArg Prod.snd he₀_eq); dsimp [emb₁] at h1' h2'
          exact (Prod.ext (Fin.ext (by dsimp [emb₁']; omega))
            (Fin.ext (by dsimp [emb₁']; omega)) : e = (emb₁' e₀.1, emb₁' e₀.2)) ▸
            (Finset.mem_filter.mp he₀).2
        · exact hiv
        · exact hiw
      · by_cases hew : e.2 = w
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (hT1.eq_of_mem heT (hew ▸ hiw)) hew)))
        · by_cases hev : e.2 = v
          · exact Or.inr (Or.inr (Or.inl (Prod.ext (hT1.eq_of_mem heT (hev ▸ hiv)) hev)))
          · have := e.2.2; have : e.2.1 ≠ n - 1 := fun h ↦ hew (Fin.ext (by dsimp [w]; omega))
            have : e.2.1 ≠ n - 2 := fun h ↦ hev (Fin.ext (by dsimp [v]; omega))
            by_cases he2_i : e.2 < i
            · exact Or.inl ⟨Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
                (Finset.mem_union_left _ ((hI₂_mem e).mpr ⟨heT, he2_i⟩))), he2_i⟩
            · have : ¬ e.2.1 < i.1 := he2_i
              have : e.2.1 ≠ i.1 := fun h ↦ hno_end_i e.1 ((show e.2 = i from Fin.ext h) ▸ heT)
              have : e.2.1 ≠ i.1 + 1 := fun h ↦
                hno_end_i1 e.1 ((show e.2 = ⟨i.1 + 1, by omega⟩ from Fin.ext h) ▸ heT)
              let b₀ : Fin k_i := ⟨e.2.1 - (i.1 + 2), by dsimp [k_i]; omega⟩
              have hb₀_eq : emb₁' b₀ = e.2 := Fin.ext (by dsimp [emb₁', b₀]; omega)
              have he1_ge : i.1 + 2 ≤ e.1.1 := hno_cross₁ e.1 b₀
                (by change (e.1, emb₁' b₀) ∈ T; rw [hb₀_eq]; exact heT)
              have he1_lt : e.1.1 < e.2.1 := hT1.lt_of_mem heT
              let a₀ : Fin k_i := ⟨e.1.1 - (i.1 + 2), by dsimp [k_i]; omega⟩
              have ha₀_eq : emb₁' a₀ = e.1 := Fin.ext (by dsimp [emb₁', a₀]; omega)
              have hab_Δ1 : (a₀, b₀) ∈ Δ₁ := Finset.mem_filter.mpr ⟨Finset.mem_univ _,
                by change (emb₁' a₀, emb₁' b₀) ∈ T; rw [ha₀_eq, hb₀_eq]; exact heT⟩
              exact Or.inr (Or.inl ⟨emb₁ a₀, emb₁ b₀, Fin.lt_def.mpr (by dsimp [emb₁]; omega),
                Fin.lt_def.mpr (by dsimp [emb₁, u, k_i]; have := b₀.2; omega),
                Finset.mem_insert_of_mem (Finset.mem_insert_of_mem (Finset.mem_union_right _
                  (Finset.mem_image.mpr ⟨(a₀, b₀), hab_Δ1, rfl⟩))),
                by dsimp [emb₁, a₀]; omega, by dsimp [emb₁, b₀]; omega⟩)
  · have hT1_dec : IsOneSubgraph (Combinatorics.decPerm n) T :=
      isOneSubgraph_iff.mpr ⟨fun e he ↦ mem_invSet_decPerm.mpr
        ((invSet_splitLeftTwoPerm (by omega)).mp (hT1.subset_invSet he)).1,
        (isOneSubgraph_iff.mp hT1).2⟩
    have hp_dec : subToPF (Combinatorics.decPerm n) T = p ∘ Equiv.swap (0 : Fin n) 1 := by
      funext c; change subToPF (Combinatorics.decPerm n) T c = subToPF π' T (Equiv.swap 0 1 c)
      rw [subToPF_splitLeftTwoPerm_eq n hn T, Function.comp_apply, Equiv.swap_apply_self]
    have hT_dec : T ∈ validOneSubgraphs (Combinatorics.decPerm n) := by
      rw [mem_validOneSubgraphs, isValidOneSubgraph_iff]
      refine ⟨hT1_dec, ?_⟩
      rw [hp_dec, Combinatorics.mvpOutcome?_comp_swap_of_injective_le (Fin.zero_le 1)
          (injective_le_one_of_ne hn hp01),
        show Combinatorics.mvpOutcome? p = some π' from hT_val.mvpOutcome?, Option.map_some]
      congr 1; dsimp only [π']
      rw [splitLeftTwoPerm_eq_swap_mul_decPerm n hn, ← mul_assoc, Equiv.swap_mul_self, one_mul]
    exact ⟨T, Finset.mem_coe.mpr hT_dec, psiNearDec_of_not_mem hn hvw_not⟩

/-- The bijection `Ψ : validOneSubgraphs (Combinatorics.decPerm n) ≃ validOneSubgraphs
(splitLeftTwoPerm n _)` for `n ≥ 3`. -/
noncomputable def psiNearDecEquiv (n : ℕ) (hn : 3 ≤ n) :
    validOneSubgraphs (Combinatorics.decPerm n) ≃
      validOneSubgraphs (splitLeftTwoPerm n (by omega)) :=
  Equiv.ofBijective
    (fun S ↦ ⟨psiNearDec hn S.1, psiNearDec_mem_validOneSubgraphs hn S.2⟩)
    ⟨fun S₁ S₂ h ↦ Subtype.ext (psiNearDec_injOn hn S₁.2 S₂.2 (congrArg Subtype.val h)),
     fun T ↦ by
       obtain ⟨S, hS, hST⟩ := psiNearDec_surjOn hn T.2
       exact ⟨⟨S, hS⟩, Subtype.ext hST⟩⟩

/-- Definitional application lemma for `psiNearDecEquiv`. -/
@[simp]
theorem psiNearDecEquiv_apply (n : ℕ) (hn : 3 ≤ n)
    (S : validOneSubgraphs (Combinatorics.decPerm n)) :
    (psiNearDecEquiv n hn S).1 = psiNearDec hn S.1 := by
  rfl

/-- Theorem 6.3, part 1: for all `n ≥ 3`, the MVP fibre of
`splitLeftTwoPerm n _` has the same cardinality as that of `Combinatorics.decPerm n`. -/
theorem card_mvpFibre_splitLeftTwoPerm (n : ℕ) (hn : 3 ≤ n) :
    (Combinatorics.mvpFibre (splitLeftTwoPerm n (by omega))).card =
      (Combinatorics.mvpFibre (Combinatorics.decPerm n)).card := by
  rw [card_mvpFibre_eq_card_validOneSubgraphs, card_mvpFibre_eq_card_validOneSubgraphs,
    ← Fintype.card_coe (validOneSubgraphs (splitLeftTwoPerm n (by omega))),
    ← Fintype.card_coe (validOneSubgraphs (Combinatorics.decPerm n))]
  exact (Fintype.card_congr (psiNearDecEquiv n hn)).symm

/-- Theorem 6.3, part 2: for all `n ≥ 3`, the MVP fibre of
`splitLeftTwoPerm n _` is enumerated by the `n`-th Motzkin number `Nat.motzkin n`. -/
theorem card_mvpFibre_splitLeftTwoPerm_eq_motzkin (n : ℕ) (hn : 3 ≤ n) :
    (Combinatorics.mvpFibre (splitLeftTwoPerm n (by omega))).card = Nat.motzkin n := by
  rw [card_mvpFibre_splitLeftTwoPerm n hn, card_mvpFibre_decPerm]

end Papers.arxiv_2309_11788
