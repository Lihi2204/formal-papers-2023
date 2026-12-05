module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ervin Győri, Binlong Li, Nika Salia, Casey
   Tompkins, Kitti Varga, Manran Zhu, "On graphs without cycles of length 0 modulo 4",
   arXiv:2312.09999 (v1), https://arxiv.org/abs/2312.09999v1, DOI:
   https://doi.org/10.1016/j.jctb.2025.07.008. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.CycleArcs
public import Papers.arxiv_2312_09999.GoodCutCycle
public import Papers.arxiv_2312_09999.GoodCutOneComp
public import Papers.arxiv_2312_09999.GoodCutChords
public import Papers.arxiv_2312_09999.GoodCutOneNeighbor

import Papers.arxiv_2312_09999.Bridges
import Papers.arxiv_2312_09999.GoodCutHelpers

/-!
# Claim 5 Subclaim 5.5 and Cycle Dihedral Symmetry Helpers

Formalizes Subclaim 5.5 from Section 3 of Győri–Li–Salia–Tompkins–Varga–Zhu
(`arXiv:2312.09999v1`), proving that the $B_1$-maximal even cycle $C$ in $G_1$ has length
$|C| = 6$, together with even-cycle hitting-set and dihedral rotation/reversal symmetry lemmas
shared with Subclaim 5.6 and Claim 5.

## Main declarations

* `hitting_set_even_cycle`: if $S \subseteq V(L)$ hits every edge of an even cycle $L$, then either
  $|L|/2 < |S|$ or $|S| = |L|/2$ and $S \in \{X, Y\}$.
* `cyclePart_rotate_even`, `cyclePart_rotate_one`, `cyclePart_reverse`, `transport_cycle_comp`:
  action of cyclic rotations and list reversal on `cyclePartX`, `cyclePartY`, `compVerts`, and
  `compNeighbors`.
* `clCycle6`: **Subclaim 5.5** — $|C| = 6$.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 477–483.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Combinatorial Cycle-Hitting and Dihedral Symmetry Helpers -/

section CycleDihedralHelpers

/-- If $L$ has even length $2 m$ and $S \subseteq V(L)$ hits every edge of $L$, then either
$m < |S|$, or $|S| = m$ and $S = \mathrm{cyclePartX}(L)$ or $S = \mathrm{cyclePartY}(L)$. -/
lemma hitting_set_even_cycle {V : Type*} {G : SimpleGraph V} {L : List V}
    (hL : IsCycleList G L) (hLeven : Even L.length) {S : Set V}
    (hSC : S ⊆ {v : V | v ∈ L})
    (hhit : ∀ (i : ℕ) (hi : i < L.length),
      L[i]'hi ∈ S ∨ L[(i + 1) % L.length]'(Nat.mod_lt _ hL.pos_length) ∈ S) :
    L.length / 2 < S.ncard ∨
      (S.ncard = L.length / 2 ∧ (S = cyclePartX L ∨ S = cyclePartY L)) := by
  classical
  obtain ⟨m, hm⟩ := hLeven
  have hm_len : L.length = 2 * m := by omega
  have hm_div : L.length / 2 = m := by omega
  have hm_pos : 0 < m := by have := hL.1; omega
  let idxS : Finset (Fin L.length) := Finset.univ.filter fun i ↦ L[i.1]'i.2 ∈ S
  have hcard_S : S.ncard = idxS.card := by
    have himg : S = (fun i : Fin L.length ↦ L[i.1]'i.2) '' (idxS : Set (Fin L.length)) := by
      ext v; simp only [idxS, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_image,
        Set.mem_ofPred_eq]
      refine ⟨fun hv ↦ ?_, fun ⟨_, hi, heq⟩ ↦ heq ▸ hi⟩
      obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hSC hv)
      exact ⟨⟨k, hk⟩, hv, rfl⟩
    rw [himg, Set.ncard_image_of_injective _ (fun i j hij ↦ Fin.ext (hL.getElem_inj i.2 j.2 hij)),
      Set.ncard_coe_finset]
  let pairF (r : Fin m) : Finset (Fin L.length) :=
    {⟨2 * r.1, by omega⟩, ⟨2 * r.1 + 1, by omega⟩}
  have hdisj_p : Pairwise fun r₁ r₂ : Fin m ↦ Disjoint (pairF r₁) (pairF r₂) := by
    intro r₁ r₂ hne
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ hne (Fin.ext ?_)
    simp only [pairF, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff] at hx1 hx2
    omega
  have hge1 : ∀ r : Fin m, 1 ≤ (idxS ∩ pairF r).card := fun r ↦ by
    have h := hhit (2 * r.1) (by omega)
    have hmod : (2 * r.1 + 1) % L.length = 2 * r.1 + 1 := Nat.mod_eq_of_lt (by omega)
    simp only [hmod] at h
    rcases h with h0 | h1
    · exact Finset.card_pos.mpr ⟨⟨2 * r.1, by omega⟩,
        Finset.mem_inter.mpr ⟨by simp [idxS, h0], by simp [pairF]⟩⟩
    · exact Finset.card_pos.mpr ⟨⟨2 * r.1 + 1, by omega⟩,
        Finset.mem_inter.mpr ⟨by simp [idxS, h1], by simp [pairF]⟩⟩
  have hbi : (Finset.univ : Finset (Fin m)).biUnion pairF = Finset.univ := by
    ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, pairF,
      Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
    have hx_lt : x.1 / 2 < m := Nat.div_lt_of_lt_mul (by have := x.2; omega)
    exact ⟨⟨x.1 / 2, hx_lt⟩, by dsimp only; omega⟩
  have hsum : idxS.card = ∑ r : Fin m, (idxS ∩ pairF r).card := by
    have h1 : idxS = (Finset.univ : Finset (Fin m)).biUnion (fun r ↦ idxS ∩ pairF r) := by
      ext x; simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_inter]
      refine ⟨fun hx ↦ ?_, fun ⟨_, hx, _⟩ ↦ hx⟩
      obtain ⟨r, _, hr⟩ := Finset.mem_biUnion.mp (hbi ▸ Finset.mem_univ x)
      exact ⟨r, hx, hr⟩
    conv_lhs => rw [h1]
    exact Finset.card_biUnion fun r₁ _ r₂ _ hne ↦
      (hdisj_p hne).mono Finset.inter_subset_right Finset.inter_subset_right
  have hm_le : m ≤ idxS.card := by
    calc m = ∑ _r : Fin m, 1 := by simp
      _ ≤ ∑ r : Fin m, (idxS ∩ pairF r).card := Finset.sum_le_sum fun r _ ↦ hge1 r
      _ = idxS.card := hsum.symm
  rw [hm_div, hcard_S]
  by_cases hgt : m < idxS.card
  · exact Or.inl hgt
  · refine Or.inr ⟨by omega, ?_⟩
    have heq1 : ∀ r : Fin m, (idxS ∩ pairF r).card = 1 := by
      by_contra hnot; push Not at hnot; obtain ⟨r₀, hr₀⟩ := hnot
      have hr₀_gt : 1 < (idxS ∩ pairF r₀).card := by have := hge1 r₀; omega
      have hlt_sum : ∑ _r : Fin m, 1 < ∑ r : Fin m, (idxS ∩ pairF r).card :=
        Finset.sum_lt_sum (fun r _ ↦ hge1 r) ⟨r₀, Finset.mem_univ r₀, hr₀_gt⟩
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one]
        at hlt_sum
      omega
    have hno_both : ∀ r : Fin m,
        ¬ (L[2 * r.1]'(by omega) ∈ S ∧ L[2 * r.1 + 1]'(by omega) ∈ S) := by
      rintro r ⟨h0, h1⟩
      have hne_f : (⟨2 * r.1, by omega⟩ : Fin L.length) ≠ ⟨2 * r.1 + 1, by omega⟩ := by
        simp [Fin.ext_iff]
      have hsub : ({⟨2 * r.1, by omega⟩, ⟨2 * r.1 + 1, by omega⟩} : Finset (Fin L.length)) ⊆
          idxS ∩ pairF r := by
        rintro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h0⟩, by simp [pairF]⟩
        · exact Finset.mem_inter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, h1⟩, by simp [pairF]⟩
      have hc2 := Finset.card_le_card hsub
      rw [Finset.card_pair hne_f, heq1 r] at hc2; omega
    have hprop_even : ∀ r : ℕ, (hr : r < m) → L[0]'hL.pos_length ∈ S →
        L[2 * r]'(by omega) ∈ S := by
      intro r hr h0
      induction r with
      | zero => simpa using h0
      | succ k ih =>
        have hk : k < m := by omega
        have h2k : L[2 * k]'(by omega) ∈ S := ih hk
        have hn2k1 : L[2 * k + 1]'(by omega) ∉ S := fun h1 ↦ hno_both ⟨k, hk⟩ ⟨h2k, h1⟩
        have hstep := hhit (2 * k + 1) (by omega)
        have hmod : (2 * k + 1 + 1) % L.length = 2 * (k + 1) := Nat.mod_eq_of_lt (by omega)
        simp only [hmod] at hstep
        exact hstep.resolve_left hn2k1
    by_cases h0S : L[0]'hL.pos_length ∈ S
    · left; ext v; constructor
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hSC hv)
        rcases Nat.even_or_odd k with hek | hok
        · exact ⟨k, hk, rfl, hek⟩
        · obtain ⟨r, rfl⟩ := hok
          have hr : r < m := by omega
          exact (hno_both ⟨r, hr⟩ ⟨hprop_even r hr h0S, hv⟩).elim
      · rintro ⟨k, hk, rfl, hek⟩
        obtain ⟨r, hr_eq⟩ := hek
        have h2r : k = 2 * r := by omega
        subst h2r
        exact hprop_even r (by omega) h0S
    · right
      have hprop_odd : ∀ r : ℕ, (hr : r < m) → L[2 * r + 1]'(by omega) ∈ S := by
        intro r hr
        by_contra hnot_r
        have hstep_r := hhit (2 * r) (by omega)
        have hmod_r : (2 * r + 1) % L.length = 2 * r + 1 := Nat.mod_eq_of_lt (by omega)
        simp only [hmod_r] at hstep_r
        have h2r : L[2 * r]'(by omega) ∈ S := hstep_r.resolve_right hnot_r
        have hup : ∀ d : ℕ, (hd : r + d < m) → L[2 * (r + d)]'(by omega) ∈ S := by
          intro d hd
          induction d with
          | zero => simpa using h2r
          | succ j ih =>
            have hj : r + j < m := by omega
            have h2rj := ih hj
            have hnrj1 : L[2 * (r + j) + 1]'(by omega) ∉ S :=
              fun h1 ↦ hno_both ⟨r + j, hj⟩ ⟨h2rj, h1⟩
            have hst := hhit (2 * (r + j) + 1) (by omega)
            have hm' : (2 * (r + j) + 1 + 1) % L.length = 2 * (r + (j + 1)) := by
              rw [Nat.mod_eq_of_lt (by omega)]; omega
            simp only [hm'] at hst
            exact hst.resolve_left hnrj1
        have hlast_even : L[2 * (m - 1)]'(by omega) ∈ S := by
          have heq_m : r + (m - 1 - r) = m - 1 := by omega
          simpa [heq_m] using hup (m - 1 - r) (by omega)
        have hn_last_odd : L[2 * (m - 1) + 1]'(by omega) ∉ S :=
          fun h1 ↦ hno_both ⟨m - 1, by omega⟩ ⟨hlast_even, h1⟩
        have hwrap := hhit (2 * (m - 1) + 1) (by omega)
        have hm_wrap : (2 * (m - 1) + 1 + 1) % L.length = 0 := by
          have : 2 * (m - 1) + 1 + 1 = L.length := by omega
          rw [this, Nat.mod_self]
        simp only [hm_wrap] at hwrap
        exact h0S (hwrap.resolve_left hn_last_odd)
      ext v; constructor
      · intro hv
        obtain ⟨k, hk, rfl⟩ := List.mem_iff_getElem.mp (hSC hv)
        rcases Nat.even_or_odd k with hek | hok
        · obtain ⟨r, hr_eq⟩ := hek
          have h2r : k = 2 * r := by omega
          subst h2r
          have hr : r < m := by omega
          exact (hno_both ⟨r, hr⟩ ⟨hv, hprop_odd r hr⟩).elim
        · exact ⟨k, hk, rfl, hok⟩
      · rintro ⟨k, hk, rfl, hok⟩
        obtain ⟨r, rfl⟩ := hok
        exact hprop_odd r (by omega)

/-- Rotating an even cycle list $C$ by an even offset preserves both `cyclePartX` and
`cyclePartY`. -/
lemma cyclePart_rotate_even {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length) {k : ℕ} (hk : Even k) :
    cyclePartX (C.rotate k) = cyclePartX C ∧ cyclePartY (C.rotate k) = cyclePartY C := by
  have hpos := hC.pos_length
  have hmod_par : ∀ i : ℕ, Even ((i + k) % C.length) ↔ Even i := fun i ↦ by
    have hL2 : C.length % 2 = 0 := Nat.even_iff.mp hCeven
    have hk2 : k % 2 = 0 := Nat.even_iff.mp hk
    have hm2 : ((i + k) % C.length) % 2 = (i + k) % 2 := Nat.mod_mod_of_dvd _ (by omega)
    rw [Nat.even_iff, Nat.even_iff, hm2]; omega
  have hmod_odd : ∀ i : ℕ, Odd ((i + k) % C.length) ↔ Odd i := fun i ↦ by
    rw [← Nat.not_even_iff_odd, ← Nat.not_even_iff_odd, hmod_par]
  constructor
  · ext v; simp only [mem_cyclePartX_iff, List.length_rotate, List.getElem_rotate]
    constructor
    · rintro ⟨i, hi, rfl, hei⟩
      exact ⟨(i + k) % C.length, Nat.mod_lt _ hpos, rfl, (hmod_par i).mpr hei⟩
    · rintro ⟨j, hj, rfl, hej⟩
      set r := k % C.length; have hr : r < C.length := Nat.mod_lt _ hpos
      set i := (j + C.length - r) % C.length; have hi : i < C.length := Nat.mod_lt _ hpos
      have hik : (i + k) % C.length = j := by
        calc (i + k) % C.length = (i + r) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = j := by simpa [i, Nat.add_comm] using add_cyclicDist_mod hr hj
      exact ⟨i, hi, by simp [hik], (hmod_par i).mp (hik ▸ hej)⟩
  · ext v; simp only [mem_cyclePartY_iff, List.length_rotate, List.getElem_rotate]
    constructor
    · rintro ⟨i, hi, rfl, hoi⟩
      exact ⟨(i + k) % C.length, Nat.mod_lt _ hpos, rfl, (hmod_odd i).mpr hoi⟩
    · rintro ⟨j, hj, rfl, hoj⟩
      set r := k % C.length; have hr : r < C.length := Nat.mod_lt _ hpos
      set i := (j + C.length - r) % C.length; have hi : i < C.length := Nat.mod_lt _ hpos
      have hik : (i + k) % C.length = j := by
        calc (i + k) % C.length = (i + r) % C.length := by
              rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
          _ = j := by simpa [i, Nat.add_comm] using add_cyclicDist_mod hr hj
      exact ⟨i, hi, by simp [hik], (hmod_odd i).mp (hik ▸ hoj)⟩

/-- Rotating an even cycle list $C$ by $1$ swaps `cyclePartX` and `cyclePartY`. -/
lemma cyclePart_rotate_one {V : Type*} {G : SimpleGraph V} {C : List V}
    (hC : IsCycleList G C) (hCeven : Even C.length) :
    cyclePartX (C.rotate 1) = cyclePartY C ∧ cyclePartY (C.rotate 1) = cyclePartX C := by
  have hpos := hC.pos_length
  have hL2 : C.length % 2 = 0 := Nat.even_iff.mp hCeven
  have h1 : ∀ i : ℕ, Odd ((i + 1) % C.length) ↔ Even i := fun i ↦ by
    have hm2 : ((i + 1) % C.length) % 2 = (i + 1) % 2 := Nat.mod_mod_of_dvd _ (by omega)
    rw [Nat.odd_iff, Nat.even_iff, hm2]; omega
  have h2 : ∀ i : ℕ, Even ((i + 1) % C.length) ↔ Odd i := fun i ↦ by
    have hm2 : ((i + 1) % C.length) % 2 = (i + 1) % 2 := Nat.mod_mod_of_dvd _ (by omega)
    rw [Nat.even_iff, Nat.odd_iff, hm2]; omega
  constructor
  · ext v; simp only [mem_cyclePartX_iff, mem_cyclePartY_iff, List.length_rotate,
      List.getElem_rotate]
    constructor
    · rintro ⟨i, hi, rfl, hei⟩
      exact ⟨(i + 1) % C.length, Nat.mod_lt _ hpos, rfl, (h1 i).mpr hei⟩
    · rintro ⟨j, hj, rfl, hoj⟩
      have h1lt : 1 < C.length := by have := hC.1; omega
      set i := (j + C.length - 1) % C.length; have hi : i < C.length := Nat.mod_lt _ hpos
      have hik : (i + 1) % C.length = j := by
        simpa [i, Nat.add_comm] using add_cyclicDist_mod h1lt hj
      exact ⟨i, hi, by simp [hik], (h1 i).mp (hik ▸ hoj)⟩
  · ext v; simp only [mem_cyclePartY_iff, mem_cyclePartX_iff, List.length_rotate,
      List.getElem_rotate]
    constructor
    · rintro ⟨i, hi, rfl, hoi⟩
      exact ⟨(i + 1) % C.length, Nat.mod_lt _ hpos, rfl, (h2 i).mpr hoi⟩
    · rintro ⟨j, hj, rfl, hej⟩
      have h1lt : 1 < C.length := by have := hC.1; omega
      set i := (j + C.length - 1) % C.length; have hi : i < C.length := Nat.mod_lt _ hpos
      have hik : (i + 1) % C.length = j := by
        simpa [i, Nat.add_comm] using add_cyclicDist_mod h1lt hj
      exact ⟨i, hi, by simp [hik], (h2 i).mp (hik ▸ hej)⟩

/-- Reversing an even cycle list swaps `cyclePartX` and `cyclePartY`, so `C.reverse.rotate 1`
preserves both `cyclePartX` and `cyclePartY`. -/
lemma cyclePart_reverse {V : Type*} {C : List V} (hCeven : Even C.length) :
    cyclePartX C.reverse = cyclePartY C ∧ cyclePartY C.reverse = cyclePartX C := by
  have h1 : ∀ i < C.length, Odd (C.length - 1 - i) ↔ Even i := fun i hi ↦ by
    obtain ⟨m, hm⟩ := hCeven; rw [Nat.odd_iff, Nat.even_iff]; omega
  have h2 : ∀ i < C.length, Even (C.length - 1 - i) ↔ Odd i := fun i hi ↦ by
    obtain ⟨m, hm⟩ := hCeven; rw [Nat.even_iff, Nat.odd_iff]; omega
  constructor
  · ext v; simp only [mem_cyclePartX_iff, mem_cyclePartY_iff, List.length_reverse,
      List.getElem_reverse]
    exact ⟨fun ⟨i, hi, heq, hei⟩ ↦ ⟨C.length - 1 - i, by omega, heq, (h1 i hi).mpr hei⟩,
      fun ⟨j, hj, heq, hoj⟩ ↦ ⟨C.length - 1 - j, by omega,
        by simpa [Nat.sub_sub_self (by omega : j ≤ C.length - 1)] using heq,
        (h1 (C.length - 1 - j) (by omega)).mp (by
          rw [Nat.sub_sub_self (by omega : j ≤ C.length - 1)]; exact hoj)⟩⟩
  · ext v; simp only [mem_cyclePartY_iff, mem_cyclePartX_iff, List.length_reverse,
      List.getElem_reverse]
    exact ⟨fun ⟨i, hi, heq, hoi⟩ ↦ ⟨C.length - 1 - i, by omega, heq, (h2 i hi).mpr hoi⟩,
      fun ⟨j, hj, heq, hej⟩ ↦ ⟨C.length - 1 - j, by omega,
        by simpa [Nat.sub_sub_self (by omega : j ≤ C.length - 1)] using heq,
        (h2 (C.length - 1 - j) (by omega)).mp (by
          rw [Nat.sub_sub_self (by omega : j ≤ C.length - 1)]; exact hej)⟩⟩

/-- Transporting `B₁ : (G.induce {v | v ∈ C}ᶜ).ConnectedComponent` along any vertex-set-preserving
transformation `C ↦ C'` (`∀ v, v ∈ C' ↔ v ∈ C`) preserves `compVerts` and `compNeighbors`. -/
lemma transport_cycle_comp {V : Type*} {G : SimpleGraph V} {C C' : List V}
    (hmem : ∀ v : V, v ∈ C' ↔ v ∈ C)
    (B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent) :
    ∃ B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent,
      compVerts G {v : V | v ∈ C'} B₁' = compVerts G {v : V | v ∈ C} B₁ ∧
      compNeighbors G {v : V | v ∈ C'} B₁' = compNeighbors G {v : V | v ∈ C} B₁ := by
  have hdisj : Disjoint (compVerts G {v : V | v ∈ C} B₁) {v : V | v ∈ C'} :=
    Set.disjoint_right.mpr fun z hz hB ↦ hB.1 ((hmem z).mp hz)
  obtain ⟨B₁', hB₁'⟩ := exists_comp_eq_of_adj_closed
    (compVerts_nonempty G {v : V | v ∈ C} B₁)
    (connected_induce_compVerts G {v : V | v ∈ C} B₁).preconnected hdisj
    (fun u hu v huv ↦ (mem_compVerts_or_mem_of_adj hu huv).imp_right fun h ↦ (hmem v).mpr h)
  refine ⟨B₁', hB₁', ?_⟩
  ext u; simp only [mem_compNeighbors_iff, hB₁']; exact and_congr_left fun _ ↦ hmem u

end CycleDihedralHelpers

/-! ### 2. Subclaim 5.5: $|C| = 6$ -/

section SubclaimCycle6

/-- Every vertex on $C$ with an edge outside `cycleEdgeSet C` belongs either to $N_C(B_1)$ or
to the endpoint set of a chord of $C$. -/
lemma mem_neighbors_or_chord_of_outside_edge {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard)
    {u w : V} (huC : u ∈ C) (hadj : G.Adj u w) (hnot : s(u, w) ∉ cycleEdgeSet C) :
    u ∈ compNeighbors G {v : V | v ∈ C} B₁ ∨
      (w ∈ C ∧ G.Adj u w ∧ s(u, w) ∉ cycleEdgeSet C) := by
  by_cases hwC : w ∈ C
  · exact Or.inr ⟨hwC, hadj, hnot⟩
  · exact Or.inl ⟨huC, w,
      all_outside_C_in_B1 hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax hwC,
      hadj.symm⟩

/-- **Subclaim 5.5**: $|C| = 6$. -/
theorem clCycle6 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₀ y₀ : V} (B₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    {x y : V} (hcut : IsGoodCut G x y)
    (B D : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent) (hBD : B ≠ D)
    (hB₀sub : compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B)
    (hmax : ∀ (x' y' : V), IsGoodCut G x' y' →
      x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
      ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
      compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
      (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard)
    {C : List V} (hC : IsCycleList G C) (hCeven : Even C.length)
    (hCG1 : ∀ v ∈ C, v ∈ compVerts G {x, y} D ∪ {x, y})
    {B₁ : (G.induce {v : V | v ∈ C}ᶜ).ConnectedComponent}
    (hBsubB₁ : compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C} B₁)
    (hCmax : ∀ (C' : List V), IsCycleList G C' → Even C'.length →
      (∀ v ∈ C', v ∈ compVerts G {x, y} D ∪ {x, y}) →
      ∀ (B₁' : (G.induce {v : V | v ∈ C'}ᶜ).ConnectedComponent),
        compVerts G {x, y} B ⊆ compVerts G {v : V | v ∈ C'} B₁' →
        (compVerts G {v : V | v ∈ C'} B₁').ncard ≤ (compVerts G {v : V | v ∈ C} B₁).ncard) :
    C.length = 6 := by
  classical
  have h6 := six_le_length_of_even_isCycleList hG.2.1 hC hCeven
  have hndvd4 : C.length % 4 ≠ 0 := fun hm4 ↦ by
    obtain ⟨v, c, hc, hlen, _⟩ := hC.exists_walk_isCycle
    exact hG.2.1 ⟨v, c, hc, hlen.symm ▸ Nat.dvd_of_mod_eq_zero hm4⟩
  have hev2 : C.length % 2 = 0 := Nat.even_iff.mp hCeven
  obtain ⟨⟨hX1, hX2⟩, ⟨hY1, hY2⟩⟩ := clTwoNeighbor hG hcut hBD hC hCeven hCG1 hBsubB₁
  have h1N := clOneNeighbor hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
  have hN_split : compNeighbors G {v : V | v ∈ C} B₁ =
      (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C) ∪
      (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C) := by
    ext v; refine ⟨fun hv ↦ ?_, fun h ↦ h.elim (·.1) (·.1)⟩
    exact ((mem_C_iff_mem_X_or_Y v).mp hv.1).imp (⟨hv, ·⟩) (⟨hv, ·⟩)
  have hN_le3 : (compNeighbors G {v : V | v ∈ C} B₁).ncard ≤ 3 := by
    have hdisj : Disjoint (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C)
        (compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C) :=
      (disjoint_cyclePartX_cyclePartY hC).mono Set.inter_subset_right Set.inter_subset_right
    rw [hN_split, Set.ncard_union_eq hdisj (Set.toFinite _) (Set.toFinite _)]
    rcases h1N with h1 | h1 <;> omega
  let Ch : Set V := {u ∈ C | ∃ w ∈ C, G.Adj u w ∧ s(u, w) ∉ cycleEdgeSet C}
  have hCh_le2 : Ch.ncard ≤ 2 := by
    by_cases hne : Ch.Nonempty
    · obtain ⟨u₀, hu₀C, w₀, hw₀C, hadj₀, hnot₀⟩ := hne
      have hsub : Ch ⊆ {u₀, w₀} := by
        rintro u ⟨huC, w, hwC, hadj, hnot⟩
        have heq := clOneChord_unique hG B₀ hcut B D hBD hB₀sub hmax hC hCeven hCG1 hBsubB₁ hCmax
          huC hwC hu₀C hw₀C hadj hadj₀ hnot hnot₀
        rw [Sym2.eq_iff] at heq
        rcases heq with ⟨rfl, _⟩ | ⟨rfl, _⟩ <;> simp
      calc Ch.ncard ≤ ({u₀, w₀} : Set V).ncard := Set.ncard_le_ncard hsub (Set.toFinite _)
        _ ≤ ({w₀} : Set V).ncard + 1 := Set.ncard_insert_le u₀ {w₀}
        _ = 2 := by rw [Set.ncard_singleton]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.ncard_empty]; omega
  let S : Set V := compNeighbors G {v : V | v ∈ C} B₁ ∪ Ch
  have hSC : S ⊆ {v : V | v ∈ C} := by rintro v (hv | hv); exacts [hv.1, hv.1]
  have hS_le5 : S.ncard ≤ 5 := by
    calc S.ncard ≤ (compNeighbors G {v : V | v ∈ C} B₁).ncard + Ch.ncard :=
          Set.ncard_union_le _ _
      _ ≤ 5 := by omega
  have hhit : ∀ (i : ℕ) (hi : i < C.length),
      C[i]'hi ∈ S ∨ C[(i + 1) % C.length]'(Nat.mod_lt _ hC.pos_length) ∈ S := fun i hi ↦ by
    obtain ⟨k, hk, hki, v, hadj, hnot⟩ :=
      degree_ne_two_edge_outside_cycle hG hC hi (Nat.mod_lt _ hC.pos_length) (hC.2.2 i hi)
    have hkS : C[k]'hk ∈ S := by
      rcases mem_neighbors_or_chord_of_outside_edge hG B₀ hcut B D hBD hB₀sub hmax
          hC hCeven hCG1 hBsubB₁ hCmax (List.getElem_mem hk) hadj hnot with hN | ⟨hvC, h1, h2⟩
      · exact Or.inl hN
      · exact Or.inr ⟨List.getElem_mem hk, v, hvC, h1, h2⟩
    rcases hki with rfl | rfl; exacts [Or.inl hkS, Or.inr hkS]
  have hres := hitting_set_even_cycle hC hCeven hSC hhit
  rcases hres with hlt | ⟨heq, hpart⟩
  · omega
  · by_cases hlen6 : C.length = 6
    · exact hlen6
    · exfalso
      rcases hpart with hSX | hSY
      · have hNY0 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartY C = ∅ := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hvN hvY
          exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC) (hSX ▸ Or.inl hvN) hvY
        rw [hNY0, Set.ncard_empty] at hY1; omega
      · have hNX0 : compNeighbors G {v : V | v ∈ C} B₁ ∩ cyclePartX C = ∅ := by
          ext v; simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
          intro hvN hvX
          exact Set.disjoint_left.mp (disjoint_cyclePartX_cyclePartY hC) hvX (hSY ▸ Or.inl hvN)
        rw [hNX0, Set.ncard_empty] at hX1; omega

end SubclaimCycle6

end Papers.arxiv_2312_09999
