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

public import Papers.arxiv_2312_09999.NoGoodCutPaths
public import Papers.arxiv_2312_09999.MinCounterexample
public import Papers.arxiv_2312_09999.KuratowskiSwitch
public import Papers.arxiv_2312_09999.Prelim

import Papers.arxiv_2312_09999.GoodCut
import PaperLib.Combinatorics.GraphMinor.InfiniteQuasiTransitive.FiniteMenger

/-!
# Claim 6: Absence of Good Two-Cuts

Formalizes Subclaim 6.3 and Claim 6 from Section 3
of Győri–Li–Salia–Tompkins–Varga–Zhu (`arXiv:2312.09999v1`), proving that a minimal counterexample
$G$ contains no good $2$-cut.

## Main declarations

* `clTwoEdge`: there are at most two edges between the minimum-length
  vertex-disjoint paths $P^x$ and $P^y$.
* `clNoGoodCut`: a minimal counterexample $G$ has no good $2$-cut.
* Re-exports `clEquiv` and `clNoComponent` via
  `Papers.arxiv_2312_09999.NoGoodCutPaths`.

## Source correspondence

* `arXiv:2312.09999v1` (`main.tex`), Section 3, lines 506–555:
  Claim 6 (`\label{ClNoGoodCut}`, lines 506–514 and 547–554) and Subclaim 6.3 (`\label{ClTwoEdge}`,
  lines 535–545).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09999

open SimpleGraph

/-! ### 1. Subclaim 6.3 -/

section SubclaimTwoEdge
variable {V : Type*}

private lemma adj_getVert_abs_eq_one {G : SimpleGraph V} {a b : V} {p : G.Walk a b}
    (hchord : ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) → j = i + 1)
    {i k : ℕ} (hi : i ≤ p.length) (hk : k ≤ p.length)
    (hadj : G.Adj (p.getVert i) (p.getVert k)) : k = i + 1 ∨ i = k + 1 := by
  have hne : i ≠ k := fun h ↦ hadj.ne (by rw [h])
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact Or.inl (hchord hlt hk hadj)
  · exact Or.inr (hchord hgt hi hadj.symm)

private lemma cycle_of_two_cross_edges {G : SimpleGraph V} {x₁ y₁ x₂ y₂ : V}
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    {i₁ i₂ j₁ j₂ : ℕ} (hi12 : i₁ ≤ i₂) (hi₂ : i₂ ≤ Px.length)
    (hj12 : j₁ ≤ j₂) (hj₂ : j₂ ≤ Py.length) (hlt : i₁ + j₁ < i₂ + j₂)
    (h₁ : G.Adj (Px.getVert i₁) (Py.getVert j₁))
    (h₂ : G.Adj (Px.getVert i₂) (Py.getVert j₂)) :
    ∃ c : G.Walk (Px.getVert i₁) (Px.getVert i₁),
      c.IsCycle ∧ c.length = (i₂ - i₁) + (j₂ - j₁) + 2 := by
  let sx := walkSeg Px i₁ i₂ hi12
  let sy := (walkSeg Py j₁ j₂ hj12).reverse
  let e₂ : G.Walk (Px.getVert i₂) (Py.getVert j₂) := Walk.cons h₂ Walk.nil
  let w₁ : G.Walk (Px.getVert i₁) (Py.getVert j₁) := (sx.append e₂).append sy
  have hsxe : (sx.append e₂).IsPath := isPath_append_of_support_inter (walkSeg_isPath hPx hi12)
    (Walk.IsPath.mk' (by simp [e₂, h₂.ne])) fun z hzx hze ↦ by
      simp only [e₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hze
      exact hze.elim id fun h ↦ by
        rw [mem_support_walkSeg_iff Px hi12 hi₂] at hzx
        obtain ⟨t, _, _, rfl⟩ := hzx
        exact (hPdisj _ (Walk.getVert_mem_support Px t)
          (h ▸ Walk.getVert_mem_support Py j₂)).elim
  have hw₁ : w₁.IsPath := isPath_append_of_support_inter hsxe (walkSeg_isPath hPy hj12).reverse
    fun z hzx hzy ↦ by
      rw [Walk.support_reverse, List.mem_reverse, mem_support_walkSeg_iff Py hj12 hj₂] at hzy
      obtain ⟨s, _, _, rfl⟩ := hzy
      rcases (Walk.mem_support_append_iff sx e₂).mp hzx with hz1 | hze
      · rw [mem_support_walkSeg_iff Px hi12 hi₂] at hz1
        obtain ⟨t, _, _, hts⟩ := hz1
        exact (hPdisj _ (Walk.getVert_mem_support Px t)
          (hts ▸ Walk.getVert_mem_support Py s)).elim
      · simp only [e₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
          or_false] at hze
        exact hze.elim (fun h ↦ (hPdisj _ (Walk.getVert_mem_support Px i₂)
          (h.symm ▸ Walk.getVert_mem_support Py s)).elim) id
  let e₁ : G.Walk (Px.getVert i₁) (Py.getVert j₁) := Walk.cons h₁ Walk.nil
  have he₁ : e₁.IsPath := Walk.IsPath.mk' (by simp [e₁, h₁.ne])
  have hw₁_len : w₁.length = (i₂ - i₁) + 1 + (j₂ - j₁) := by
    simp only [w₁, sx, sy, e₂, Walk.length_append, Walk.length_reverse, Walk.length_cons,
      Walk.length_nil, walkSeg_length Px hi12 hi₂, walkSeg_length Py hj12 hj₂]
  have hdisj : ∀ z ∈ w₁.support, z ∈ e₁.support → z = Px.getVert i₁ ∨ z = Py.getVert j₁ :=
    fun z _ hze ↦ by
      simp only [e₁, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hze
      exact hze
  have hne : w₁ ≠ e₁ := ne_of_two_le_length_of_internallyDisjoint hw₁ (by omega) hdisj
  refine ⟨w₁.append e₁.reverse,
    isCycle_append_reverse_of_internallyDisjoint h₁.ne hw₁ he₁ hne hdisj, ?_⟩
  simp only [Walk.length_append, Walk.length_reverse, hw₁_len, e₁, Walk.length_cons,
    Walk.length_nil]
  omega

private lemma no_gap_ge_three_between_consecutive_cross_edges
    {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V}
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    (hcover : ∀ v : V, v ∈ U₁ ∨ v ∈ U₂ ∨ v ∈ Px.support ∨ v ∈ Py.support)
    (hPx_ch : ∀ {i j : ℕ}, i < j → j ≤ Px.length → G.Adj (Px.getVert i) (Px.getVert j) → j = i + 1)
    (hPy_ch : ∀ {i j : ℕ}, i < j → j ≤ Py.length → G.Adj (Py.getVert i) (Py.getVert j) → j = i + 1)
    (hnc : ∀ {i₁ i₂ j₁ j₂ : ℕ}, i₁ < i₂ → i₂ ≤ Px.length → j₂ < j₁ → j₁ ≤ Py.length →
      G.Adj (Px.getVert i₁) (Py.getVert j₁) → G.Adj (Px.getVert i₂) (Py.getVert j₂) → False)
    {i_a i_b j_a j_b : ℕ} (hiab : i_a ≤ i_b) (hib : i_b ≤ Px.length)
    (hjab : j_a ≤ j_b) (hjb : j_b ≤ Py.length) (hgap : 3 ≤ (i_b - i_a) + (j_b - j_a))
    (ha : G.Adj (Px.getVert i_a) (Py.getVert j_a))
    (hb : G.Adj (Px.getVert i_b) (Py.getVert j_b))
    (honly : ∀ i j, i_a ≤ i → i ≤ i_b → j_a ≤ j → j ≤ j_b →
      G.Adj (Px.getVert i) (Py.getVert j) → (i = i_a ∧ j = j_a) ∨ (i = i_b ∧ j = j_b)) : False := by
  classical
  have hp₁U₁ : ∀ z ∈ Px.support, z ∉ U₁ := disjoint_path_notMem_sep hx₁U₁ hx₂U₁ hsep₁ hPx hPdisj
  have hp₂U₁ : ∀ z ∈ Py.support, z ∉ U₁ :=
    disjoint_path_notMem_sep hy₁U₁ hy₂U₁ (fun u hu v huv ↦ (hsep₁ u hu v huv).imp_right Or.symm)
      hPy (fun z h2 h1 ↦ hPdisj z h1 h2)
  have hp₁U₂ : ∀ z ∈ Px.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := Py.reverse) hx₂U₂ hx₁U₂ hsep₂ hPx.reverse
      (fun w h1 h2 ↦ hPdisj w (by simpa using h1) (by simpa using h2)) z (by simpa using hz)
  have hp₂U₂ : ∀ z ∈ Py.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := Px.reverse) hy₂U₂ hy₁U₂
      (fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm)
      hPy.reverse (fun w h2 h1 ↦ hPdisj w (by simpa using h1) (by simpa using h2))
      z (by simpa using hz)
  have hPx_noU₁ : ∀ k, 0 < k → k ≤ Px.length → ∀ w ∈ U₁, ¬ G.Adj (Px.getVert k) w :=
    fun k hk0 hkl w hw hadj ↦ by
      rcases hsep₁ w hw _ hadj.symm with hU | hx | hy
      · exact hp₁U₁ _ (Walk.getVert_mem_support Px k) hU
      · have := (getVert_eq_iff_of_isPath hPx hkl (Nat.zero_le _)).mp
          (hx.trans Px.getVert_zero.symm)
        omega
      · exact hPdisj _ (Walk.getVert_mem_support Px k) (hy ▸ Walk.start_mem_support Py)
  have hPx_noU₂ : ∀ k, k < Px.length → ∀ w ∈ U₂, ¬ G.Adj (Px.getVert k) w :=
    fun k hkl w hw hadj ↦ by
      rcases hsep₂ w hw _ hadj.symm with hU | hx | hy
      · exact hp₁U₂ _ (Walk.getVert_mem_support Px k) hU
      · have := (getVert_eq_iff_of_isPath hPx (by omega) le_rfl).mp
          (hx.trans Px.getVert_length.symm)
        omega
      · exact hPdisj _ (Walk.getVert_mem_support Px k) (hy ▸ Walk.end_mem_support Py)
  have hPy_noU₁ : ∀ l, 0 < l → l ≤ Py.length → ∀ w ∈ U₁, ¬ G.Adj (Py.getVert l) w :=
    fun l hl0 hll w hw hadj ↦ by
      rcases hsep₁ w hw _ hadj.symm with hU | hx | hy
      · exact hp₂U₁ _ (Walk.getVert_mem_support Py l) hU
      · exact hPdisj _ (hx ▸ Walk.start_mem_support Px) (Walk.getVert_mem_support Py l)
      · have := (getVert_eq_iff_of_isPath hPy hll (Nat.zero_le _)).mp
          (hy.trans Py.getVert_zero.symm)
        omega
  have hPy_noU₂ : ∀ l, l < Py.length → ∀ w ∈ U₂, ¬ G.Adj (Py.getVert l) w :=
    fun l hll w hw hadj ↦ by
      rcases hsep₂ w hw _ hadj.symm with hU | hx | hy
      · exact hp₂U₂ _ (Walk.getVert_mem_support Py l) hU
      · exact hPdisj _ (hx ▸ Walk.end_mem_support Px) (Walk.getVert_mem_support Py l)
      · have := (getVert_eq_iff_of_isPath hPy (by omega) le_rfl).mp
          (hy.trans Py.getVert_length.symm)
        omega
  have hdeg_Px : ∀ k, i_a < k → k < i_b → G.degree (Px.getVert k) = 2 := by
    intro k hka hkb
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (Px.getVert k) = {Px.getVert (k - 1), Px.getVert (k + 1)} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        rcases hcover z with hzU₁ | hzU₂ | hzx | hzy
        · exact (hPx_noU₁ k (by omega) (by omega) z hzU₁ hadj).elim
        · exact (hPx_noU₂ k (by omega) z hzU₂ hadj).elim
        · obtain ⟨k', rfl, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hzx
          rcases adj_getVert_abs_eq_one hPx_ch (by omega) hk' hadj with rfl | h
          · exact Or.inr rfl
          · exact Or.inl (by congr 1; omega)
        · obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hzy
          by_cases hl1 : l < j_a
          · exact (hnc hka (by omega) hl1 (by omega) ha hadj).elim
          · by_cases hl2 : j_b < l
            · exact (hnc hkb hib hl2 hl hadj hb).elim
            · rcases honly k l (by omega) (by omega) (by omega) (by omega) hadj with ⟨h, _⟩ | ⟨h, _⟩
                <;> omega
      · rintro (rfl | rfl)
        · have h1 := Px.adj_getVert_succ (i := k - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
        · exact Px.adj_getVert_succ (by omega)
    rw [hnb, Finset.card_pair]
    intro heq
    have := (getVert_eq_iff_of_isPath hPx (by omega) (by omega)).mp heq; omega
  have hdeg_Py : ∀ l, j_a < l → l < j_b → G.degree (Py.getVert l) = 2 := by
    intro l hla hlb
    rw [← card_neighborFinset_eq_degree]
    have hnb : G.neighborFinset (Py.getVert l) = {Py.getVert (l - 1), Py.getVert (l + 1)} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · intro hadj
        rcases hcover z with hzU₁ | hzU₂ | hzx | hzy
        · exact (hPy_noU₁ l (by omega) (by omega) z hzU₁ hadj).elim
        · exact (hPy_noU₂ l (by omega) z hzU₂ hadj).elim
        · obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hzx
          by_cases hk1 : k < i_a
          · exact (hnc hk1 (by omega) hla (by omega) hadj.symm ha).elim
          · by_cases hk2 : i_b < k
            · exact (hnc hk2 hk hlb hjb hb hadj.symm).elim
            · rcases honly k l (by omega) (by omega) (by omega) (by omega) hadj.symm with
                ⟨_, h⟩ | ⟨_, h⟩ <;> omega
        · obtain ⟨l', rfl, hl'⟩ := Walk.mem_support_iff_exists_getVert.mp hzy
          rcases adj_getVert_abs_eq_one hPy_ch (by omega) hl' hadj with rfl | h
          · exact Or.inr rfl
          · exact Or.inl (by congr 1; omega)
      · rintro (rfl | rfl)
        · have h1 := Py.adj_getVert_succ (i := l - 1) (by omega)
          rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
        · exact Py.adj_getVert_succ (by omega)
    rw [hnb, Finset.card_pair]
    intro heq
    have := (getVert_eq_iff_of_isPath hPy (by omega) (by omega)).mp heq; omega
  have hia_lt : i_a < i_b := by
    by_contra hle; have hEq : i_a = i_b := by omega
    exact not_adj_of_degree_two hG (hdeg_Py (j_a + 1) (by omega) (by omega))
      (hdeg_Py (j_a + 2) (by omega) (by omega)) (Py.adj_getVert_succ (by omega))
  have hja_lt : j_a < j_b := by
    by_contra hle; have hEq : j_a = j_b := by omega
    exact not_adj_of_degree_two hG (hdeg_Px (i_a + 1) (by omega) (by omega))
      (hdeg_Px (i_a + 2) (by omega) (by omega)) (Px.adj_getVert_succ (by omega))
  let u_a : V := Px.getVert i_a
  let v_b : V := Py.getVert j_b
  let K_R : Set V := {z | z ∈ U₂ ∨
    (∃ k, i_a < k ∧ k ≤ Px.length ∧ Px.getVert k = z) ∨
    (∃ l, j_b < l ∧ l ≤ Py.length ∧ Py.getVert l = z)}
  have hu_a_notK : u_a ∉ K_R := by
    rintro (hU | ⟨k, hka, hkl, hk⟩ | ⟨l, _, _, hl⟩)
    · exact hp₁U₂ u_a (Walk.getVert_mem_support Px i_a) hU
    · have := (getVert_eq_iff_of_isPath hPx hkl (by omega)).mp hk; omega
    · exact hPdisj u_a (Walk.getVert_mem_support Px i_a) (hl ▸ Walk.getVert_mem_support Py l)
  have hv_b_notK : v_b ∉ K_R := by
    rintro (hU | ⟨k, _, _, hk⟩ | ⟨l, hlb, hll, hl⟩)
    · exact hp₂U₂ v_b (Walk.getVert_mem_support Py j_b) hU
    · exact hPdisj v_b (hk ▸ Walk.getVert_mem_support Px k) (Walk.getVert_mem_support Py j_b)
    · have := (getVert_eq_iff_of_isPath hPy hll hjb).mp hl; omega
  have hcutK : ∀ w ∈ K_R, ∀ z, G.Adj w z → z ∈ K_R ∨ z = u_a ∨ z = v_b := by
    rintro w (hwU₂ | ⟨k, hka, hkl, rfl⟩ | ⟨l, hlb, hll, rfl⟩) z hadj
    · rcases hsep₂ w hwU₂ z hadj with hzU | rfl | rfl
      · exact Or.inl (Or.inl hzU)
      · exact Or.inl (Or.inr (Or.inl ⟨Px.length, by omega, le_rfl, Px.getVert_length⟩))
      · by_cases hjbl : j_b < Py.length
        · exact Or.inl (Or.inr (Or.inr ⟨Py.length, hjbl, le_rfl, Py.getVert_length⟩))
        · exact Or.inr (Or.inr (by
            have hEq : j_b = Py.length := by omega
            simp only [v_b, hEq, Walk.getVert_length]))
    · rcases hcover z with hzU₁ | hzU₂ | hzx | hzy
      · exact (hPx_noU₁ k (by omega) hkl z hzU₁ hadj).elim
      · exact Or.inl (Or.inl hzU₂)
      · obtain ⟨k', rfl, hk'⟩ := Walk.mem_support_iff_exists_getVert.mp hzx
        rcases adj_getVert_abs_eq_one hPx_ch hkl hk' hadj with rfl | h
        · exact Or.inl (Or.inr (Or.inl ⟨k + 1, by omega, hk', rfl⟩))
        · by_cases hk'a : k' = i_a
          · subst hk'a; exact Or.inr (Or.inl rfl)
          · exact Or.inl (Or.inr (Or.inl ⟨k', by omega, hk', rfl⟩))
      · obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hzy
        by_cases hljb : j_b < l
        · exact Or.inl (Or.inr (Or.inr ⟨l, hljb, hl, rfl⟩))
        · by_cases hleq : l = j_b
          · subst hleq; exact Or.inr (Or.inr rfl)
          · exfalso
            by_cases hkib : i_b < k
            · exact hnc hkib hkl (by omega) hjb hb hadj
            · by_cases hlja : l < j_a
              · exact hnc hka hkl hlja (by omega) ha hadj
              · rcases honly k l (by omega) (by omega) (by omega) (by omega) hadj with
                  ⟨h, _⟩ | ⟨_, h⟩ <;> omega
    · rcases hcover z with hzU₁ | hzU₂ | hzx | hzy
      · exact (hPy_noU₁ l (by omega) hll z hzU₁ hadj).elim
      · exact Or.inl (Or.inl hzU₂)
      · obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hzx
        by_cases hka : i_a < k
        · exact Or.inl (Or.inr (Or.inl ⟨k, hka, hk, rfl⟩))
        · by_cases hkeq : k = i_a
          · subst hkeq; exact Or.inr (Or.inl rfl)
          · exact (hnc (by omega) (by omega) (by omega) hll hadj.symm ha).elim
      · obtain ⟨l', rfl, hl'⟩ := Walk.mem_support_iff_exists_getVert.mp hzy
        rcases adj_getVert_abs_eq_one hPy_ch hll hl' hadj with rfl | h
        · exact Or.inl (Or.inr (Or.inr ⟨l + 1, by omega, hl', rfl⟩))
        · by_cases hl'b : l' = j_b
          · subst hl'b; exact Or.inr (Or.inr rfl)
          · exact Or.inl (Or.inr (Or.inr ⟨l', by omega, hl', rfl⟩))
  let G' : SimpleGraph V := twoCutSwitch G u_a v_b K_R
  have hG' : IsMinCounterexample G' := hG.twoCutSwitch hu_a_notK hv_b_notK hcutK
  have hne_uv : u_a ≠ v_b := fun h ↦
    hPdisj u_a (Walk.getVert_mem_support Px i_a) (h ▸ Walk.getVert_mem_support Py j_b)
  have hKR_sdiff : K_R \ {u_a, v_b} = K_R := by
    ext z; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff,
      and_iff_left_iff_imp]
    rintro hz (rfl | rfl)
    · exact hu_a_notK hz
    · exact hv_b_notK hz
  have hG'_adj_vb : ∀ z : V, G'.Adj v_b z ↔
      (z ∈ K_R ∧ G.Adj u_a z) ∨ (z ∉ K_R ∧ G.Adj v_b z) := by
    intro z
    change (twoCutSwitch G u_a v_b K_R).Adj v_b z ↔ _
    rw [twoCutSwitch_adj, hKR_sdiff]
    constructor
    · rintro (⟨h, _, _⟩ | ⟨h, _, _⟩ | ⟨_, h, _⟩ | ⟨hzK, _, hadj⟩ | ⟨_, hnot, hadj⟩)
      · exact (hv_b_notK h).elim
      · exact (hv_b_notK h).elim
      · exact (hne_uv h.symm).elim
      · exact Or.inl ⟨hzK, hadj⟩
      · exact Or.inr ⟨fun hzK ↦ hnot ⟨hzK, Or.inr rfl⟩, hadj⟩
    · rintro (⟨hzK, hadj⟩ | ⟨hzK, hadj⟩)
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hzK, rfl, hadj⟩)))
      · exact Or.inr (Or.inr (Or.inr (Or.inr
          ⟨fun ⟨h, _⟩ ↦ hv_b_notK h, fun ⟨h, _⟩ ↦ hzK h, hadj⟩)))
  have hu_next_mem : Px.getVert (i_a + 1) ∈ K_R :=
    Or.inr (Or.inl ⟨i_a + 1, by omega, by omega, rfl⟩)
  have hv_prev_notK : Py.getVert (j_b - 1) ∉ K_R := by
    rintro (hU | ⟨k, _, _, hk⟩ | ⟨l, hlb, hll, hl⟩)
    · exact hp₂U₂ _ (Walk.getVert_mem_support Py (j_b - 1)) hU
    · exact hPdisj _ (Walk.getVert_mem_support Px k) (hk ▸ Walk.getVert_mem_support Py (j_b - 1))
    · have := (getVert_eq_iff_of_isPath hPy hll (by omega)).mp hl; omega
  have hadj_u_next : G.Adj u_a (Px.getVert (i_a + 1)) := Px.adj_getVert_succ (by omega)
  have hadj_v_prev : G.Adj v_b (Py.getVert (j_b - 1)) := by
    have h1 := Py.adj_getVert_succ (i := j_b - 1) (by omega)
    rw [Nat.sub_add_cancel (by omega)] at h1; exact h1.symm
  have hdeg'_vb : G'.degree v_b = 2 := by
    rw [← card_neighborFinset_eq_degree]
    have hnb : G'.neighborFinset v_b = {Px.getVert (i_a + 1), Py.getVert (j_b - 1)} := by
      ext z; simp only [mem_neighborFinset, Finset.mem_insert, Finset.mem_singleton, hG'_adj_vb]
      constructor
      · rintro (⟨hzK, hadj⟩ | ⟨hzK, hadj⟩)
        · rcases hzK with hzU₂ | ⟨k, hka, hkl, rfl⟩ | ⟨l, hlb, hll, rfl⟩
          · exact (hPx_noU₂ i_a (by omega) z hzU₂ hadj).elim
          · exact Or.inl (by rw [hPx_ch hka hkl hadj])
          · exact (hnc hia_lt hib hlb hll hadj hb).elim
        · rcases hcover z with hzU₁ | hzU₂ | hzx | hzy
          · exact (hPy_noU₁ j_b (by omega) hjb z hzU₁ hadj).elim
          · exact (hzK (Or.inl hzU₂)).elim
          · obtain ⟨k, rfl, hk⟩ := Walk.mem_support_iff_exists_getVert.mp hzx
            have hkle : k ≤ i_a := by
              by_contra hgt; exact hzK (Or.inr (Or.inl ⟨k, by omega, hk, rfl⟩))
            by_cases hkeq : k = i_a
            · subst k
              rcases honly i_a j_b le_rfl hiab hjab le_rfl hadj.symm with ⟨_, h⟩ | ⟨h, _⟩ <;> omega
            · exact (hnc (by omega) (by omega) hja_lt hjb hadj.symm ha).elim
          · obtain ⟨l, rfl, hl⟩ := Walk.mem_support_iff_exists_getVert.mp hzy
            have hlle : l ≤ j_b := by
              by_contra hgt; exact hzK (Or.inr (Or.inr ⟨l, by omega, hl, rfl⟩))
            rcases adj_getVert_abs_eq_one hPy_ch hjb hl hadj with h | h
            · omega
            · exact Or.inr (by congr 1; omega)
      · rintro (rfl | rfl)
        · exact Or.inl ⟨hu_next_mem, hadj_u_next⟩
        · exact Or.inr ⟨hv_prev_notK, hadj_v_prev⟩
    rw [hnb, Finset.card_pair]
    exact fun h ↦ hPdisj _ (Walk.getVert_mem_support Px (i_a + 1))
      (h ▸ Walk.getVert_mem_support Py (j_b - 1))
  by_cases hcase : i_a + 1 < i_b
  · let w := Px.getVert (i_a + 1)
    have hdeg'_w : G'.degree w = 2 := by
      rw [degree_twoCutSwitch_of_mem G u_a v_b K_R (hKR_sdiff.symm ▸ hu_next_mem)]
      exact hdeg_Px (i_a + 1) (by omega) hcase
    exact not_adj_of_degree_two hG' hdeg'_vb hdeg'_w
      ((hG'_adj_vb w).mpr (Or.inl ⟨hu_next_mem, hadj_u_next⟩))
  · have hjcase : j_a < j_b - 1 := by omega
    let w := Py.getVert (j_b - 1)
    have hwu : w ≠ u_a := fun h ↦
      hPdisj u_a (Walk.getVert_mem_support Px i_a) (h ▸ Walk.getVert_mem_support Py (j_b - 1))
    have hwv : w ≠ v_b := fun h ↦ by
      have := (getVert_eq_iff_of_isPath hPy (by omega) hjb).mp h; omega
    have hdeg'_w : G'.degree w = 2 := by
      rw [degree_twoCutSwitch_of_notMem G u_a v_b K_R hv_prev_notK hwu hwv]
      exact hdeg_Py (j_b - 1) hjcase (by omega)
    exact not_adj_of_degree_two hG' hdeg'_vb hdeg'_w
      ((hG'_adj_vb w).mpr (Or.inr ⟨hv_prev_notK, hadj_v_prev⟩))

/-- **Subclaim 6.3**: in a minimal counterexample $G$, there are at most two
edges between the minimum-length vertex-disjoint paths $P^x$ and $P^y$. -/
theorem clTwoEdge {G : SimpleGraph V} [Fintype V] [DecidableEq V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x₁ y₁ x₂ y₂ : V} {U₁ U₂ : Set V} (hx₁y₁ : x₁ ≠ y₁)
    (hx₁U₁ : x₁ ∉ U₁) (hx₂U₁ : x₂ ∉ U₁) (hy₁U₁ : y₁ ∉ U₁) (hy₂U₁ : y₂ ∉ U₁)
    (hx₁U₂ : x₁ ∉ U₂) (hx₂U₂ : x₂ ∉ U₂) (hy₁U₂ : y₁ ∉ U₂) (hy₂U₂ : y₂ ∉ U₂)
    (hUdisj : Disjoint U₁ U₂)
    (hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁)
    (hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂)
    (hT₁ : IsT1Construction G x₁ y₁ U₁ ∨ IsT2UpToSwitch G x₁ y₁ U₁)
    (hT₂ : IsT1Construction G x₂ y₂ U₂ ∨ IsT2UpToSwitch G x₂ y₂ U₂)
    {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂} (hPx : Px.IsPath) (hPy : Py.IsPath)
    (hPdisj : ∀ z ∈ Px.support, z ∉ Py.support)
    (hmin : ∀ {b₁ b₂ : V}, ((b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂)) →
      ∀ (p₁ : G.Walk x₁ b₁) (p₂ : G.Walk y₁ b₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Px.length + Py.length ≤ p₁.length + p₂.length) :
    (G.edgeFinset.filter fun e ↦ ∃ u ∈ Px.support, ∃ v ∈ Py.support, e = s(u, v)).card ≤ 2 := by
  classical
  have hcover := clNoComponent hG hx₁y₁ hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
    hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj
  have hmin_swap : ∀ {b₁ b₂ : V}, ((b₁ = y₂ ∧ b₂ = x₂) ∨ (b₁ = x₂ ∧ b₂ = y₂)) →
      ∀ (p₁ : G.Walk y₁ b₁) (p₂ : G.Walk x₁ b₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Py.length + Px.length ≤ p₁.length + p₂.length := by
    intro b₁ b₂ hb p₁ p₂ hp₁ hp₂ hd
    have hle := hmin (hb.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩))
      p₂ p₁ hp₂ hp₁ (fun z h2 h1 ↦ hd z h1 h2)
    omega
  have hPx_ch : ∀ {i j : ℕ}, i < j → j ≤ Px.length → G.Adj (Px.getVert i) (Px.getVert j) →
      j = i + 1 := fun hij hj hadj ↦
    adj_getVert_eq_succ_of_min_paths hPx hPy hPdisj hmin hij hj hadj
  have hPy_ch : ∀ {i j : ℕ}, i < j → j ≤ Py.length → G.Adj (Py.getVert i) (Py.getVert j) →
      j = i + 1 := fun hij hj hadj ↦
    adj_getVert_eq_succ_of_min_paths hPy hPx (fun z h2 h1 ↦ hPdisj z h1 h2) hmin_swap hij hj hadj
  have hnc : ∀ {i₁ i₂ j₁ j₂ : ℕ}, i₁ < i₂ → i₂ ≤ Px.length → j₂ < j₁ → j₁ ≤ Py.length →
      G.Adj (Px.getVert i₁) (Py.getVert j₁) → G.Adj (Px.getVert i₂) (Py.getVert j₂) → False :=
    fun hi hi₂ hj hj₁ h₁ h₂ ↦
      not_crossed_of_min_paths hG.2.1 hPx hPy hPdisj hmin hi hi₂ hj hj₁ h₁ h₂
  let E_idx : Finset (Fin (Px.length + 1) × Fin (Py.length + 1)) :=
    Finset.univ.filter fun p ↦ G.Adj (Px.getVert p.1.1) (Py.getVert p.2.1)
  have hcard_eq : (G.edgeFinset.filter fun e ↦
      ∃ u ∈ Px.support, ∃ v ∈ Py.support, e = s(u, v)).card = E_idx.card := by
    symm
    refine Finset.card_bij (fun p _ ↦ s(Px.getVert p.1.1, Py.getVert p.2.1)) ?_ ?_ ?_
    · intro p hp
      simp only [E_idx, Finset.mem_filter, Finset.mem_univ, true_and] at hp
      exact Finset.mem_filter.mpr ⟨mem_edgeFinset.mpr hp,
        Px.getVert p.1.1, Walk.getVert_mem_support Px p.1.1,
        Py.getVert p.2.1, Walk.getVert_mem_support Py p.2.1, rfl⟩
    · intro p hp q hq heq
      rcases Sym2.eq_iff.mp heq with ⟨hx, hy⟩ | ⟨hx, _⟩
      · exact Prod.ext
          (Fin.ext ((getVert_eq_iff_of_isPath hPx (Nat.lt_succ_iff.mp p.1.2)
            (Nat.lt_succ_iff.mp q.1.2)).mp hx))
          (Fin.ext ((getVert_eq_iff_of_isPath hPy (Nat.lt_succ_iff.mp p.2.2)
            (Nat.lt_succ_iff.mp q.2.2)).mp hy))
      · exact (hPdisj _ (Walk.getVert_mem_support Px p.1.1)
          (hx ▸ Walk.getVert_mem_support Py q.2.1)).elim
    · intro e he
      simp only [Finset.mem_filter, mem_edgeFinset] at he
      obtain ⟨hadj, u, hu, v, hv, rfl⟩ := he
      obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
      obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
      exact ⟨(⟨i, Nat.lt_succ_of_le hi⟩, ⟨j, Nat.lt_succ_of_le hj⟩),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
  rw [hcard_eq]
  by_contra hgt; push Not at hgt
  have hsum_ord : ∀ {p q : Fin (Px.length + 1) × Fin (Py.length + 1)},
      p ∈ E_idx → q ∈ E_idx → p.1.1 + p.2.1 < q.1.1 + q.2.1 →
      p.1.1 ≤ q.1.1 ∧ p.2.1 ≤ q.2.1 := by
    intro p q hp hq hlt
    have hp_adj : G.Adj (Px.getVert p.1.1) (Py.getVert p.2.1) := (Finset.mem_filter.mp hp).2
    have hq_adj : G.Adj (Px.getVert q.1.1) (Py.getVert q.2.1) := (Finset.mem_filter.mp hq).2
    constructor
    · by_contra h1; push Not at h1
      have h2 : p.2.1 < q.2.1 := by omega
      exact hnc h1 (Nat.lt_succ_iff.mp p.1.2) h2 (Nat.lt_succ_iff.mp q.2.2) hq_adj hp_adj
    · by_contra h2; push Not at h2
      have h1 : p.1.1 < q.1.1 := by omega
      exact hnc h1 (Nat.lt_succ_iff.mp q.1.2) h2 (Nat.lt_succ_iff.mp p.2.2) hp_adj hq_adj
  have hsum_inj : ∀ {p q : Fin (Px.length + 1) × Fin (Py.length + 1)},
      p ∈ E_idx → q ∈ E_idx → p.1.1 + p.2.1 = q.1.1 + q.2.1 → p = q := by
    intro p q hp hq heq
    have hp_adj : G.Adj (Px.getVert p.1.1) (Py.getVert p.2.1) := (Finset.mem_filter.mp hp).2
    have hq_adj : G.Adj (Px.getVert q.1.1) (Py.getVert q.2.1) := (Finset.mem_filter.mp hq).2
    have h1 : p.1.1 = q.1.1 := by
      rcases lt_trichotomy p.1.1 q.1.1 with hlt | he | hgt'
      · exact (hnc hlt (Nat.lt_succ_iff.mp q.1.2) (by omega) (Nat.lt_succ_iff.mp p.2.2)
          hp_adj hq_adj).elim
      · exact he
      · exact (hnc hgt' (Nat.lt_succ_iff.mp p.1.2) (by omega) (Nat.lt_succ_iff.mp q.2.2)
          hq_adj hp_adj).elim
    exact Prod.ext (Fin.ext h1) (Fin.ext (by omega))
  let Triples := (E_idx ×ˢ (E_idx ×ˢ E_idx)).filter fun t ↦
    t.1.1.1 + t.1.2.1 < t.2.1.1.1 + t.2.1.2.1 ∧
    t.2.1.1.1 + t.2.1.2.1 < t.2.2.1.1 + t.2.2.2.1
  have hTriples_ne : Triples.Nonempty := by
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < E_idx.card)
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem ha]; omega : 0 < (E_idx.erase a).card)
    obtain ⟨c, hc⟩ := Finset.card_pos.mp (by
      rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem ha]; omega :
        0 < ((E_idx.erase a).erase b).card)
    have hb' := Finset.mem_erase.mp hb
    have hc' := Finset.mem_erase.mp hc
    have hc'' := Finset.mem_erase.mp hc'.2
    have hab : a.1.1 + a.2.1 ≠ b.1.1 + b.2.1 := fun h ↦ hb'.1 (hsum_inj hb'.2 ha h.symm)
    have hac : a.1.1 + a.2.1 ≠ c.1.1 + c.2.1 := fun h ↦ hc''.1 (hsum_inj hc''.2 ha h.symm)
    have hbc : b.1.1 + b.2.1 ≠ c.1.1 + c.2.1 := fun h ↦ hc'.1 (hsum_inj hc''.2 hb'.2 h.symm)
    have hmk : ∀ p q r, p ∈ E_idx → q ∈ E_idx → r ∈ E_idx →
        p.1.1 + p.2.1 < q.1.1 + q.2.1 → q.1.1 + q.2.1 < r.1.1 + r.2.1 → Triples.Nonempty :=
      fun p q r hp hq hr h1 h2 ↦
        ⟨(p, q, r), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨hp, Finset.mem_product.mpr ⟨hq, hr⟩⟩, h1, h2⟩⟩
    rcases lt_or_gt_of_ne hab with h1 | h1 <;> rcases lt_or_gt_of_ne hbc with h2 | h2
    · exact hmk a b c ha hb'.2 hc''.2 h1 h2
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hmk a c b ha hc''.2 hb'.2 h3 h2
      · exact hmk c a b hc''.2 ha hb'.2 h3 h1
    · rcases lt_or_gt_of_ne hac with h3 | h3
      · exact hmk b a c hb'.2 ha hc''.2 h1 h3
      · exact hmk b c a hb'.2 hc''.2 ha h2 h3
    · exact hmk c b a hc''.2 hb'.2 ha h2 h1
  obtain ⟨⟨e₁, e₂, e₃⟩, hmem, hmin_t⟩ :=
    Finset.exists_min_image Triples (fun t ↦ (t.2.2.1.1 + t.2.2.2.1) - (t.1.1.1 + t.1.2.1))
      hTriples_ne
  simp only [Triples, Finset.mem_filter, Finset.mem_product] at hmem
  obtain ⟨⟨he₁, he₂, he₃⟩, h12, h23⟩ := hmem
  have h12_le := hsum_ord he₁ he₂ h12
  have h23_le := hsum_ord he₂ he₃ h23
  have ha₁ : G.Adj (Px.getVert e₁.1.1) (Py.getVert e₁.2.1) := (Finset.mem_filter.mp he₁).2
  have ha₂ : G.Adj (Px.getVert e₂.1.1) (Py.getVert e₂.2.1) := (Finset.mem_filter.mp he₂).2
  have ha₃ : G.Adj (Px.getVert e₃.1.1) (Py.getVert e₃.2.1) := (Finset.mem_filter.mp he₃).2
  have honly3 : ∀ i j, e₁.1.1 ≤ i → i ≤ e₃.1.1 → e₁.2.1 ≤ j → j ≤ e₃.2.1 →
      G.Adj (Px.getVert i) (Py.getVert j) →
      (i = e₁.1.1 ∧ j = e₁.2.1) ∨ (i = e₂.1.1 ∧ j = e₂.2.1) ∨ (i = e₃.1.1 ∧ j = e₃.2.1) := by
    intro i j hi1 hi3 hj1 hj3 hadj
    have hi_lt : i < Px.length + 1 := Nat.lt_succ_of_le (hi3.trans (Nat.lt_succ_iff.mp e₃.1.2))
    have hj_lt : j < Py.length + 1 := Nat.lt_succ_of_le (hj3.trans (Nat.lt_succ_iff.mp e₃.2.2))
    let e : Fin (Px.length + 1) × Fin (Py.length + 1) := (⟨i, hi_lt⟩, ⟨j, hj_lt⟩)
    have he : e ∈ E_idx := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩
    by_cases h1 : i + j = e₁.1.1 + e₁.2.1
    · have := hsum_inj he he₁ h1
      exact Or.inl ⟨congrArg (fun p ↦ p.1.1) this, congrArg (fun p ↦ p.2.1) this⟩
    · by_cases h2 : i + j = e₂.1.1 + e₂.2.1
      · have := hsum_inj he he₂ h2
        exact Or.inr (Or.inl ⟨congrArg (fun p ↦ p.1.1) this, congrArg (fun p ↦ p.2.1) this⟩)
      · by_cases h3 : i + j = e₃.1.1 + e₃.2.1
        · have := hsum_inj he he₃ h3
          exact Or.inr (Or.inr ⟨congrArg (fun p ↦ p.1.1) this, congrArg (fun p ↦ p.2.1) this⟩)
        · exfalso
          by_cases hlt2 : i + j < e₂.1.1 + e₂.2.1
          · have ht : (e₁, e, e₂) ∈ Triples := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨he₁, Finset.mem_product.mpr ⟨he, he₂⟩⟩,
                show e₁.1.1 + e₁.2.1 < i + j by omega, hlt2⟩
            have hle := hmin_t (e₁, e, e₂) ht; dsimp only [e] at hle; omega
          · have ht : (e₂, e, e₃) ∈ Triples := Finset.mem_filter.mpr
              ⟨Finset.mem_product.mpr ⟨he₂, Finset.mem_product.mpr ⟨he, he₃⟩⟩,
                show e₂.1.1 + e₂.2.1 < i + j by omega, show i + j < e₃.1.1 + e₃.2.1 by omega⟩
            have hle := hmin_t (e₂, e, e₃) ht; dsimp only [e] at hle; omega
  have hcyc1 : ¬ (4 ∣ (e₂.1.1 - e₁.1.1) + (e₂.2.1 - e₁.2.1) + 2) := fun hdvd ↦ by
    obtain ⟨c, hc, hcl⟩ := cycle_of_two_cross_edges hPx hPy hPdisj h12_le.1
      (Nat.lt_succ_iff.mp e₂.1.2) h12_le.2 (Nat.lt_succ_iff.mp e₂.2.2) h12 ha₁ ha₂
    exact hG.2.1 ⟨_, c, hc, hcl ▸ hdvd⟩
  have hcyc2 : ¬ (4 ∣ (e₃.1.1 - e₂.1.1) + (e₃.2.1 - e₂.2.1) + 2) := fun hdvd ↦ by
    obtain ⟨c, hc, hcl⟩ := cycle_of_two_cross_edges hPx hPy hPdisj h23_le.1
      (Nat.lt_succ_iff.mp e₃.1.2) h23_le.2 (Nat.lt_succ_iff.mp e₃.2.2) h23 ha₂ ha₃
    exact hG.2.1 ⟨_, c, hc, hcl ▸ hdvd⟩
  have hcyc13 : ¬ (4 ∣ (e₃.1.1 - e₁.1.1) + (e₃.2.1 - e₁.2.1) + 2) := fun hdvd ↦ by
    obtain ⟨c, hc, hcl⟩ := cycle_of_two_cross_edges hPx hPy hPdisj (h12_le.1.trans h23_le.1)
      (Nat.lt_succ_iff.mp e₃.1.2) (h12_le.2.trans h23_le.2) (Nat.lt_succ_iff.mp e₃.2.2)
      (h12.trans h23) ha₁ ha₃
    exact hG.2.1 ⟨_, c, hc, hcl ▸ hdvd⟩
  have hgap_or : 3 ≤ (e₂.1.1 - e₁.1.1) + (e₂.2.1 - e₁.2.1) ∨
      3 ≤ (e₃.1.1 - e₂.1.1) + (e₃.2.1 - e₂.2.1) := by omega
  rcases hgap_or with hgap1 | hgap2
  · exact no_gap_ge_three_between_consecutive_cross_edges hG hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁
      hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂ hsep₁ hsep₂ hPx hPy hPdisj hcover hPx_ch hPy_ch hnc
      h12_le.1 (Nat.lt_succ_iff.mp e₂.1.2) h12_le.2 (Nat.lt_succ_iff.mp e₂.2.2) hgap1 ha₁ ha₂
      fun i j hi1 hi2 hj1 hj2 hadj ↦ by
        rcases honly3 i j hi1 (hi2.trans h23_le.1) hj1 (hj2.trans h23_le.2) hadj with
          h | h | ⟨rfl, rfl⟩
        · exact Or.inl h
        · exact Or.inr h
        · omega
  · exact no_gap_ge_three_between_consecutive_cross_edges hG hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁
      hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂ hsep₁ hsep₂ hPx hPy hPdisj hcover hPx_ch hPy_ch hnc
      h23_le.1 (Nat.lt_succ_iff.mp e₃.1.2) h23_le.2 (Nat.lt_succ_iff.mp e₃.2.2) hgap2 ha₂ ha₃
      fun i j hi2 hi3 hj2 hj3 hadj ↦ by
        rcases honly3 i j (h12_le.1.trans hi2) hi3 (h12_le.2.trans hj2) hj3 hadj with
          ⟨rfl, rfl⟩ | h | h
        · omega
        · exact Or.inl h
        · exact Or.inr h

end SubclaimTwoEdge

/-! ### 2. Claim 6: Setup and Final Edge-Count Contradiction -/

section ClaimNoGoodCut
variable {V : Type*}

private lemma exists_max_goodCut_avoiding {G : SimpleGraph V} [Fintype V] [DecidableRel G.Adj]
    (hG : IsMinCounterexample G) {x₀ y₀ : V} (hgood₀ : IsGoodCut G x₀ y₀)
    (B₀ D₀ : (G.induce ({x₀, y₀}ᶜ : Set V)).ConnectedComponent)
    (hBD₀ : B₀ ≠ D₀) (hall₀ : ∀ c, c = B₀ ∨ c = D₀) :
    ∃ (x y : V) (B H : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent),
      IsGoodCut G x y ∧
      x ∉ compVerts G {x₀, y₀} B₀ ∧ y ∉ compVerts G {x₀, y₀} B₀ ∧
      B ≠ H ∧ compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B ∧
      compVerts G {x, y} H ⊆ compVerts G {x₀, y₀} D₀ ∧
      (∀ (x' y' : V), IsGoodCut G x' y' →
        x' ∉ compVerts G {x₀, y₀} B₀ → y' ∉ compVerts G {x₀, y₀} B₀ →
        ∀ (B' : (G.induce ({x', y'}ᶜ : Set V)).ConnectedComponent),
        compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x', y'} B' →
        (compVerts G {x', y'} B').ncard ≤ (compVerts G {x, y} B).ncard) := by
  classical
  let P : ℕ → Prop := fun m ↦ ∃ (x y : V)
    (B : (G.induce ({x, y}ᶜ : Set V)).ConnectedComponent),
    IsGoodCut G x y ∧ x ∉ compVerts G {x₀, y₀} B₀ ∧ y ∉ compVerts G {x₀, y₀} B₀ ∧
    compVerts G {x₀, y₀} B₀ ⊆ compVerts G {x, y} B ∧ (compVerts G {x, y} B).ncard = m
  let S_n : Finset ℕ := (Finset.range (Fintype.card V + 1)).filter P
  have hS_ne : S_n.Nonempty := by
    refine ⟨(compVerts G {x₀, y₀} B₀).ncard, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_,
      x₀, y₀, B₀, hgood₀, fun h ↦ h.1 (Or.inl rfl), fun h ↦ h.1 (Or.inr rfl), Set.Subset.rfl, rfl⟩⟩
    have hle := Set.ncard_le_ncard (Set.subset_univ (compVerts G {x₀, y₀} B₀))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle; omega
  obtain ⟨m, hm_mem, hm_max⟩ := Finset.exists_max_image S_n id hS_ne
  obtain ⟨x, y, B, hgood, hxB₀, hyB₀, hB₀B, hBcard⟩ := (Finset.mem_filter.mp hm_mem).2
  obtain ⟨c₁, c₂, hc12, hall⟩ := exists_unique_two_components_of_isTwoCut hG hgood.1
  obtain ⟨H, hBH⟩ : ∃ H, B ≠ H :=
    (hall B).elim (fun h ↦ ⟨c₂, h ▸ hc12⟩) (fun h ↦ ⟨c₁, h ▸ hc12.symm⟩)
  have hHsub : compVerts G {x, y} H ⊆ compVerts G {x₀, y₀} D₀ := by
    intro v hvH
    have hv_notB₀ : v ∉ compVerts G {x₀, y₀} B₀ := fun hvB₀ ↦
      Set.disjoint_left.mp (disjoint_compVerts_of_ne hBH) (hB₀B hvB₀) hvH
    have h2 := clTwoConnected hG
    have hv_nx₀ : v ≠ x₀ := by
      rintro rfl
      obtain ⟨u, huB₀, hxu⟩ := exists_adj_mem_compVerts_left h2 hgood₀.1.1 B₀
      have huB : u ∈ compVerts G {x, y} B := hB₀B huB₀
      rcases mem_compVerts_or_mem_of_adj hvH hxu with huH | hu_xy
      · exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBH) huB huH
      · exact huB.1 hu_xy
    have hv_ny₀ : v ≠ y₀ := by
      rintro rfl
      obtain ⟨u, huB₀, hyu⟩ := exists_adj_mem_compVerts_right h2 hgood₀.1.1 B₀
      have huB : u ∈ compVerts G {x, y} B := hB₀B huB₀
      rcases mem_compVerts_or_mem_of_adj hvH hyu with huH | hu_xy
      · exact Set.disjoint_left.mp (disjoint_compVerts_of_ne hBH) huB huH
      · exact huB.1 hu_xy
    have hv_n0 : v ∉ ({x₀, y₀} : Set V) := fun h ↦ h.elim hv_nx₀ hv_ny₀
    let cv := (G.induce ({x₀, y₀}ᶜ : Set V)).connectedComponentMk ⟨v, hv_n0⟩
    rcases hall₀ cv with hcv | hcv
    · exact (hv_notB₀ ⟨hv_n0, hcv⟩).elim
    · exact ⟨hv_n0, hcv⟩
  refine ⟨x, y, B, H, hgood, hxB₀, hyB₀, hBH, hB₀B, hHsub, fun x' y' hg' hx' hy' B' hB' ↦ ?_⟩
  rw [hBcard]
  have hmem' : (compVerts G {x', y'} B').ncard ∈ S_n := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ?_, x', y', B', hg', hx', hy', hB', rfl⟩
    have hle := Set.ncard_le_ncard (Set.subset_univ (compVerts G {x', y'} B'))
    rw [Set.ncard_univ, Nat.card_eq_fintype_card] at hle; omega
  exact hm_max _ hmem'

private lemma exists_min_disjoint_paths {G : SimpleGraph V} [Finite V]
    (h2 : G.IsVertexConnected 2) {x₁ y₁ x₂ y₂ : V} (h1 : x₁ ≠ y₁) (h2ne : x₂ ≠ y₂) :
    ∃ (b₁ b₂ : V) (Px : G.Walk x₁ b₁) (Py : G.Walk y₁ b₂),
      ((b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂)) ∧
      Px.IsPath ∧ Py.IsPath ∧ (∀ z ∈ Px.support, z ∉ Py.support) ∧
      ∀ {c₁ c₂ : V}, ((c₁ = x₂ ∧ c₂ = y₂) ∨ (c₁ = y₂ ∧ c₂ = x₂)) →
        ∀ (p₁ : G.Walk x₁ c₁) (p₂ : G.Walk y₁ c₂), p₁.IsPath → p₂.IsPath →
          (∀ z ∈ p₁.support, z ∉ p₂.support) → Px.length + Py.length ≤ p₁.length + p₂.length := by
  classical
  have hsep : ∀ S : Set V, G.IsABSeparator {x₁, y₁} {x₂, y₂} S → 2 ≤ S.ncard := by
    intro S hS; by_contra hlt
    have hle1 : S.ncard ≤ 1 := by omega
    rcases (Set.ncard_le_one_iff_eq (hs := Set.toFinite S)).mp hle1 with rfl | ⟨w, rfl⟩
    · have hpre : (G.induce (∅ᶜ : Set V)).Preconnected := (isVertexConnected_iff.mp h2).2 (by simp)
      obtain ⟨p⟩ := hpre ⟨x₁, by simp⟩ ⟨x₂, by simp⟩
      let ι : G.induce (∅ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
      obtain ⟨_, _, hz⟩ := hS (Or.inl rfl) (Or.inl rfl) (p.map ι)
      exact hz
    · obtain ⟨a, haA, haw⟩ : ∃ a ∈ ({x₁, y₁} : Set V), a ≠ w :=
        (em (x₁ = w)).elim (fun h ↦ ⟨y₁, Or.inr rfl, fun hy ↦ h1 (h.trans hy.symm)⟩)
          (fun h ↦ ⟨x₁, Or.inl rfl, h⟩)
      obtain ⟨b, hbB, hbw⟩ : ∃ b ∈ ({x₂, y₂} : Set V), b ≠ w :=
        (em (x₂ = w)).elim (fun h ↦ ⟨y₂, Or.inr rfl, fun hy ↦ h2ne (h.trans hy.symm)⟩)
          (fun h ↦ ⟨x₂, Or.inl rfl, h⟩)
      have hpre : (G.induce ({w}ᶜ : Set V)).Preconnected :=
        (isVertexConnected_iff.mp h2).2 (by simp)
      obtain ⟨p⟩ := hpre ⟨a, Set.mem_compl_singleton_iff.mpr haw⟩
        ⟨b, Set.mem_compl_singleton_iff.mpr hbw⟩
      let ι : G.induce ({w}ᶜ : Set V) →g G := ⟨Subtype.val, fun h ↦ h⟩
      obtain ⟨z, hz, hzw⟩ := hS haA hbB (p.map ι)
      rw [Walk.support_map, List.mem_map] at hz
      obtain ⟨⟨_, hz'⟩, _, rfl⟩ := hz
      exact Set.mem_compl_singleton_iff.mp hz' (Set.mem_singleton_iff.mp hzw)
  obtain ⟨a, b, p, ha, hb, hp, hdisj⟩ := exists_disjoint_paths_menger G {x₁, y₁} {x₂, y₂} 2 hsep
  have ha01 : a 0 ≠ a 1 := fun h ↦ hdisj 0 1 (by decide) (a 0)
    (Walk.start_mem_support (p 0)) (by rw [h]; exact Walk.start_mem_support (p 1))
  have hb01 : b 0 ≠ b 1 := fun h ↦ hdisj 0 1 (by decide) (b 0)
    (Walk.end_mem_support (p 0)) (by rw [h]; exact Walk.end_mem_support (p 1))
  let Q : ℕ → Prop := fun m ↦ ∃ (b₁ b₂ : V) (p₁ : G.Walk x₁ b₁) (p₂ : G.Walk y₁ b₂),
    ((b₁ = x₂ ∧ b₂ = y₂) ∨ (b₁ = y₂ ∧ b₂ = x₂)) ∧
    p₁.IsPath ∧ p₂.IsPath ∧ (∀ z ∈ p₁.support, z ∉ p₂.support) ∧ p₁.length + p₂.length = m
  have hQ_ex : ∃ m, Q m := by
    have ha0 := ha 0; have ha1 := ha 1; have hb0 := hb 0; have hb1 := hb 1
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha0 ha1 hb0 hb1
    rcases ha0 with h0 | h0 <;> rcases ha1 with h1' | h1'
    · exact (ha01 (h0.trans h1'.symm)).elim
    · refine ⟨(p 0).length + (p 1).length, b 0, b 1, (p 0).copy h0 rfl, (p 1).copy h1' rfl,
        ?_, (Walk.isPath_copy ..).mpr (hp 0), (Walk.isPath_copy ..).mpr (hp 1),
        fun z hz1 hz2 ↦ hdisj 0 1 (by decide) z
          (by rwa [Walk.support_copy] at hz1) (by rwa [Walk.support_copy] at hz2),
        by simp⟩
      rcases hb0 with hb0' | hb0' <;> rcases hb1 with hb1' | hb1'
      · exact (hb01 (hb0'.trans hb1'.symm)).elim
      · exact Or.inl ⟨hb0', hb1'⟩
      · exact Or.inr ⟨hb0', hb1'⟩
      · exact (hb01 (hb0'.trans hb1'.symm)).elim
    · refine ⟨(p 1).length + (p 0).length, b 1, b 0, (p 1).copy h1' rfl, (p 0).copy h0 rfl,
        ?_, (Walk.isPath_copy ..).mpr (hp 1), (Walk.isPath_copy ..).mpr (hp 0),
        fun z hz1 hz2 ↦ hdisj 1 0 (by decide) z
          (by rwa [Walk.support_copy] at hz1) (by rwa [Walk.support_copy] at hz2),
        by simp⟩
      rcases hb0 with hb0' | hb0' <;> rcases hb1 with hb1' | hb1'
      · exact (hb01 (hb0'.trans hb1'.symm)).elim
      · exact Or.inr ⟨hb1', hb0'⟩
      · exact Or.inl ⟨hb1', hb0'⟩
      · exact (hb01 (hb0'.trans hb1'.symm)).elim
    · exact (ha01 (h0.trans h1'.symm)).elim
  obtain ⟨b₁, b₂, Px, Py, hb_eq, hPx, hPy, hPdisj, hlen⟩ := Nat.find_spec hQ_ex
  refine ⟨b₁, b₂, Px, Py, hb_eq, hPx, hPy, hPdisj, fun {c₁ c₂} hc p₁ p₂ hp₁ hp₂ hd ↦ ?_⟩
  rw [hlen]
  exact Nat.find_min' hQ_ex ⟨c₁, c₂, p₁, p₂, hc, hp₁, hp₂, hd, rfl⟩

private lemma card_edges_in_chordless_path_le {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {a b : V} {p : G.Walk a b}
    (hch : ∀ {i j : ℕ}, i < j → j ≤ p.length → G.Adj (p.getVert i) (p.getVert j) → j = i + 1) :
    (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ p.support).card ≤ p.length := by
  classical
  let img := (Finset.univ : Finset (Fin p.length)).image
    fun i ↦ s(p.getVert i.1, p.getVert (i.1 + 1))
  calc (G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ p.support).card
      ≤ img.card := Finset.card_le_card fun e he ↦ by
        simp only [Finset.mem_filter, mem_edgeFinset] at he
        induction e using Sym2.ind with | _ u v =>
        obtain ⟨i, hiu, hi⟩ := Walk.mem_support_iff_exists_getVert.mp
          (he.2 u (Sym2.mem_mk_left u v))
        obtain ⟨j, hjv, hj⟩ := Walk.mem_support_iff_exists_getVert.mp
          (he.2 v (Sym2.mem_mk_right u v))
        subst hiu; subst hjv
        rcases adj_getVert_abs_eq_one hch hi hj he.1 with rfl | rfl
        · exact Finset.mem_image.mpr ⟨⟨i, by omega⟩, Finset.mem_univ _, rfl⟩
        · exact Finset.mem_image.mpr ⟨⟨j, by omega⟩, Finset.mem_univ _, Sym2.eq_swap⟩
    _ ≤ (Finset.univ : Finset (Fin p.length)).card := Finset.card_image_le
    _ = p.length := by simp

private lemma card_cross_edges_le_one_of_len_one {G : SimpleGraph V} [Fintype V] [DecidableEq V]
    [DecidableRel G.Adj] {x₁ y₁ x₂ y₂ : V} {Px : G.Walk x₁ x₂} {Py : G.Walk y₁ y₂}
    (hlen : Px.length + Py.length = 1) (hnot : ¬ G.Adj x₁ y₁ ∨ ¬ G.Adj x₂ y₂) :
    (G.edgeFinset.filter fun e ↦ ∃ u ∈ Px.support, ∃ v ∈ Py.support, e = s(u, v)).card ≤ 1 := by
  classical
  have hsub : (G.edgeFinset.filter fun e ↦ ∃ u ∈ Px.support, ∃ v ∈ Py.support, e = s(u, v)) ⊆
      ({s(x₁, y₁), s(x₂, y₂)} : Finset (Sym2 V)) := by
    intro e he
    simp only [Finset.mem_filter, mem_edgeFinset] at he
    obtain ⟨_, u, hu, v, hv, rfl⟩ := he
    obtain ⟨i, rfl, hi⟩ := Walk.mem_support_iff_exists_getVert.mp hu
    obtain ⟨j, rfl, hj⟩ := Walk.mem_support_iff_exists_getVert.mp hv
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_cases hx0 : Px.length = 0
    · have hi0 : i = 0 := by omega
      have hxu : Px.getVert i = x₁ := by rw [hi0, Walk.getVert_zero]
      have hx12 : x₁ = x₂ := by rw [← Px.getVert_zero, ← hx0, Walk.getVert_length]
      by_cases hj0 : j = 0
      · exact Or.inl (by rw [hxu, hj0, Walk.getVert_zero])
      · have hj1 : j = Py.length := by omega
        exact Or.inr (by rw [hxu, hx12, hj1, Walk.getVert_length])
    · have hy0 : Py.length = 0 := by omega
      have hj0 : j = 0 := by omega
      have hyv : Py.getVert j = y₁ := by rw [hj0, Walk.getVert_zero]
      have hy12 : y₁ = y₂ := by rw [← Py.getVert_zero, ← hy0, Walk.getVert_length]
      by_cases hi0 : i = 0
      · exact Or.inl (by rw [hi0, Walk.getVert_zero, hyv])
      · have hi1 : i = Px.length := by omega
        exact Or.inr (by rw [hi1, Walk.getVert_length, hyv, hy12])
  rcases hnot with hn1 | hn2
  · calc _ ≤ ({s(x₂, y₂)} : Finset (Sym2 V)).card := Finset.card_le_card fun e he ↦ by
          have h12 := hsub he
          simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢
          exact h12.resolve_left fun h ↦
            hn1 (by simpa [h] using mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      _ = 1 := Finset.card_singleton _
  · calc _ ≤ ({s(x₁, y₁)} : Finset (Sym2 V)).card := Finset.card_le_card fun e he ↦ by
          have h12 := hsub he
          simp only [Finset.mem_insert, Finset.mem_singleton] at h12 ⊢
          exact h12.resolve_right fun h ↦
            hn2 (by simpa [h] using mem_edgeFinset.mp (Finset.mem_filter.mp he).1)
      _ = 1 := Finset.card_singleton _

/-- **Claim 6**: a minimal counterexample $G$ has no good $2$-cut. -/
theorem clNoGoodCut {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : IsMinCounterexample G)
    (x₀ y₀ : V) : ¬ IsGoodCut G x₀ y₀ := by
  classical
  intro hgood₀
  obtain ⟨B₀, D₀, hBD₀, hall₀⟩ := exists_unique_two_components_of_isTwoCut hG hgood₀.1
  obtain ⟨x₁, y₁, B₁, H₁, hgood₁, hx₁B₀, hy₁B₀, hB₁H₁, hB₀B₁, hH₁sub, hmax₁⟩ :=
    exists_max_goodCut_avoiding hG hgood₀ B₀ D₀ hBD₀ hall₀
  obtain ⟨x₂', y₂', B₂, H₂, hgood₂', hx₂D₀, hy₂D₀, hB₂H₂, hD₀B₂, hH₂sub, hmax₂⟩ :=
    exists_max_goodCut_avoiding hG hgood₀ D₀ B₀ hBD₀.symm fun c ↦ (hall₀ c).symm
  have hT₁ : IsT1Construction G x₁ y₁ (compVerts G {x₁, y₁} H₁) ∨
      IsT2UpToSwitch G x₁ y₁ (compVerts G {x₁, y₁} H₁) :=
    clGoodCut hG B₀ hgood₁ B₁ H₁ hB₁H₁ hB₀B₁ hmax₁
  have hT₂' : IsT1Construction G x₂' y₂' (compVerts G {x₂', y₂'} H₂) ∨
      IsT2UpToSwitch G x₂' y₂' (compVerts G {x₂', y₂'} H₂) :=
    clGoodCut hG D₀ hgood₂' B₂ H₂ hB₂H₂ hD₀B₂ hmax₂
  let U₁ : Set V := compVerts G {x₁, y₁} H₁
  let U₂ : Set V := compVerts G {x₂', y₂'} H₂
  have hUdisj : Disjoint U₁ U₂ :=
    (disjoint_compVerts_of_ne hBD₀.symm).mono hH₁sub hH₂sub
  have hx₁U₁ : x₁ ∉ U₁ := fun h ↦ h.1 (Or.inl rfl)
  have hy₁U₁ : y₁ ∉ U₁ := fun h ↦ h.1 (Or.inr rfl)
  have hx₁U₂ : x₁ ∉ U₂ := fun h ↦ hx₁B₀ (hH₂sub h)
  have hy₁U₂ : y₁ ∉ U₂ := fun h ↦ hy₁B₀ (hH₂sub h)
  have hsep₁ : ∀ u ∈ U₁, ∀ v, G.Adj u v → v ∈ U₁ ∨ v = x₁ ∨ v = y₁ := fun u hu v huv ↦ by
    rcases mem_compVerts_or_mem_of_adj hu huv with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  obtain ⟨x₂, y₂, Px, Py, hxy₂_eq, hPx, hPy, hPdisj, hmin'⟩ :=
    exists_min_disjoint_paths (clTwoConnected hG) hgood₁.1.1 hgood₂'.1.1
  have hmin : ∀ {c₁ c₂ : V}, ((c₁ = x₂ ∧ c₂ = y₂) ∨ (c₁ = y₂ ∧ c₂ = x₂)) →
      ∀ (p₁ : G.Walk x₁ c₁) (p₂ : G.Walk y₁ c₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Px.length + Py.length ≤ p₁.length + p₂.length := by
    intro c₁ c₂ hc
    refine hmin' ?_
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hc
    · exact hc.symm
  have hx₂U₂ : x₂ ∉ U₂ := by
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ h.1 (Or.inl rfl)
    · exact fun h ↦ h.1 (Or.inr rfl)
  have hy₂U₂ : y₂ ∉ U₂ := by
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ h.1 (Or.inr rfl)
    · exact fun h ↦ h.1 (Or.inl rfl)
  have hx₂U₁ : x₂ ∉ U₁ := by
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hx₂D₀ (hH₁sub h)
    · exact fun h ↦ hy₂D₀ (hH₁sub h)
  have hy₂U₁ : y₂ ∉ U₁ := by
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact fun h ↦ hy₂D₀ (hH₁sub h)
    · exact fun h ↦ hx₂D₀ (hH₁sub h)
  have hsep₂ : ∀ u ∈ U₂, ∀ v, G.Adj u v → v ∈ U₂ ∨ v = x₂ ∨ v = y₂ := by
    intro u hu v huv
    rcases mem_compVerts_or_mem_of_adj hu huv with h | h | h
    · exact Or.inl h
    · rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Or.inr (Or.inr h)
      · exact Or.inr (Or.inl h)
  have hT₂ : IsT1Construction G x₂ y₂ U₂ ∨ IsT2UpToSwitch G x₂ y₂ U₂ := by
    rcases hxy₂_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hT₂'
    · exact hT₂'.imp IsT1Construction.symm.mp IsT2UpToSwitch.symm.mp
  have hcover := clNoComponent hG hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
    hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj
  have hcross_le2 := clTwoEdge hG hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
    hUdisj hsep₁ hsep₂ hT₁ hT₂ hPx hPy hPdisj hmin
  have hp₁U₁ : ∀ z ∈ Px.support, z ∉ U₁ := disjoint_path_notMem_sep hx₁U₁ hx₂U₁ hsep₁ hPx hPdisj
  have hp₂U₁ : ∀ z ∈ Py.support, z ∉ U₁ :=
    disjoint_path_notMem_sep hy₁U₁ hy₂U₁ (fun u hu v huv ↦ (hsep₁ u hu v huv).imp_right Or.symm)
      hPy (fun z h2 h1 ↦ hPdisj z h1 h2)
  have hp₁U₂ : ∀ z ∈ Px.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := Py.reverse) hx₂U₂ hx₁U₂ hsep₂ hPx.reverse
      (fun w h1 h2 ↦ hPdisj w (by simpa using h1) (by simpa using h2)) z (by simpa using hz)
  have hp₂U₂ : ∀ z ∈ Py.support, z ∉ U₂ := fun z hz ↦
    disjoint_path_notMem_sep (p₂ := Px.reverse) hy₂U₂ hy₁U₂
      (fun u hu v huv ↦ (hsep₂ u hu v huv).imp_right Or.symm)
      hPy.reverse (fun w h2 h1 ↦ hPdisj w (by simpa using h1) (by simpa using h2))
      z (by simpa using hz)
  let U₁f : Finset V := U₁.toFinset
  let U₂f : Finset V := U₂.toFinset
  let Pxf : Finset V := Px.support.toFinset
  let Pyf : Finset V := Py.support.toFinset
  have hU₁f_coe : (U₁f : Set V) = U₁ := Set.coe_toFinset U₁
  have hU₂f_coe : (U₂f : Set V) = U₂ := Set.coe_toFinset U₂
  have hU₁f_card : U₁f.card = U₁.ncard := by rw [← hU₁f_coe, Set.ncard_coe_finset]
  have hU₂f_card : U₂f.card = U₂.ncard := by rw [← hU₂f_coe, Set.ncard_coe_finset]
  have hPxf_card : Pxf.card = Px.length + 1 := by
    rw [List.toFinset_card_of_nodup hPx.support_nodup, Walk.length_support]
  have hPyf_card : Pyf.card = Py.length + 1 := by
    rw [List.toFinset_card_of_nodup hPy.support_nodup, Walk.length_support]
  have hdisj_12 : Disjoint U₁f U₂f := Finset.disjoint_left.mpr fun z h1 h2 ↦
    Set.disjoint_left.mp hUdisj (Set.mem_toFinset.mp h1) (Set.mem_toFinset.mp h2)
  have hdisj_12_x : Disjoint (U₁f ∪ U₂f) Pxf := Finset.disjoint_left.mpr fun z h12 hx ↦ by
    rcases Finset.mem_union.mp h12 with h1 | h2
    · exact hp₁U₁ z (List.mem_toFinset.mp hx) (Set.mem_toFinset.mp h1)
    · exact hp₁U₂ z (List.mem_toFinset.mp hx) (Set.mem_toFinset.mp h2)
  have hdisj_12x_y : Disjoint (U₁f ∪ U₂f ∪ Pxf) Pyf := Finset.disjoint_left.mpr fun z h12x hy ↦ by
    rcases Finset.mem_union.mp h12x with h12 | hx
    · rcases Finset.mem_union.mp h12 with h1 | h2
      · exact hp₂U₁ z (List.mem_toFinset.mp hy) (Set.mem_toFinset.mp h1)
      · exact hp₂U₂ z (List.mem_toFinset.mp hy) (Set.mem_toFinset.mp h2)
    · exact hPdisj z (List.mem_toFinset.mp hx) (List.mem_toFinset.mp hy)
  have huniv_eq : U₁f ∪ U₂f ∪ Pxf ∪ Pyf = Finset.univ := by
    ext v; simp only [Finset.mem_union, Finset.mem_univ, iff_true, U₁f, U₂f, Pxf, Pyf,
      Set.mem_toFinset, List.mem_toFinset]
    rcases hcover v with h | h | h | h
    · exact Or.inl (Or.inl (Or.inl h))
    · exact Or.inl (Or.inl (Or.inr h))
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hV_card : Fintype.card V = U₁.ncard + U₂.ncard + Px.length + Py.length + 2 := by
    rw [← Finset.card_univ, ← huniv_eq, Finset.card_union_of_disjoint hdisj_12x_y,
      Finset.card_union_of_disjoint hdisj_12_x, Finset.card_union_of_disjoint hdisj_12,
      hU₁f_card, hU₂f_card, hPxf_card, hPyf_card]
    omega
  let E₁ := G.edgeFinset.filter fun e ↦ ∃ u ∈ U₁f, u ∈ e
  let E₂ := G.edgeFinset.filter fun e ↦ ∃ u ∈ U₂f, u ∈ e
  let Ex := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ Px.support
  let Ey := G.edgeFinset.filter fun e ↦ ∀ w ∈ e, w ∈ Py.support
  let Ec := G.edgeFinset.filter fun e ↦ ∃ u ∈ Px.support, ∃ v ∈ Py.support, e = s(u, v)
  have hE_sub : G.edgeFinset ⊆ E₁ ∪ E₂ ∪ Ex ∪ Ey ∪ Ec := by
    intro e he; induction e using Sym2.ind with | _ a b =>
    simp only [Finset.mem_union, E₁, E₂, Ex, Ey, Ec, Finset.mem_filter]
    by_cases ha1 : a ∈ U₁f
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, a, ha1, Sym2.mem_mk_left a b⟩)))
    by_cases hb1 : b ∈ U₁f
    · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨he, b, hb1, Sym2.mem_mk_right a b⟩)))
    by_cases ha2 : a ∈ U₂f
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, a, ha2, Sym2.mem_mk_left a b⟩)))
    by_cases hb2 : b ∈ U₂f
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨he, b, hb2, Sym2.mem_mk_right a b⟩)))
    have haP : a ∈ Px.support ∨ a ∈ Py.support := by
      rcases hcover a with h | h | h | h
      · exact (ha1 (Set.mem_toFinset.mpr h)).elim
      · exact (ha2 (Set.mem_toFinset.mpr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    have hbP : b ∈ Px.support ∨ b ∈ Py.support := by
      rcases hcover b with h | h | h | h
      · exact (hb1 (Set.mem_toFinset.mpr h)).elim
      · exact (hb2 (Set.mem_toFinset.mpr h)).elim
      · exact Or.inl h
      · exact Or.inr h
    rcases haP with ha | ha <;> rcases hbP with hb | hb
    · exact Or.inl (Or.inl (Or.inr ⟨he, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ ha) (· ▸ hb)⟩))
    · exact Or.inr ⟨he, a, ha, b, hb, rfl⟩
    · exact Or.inr ⟨he, b, hb, a, ha, Sym2.eq_swap⟩
    · exact Or.inl (Or.inr ⟨he, fun w hw ↦ (Sym2.mem_iff.mp hw).elim (· ▸ ha) (· ▸ hb)⟩)
  have hmin_swap : ∀ {c₁ c₂ : V}, ((c₁ = y₂ ∧ c₂ = x₂) ∨ (c₁ = x₂ ∧ c₂ = y₂)) →
      ∀ (p₁ : G.Walk y₁ c₁) (p₂ : G.Walk x₁ c₂), p₁.IsPath → p₂.IsPath →
        (∀ z ∈ p₁.support, z ∉ p₂.support) → Py.length + Px.length ≤ p₁.length + p₂.length := by
    intro c₁ c₂ hc p₁ p₂ hp₁ hp₂ hd
    have hle := hmin (hc.elim (fun ⟨h1, h2⟩ ↦ Or.inl ⟨h2, h1⟩) (fun ⟨h1, h2⟩ ↦ Or.inr ⟨h2, h1⟩))
      p₂ p₁ hp₂ hp₁ (fun z h2 h1 ↦ hd z h1 h2)
    omega
  have hEx_le : Ex.card ≤ Px.length := card_edges_in_chordless_path_le fun hij hj hadj ↦
    adj_getVert_eq_succ_of_min_paths hPx hPy hPdisj hmin hij hj hadj
  have hEy_le : Ey.card ≤ Py.length := card_edges_in_chordless_path_le fun hij hj hadj ↦
    adj_getVert_eq_succ_of_min_paths hPy hPx (fun z h2 h1 ↦ hPdisj z h1 h2) hmin_swap hij hj hadj
  have hE_le : G.edgeFinset.card ≤
      incidentEdgeCount G U₁f + incidentEdgeCount G U₂f + Px.length + Py.length + Ec.card := by
    have h1 := Finset.card_le_card hE_sub
    have h2 := Finset.card_union_le (E₁ ∪ E₂ ∪ Ex ∪ Ey) Ec
    have h3 := Finset.card_union_le (E₁ ∪ E₂ ∪ Ex) Ey
    have h4 := Finset.card_union_le (E₁ ∪ E₂) Ex
    have h5 := Finset.card_union_le E₁ E₂
    have hE1 : E₁.card = incidentEdgeCount G U₁f := rfl
    have hE2 : E₂.card = incidentEdgeCount G U₂f := rfl
    omega
  have hEc2 : Ec.card ≤ 2 := hcross_le2
  have hgt := hG.lt_card_edgeFinset_nat
  have h8 := hG.1
  rcases hT₁ with h1 | h1 <;> rcases hT₂ with h2 | h2
  · have hmod := clEquiv_mod_four hG.2.1 hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
      hUdisj hsep₁ hsep₂ (Or.inl rfl) (Or.inl rfl)
      h1.exists_paths_len_one_two h2.exists_paths_len_one_two hPx hPy hPdisj
    have hc1 : U₁.ncard = 1 := h1.card_eq_one
    have hc2 : U₂.ncard = 1 := h2.card_eq_one
    have he1 := h1.incidentEdgeCount_eq_two hU₁f_coe hsep₁
    have he2 := h2.incidentEdgeCount_eq_two hU₂f_coe hsep₂
    rw [hc1, hc2] at hV_card; rw [he1, he2] at hE_le; omega
  · have hmod := clEquiv_mod_four hG.2.1 hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
      hUdisj hsep₁ hsep₂ (Or.inl rfl) (Or.inr rfl)
      h1.exists_paths_len_one_two h2.exists_paths_len_three_four hPx hPy hPdisj
    have hc1 : U₁.ncard = 1 := h1.card_eq_one
    have hc2 : U₂.ncard = 4 := h2.card_eq_four
    have he1 := h1.incidentEdgeCount_eq_two hU₁f_coe hsep₁
    have he2 := h2.incidentEdgeCount_eq_seven hU₂f_coe hsep₂
    rw [hc1, hc2] at hV_card; rw [he1, he2] at hE_le
    by_cases hs1 : Px.length + Py.length = 1
    · have hEc1 : Ec.card ≤ 1 := card_cross_edges_le_one_of_len_one hs1 (Or.inr h2.not_adj)
      omega
    · omega
  · have hmod := clEquiv_mod_four hG.2.1 hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
      hUdisj hsep₁ hsep₂ (Or.inr rfl) (Or.inl rfl)
      h1.exists_paths_len_three_four h2.exists_paths_len_one_two hPx hPy hPdisj
    have hc1 : U₁.ncard = 4 := h1.card_eq_four
    have hc2 : U₂.ncard = 1 := h2.card_eq_one
    have he1 := h1.incidentEdgeCount_eq_seven hU₁f_coe hsep₁
    have he2 := h2.incidentEdgeCount_eq_two hU₂f_coe hsep₂
    rw [hc1, hc2] at hV_card; rw [he1, he2] at hE_le
    by_cases hs1 : Px.length + Py.length = 1
    · have hEc1 : Ec.card ≤ 1 := card_cross_edges_le_one_of_len_one hs1 (Or.inl h1.not_adj)
      omega
    · omega
  · have hmod := clEquiv_mod_four hG.2.1 hgood₁.1.1 hx₁U₁ hx₂U₁ hy₁U₁ hy₂U₁ hx₁U₂ hx₂U₂ hy₁U₂ hy₂U₂
      hUdisj hsep₁ hsep₂ (Or.inr rfl) (Or.inr rfl)
      h1.exists_paths_len_three_four h2.exists_paths_len_three_four hPx hPy hPdisj
    have hc1 : U₁.ncard = 4 := h1.card_eq_four
    have hc2 : U₂.ncard = 4 := h2.card_eq_four
    have he1 := h1.incidentEdgeCount_eq_seven hU₁f_coe hsep₁
    have he2 := h2.incidentEdgeCount_eq_seven hU₂f_coe hsep₂
    rw [hc1, hc2] at hV_card; rw [he1, he2] at hE_le; omega

end ClaimNoGoodCut

end Papers.arxiv_2312_09999
