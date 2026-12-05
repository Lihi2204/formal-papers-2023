module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Quentin Dubroff, Benjamin Gunby, Bhargav Narayanan, and Sam Spiro, "Clique Supersaturation",
arXiv:2312.08265 (2023), https://arxiv.org/abs/2312.08265, published in SIAM J. Discrete Math.
(2025), DOI https://doi.org/10.1137/24m1642172. Original paper copyright (c) 2025 the authors,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the authors is
implied. See README.md. -/

public import Papers.arxiv_2312_08265.Defs
public import Papers.arxiv_2312_08265.Preliminaries

import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# Clique-Union Obstructions for `K_{s, t}` Clique Supersaturation (`arXiv:2312.08265`)

This module formalizes Section 4 of Dubroff–Gunby–Narayanan–Spiro,
*Clique Supersaturation* (`Temp_Clique_Supersaturation.tex`,
`arXiv:2312.08265`, SIAM J. Discrete Math. 2025), isolated inside
`namespace Papers.arxiv_2312_08265`.

When $2 \le s \le t$ and $2 \le r \le (2st - s - t) / (s + t - 2)$, any $n$-vertex graph $G$
formed as the union of $u$ cliques of size $m$ in which every edge belongs to at most $M$ cliques
and $u m^r = k n^{r - \binom{r}{2} / s}$ ($k \ge k_0$) must contain
$\Omega(k^{st / \binom{r}{2}} n^s)$ unlabelled copies of $K_{s, t}$, ruling out bounded-overlap
clique-union constructions below the random-clique threshold.

## Main declarations

- `union_of_cliques_kst_obstruction`: the lower bound
  `c * k ^ (s * t / r.choose 2) * n ^ s ≤ G.copyCount (completeBipartiteGraph (Fin s) (Fin t))`
  for bounded-overlap unions of `m`-cliques.
- `disjoint_cliques_satisfy_obstruction_hypotheses`: concrete non-vacuity verification that
  pairwise-disjoint `m`-cliques in `Fin (u * m)` satisfy all structural hypotheses with `M = 1`.

## Source correspondence

Corresponds to `Temp_Clique_Supersaturation.tex`:

- Lines 618–628: `union_of_cliques_kst_obstruction`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph

/-! ### 1. Basic Edge-Count and Parameter Bounds for Unions of Cliques -/

section CliqueUnionBounds

private lemma m_le_n_of_clique_family {n u m : ℕ} {𝒞 : Finset (Finset (Fin n))}
    (hu : 1 ≤ u) (h𝒞_card : 𝒞.card = u) (h𝒞_size : ∀ C ∈ 𝒞, C.card = m) :
    m ≤ n := by
  obtain ⟨C₀, hC₀⟩ := Finset.card_pos.mp (by omega : 0 < 𝒞.card)
  calc m = C₀.card := (h𝒞_size C₀ hC₀).symm
    _ ≤ Fintype.card (Fin n) := Finset.card_le_univ C₀
    _ = n := Fintype.card_fin n

private lemma card_ordered_adj_le_two_mul_ncard_edgeSet {n : ℕ} (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] :
    ((Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2).card ≤
      2 * G.edgeSet.ncard := by
  let S := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2
  let π : Fin n × Fin n → Sym2 (Fin n) := fun p ↦ s(p.1, p.2)
  have himg : S.image π ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp he
    exact G.mem_edgeFinset.mpr (Finset.mem_filter.mp hp).2
  have hfib : ∀ e ∈ S.image π, (S.filter fun p ↦ π p = e).card ≤ 2 := by
    intro e he
    obtain ⟨p₀, _, rfl⟩ := Finset.mem_image.mp he
    have hsub : (S.filter fun p ↦ π p = π p₀) ⊆ ({(p₀.1, p₀.2), (p₀.2, p₀.1)} : Finset _) := by
      intro p hp
      have heq : s(p.1, p.2) = s(p₀.1, p₀.2) := (Finset.mem_filter.mp hp).2
      rcases Sym2.eq_iff.mp heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact Finset.mem_insert.mpr (Or.inl (Prod.ext h1 h2))
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Prod.ext h1 h2)))
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have hmul := Finset.card_le_mul_card_image S 2 hfib
  rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
  exact hmul.trans (Nat.mul_le_mul_left 2 (Finset.card_le_card himg))

private lemma u_mul_m_sq_le_four_mul_M_mul_ncard_edgeSet {n u m : ℕ} (hm : 2 ≤ m)
    {M : ℝ} (hM : 1 ≤ M) {G : SimpleGraph (Fin n)} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_card : 𝒞.card = u) (h𝒞_size : ∀ C ∈ 𝒞, C.card = m)
    (hG_union : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)
    (hG_mult : ∀ x y : Fin n, G.Adj x y → ((𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card : ℝ) ≤ M) :
    (u : ℝ) * (m : ℝ) ^ 2 ≤ 4 * M * (G.edgeSet.ncard : ℝ) := by
  classical
  let E_ord := (Finset.univ ×ˢ Finset.univ).filter fun p : Fin n × Fin n ↦ G.Adj p.1 p.2
  let Inc := (𝒞 ×ˢ E_ord).filter fun q ↦ q.2.1 ∈ q.1 ∧ q.2.2 ∈ q.1
  have hInc_left : Inc.card = u * (m * (m - 1)) := by
    have hbi : Inc = 𝒞.biUnion fun C ↦ C.offDiag.image fun p ↦ (C, p) := by
      ext ⟨C, p⟩
      simp only [Inc, E_ord, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and,
        Finset.mem_biUnion, Finset.mem_image, Finset.mem_offDiag, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hC, hadj⟩, hp1, hp2⟩
        exact ⟨C, hC, p, ⟨hp1, hp2, G.ne_of_adj hadj⟩, rfl, rfl⟩
      · rintro ⟨C', hC', p', ⟨hp1, hp2, hpne⟩, rfl, rfl⟩
        exact ⟨⟨hC', (hG_union p'.1 p'.2).mpr ⟨hpne, C', hC', hp1, hp2⟩⟩, hp1, hp2⟩
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ C ∈ 𝒞, (C.offDiag.image fun p ↦ (C, p)).card = m * (m - 1) := by
        intro C hC
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
          Finset.offDiag_card, h𝒞_size C hC, Nat.mul_sub_one]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, h𝒞_card, smul_eq_mul]
    · intro C₁ _ C₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨p₁, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨p₂, _, h2⟩ := Finset.mem_image.mp hq₂
      exact hne (Prod.mk.inj h2).1.symm
  have hInc_right : (Inc.card : ℝ) ≤ M * (E_ord.card : ℝ) := by
    have hsum : Inc.card = ∑ p ∈ E_ord, (Inc.filter fun q ↦ q.2 = p).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)
    have hsum_cast : (Inc.card : ℝ) = ∑ p ∈ E_ord, ((Inc.filter fun q ↦ q.2 = p).card : ℝ) := by
      exact_mod_cast hsum
    rw [hsum_cast]
    have hbound : ∀ p ∈ E_ord, ((Inc.filter fun q ↦ q.2 = p).card : ℝ) ≤ M := by
      intro p hp
      have hadj : G.Adj p.1 p.2 := (Finset.mem_filter.mp hp).2
      have hcard_eq : (Inc.filter fun q ↦ q.2 = p).card =
          (𝒞.filter fun C ↦ p.1 ∈ C ∧ p.2 ∈ C).card := by
        refine Finset.card_bij (fun q _ ↦ q.1) ?_ ?_ ?_
        · intro q hq
          obtain ⟨hqInc, rfl⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqProd, hp1, hp2⟩ := Finset.mem_filter.mp hqInc
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqProd).1, hp1, hp2⟩
        · intro q₁ hq₁ q₂ hq₂ h1
          have h2₁ := (Finset.mem_filter.mp hq₁).2
          have h2₂ := (Finset.mem_filter.mp hq₂).2
          exact Prod.ext h1 (h2₁.trans h2₂.symm)
        · intro C hC
          obtain ⟨hC𝒞, hp1, hp2⟩ := Finset.mem_filter.mp hC
          refine ⟨(C, p), Finset.mem_filter.mpr
            ⟨Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hC𝒞, hp⟩, hp1, hp2⟩, rfl⟩, rfl⟩
      rw [hcard_eq]
      exact hG_mult p.1 p.2 hadj
    calc ∑ p ∈ E_ord, ((Inc.filter fun q ↦ q.2 = p).card : ℝ)
        ≤ ∑ _p ∈ E_ord, M := Finset.sum_le_sum hbound
      _ = M * (E_ord.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hE_ord : (E_ord.card : ℝ) ≤ 2 * (G.edgeSet.ncard : ℝ) := by
    exact_mod_cast card_ordered_adj_le_two_mul_ncard_edgeSet G
  have hm_sq : (m : ℝ) ^ 2 ≤ 2 * ((m * (m - 1) : ℕ) : ℝ) := by
    have hnat : m ^ 2 ≤ 2 * (m * (m - 1)) := by
      rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
      have hsub : 2 + d - 1 = d + 1 := by omega
      rw [hsub]
      nlinarith
    exact_mod_cast hnat
  have hInc_cast : (Inc.card : ℝ) = (u : ℝ) * ((m * (m - 1) : ℕ) : ℝ) := by
    exact_mod_cast hInc_left
  calc (u : ℝ) * (m : ℝ) ^ 2
      ≤ 2 * ((u : ℝ) * ((m * (m - 1) : ℕ) : ℝ)) := by nlinarith
    _ = 2 * (Inc.card : ℝ) := by rw [hInc_cast]
    _ ≤ 2 * (M * (E_ord.card : ℝ)) := by linarith
    _ ≤ 2 * (M * (2 * (G.edgeSet.ncard : ℝ))) := by nlinarith
    _ = 4 * M * (G.edgeSet.ncard : ℝ) := by ring

private lemma u_mul_m_sq_le_two_mul_M_mul_n_sq {n u m : ℕ} (hm : 2 ≤ m)
    {M : ℝ} (hM : 1 ≤ M) {G : SimpleGraph (Fin n)} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_card : 𝒞.card = u) (h𝒞_size : ∀ C ∈ 𝒞, C.card = m)
    (hG_union : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)
    (hG_mult : ∀ x y : Fin n, G.Adj x y → ((𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card : ℝ) ≤ M) :
    (u : ℝ) * (m : ℝ) ^ 2 ≤ 2 * M * (n : ℝ) ^ 2 := by
  classical
  have h1 := u_mul_m_sq_le_four_mul_M_mul_ncard_edgeSet hm hM h𝒞_card h𝒞_size hG_union hG_mult
  have hchoose : 2 * G.edgeSet.ncard ≤ n ^ 2 := by
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset]
    have hle := G.card_edgeFinset_le_card_choose_two
    rw [Fintype.card_fin] at hle
    have hc2 : 2 * n.choose 2 = n * (n - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self n).two_dvd
    have hsub : n * (n - 1) ≤ n ^ 2 := by
      rw [sq]
      exact Nat.mul_le_mul_left n (Nat.sub_le n 1)
    omega
  have h2 : (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
    have hcast : 2 * (G.edgeSet.ncard : ℝ) ≤ (n : ℝ) ^ 2 := by exact_mod_cast hchoose
    linarith
  nlinarith

private lemma k_le_two_mul_M_mul_n_rpow {n u m s r : ℕ} (hm : 2 ≤ m) (hr : 2 ≤ r)
    (hmn : m ≤ n) {M k : ℝ} (hM : 1 ≤ M)
    (hum2 : (u : ℝ) * (m : ℝ) ^ 2 ≤ 2 * M * (n : ℝ) ^ 2)
    (humr : (u : ℝ) * (m : ℝ) ^ r =
      k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))) :
    k ≤ 2 * M * (n : ℝ) ^ (((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hmn_cast : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
  have hpow_le : (m : ℝ) ^ (r - 2) ≤ (n : ℝ) ^ (r - 2) :=
    pow_le_pow_left₀ hm_nonneg hmn_cast (r - 2)
  have hr_split : 2 + (r - 2) = r := by omega
  have humr_le : (u : ℝ) * (m : ℝ) ^ r ≤ 2 * M * (n : ℝ) ^ r := by
    calc (u : ℝ) * (m : ℝ) ^ r
        = ((u : ℝ) * (m : ℝ) ^ 2) * (m : ℝ) ^ (r - 2) := by
            conv_lhs => rw [← hr_split]
            rw [pow_add, mul_assoc]
      _ ≤ (2 * M * (n : ℝ) ^ 2) * (n : ℝ) ^ (r - 2) := by gcongr
      _ = 2 * M * (n : ℝ) ^ r := by
            conv_rhs => rw [← hr_split]
            rw [pow_add, mul_assoc (2 * M)]
  rw [humr] at humr_le
  have hn_rpow_split :
      (n : ℝ) ^ r =
        (n : ℝ) ^ (((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    congr 1
    ring
  rw [hn_rpow_split, ← mul_assoc] at humr_le
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  exact le_of_mul_le_mul_right humr_le hpos

private lemma exists_k₀_for_large_n (s r N₀ : ℕ) (hs : 2 ≤ s) (hr : 2 ≤ r) {M : ℝ} (hM : 1 ≤ M) :
    ∃ K_n : ℝ, 0 < K_n ∧
      ∀ {n : ℕ} {k : ℝ}, K_n ≤ k →
        k ≤ 2 * M * (n : ℝ) ^ (((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) →
        N₀ ≤ n := by
  let α : ℝ := ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)
  have hα_pos : 0 < α := by
    have hc2_pos : (0 : ℝ) < (r.choose 2 : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hr)
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    exact div_pos hc2_pos hs_pos
  refine ⟨2 * M * (N₀ : ℝ) ^ α + 1, by positivity, fun {n k} hk hle ↦ ?_⟩
  by_contra hlt
  have hN₀_lt : (n : ℝ) < (N₀ : ℝ) := Nat.cast_lt.mpr (by omega)
  have hpow_lt : (n : ℝ) ^ α < (N₀ : ℝ) ^ α :=
    Real.rpow_lt_rpow (Nat.cast_nonneg n) hN₀_lt hα_pos
  have : 2 * M * (n : ℝ) ^ α < 2 * M * (N₀ : ℝ) ^ α + 1 := by nlinarith
  linarith

end CliqueUnionBounds

/-! ### 2. Supersaturation from Edge Lower Bounds and Bipartite Subgraph Counting -/

section SupersatAndBipartiteCounting

private lemma kst_supersat_of_le_ncard_edgeSet (s t : ℕ) (hs : 1 ≤ s) (hst : s ≤ t) :
    ∃ C : ℝ, 0 < C ∧ ∃ c : ℝ, 0 < c ∧ ∃ N₀ : ℕ,
      ∀ n : ℕ, N₀ ≤ n →
        ∀ (G : SimpleGraph (Fin n)) (L : ℝ),
          C ≤ L →
          L * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) ≤ (G.edgeSet.ncard : ℝ) →
          c * L ^ (s * t) * (n : ℝ) ^ s ≤
            (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  obtain ⟨C, hC, c, hc, hev⟩ := erdos_simonovits_kst_supersat s t hs hst
  rw [Filter.eventually_atTop] at hev
  obtain ⟨N₀, hN₀⟩ := hev
  refine ⟨C, hC, c, hc, max N₀ 2, fun n hn G L hL hedge ↦ ?_⟩
  have hn2 : 2 ≤ n := le_trans (le_max_right N₀ 2) hn
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hpow_pos : (0 : ℝ) < (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  let k' : ℝ := (G.edgeSet.ncard : ℝ) / (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))
  have hk'_eq : (G.edgeSet.ncard : ℝ) = k' * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) :=
    (div_mul_cancel₀ _ hpow_pos.ne').symm
  have hLk' : L ≤ k' := (le_div_iff₀ hpow_pos).mpr hedge
  have hres := hN₀ n (le_trans (le_max_left N₀ 2) hn) G k' (hL.trans hLk') hk'_eq
  have hL_nonneg : 0 ≤ L := (le_of_lt hC).trans hL
  have hpow_st : L ^ (s * t) ≤ k' ^ (s * t) := pow_le_pow_left₀ hL_nonneg hLk' (s * t)
  calc c * L ^ (s * t) * (n : ℝ) ^ s
      ≤ c * k' ^ (s * t) * (n : ℝ) ^ s := by gcongr
    _ ≤ (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := hres

private def orderedBipartiteSubgraph {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (A B : Finset V) : G.Subgraph where
  verts := (A ∪ B : Finset V)
  Adj u v := (u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A) ∧ G.Adj u v
  adj_sub h := h.2
  edge_vert h := by
    rw [Finset.mem_coe, Finset.mem_union]
    rcases h.1 with ⟨hu, _⟩ | ⟨hu, _⟩
    · exact Or.inl hu
    · exact Or.inr hu
  symm := ⟨fun _ _ h ↦
    ⟨h.1.elim (fun h' ↦ Or.inr ⟨h'.2, h'.1⟩) (fun h' ↦ Or.inl ⟨h'.2, h'.1⟩), h.2.symm⟩⟩

private lemma orderedBipartiteSubgraph_iso_completeBipartiteGraph {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {s t : ℕ} {A B : Finset V}
    (hA : A.card = s) (hB : B.card = t) (hdisj : Disjoint A B)
    (hadj : ∀ u ∈ A, ∀ v ∈ B, G.Adj u v) :
    Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g (orderedBipartiteSubgraph G A B).coe) := by
  classical
  let eA : Fin s ≃ A := (Fintype.equivFinOfCardEq (by simp [hA])).symm
  let eB : Fin t ≃ B := (Fintype.equivFinOfCardEq (by simp [hB])).symm
  let f : Fin s ⊕ Fin t → (orderedBipartiteSubgraph G A B).verts
    | .inl i => ⟨(eA i).1, Finset.mem_coe.mpr (Finset.mem_union_left _ (eA i).2)⟩
    | .inr j => ⟨(eB j).1, Finset.mem_coe.mpr (Finset.mem_union_right _ (eB j).2)⟩
  have hinj : Function.Injective f := by
    intro x y hxy
    rcases x with i | j <;> rcases y with i' | j'
    · have hval : (eA i).1 = (eA i').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact congrArg Sum.inl (eA.injective (Subtype.ext hval))
    · exfalso
      have hval : (eA i).1 = (eB j').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact Finset.disjoint_left.mp hdisj (eA i).2 (hval ▸ (eB j').2)
    · exfalso
      have hval : (eB j).1 = (eA i').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact Finset.disjoint_left.mp hdisj (eA i').2 (hval ▸ (eB j).2)
    · have hval : (eB j).1 = (eB j').1 :=
        congrArg (fun z : (orderedBipartiteSubgraph G A B).verts ↦ z.1) hxy
      exact congrArg Sum.inr (eB.injective (Subtype.ext hval))
  let instFinVerts : Fintype (orderedBipartiteSubgraph G A B).verts := Finset.fintypeCoeSort (A ∪ B)
  have hcard_eq : Fintype.card (Fin s ⊕ Fin t) =
      @Fintype.card (orderedBipartiteSubgraph G A B).verts instFinVerts := by
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    change s + t = @Fintype.card (A ∪ B : Finset V) (Finset.fintypeCoeSort (A ∪ B))
    rw [Fintype.card_coe (A ∪ B), Finset.card_union_of_disjoint hdisj, hA, hB]
  let eqv : Fin s ⊕ Fin t ≃ (orderedBipartiteSubgraph G A B).verts :=
    Equiv.ofBijective f
      ((@Fintype.bijective_iff_injective_and_card _ _ _ instFinVerts f).mpr ⟨hinj, hcard_eq⟩)
  refine ⟨⟨eqv, ?_⟩⟩
  intro x y
  rcases x with i | j <;> rcases y with i' | j'
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inl, Bool.false_eq_true,
      and_false, false_and, or_self, iff_false]
    rintro ⟨⟨_, hi'⟩ | ⟨hi, _⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj (eA i').2 hi'
    · exact Finset.disjoint_left.mp hdisj (eA i).2 hi
  · simp only [Subgraph.coe_adj, completeBipartiteGraph_adj, Sum.isLeft_inl, Sum.isRight_inr,
      and_self, Sum.isRight_inl, Bool.false_eq_true, Sum.isLeft_inr, or_false, iff_true]
    exact ⟨Or.inl ⟨(eA i).2, (eB j').2⟩, hadj _ (eA i).2 _ (eB j').2⟩
  · simp only [Subgraph.coe_adj, completeBipartiteGraph_adj, Sum.isLeft_inr, Bool.false_eq_true,
      Sum.isRight_inl, and_self, Sum.isRight_inr, Sum.isLeft_inl, or_true, iff_true]
    exact ⟨Or.inr ⟨(eB j).2, (eA i').2⟩, (hadj _ (eA i').2 _ (eB j).2).symm⟩
  · simp only [completeBipartiteGraph_adj, Sum.isLeft_inr, Sum.isRight_inr, Bool.false_eq_true,
      false_and, and_false, or_self, iff_false]
    rintro ⟨⟨hj, _⟩ | ⟨_, hj'⟩, _⟩
    · exact Finset.disjoint_left.mp hdisj hj (eB j).2
    · exact Finset.disjoint_left.mp hdisj hj' (eB j').2

private lemma orderedBipartiteSubgraph_eq_imp_pair_mem {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    {A B A' B' : Finset V}
    (hA : A.card = s) (hB : B.card = t) (hdisj : Disjoint A B)
    (hA' : A'.card = s) (hB' : B'.card = t) (hadj' : ∀ u ∈ A', ∀ v ∈ B', G.Adj u v)
    (heq : orderedBipartiteSubgraph G A' B' = orderedBipartiteSubgraph G A B) :
    (A', B') ∈ ({(A, B), (B, A)} : Finset (Finset V × Finset V)) := by
  obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < A'.card)
  obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < B'.card)
  have hverts : (A' ∪ B' : Finset V) = A ∪ B := by
    have hv : ((A' ∪ B' : Finset V) : Set V) = ((A ∪ B : Finset V) : Set V) :=
      congrArg Subgraph.verts heq
    exact Finset.coe_inj.mp hv
  have ha₀_union : a₀ ∈ A ∪ B := hverts ▸ Finset.mem_union_left _ ha₀
  have hadj_in_AB : ∀ u ∈ A', ∀ v ∈ B', u ∈ A ∧ v ∈ B ∨ u ∈ B ∧ v ∈ A := by
    intro u hu v hv
    have h1 : (orderedBipartiteSubgraph G A' B').Adj u v := ⟨Or.inl ⟨hu, hv⟩, hadj' u hu v hv⟩
    rw [heq] at h1
    exact h1.1
  rcases Finset.mem_union.mp ha₀_union with ha₀A | ha₀B
  · have hB'_sub : B' ⊆ B := by
      intro v hv
      rcases hadj_in_AB a₀ ha₀ v hv with ⟨_, hvB⟩ | ⟨ha₀B, _⟩
      · exact hvB
      · exact absurd ha₀B (Finset.disjoint_left.mp hdisj ha₀A)
    have hB'_eq : B' = B := Finset.eq_of_subset_of_card_le hB'_sub (by omega)
    have hb₀B : b₀ ∈ B := hB'_eq ▸ hb₀
    have hA'_sub : A' ⊆ A := by
      intro u hu
      rcases hadj_in_AB u hu b₀ hb₀ with ⟨huA, _⟩ | ⟨_, hb₀A⟩
      · exact huA
      · exact absurd hb₀B (Finset.disjoint_left.mp hdisj hb₀A)
    have hA'_eq : A' = A := Finset.eq_of_subset_of_card_le hA'_sub (by omega)
    simp [hA'_eq, hB'_eq]
  · have hB'_sub : B' ⊆ A := by
      intro v hv
      rcases hadj_in_AB a₀ ha₀ v hv with ⟨ha₀A, _⟩ | ⟨_, hvA⟩
      · exact absurd ha₀B (Finset.disjoint_left.mp hdisj ha₀A)
      · exact hvA
    have hts : t ≤ s := by
      have := Finset.card_le_card hB'_sub
      omega
    have hB'_eq : B' = A := Finset.eq_of_subset_of_card_le hB'_sub (by omega)
    have hb₀A : b₀ ∈ A := hB'_eq ▸ hb₀
    have hA'_sub : A' ⊆ B := by
      intro u hu
      rcases hadj_in_AB u hu b₀ hb₀ with ⟨_, hb₀B⟩ | ⟨huB, _⟩
      · exact absurd hb₀B (Finset.disjoint_left.mp hdisj hb₀A)
      · exact huB
    have hA'_eq : A' = B := Finset.eq_of_subset_of_card_le hA'_sub (by omega)
    simp [hA'_eq, hB'_eq]

private lemma card_ordered_kst_le_two_mul_copyCount {V : Type*} [Fintype V]
    (G : SimpleGraph V) {s t : ℕ} (hs : 1 ≤ s) (hst : s ≤ t)
    [DecidablePred fun P : Finset V × Finset V ↦
      P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
        ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v] :
    (Finset.univ.filter fun P : Finset V × Finset V ↦
      P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
        ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v).card ≤
      2 * G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) := by
  let S_ord := Finset.univ.filter fun P : Finset V × Finset V ↦
    P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
      ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v
  classical
  let π : Finset V × Finset V → G.Subgraph := fun P ↦ orderedBipartiteSubgraph G P.1 P.2
  have hfib : ∀ H ∈ S_ord.image π, (S_ord.filter fun P ↦ π P = H).card ≤ 2 := by
    intro H hH
    obtain ⟨P₀, hP₀, rfl⟩ := Finset.mem_image.mp hH
    have hP₀_spec := (Finset.mem_filter.mp hP₀).2
    have hsub : (S_ord.filter fun P ↦ π P = π P₀) ⊆ ({(P₀.1, P₀.2), (P₀.2, P₀.1)} : Finset _) := by
      intro P hP
      obtain ⟨hPS, hPeq⟩ := Finset.mem_filter.mp hP
      have hP_spec := (Finset.mem_filter.mp hPS).2
      exact orderedBipartiteSubgraph_eq_imp_pair_mem hs hst hP₀_spec.1 hP₀_spec.2.1
        hP₀_spec.2.2.1 hP_spec.1 hP_spec.2.1 hP_spec.2.2.2 hPeq
    exact (Finset.card_le_card hsub).trans Finset.card_le_two
  have himg_le :
      (S_ord.image π).card ≤ G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) := by
    let g : {H : G.Subgraph // H ∈ S_ord.image π} →
        {H : G.Subgraph // Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g H.coe)} := fun x ↦
      let h := Finset.mem_image.mp x.2
      let hP_spec := (Finset.mem_filter.mp h.choose_spec.1).2
      ⟨x.1, h.choose_spec.2 ▸ orderedBipartiteSubgraph_iso_completeBipartiteGraph G
        hP_spec.1 hP_spec.2.1 hP_spec.2.2.1 hP_spec.2.2.2⟩
    have hginj : Function.Injective g := fun _ _ h ↦
      Subtype.ext (congrArg (fun z :
        {H : G.Subgraph // Nonempty (completeBipartiteGraph (Fin s) (Fin t) ≃g H.coe)} ↦ z.1) h)
    rw [copyCount, ← Fintype.card_subtype, Fintype.card_eq_nat_card]
    refine (Nat.card_le_card_of_injective g hginj).trans_eq' ?_
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  have hmul := Finset.card_le_mul_card_image S_ord 2 hfib
  exact hmul.trans (Nat.mul_le_mul_left 2 himg_le)

private lemma choose_lower_bound {a b : ℕ} (hb : 1 ≤ b) (hab : b ≤ a) :
    ((a : ℝ) ^ b) / ((b ^ b * b.factorial : ℕ) : ℝ) ≤ (a.choose b : ℝ) := by
  have hdesc : a ^ b ≤ b ^ b * a.descFactorial b := by
    induction b generalizing a with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hstep : a ≤ (k + 1) * (a - k) := by
          rcases Nat.exists_eq_add_of_le hab with ⟨d, rfl⟩
          have hsub : k + 1 + d - k = 1 + d := by omega
          rw [hsub]
          nlinarith
        have hih := ih hk (by omega : k ≤ a)
        rw [pow_succ, Nat.descFactorial_succ]
        calc a ^ k * a
            ≤ (k ^ k * a.descFactorial k) * ((k + 1) * (a - k)) :=
              Nat.mul_le_mul hih hstep
          _ ≤ ((k + 1) ^ k * a.descFactorial k) * ((k + 1) * (a - k)) := by
              gcongr
              omega
          _ = (k + 1) ^ (k + 1) * ((a - k) * a.descFactorial k) := by
              rw [pow_succ]
              ring
  have hnat : a ^ b ≤ (b ^ b * b.factorial) * a.choose b := by
    calc a ^ b ≤ b ^ b * a.descFactorial b := hdesc
      _ = b ^ b * (b.factorial * a.choose b) := by rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ = (b ^ b * b.factorial) * a.choose b := by ring
  have hden_pos : (0 : ℝ) < ((b ^ b * b.factorial : ℕ) : ℝ) :=
    Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos b))
  rw [div_le_iff₀ hden_pos, mul_comm]
  exact_mod_cast hnat

private lemma choose_mul_choose_lower_bound {s t m : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (hm : s + t ≤ m) :
    (1 / (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ)) *
        (m : ℝ) ^ (s + t) ≤
      ((m.choose s * (m - s).choose t : ℕ) : ℝ) := by
  have h1 := choose_lower_bound (by omega : 1 ≤ s) (by omega : s ≤ m)
  have h2 := choose_lower_bound (by omega : 1 ≤ t) (by omega : t ≤ m - s)
  have hm_sub : m ≤ (s + 1) * (m - s) := by
    rcases Nat.exists_eq_add_of_le hm with ⟨d, rfl⟩
    have hsub : s + t + d - s = t + d := by omega
    rw [hsub]
    nlinarith
  have hm_sub_cast : (m : ℝ) ≤ ((s + 1 : ℕ) : ℝ) * ((m - s : ℕ) : ℝ) := by exact_mod_cast hm_sub
  have hm_pow_t : (m : ℝ) ^ t ≤ ((s + 1 : ℕ) : ℝ) ^ t * ((m - s : ℕ) : ℝ) ^ t := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg m) hm_sub_cast t
  let D₁ : ℝ := ((s ^ s * s.factorial : ℕ) : ℝ)
  let D₂ : ℝ := ((t ^ t * t.factorial : ℕ) : ℝ)
  let D₃ : ℝ := (((s + 1) ^ t : ℕ) : ℝ)
  have hD₁ : 0 < D₁ := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos s))
  have hD₂ : 0 < D₂ := Nat.cast_pos.mpr (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos t))
  have hD₃ : 0 < D₃ := Nat.cast_pos.mpr (Nat.pow_pos (by omega))
  have hD₃_eq : D₃ = ((s + 1 : ℕ) : ℝ) ^ t := by push_cast [D₃]; rfl
  have hden_eq : (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ) =
      D₁ * D₂ * D₃ := by
    push_cast [D₁, D₂, D₃]
    rfl
  rw [hden_eq, pow_add]
  calc (1 / (D₁ * D₂ * D₃)) * ((m : ℝ) ^ s * (m : ℝ) ^ t)
      ≤ (1 / (D₁ * D₂ * D₃)) * ((m : ℝ) ^ s * (D₃ * ((m - s : ℕ) : ℝ) ^ t)) := by
          rw [hD₃_eq]
          gcongr
    _ = ((m : ℝ) ^ s / D₁) * (((m - s : ℕ) : ℝ) ^ t / D₂) := by
          field_simp
    _ ≤ (m.choose s : ℝ) * ((m - s).choose t : ℝ) := by
          gcongr
    _ = ((m.choose s * (m - s).choose t : ℕ) : ℝ) := by
          push_cast; rfl

private lemma copyCount_kst_lower_of_large_m {n u m s t : ℕ} (hs : 2 ≤ s) (hst : s ≤ t)
    (hm : s + t ≤ m) {M : ℝ} (hM : 1 ≤ M)
    {G : SimpleGraph (Fin n)} {𝒞 : Finset (Finset (Fin n))}
    (h𝒞_card : 𝒞.card = u) (h𝒞_size : ∀ C ∈ 𝒞, C.card = m)
    (hG_union : ∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C)
    (hG_mult : ∀ x y : Fin n, G.Adj x y → ((𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card : ℝ) ≤ M) :
    ((1 / (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ)) / (2 * M)) *
        (u : ℝ) * (m : ℝ) ^ (s + t) ≤
      (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  classical
  let S_ord := Finset.univ.filter fun P : Finset (Fin n) × Finset (Fin n) ↦
    P.1.card = s ∧ P.2.card = t ∧ Disjoint P.1 P.2 ∧
      ∀ u ∈ P.1, ∀ v ∈ P.2, G.Adj u v
  let Inc := (𝒞 ×ˢ S_ord).filter fun q ↦ q.2.1 ⊆ q.1 ∧ q.2.2 ⊆ q.1
  have hInc_left : Inc.card = u * (m.choose s * (m - s).choose t) := by
    let pairsIn (C : Finset (Fin n)) : Finset (Finset (Fin n) × Finset (Fin n)) :=
      (C.powersetCard s).biUnion fun A ↦ ((C \ A).powersetCard t).image fun B ↦ (A, B)
    have hpairs_card : ∀ C ∈ 𝒞, (pairsIn C).card = m.choose s * (m - s).choose t := by
      intro C hC
      rw [Finset.card_biUnion]
      · have hterm : ∀ A ∈ C.powersetCard s,
            (((C \ A).powersetCard t).image fun B ↦ (A, B)).card = (m - s).choose t := by
          intro A hA
          rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2),
            Finset.card_powersetCard, Finset.card_sdiff_of_subset (Finset.mem_powersetCard.mp hA).1,
            h𝒞_size C hC, (Finset.mem_powersetCard.mp hA).2]
        rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard,
          h𝒞_size C hC, smul_eq_mul]
      · intro A₁ _ A₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]
        intro P hP₁ hP₂
        obtain ⟨B₁, _, rfl⟩ := Finset.mem_image.mp hP₁
        obtain ⟨B₂, _, h2⟩ := Finset.mem_image.mp hP₂
        exact hne (Prod.mk.inj h2).1.symm
    have hbi : Inc = 𝒞.biUnion fun C ↦ (pairsIn C).image fun P ↦ (C, P) := by
      ext ⟨C, P⟩
      simp only [Inc, S_ord, pairsIn, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
        true_and, Finset.mem_biUnion, Finset.mem_image, Finset.mem_powersetCard,
        Finset.subset_sdiff, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨hC, hAs, hBt, hdisj, _⟩, hAC, hBC⟩
        refine ⟨C, hC, P, ⟨P.1, ⟨hAC, hAs⟩, P.2, ⟨⟨hBC, hdisj.symm⟩, hBt⟩, rfl⟩, rfl, rfl⟩
      · rintro ⟨C', hC', P', ⟨A, ⟨hAC, hAs⟩, B, ⟨⟨hBC, hdisj_sym⟩, hBt⟩, rfl⟩, rfl, rfl⟩
        have hdisj : Disjoint A B := hdisj_sym.symm
        refine ⟨⟨hC', hAs, hBt, hdisj, fun u hu v hv ↦ ?_⟩, hAC, hBC⟩
        have hne : u ≠ v := fun h ↦ Finset.disjoint_left.mp hdisj hu (h ▸ hv)
        exact (hG_union u v).mpr ⟨hne, C', hC', hAC hu, hBC hv⟩
    rw [hbi, Finset.card_biUnion]
    · have hterm : ∀ C ∈ 𝒞, ((pairsIn C).image fun P ↦ (C, P)).card =
          m.choose s * (m - s).choose t := by
        intro C hC
        rw [Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.mk.inj h).2), hpairs_card C hC]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, h𝒞_card, smul_eq_mul]
    · intro C₁ _ C₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro q hq₁ hq₂
      obtain ⟨P₁, _, rfl⟩ := Finset.mem_image.mp hq₁
      obtain ⟨P₂, _, h2⟩ := Finset.mem_image.mp hq₂
      exact hne (Prod.mk.inj h2).1.symm
  have hInc_right : (Inc.card : ℝ) ≤ M * (S_ord.card : ℝ) := by
    have hsum : Inc.card = ∑ P ∈ S_ord, (Inc.filter fun q ↦ q.2 = P).card :=
      Finset.card_eq_sum_card_fiberwise
        (fun q hq ↦ (Finset.mem_product.mp (Finset.mem_filter.mp hq).1).2)
    have hsum_cast : (Inc.card : ℝ) = ∑ P ∈ S_ord, ((Inc.filter fun q ↦ q.2 = P).card : ℝ) := by
      exact_mod_cast hsum
    rw [hsum_cast]
    have hbound : ∀ P ∈ S_ord, ((Inc.filter fun q ↦ q.2 = P).card : ℝ) ≤ M := by
      intro P hP
      obtain ⟨hAs, hBt, _, hadj⟩ := (Finset.mem_filter.mp hP).2
      obtain ⟨a₀, ha₀⟩ := Finset.card_pos.mp (by omega : 0 < P.1.card)
      obtain ⟨b₀, hb₀⟩ := Finset.card_pos.mp (by omega : 0 < P.2.card)
      have hcard_le : (Inc.filter fun q ↦ q.2 = P).card ≤
          (𝒞.filter fun C ↦ a₀ ∈ C ∧ b₀ ∈ C).card := by
        refine Finset.card_le_card_of_injOn (fun q ↦ q.1) ?_ ?_
        · intro q hq
          obtain ⟨hqInc, rfl⟩ := Finset.mem_filter.mp hq
          obtain ⟨hqProd, hAC, hBC⟩ := Finset.mem_filter.mp hqInc
          exact Finset.mem_filter.mpr ⟨(Finset.mem_product.mp hqProd).1, hAC ha₀, hBC hb₀⟩
        · intro q₁ hq₁ q₂ hq₂ h1
          exact Prod.ext h1 ((Finset.mem_filter.mp hq₁).2.trans (Finset.mem_filter.mp hq₂).2.symm)
      have hcast : ((Inc.filter fun q ↦ q.2 = P).card : ℝ) ≤
          ((𝒞.filter fun C ↦ a₀ ∈ C ∧ b₀ ∈ C).card : ℝ) := Nat.cast_le.mpr hcard_le
      exact hcast.trans (hG_mult a₀ b₀ (hadj a₀ ha₀ b₀ hb₀))
    calc ∑ P ∈ S_ord, ((Inc.filter fun q ↦ q.2 = P).card : ℝ)
        ≤ ∑ _P ∈ S_ord, M := Finset.sum_le_sum hbound
      _ = M * (S_ord.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hS_ord : (S_ord.card : ℝ) ≤
      2 * (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
    exact_mod_cast card_ordered_kst_le_two_mul_copyCount G (by omega : 1 ≤ s) hst
  have hchoose := choose_mul_choose_lower_bound hs hst hm
  have hInc_cast : (Inc.card : ℝ) = (u : ℝ) * ((m.choose s * (m - s).choose t : ℕ) : ℝ) := by
    exact_mod_cast hInc_left
  let c₀ : ℝ := 1 / (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ)
  have hc₀_nonneg : 0 ≤ c₀ := by positivity
  have hM_pos : 0 < 2 * M := by linarith
  have h1 : c₀ * ((u : ℝ) * (m : ℝ) ^ (s + t)) ≤
      2 * M * (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
    calc c₀ * ((u : ℝ) * (m : ℝ) ^ (s + t))
        = (u : ℝ) * (c₀ * (m : ℝ) ^ (s + t)) := by ring
      _ ≤ (u : ℝ) * ((m.choose s * (m - s).choose t : ℕ) : ℝ) := by gcongr
      _ = (Inc.card : ℝ) := hInc_cast.symm
      _ ≤ M * (S_ord.card : ℝ) := hInc_right
      _ ≤ M * (2 * (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ)) := by gcongr
      _ = 2 * M * (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by ring
  rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ hM_pos, mul_comm _ (2 * M)]
  exact h1

end SupersatAndBipartiteCounting

/-! ### 3. Parameter Bounds and Exponent Inequalities for `r ≥ 3` -/

section LargeRAnalysis

private lemma r_param_bounds {s t r : ℕ} (hs : 2 ≤ s) (hst : s ≤ t) (hr : 3 ≤ r)
    (hr_ub : (r : ℝ) ≤ ((2 * s * t - s - t : ℕ) : ℝ) / ((s + t - 2 : ℕ) : ℝ)) :
    3 ≤ s ∧ r ≤ 2 * s - 2 ∧ r + 1 ≤ s + t ∧
      (2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ) ≤ 0 ∧
      (r : ℝ) * ((s : ℝ) + (t : ℝ) - 2) ≤ 2 * (s : ℝ) * (t : ℝ) - (s : ℝ) - (t : ℝ) := by
  have hst2_pos : 0 < s + t - 2 := by omega
  have hst2_cast_pos : (0 : ℝ) < ((s + t - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hst2_pos
  have hmul_real : (r : ℝ) * ((s + t - 2 : ℕ) : ℝ) ≤ ((2 * s * t - s - t : ℕ) : ℝ) :=
    (le_div_iff₀ hst2_cast_pos).mp hr_ub
  have hmul_nat : r * (s + t - 2) ≤ 2 * s * t - s - t := by exact_mod_cast hmul_real
  have h2st_ge : s + t ≤ 2 * s * t := by nlinarith
  have hlin_nat : r * (s + t - 2) + s + t ≤ 2 * s * t := by omega
  have hs3 : 3 ≤ s := by
    by_contra hlt
    have hs2 : s = 2 := by omega
    subst hs2
    have hsub : 2 + t - 2 = t := by omega
    rw [hsub] at hmul_nat
    have h3t : 3 * t ≤ r * t := Nat.mul_le_mul_right t hr
    omega
  have hr_2s2 : r ≤ 2 * s - 2 := by
    by_contra hlt
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + s' + 3 := ⟨t - (s' + 3), by omega⟩
    have hsub : s' + 3 + (t' + s' + 3) - 2 = 2 * s' + t' + 4 := by omega
    have hr_ge : 2 * s' + 5 ≤ r := by omega
    rw [hsub] at hlin_nat
    nlinarith
  have hr_st : r + 1 ≤ s + t := by
    obtain ⟨s', rfl⟩ : ∃ s', s = s' + 3 := ⟨s - 3, by omega⟩
    obtain ⟨t', rfl⟩ : ∃ t', t = t' + s' + 3 := ⟨t - (s' + 3), by omega⟩
    have hsub : s' + 3 + (t' + s' + 3) - 2 = 2 * s' + t' + 4 := by omega
    rw [hsub] at hlin_nat
    nlinarith
  have hlin_real :
      (r : ℝ) * ((s : ℝ) + (t : ℝ) - 2) ≤ 2 * (s : ℝ) * (t : ℝ) - (s : ℝ) - (t : ℝ) := by
    have hcast : ((r * (s + t - 2) + s + t : ℕ) : ℝ) ≤ ((2 * s * t : ℕ) : ℝ) :=
      Nat.cast_le.mpr hlin_nat
    have hst2_eq : ((s + t - 2 : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) - 2 := by
      rw [Nat.cast_sub (by omega), Nat.cast_add]; norm_num
    push_cast at hcast
    rw [hst2_eq] at hcast
    linarith
  have hexp_nonpos : (2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ) ≤ 0 := by
    have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
    have hc2_eq : 2 * ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
      have hnat : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
      push_cast at hcast
      rw [hr1] at hcast
      exact hcast
    have hr_cast : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
    have hr_ub_cast : (r : ℝ) ≤ 2 * (s : ℝ) - 2 := by
      have hcast : (r : ℝ) ≤ ((2 * s - 2 : ℕ) : ℝ) := Nat.cast_le.mpr hr_2s2
      have hsub : ((2 * s - 2 : ℕ) : ℝ) = 2 * (s : ℝ) - 2 := by
        rw [Nat.cast_sub (by omega)]; push_cast; norm_num
      rwa [hsub] at hcast
    have hs_cast : (3 : ℝ) ≤ (s : ℝ) := Nat.cast_le.mpr hs3
    have hquad : 4 * (s : ℝ) - 2 * (s : ℝ) * (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1) ≤ 0 := by
      nlinarith
    have hgoal : (s : ℝ) * ((2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤ 0 := by
      calc (s : ℝ) * ((2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))
          = (2 * (s : ℝ) - (s : ℝ) * (r : ℝ) + ((r.choose 2 : ℕ) : ℝ)) := by field_simp
        _ = (4 * (s : ℝ) - 2 * (s : ℝ) * (r : ℝ) + (r : ℝ) * ((r : ℝ) - 1)) / 2 := by
            linarith [hc2_eq]
        _ ≤ 0 := by linarith
    exact nonpos_of_mul_nonpos_right hgoal hs_pos
  exact ⟨hs3, hr_2s2, hr_st, hexp_nonpos, hlin_real⟩

private lemma large_m_of_large_k {n u m s t r : ℕ} (hr : 3 ≤ r) (hn : 2 ≤ n)
    (hexp_nonpos : (2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ) ≤ 0)
    {M k : ℝ} (hM : 1 ≤ M)
    (hum2 : (u : ℝ) * (m : ℝ) ^ 2 ≤ 2 * M * (n : ℝ) ^ 2)
    (humr : (u : ℝ) * (m : ℝ) ^ r =
      k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)))
    (hk : 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) < k) :
    s + t ≤ m := by
  by_contra hlt
  have hm_lt : (m : ℝ) < ((s + t : ℕ) : ℝ) := Nat.cast_lt.mpr (by omega)
  have hm_nonneg : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hpow_le : (m : ℝ) ^ (r - 2) ≤ ((s + t : ℕ) : ℝ) ^ (r - 2) :=
    pow_le_pow_left₀ hm_nonneg hm_lt.le (r - 2)
  have hr_split : 2 + (r - 2) = r := by omega
  have humr_le : (u : ℝ) * (m : ℝ) ^ r ≤ 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by
    calc (u : ℝ) * (m : ℝ) ^ r
        = ((u : ℝ) * (m : ℝ) ^ 2) * (m : ℝ) ^ (r - 2) := by
            conv_lhs => rw [← hr_split]
            rw [pow_add, mul_assoc]
      _ ≤ (2 * M * (n : ℝ) ^ 2) * ((s + t : ℕ) : ℝ) ^ (r - 2) := by gcongr
      _ = 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) * (n : ℝ) ^ 2 := by ring
  rw [humr] at humr_le
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  have hn_ge1 : (1 : ℝ) ≤ n := by exact_mod_cast (by omega : 1 ≤ n)
  have hn_rpow_split :
      (n : ℝ) ^ (2 : ℕ) =
        (n : ℝ) ^ ((2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
          (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) := by
    rw [← Real.rpow_natCast, ← Real.rpow_add hn_pos]
    congr 1
    ring
  rw [hn_rpow_split, ← mul_assoc] at humr_le
  have hpos : (0 : ℝ) < (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) :=
    Real.rpow_pos_of_pos hn_pos _
  have hk_le : k ≤ 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) *
      (n : ℝ) ^ ((2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) :=
    le_of_mul_le_mul_right humr_le hpos
  have hn_nonpos : (n : ℝ) ^ ((2 : ℝ) - (r : ℝ) + ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn_ge1 hexp_nonpos
  have hM_nonneg : 0 ≤ 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) := by positivity
  nlinarith

private lemma subcaseA_edge_bound {n u m s r : ℕ} (hs : 2 ≤ s) (hr : 3 ≤ r) (hn : 2 ≤ n)
    {G : SimpleGraph (Fin n)} {M k : ℝ} (hM : 1 ≤ M) (hk_pos : 0 < k) (hm_pos : 0 < (m : ℝ))
    (hedge : (u : ℝ) * (m : ℝ) ^ 2 ≤ 4 * M * (G.edgeSet.ncard : ℝ))
    (humr : (u : ℝ) * (m : ℝ) ^ r =
      k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)))
    (hm_le : (m : ℝ) ≤
      k ^ (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) *
        (n : ℝ) ^ (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) :
    ((1 / (4 * M)) * k ^ (1 / ((r.choose 2 : ℕ) : ℝ))) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) ≤
      (G.edgeSet.ncard : ℝ) := by
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
  let T := k ^ (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) *
    (n : ℝ) ^ (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))
  have hT_pos : 0 < T := by positivity
  have hpow_le : (m : ℝ) ^ (r - 2) ≤ T ^ (r - 2) := pow_le_pow_left₀ hm_pos.le hm_le (r - 2)
  have hr_split : 2 + (r - 2) = r := by omega
  have humr_le : k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤
      ((u : ℝ) * (m : ℝ) ^ 2) * T ^ (r - 2) := by
    rw [← humr]
    conv_lhs => rw [← hr_split]
    rw [pow_add, mul_assoc]
    gcongr
  have hT_pow_eq : T ^ (r - 2) =
      k ^ ((((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ)) *
        (n : ℝ) ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ)) := by
    dsimp [T]
    rw [mul_pow, ← Real.rpow_natCast (k ^ _), ← Real.rpow_natCast ((n : ℝ) ^ _),
      ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hn_pos.le]
  have hk_exp_sum :
      1 / ((r.choose 2 : ℕ) : ℝ) +
          (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ) = 1 := by
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hr_ne : (r : ℝ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    have hr1_ne : (r : ℝ) - 1 ≠ 0 := by
      have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr
      linarith
    have hc2_eq : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have hnat : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [hr1] at hcast
      linarith
    push_cast
    rw [hr1, hr2, hc2_eq]
    field_simp
    ring
  have hn_exp_sum :
      ((2 : ℝ) - 1 / (s : ℝ)) +
          (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ) =
        (r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ) := by
    have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
    have hs_ne : (s : ℝ) ≠ 0 := by exact_mod_cast (by omega : s ≠ 0)
    have hc2_eq : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
      have hnat : 2 * r.choose 2 = r * (r - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
      have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
      push_cast at hcast
      rw [hr1] at hcast
      linarith
    push_cast
    rw [hr2, hc2_eq]
    field_simp
    ring
  have hprod_id :
      k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) =
        (k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) * T ^ (r - 2) := by
    rw [hT_pow_eq]
    calc k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))
        = (k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) *
            k ^ ((((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ))) *
          ((n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) *
            (n : ℝ) ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ))) := by
            rw [← Real.rpow_add hk_pos, ← Real.rpow_add hn_pos, hk_exp_sum, hn_exp_sum,
              Real.rpow_one]
      _ = (k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) *
            (k ^ ((((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ)) *
              (n : ℝ) ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * ((r - 2 : ℕ) : ℝ))) := by
            ring
  rw [hprod_id] at humr_le
  have hum2_ge : k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) ≤
      (u : ℝ) * (m : ℝ) ^ 2 :=
    le_of_mul_le_mul_right humr_le (pow_pos hT_pos (r - 2))
  have h4M_pos : 0 < 4 * M := by linarith
  calc ((1 / (4 * M)) * k ^ (1 / ((r.choose 2 : ℕ) : ℝ))) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))
      = ((k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)))) / (4 * M) := by
          ring
    _ ≤ ((u : ℝ) * (m : ℝ) ^ 2) / (4 * M) := div_le_div_of_nonneg_right hum2_ge h4M_pos.le
    _ ≤ (G.edgeSet.ncard : ℝ) := (div_le_iff₀' h4M_pos).mpr hedge

private lemma subcaseB_exponent_bound {s t r : ℕ} (hs : 2 ≤ s) (hr : 3 ≤ r)
    (hr_st : r + 1 ≤ s + t)
    (hlin : (r : ℝ) * ((s : ℝ) + (t : ℝ) - 2) ≤ 2 * (s : ℝ) * (t : ℝ) - (s : ℝ) - (t : ℝ))
    {M k n_r m_r : ℝ} (hM : 1 ≤ M) (hk : 1 ≤ k) (hn : 2 ≤ n_r)
    (hm_ge1 : 1 ≤ m_r) (hmn : m_r ≤ n_r)
    (hb1 : (1 / (2 * M)) * k *
        n_r ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤
      m_r ^ ((r - 2 : ℕ) : ℝ))
    (hb2 : k ^ (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) *
        n_r ^ (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) ≤
      m_r) :
    (1 / (2 * M)) ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) *
        k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * n_r ^ s ≤
      k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) := by
  have hk_pos : 0 < k := by linarith
  have hn_pos : 0 < n_r := by linarith
  have hm_pos : 0 < m_r := by linarith
  have hr1 : ((r - 1 : ℕ) : ℝ) = (r : ℝ) - 1 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr2 : ((r - 2 : ℕ) : ℝ) = (r : ℝ) - 2 := by rw [Nat.cast_sub (by omega)]; norm_num
  have hr_pos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast (by omega : 0 < r)
  have hr1_pos : (0 : ℝ) < (r : ℝ) - 1 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  have hr2_pos : (0 : ℝ) < (r : ℝ) - 2 := by
    have : (3 : ℝ) ≤ (r : ℝ) := Nat.cast_le.mpr hr; linarith
  have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
  have hc2_eq : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
    have hnat : 2 * r.choose 2 = r * (r - 1) := by
      rw [Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
    have hcast : ((2 * r.choose 2 : ℕ) : ℝ) = ((r * (r - 1) : ℕ) : ℝ) := by exact_mod_cast hnat
    push_cast at hcast
    rw [hr1] at hcast
    linarith
  have hstr_cast : ((s + t - r : ℕ) : ℝ) = (s : ℝ) + (t : ℝ) - (r : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_add]
  have hstr_pos : (0 : ℝ) < (s : ℝ) + (t : ℝ) - (r : ℝ) := by
    have : ((r + 1 : ℕ) : ℝ) ≤ ((s + t : ℕ) : ℝ) := Nat.cast_le.mpr hr_st
    push_cast at this
    linarith
  have hM_inv_pos : 0 < 1 / (2 * M) := by positivity
  have hM_inv_le1 : 1 / (2 * M) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  let A : ℝ := 2 * (s : ℝ) * (t : ℝ) - (r : ℝ) * ((s : ℝ) + (t : ℝ) - 2) - ((s : ℝ) + (t : ℝ))
  let B : ℝ := 2 * ((s : ℝ) + (t : ℝ) - (r : ℝ)) - ((r : ℝ) - 2) * A
  let C_const : ℝ := (1 / (2 * M)) ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ))
  have h_helper : ∀ (α β : ℝ), 0 ≤ α →
      α * ((r : ℝ) - 2) + β = (s : ℝ) + (t : ℝ) - (r : ℝ) →
      C_const ≤ (1 / (2 * M)) ^ α →
      ((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ) ≤
        1 + α + (if 0 ≤ β then β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) else 0) →
      (s : ℝ) ≤
        ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
          α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
          (if 0 ≤ β then β * (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) else β) →
      C_const * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * n_r ^ s ≤
        k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) := by
    intro α β hα hcomb hC_le hk_exp_le hn_exp_le
    have hb1_pow :
        ((1 / (2 * M)) * k * n_r ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))) ^ α ≤
          (m_r ^ ((r - 2 : ℕ) : ℝ)) ^ α :=
      Real.rpow_le_rpow (by positivity) hb1 hα
    rw [Real.mul_rpow (by positivity) (by positivity),
      Real.mul_rpow (by positivity) (by positivity),
      ← Real.rpow_mul hn_pos.le, ← Real.rpow_mul hm_pos.le] at hb1_pow
    have hm_split : m_r ^ (s + t - r) = m_r ^ (((r - 2 : ℕ) : ℝ) * α) * m_r ^ β := by
      rw [← Real.rpow_natCast m_r (s + t - r), ← Real.rpow_add hm_pos, hstr_cast, hr2]
      congr 1
      linarith
    by_cases hβ : 0 ≤ β
    · simp only [hβ, ↓reduceIte] at hk_exp_le hn_exp_le
      have hb2_pow :
          (k ^ (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) *
              n_r ^ (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) ^ β ≤
            m_r ^ β :=
        Real.rpow_le_rpow (by positivity) hb2 hβ
      rw [Real.mul_rpow (by positivity) (by positivity),
        ← Real.rpow_mul hk_pos.le, ← Real.rpow_mul hn_pos.le] at hb2_pow
      have hcomb_bound :
          (1 / (2 * M)) ^ α *
              k ^ (1 + α + β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ))) *
              n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                β * (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) ≤
            k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) := by
        have hk_id : k ^ (1 + α + β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ))) =
            k * k ^ α * k ^ (β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ))) := by
          rw [Real.rpow_add hk_pos, Real.rpow_add hk_pos, Real.rpow_one]
        have hn_id :
            n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
              α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
              β * (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) =
            n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
              n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α) *
              n_r ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * β) := by
          rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
          ring_nf
        rw [hk_id, hn_id, hm_split]
        calc (1 / (2 * M)) ^ α *
                (k * k ^ α * k ^ (β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)))) *
                (n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                  n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α) *
                  n_r ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * β))
            = k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                (((1 / (2 * M)) ^ α * k ^ α *
                    n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α)) *
                  (k ^ ((((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) * β) *
                    n_r ^ ((((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ)) * β))) := by
                ring_nf
          _ ≤ k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                (m_r ^ (((r - 2 : ℕ) : ℝ) * α) * m_r ^ β) := by
                gcongr
      have hk_pow_le : k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) ≤
          k ^ (1 + α + β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ))) :=
        Real.rpow_le_rpow_of_exponent_le hk hk_exp_le
      have hn_pow_le : n_r ^ s ≤
          n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
            α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
            β * (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) := by
        rw [← Real.rpow_natCast n_r s]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn_exp_le
      calc C_const * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * n_r ^ s
          ≤ (1 / (2 * M)) ^ α *
              k ^ (1 + α + β * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ))) *
              n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                β * (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))) := by gcongr
        _ ≤ k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) :=
              hcomb_bound
    · simp only [hβ, ↓reduceIte, add_zero] at hk_exp_le hn_exp_le
      have hβ_neg : β ≤ 0 := le_of_not_ge hβ
      have hm_beta : n_r ^ β ≤ m_r ^ β := Real.rpow_le_rpow_of_nonpos hm_pos hmn hβ_neg
      have hcomb_bound :
          (1 / (2 * M)) ^ α * k ^ (1 + α) *
              n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) + β) ≤
            k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) := by
        have hk_id : k ^ (1 + α) = k * k ^ α := by rw [Real.rpow_add hk_pos, Real.rpow_one]
        have hn_id :
            n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
              α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) + β) =
            n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
              n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α) * n_r ^ β := by
          rw [Real.rpow_add hn_pos, Real.rpow_add hn_pos]
          ring_nf
        rw [hk_id, hn_id, hm_split]
        calc (1 / (2 * M)) ^ α * (k * k ^ α) *
                (n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                  n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α) * n_r ^ β)
            = k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                (((1 / (2 * M)) ^ α * k ^ α *
                    n_r ^ (((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * α)) * n_r ^ β) := by
                ring
          _ ≤ k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                (m_r ^ (((r - 2 : ℕ) : ℝ) * α) * m_r ^ β) := by
                gcongr
      have hk_pow_le : k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) ≤ k ^ (1 + α) :=
        Real.rpow_le_rpow_of_exponent_le hk hk_exp_le
      have hn_pow_le : n_r ^ s ≤
          n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
            α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) + β) := by
        rw [← Real.rpow_natCast n_r s]
        exact Real.rpow_le_rpow_of_exponent_le (by linarith) hn_exp_le
      calc C_const * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * n_r ^ s
          ≤ (1 / (2 * M)) ^ α * k ^ (1 + α) *
              n_r ^ (((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) +
                α * ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) + β) := by gcongr
        _ ≤ k * n_r ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * m_r ^ (s + t - r) :=
              hcomb_bound
  have hC_bound : ∀ {α : ℝ}, α ≤ ((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ) →
      C_const ≤ (1 / (2 * M)) ^ α := by
    intro α hα_ub
    exact Real.rpow_le_rpow_of_exponent_ge hM_inv_pos hM_inv_le1 hα_ub
  by_cases hA : A ≤ 0
  · refine h_helper 0 ((s : ℝ) + (t : ℝ) - (r : ℝ)) le_rfl (by ring) ?_ ?_ ?_
    · apply hC_bound
      positivity
    · simp only [hstr_pos.le, ↓reduceIte, add_zero]
      push_cast
      rw [hr1, hc2_eq, div_le_iff₀ (by positivity)]
      have : A ≤ 0 := hA
      dsimp [A] at this
      have hden_pos : 0 < (r : ℝ) * ((r : ℝ) - 1) := mul_pos hr_pos hr1_pos
      calc (s : ℝ) * (t : ℝ)
          = (2 * (s : ℝ) * (t : ℝ)) / 2 := by ring
        _ ≤ ((r : ℝ) * ((r : ℝ) - 1) + ((s : ℝ) + (t : ℝ) - (r : ℝ)) * ((r : ℝ) + 1)) / 2 := by
            linarith
        _ = (1 + ((s : ℝ) + (t : ℝ) - (r : ℝ)) * (((r : ℝ) + 1) / ((r : ℝ) * ((r : ℝ) - 1)))) *
              ((r : ℝ) * ((r : ℝ) - 1) / 2) := by
            field_simp
    · simp only [hstr_pos.le, ↓reduceIte, zero_mul, add_zero]
      have h2s_pos : 0 < 2 * (s : ℝ) := by positivity
      rw [← mul_le_mul_iff_of_pos_left h2s_pos]
      push_cast
      rw [hc2_eq]
      field_simp
      nlinarith
  · push Not at hA
    by_cases hB : 0 ≤ B
    · have hα_nonneg : 0 ≤ A / 2 := by linarith
      have hβ_nonneg : 0 ≤ B / 2 := by linarith
      have hk_eq :
          ((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ) =
            1 + A / 2 + (B / 2) * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) := by
        push_cast
        rw [hr1, hc2_eq]
        dsimp [A, B]
        field_simp
        ring
      refine h_helper (A / 2) (B / 2) hα_nonneg (by dsimp [B]; ring) ?_ ?_ ?_
      · apply hC_bound
        rw [hk_eq]
        have : 0 ≤ (B / 2) * (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) := by positivity
        linarith
      · simp only [hβ_nonneg, ↓reduceIte]
        exact le_of_eq hk_eq
      · simp only [hβ_nonneg, ↓reduceIte]
        apply le_of_eq
        push_cast
        rw [hc2_eq]
        dsimp [A, B]
        field_simp
        ring
    · push Not at hB
      let α := (2 * (s : ℝ) * (t : ℝ) - (r : ℝ) * ((r : ℝ) - 1)) / ((r : ℝ) * ((r : ℝ) - 1))
      let β := ((s : ℝ) + (t : ℝ) - (r : ℝ)) - α * ((r : ℝ) - 2)
      have hα_pos : 0 < α := by
        dsimp [α]
        rw [div_pos_iff_of_pos_right (mul_pos hr_pos hr1_pos)]
        dsimp [A] at hA
        nlinarith
      have hβ_neg : β < 0 := by
        dsimp [β, α]
        rw [sub_lt_zero, ← mul_div_right_comm, lt_div_iff₀ (mul_pos hr_pos hr1_pos)]
        dsimp [B, A] at hB
        nlinarith
      have hk_eq : ((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ) = 1 + α := by
        push_cast
        rw [hc2_eq]
        dsimp [α]
        field_simp
        ring
      refine h_helper α β hα_pos.le (by dsimp [β]; ring) ?_ ?_ ?_
      · apply hC_bound
        rw [hk_eq]
        linarith
      · simp only [not_le_of_gt hβ_neg, ↓reduceIte, add_zero]
        exact le_of_eq hk_eq
      · simp only [not_le_of_gt hβ_neg, ↓reduceIte]
        apply le_of_eq
        rw [hc2_eq]
        dsimp [α, β]
        field_simp
        ring

end LargeRAnalysis

/-! ### 4. Main Clique-Union Obstruction Theorem -/

section MainTheorem

/-- **Clique-union obstruction for `K_{s, t}` supersaturation**:
if `2 ≤ s ≤ t` and `2 ≤ r ≤ (2st - s - t) / (s + t - 2)`, then any `n`-vertex graph `G` formed as
the union of `u` cliques of size `m` in which every edge belongs to at most `M` cliques and
`u * m ^ r = k * n ^ (r - r.choose 2 / s)` (`k ≥ k₀`) contains at least
`c * k ^ (s * t / r.choose 2) * n ^ s` unlabelled copies of `K_{s, t}`. -/
theorem union_of_cliques_kst_obstruction (s t r : ℕ) (hs : 2 ≤ s) (hst : s ≤ t) (hr : 2 ≤ r)
    (hr_ub : (r : ℝ) ≤ ((2 * s * t - s - t : ℕ) : ℝ) / ((s + t - 2 : ℕ) : ℝ))
    (M : ℝ) (hM : 1 ≤ M) :
    ∃ k₀ : ℝ, 0 < k₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ (n u m : ℕ) (G : SimpleGraph (Fin n)) (𝒞 : Finset (Finset (Fin n))) (k : ℝ),
        𝒞.card = u →
        (∀ C ∈ 𝒞, C.card = m) →
        (∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C) →
        (∀ x y : Fin n, G.Adj x y → ((𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card : ℝ) ≤ M) →
        (u : ℝ) * (m : ℝ) ^ r =
          k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) →
        k₀ ≤ k →
        c * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s ≤
          (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := by
  obtain ⟨C_es, hC_es, c_es, hc_es, N₀, hES⟩ :=
    kst_supersat_of_le_ncard_edgeSet s t (by omega : 1 ≤ s) hst
  obtain ⟨K_n, hK_n, hlarge_n⟩ := exists_k₀_for_large_n s r N₀ hs hr hM
  have hc2_pos : 0 < r.choose 2 := Nat.choose_pos hr
  have hc2_cast_pos : (0 : ℝ) < ((r.choose 2 : ℕ) : ℝ) := Nat.cast_pos.mpr hc2_pos
  have h4M_pos : 0 < 4 * M := by linarith
  have h2M_pos : 0 < 2 * M := by linarith
  let k_es_thr : ℝ := max 2 ((4 * M * C_es) ^ (r.choose 2))
  let k_m_thr : ℝ := 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) + 1
  let k₀ : ℝ := max K_n (max k_es_thr k_m_thr)
  have hk₀_pos : 0 < k₀ := lt_of_lt_of_le hK_n (le_max_left _ _)
  let c₁ : ℝ := c_es * (1 / (4 * M)) ^ (s * t)
  let c₀ : ℝ := 1 / (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ)
  let c₂ : ℝ := (c₀ / (2 * M)) * (1 / (2 * M)) ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ))
  let c : ℝ := min c₁ c₂
  have hc_pos : 0 < c := by
    have hc₁_pos : 0 < c₁ := by dsimp [c₁]; positivity
    have hc₂_pos : 0 < c₂ := by
      dsimp [c₂, c₀]
      have hden_pos :
          (0 : ℝ) < (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos
          (Nat.mul_pos (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos s))
            (Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.factorial_pos t)))
          (Nat.pow_pos (by omega)))
      have h1 : 0 < 1 / (((s ^ s * s.factorial) * (t ^ t * t.factorial) * (s + 1) ^ t : ℕ) : ℝ) :=
        one_div_pos.mpr hden_pos
      have h2 : 0 < (1 / (2 * M)) ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) :=
        Real.rpow_pos_of_pos (by positivity) _
      positivity
    exact lt_min hc₁_pos hc₂_pos
  refine ⟨k₀, hk₀_pos, c, hc_pos, ?_⟩
  intro n u m G 𝒞 k h𝒞_card h𝒞_size hG_union hG_mult hum_eq hk
  rcases Nat.eq_zero_or_pos n with rfl | hn_nat_pos
  · simp [show s ≠ 0 by omega]
  have hk_ge2 : 2 ≤ k := by
    have : k_es_thr ≤ k := (le_max_left _ _).trans ((le_max_right _ _).trans hk)
    exact (le_max_left _ _).trans this
  have hk_ge1 : 1 ≤ k := by linarith
  have hk_pos : 0 < k := by linarith
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn_nat_pos
  have hum_pos : (0 : ℝ) < (u : ℝ) * (m : ℝ) ^ r := by
    rw [hum_eq]
    exact mul_pos hk_pos (Real.rpow_pos_of_pos hn_pos _)
  have hu : 1 ≤ u := by
    by_contra hu0
    have : u = 0 := by omega
    subst this
    simp at hum_pos
  have hm1 : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this
    rw [Nat.cast_zero, zero_pow (by omega : r ≠ 0), mul_zero] at hum_pos
    exact lt_irrefl _ hum_pos
  have hmn : m ≤ n := m_le_n_of_clique_family hu h𝒞_card h𝒞_size
  have hm2 : 2 ≤ m := by
    by_contra hm_lt2
    have hm_eq1 : m = 1 := by omega
    have h𝒞_sub : 𝒞 ⊆ Finset.powersetCard 1 (Finset.univ : Finset (Fin n)) := by
      intro C hC
      exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ C, by rw [h𝒞_size C hC, hm_eq1]⟩
    have hu_le_n : u ≤ n := by
      calc u = 𝒞.card := h𝒞_card.symm
        _ ≤ (Finset.powersetCard 1 (Finset.univ : Finset (Fin n))).card :=
            Finset.card_le_card h𝒞_sub
        _ = n := by simp
    have hr_lt : r ≤ 2 * s - 2 := by
      have hden : (0 : ℝ) < ((s + t - 2 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hmul : (r : ℝ) * ((s + t - 2 : ℕ) : ℝ) ≤ ((2 * s * t - s - t : ℕ) : ℝ) :=
        (le_div_iff₀ hden).mp hr_ub
      have hnat : r * (s + t - 2) ≤ 2 * s * t - s - t := by exact_mod_cast hmul
      have h1 : 2 * s * t - s - t < (2 * s - 1) * (s + t - 2) := by
        have hst_le1 : s ≤ 2 * s * t := by nlinarith
        have hst_le2 : t ≤ 2 * s * t - s := Nat.le_sub_of_add_le (by nlinarith)
        zify [hst_le1, hst_le2, show 2 ≤ s + t by omega, show 1 ≤ 2 * s by omega]
        nlinarith
      have hpos : 0 < s + t - 2 := by omega
      have hlt : r < 2 * s - 1 := by nlinarith
      omega
    have hexp_ge1 : (1 : ℝ) ≤ (r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ) := by
      have hs_pos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast (by omega : 0 < s)
      have hc2_eq : ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) / 2 := by
        have h2 : 2 * r.choose 2 = r * (r - 1) := by
          rw [Nat.choose_two_right]
          exact Nat.mul_div_cancel' (Nat.even_mul_pred_self r).two_dvd
        have h2r : (2 : ℝ) * ((r.choose 2 : ℕ) : ℝ) = (r : ℝ) * ((r : ℝ) - 1) := by
          have := congrArg (fun x : ℕ ↦ (x : ℝ)) h2
          push_cast [Nat.cast_sub (by omega : 1 ≤ r)] at this
          exact this
        linarith
      have hr_le_real : (r : ℝ) ≤ 2 * (s : ℝ) - 2 := by
        have := (Nat.cast_le (α := ℝ)).mpr hr_lt
        push_cast [Nat.cast_sub (by omega : 2 ≤ 2 * s)] at this
        linarith
      have hr_ge2_real : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
      have hs_ge2_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      have hdiv : (r : ℝ) * ((r : ℝ) - 1) / (2 * (s : ℝ)) ≤ (r : ℝ) - 1 := by
        rw [div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (s : ℝ))]
        nlinarith
      rw [hc2_eq, div_div]
      linarith
    have hpow_ge : (n : ℝ) ≤ (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
        _ ≤ (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn_nat_pos) hexp_ge1
    have hu_le_real : (u : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hu_le_n
    rw [hm_eq1, Nat.cast_one, one_pow, mul_one] at hum_eq
    nlinarith
  have hn2 : 2 ≤ n := le_trans hm2 hmn
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hedge := u_mul_m_sq_le_four_mul_M_mul_ncard_edgeSet hm2 hM h𝒞_card h𝒞_size hG_union hG_mult
  have hum2 := u_mul_m_sq_le_two_mul_M_mul_n_sq hm2 hM h𝒞_card h𝒞_size hG_union hG_mult
  have hk_ub := k_le_two_mul_M_mul_n_rpow hm2 hr hmn hM hum2 hum_eq
  have hn_large : N₀ ≤ n := hlarge_n ((le_max_left _ _).trans hk) hk_ub
  rcases Nat.eq_or_lt_of_le hr with rfl | hr3
  · have hc2_one : (2 : ℕ).choose 2 = 1 := rfl
    have hexp_eq : ((2 : ℕ) : ℝ) - (((2 : ℕ).choose 2 : ℕ) : ℝ) / (s : ℝ) =
        (2 : ℝ) - 1 / (s : ℝ) := by
      rw [hc2_one]; push_cast; rfl
    rw [hexp_eq] at hum_eq
    have hedge_L : ((1 / (4 * M)) * k) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) ≤
        (G.edgeSet.ncard : ℝ) := by
      have : (u : ℝ) * (m : ℝ) ^ 2 = k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ)) := by
        simpa using hum_eq
      rw [this] at hedge
      calc ((1 / (4 * M)) * k) * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))
          = (k * (n : ℝ) ^ ((2 : ℝ) - 1 / (s : ℝ))) / (4 * M) := by ring
        _ ≤ (G.edgeSet.ncard : ℝ) := (div_le_iff₀' h4M_pos).mpr hedge
    have hL_ge_C : C_es ≤ (1 / (4 * M)) * k := by
      have hk_es : (4 * M * C_es) ^ ((2 : ℕ).choose 2) ≤ k :=
        (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
      rw [hc2_one, pow_one] at hk_es
      calc C_es = (1 / (4 * M)) * (4 * M * C_es) := by field_simp
        _ ≤ (1 / (4 * M)) * k := by gcongr
    have hsup := hES n hn_large G ((1 / (4 * M)) * k) hL_ge_C hedge_L
    have hc_le : c ≤ c₁ := min_le_left _ _
    have hk_rpow : k ^ (((s * t : ℕ) : ℝ) / (((2 : ℕ).choose 2 : ℕ) : ℝ)) = k ^ (s * t) := by
      rw [hc2_one, Nat.cast_one, div_one, Real.rpow_natCast]
    calc c * k ^ (((s * t : ℕ) : ℝ) / (((2 : ℕ).choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s
        ≤ c₁ * k ^ (s * t) * (n : ℝ) ^ s := by rw [hk_rpow]; gcongr
      _ = c_es * ((1 / (4 * M)) * k) ^ (s * t) * (n : ℝ) ^ s := by
          dsimp [c₁]
          rw [mul_pow]
          ring
      _ ≤ (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := hsup
  · obtain ⟨_, _, hr_st, hexp_nonpos, hlin⟩ := r_param_bounds hs hst hr3 hr_ub
    let T := k ^ (((r + 1 : ℕ) : ℝ) / ((r * (r - 1) : ℕ) : ℝ)) *
      (n : ℝ) ^ (((2 * s - r - 1 : ℤ) : ℝ) / ((2 * s : ℕ) : ℝ))
    by_cases hmT : (m : ℝ) ≤ T
    · have hedge_L := subcaseA_edge_bound hs hr3 hn2 hM hk_pos hm_pos hedge hum_eq hmT
      let L : ℝ := (1 / (4 * M)) * k ^ (1 / ((r.choose 2 : ℕ) : ℝ))
      have hL_ge_C : C_es ≤ L := by
        have hk_es : (4 * M * C_es) ^ (r.choose 2) ≤ k :=
          (le_max_right _ _).trans ((le_max_left _ _).trans ((le_max_right _ _).trans hk))
        have hpow_le : ((4 * M * C_es) ^ (r.choose 2)) ^ (1 / ((r.choose 2 : ℕ) : ℝ)) ≤
            k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) :=
          Real.rpow_le_rpow (by positivity) hk_es (by positivity)
        rw [← Real.rpow_natCast (4 * M * C_es), ← Real.rpow_mul (by positivity),
          mul_one_div_cancel hc2_cast_pos.ne', Real.rpow_one] at hpow_le
        dsimp [L]
        calc C_es = (1 / (4 * M)) * (4 * M * C_es) := by field_simp
          _ ≤ (1 / (4 * M)) * k ^ (1 / ((r.choose 2 : ℕ) : ℝ)) := by gcongr
      have hsup := hES n hn_large G L hL_ge_C hedge_L
      have hc_le : c ≤ c₁ := min_le_left _ _
      have hk_rpow :
          (k ^ (1 / ((r.choose 2 : ℕ) : ℝ))) ^ (s * t) =
            k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) := by
        rw [← Real.rpow_natCast (k ^ _), ← Real.rpow_mul hk_pos.le, one_div_mul_eq_div]
      calc c * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s
          ≤ c₁ * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s := by gcongr
        _ = c_es * L ^ (s * t) * (n : ℝ) ^ s := by
            dsimp [c₁, L]
            rw [mul_pow, hk_rpow]
            ring
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := hsup
    · push Not at hmT
      have hk_m : 2 * M * ((s + t : ℕ) : ℝ) ^ (r - 2) < k := by
        have : k_m_thr ≤ k := (le_max_right _ _).trans ((le_max_right _ _).trans hk)
        dsimp [k_m_thr] at this
        linarith
      have hm_st : s + t ≤ m := large_m_of_large_k hr3 hn2 hexp_nonpos hM hum2 hum_eq hk_m
      have hcopy := copyCount_kst_lower_of_large_m hs hst hm_st hM h𝒞_card h𝒞_size hG_union hG_mult
      have hr_split : 2 + (r - 2) = r := by omega
      have hb1 : (1 / (2 * M)) * k *
          (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤
          (m : ℝ) ^ ((r - 2 : ℕ) : ℝ) := by
        have humr_le : k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤
            2 * M * (n : ℝ) ^ (2 : ℕ) * (m : ℝ) ^ (r - 2) := by
          rw [← hum_eq]
          conv_lhs => rw [← hr_split]
          rw [pow_add, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hum2 (pow_nonneg hm_pos.le (r - 2))
        have hn_split :
            (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) =
              (n : ℝ) ^ (2 : ℕ) * (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) := by
          rw [← Real.rpow_natCast (n : ℝ) 2, ← Real.rpow_add hn_pos]
          congr 1
          ring
        rw [hn_split] at humr_le
        have hn2_pos : (0 : ℝ) < (n : ℝ) ^ (2 : ℕ) := by positivity
        have hdiv : k * (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) ≤
            2 * M * (m : ℝ) ^ (r - 2) := by
          have h1 : (k * (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))) *
              (n : ℝ) ^ (2 : ℕ) ≤ (2 * M * (m : ℝ) ^ (r - 2)) * (n : ℝ) ^ (2 : ℕ) := by
            linarith
          exact le_of_mul_le_mul_right h1 hn2_pos
        calc (1 / (2 * M)) * k * (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))
            = (k * (n : ℝ) ^ ((r : ℝ) - 2 - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ))) / (2 * M) := by
                ring
          _ ≤ (m : ℝ) ^ (r - 2) := (div_le_iff₀' h2M_pos).mpr hdiv
          _ = (m : ℝ) ^ ((r - 2 : ℕ) : ℝ) := (Real.rpow_natCast (m : ℝ) (r - 2)).symm
      have hexp_bound := subcaseB_exponent_bound hs hr3 hr_st hlin hM hk_ge1
        (by exact_mod_cast hn2) (by exact_mod_cast (by omega : 1 ≤ m))
        (Nat.cast_le.mpr hmn) hb1 hmT.le
      have hc_le : c ≤ c₂ := min_le_right _ _
      have hr_st_le : r ≤ s + t := by omega
      have hst_split : r + (s + t - r) = s + t := by omega
      have hum_st : (u : ℝ) * (m : ℝ) ^ (s + t) =
          k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) * (m : ℝ) ^ (s + t - r) := by
        conv_lhs => rw [← hst_split]
        rw [pow_add, ← mul_assoc, hum_eq]
      calc c * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s
          ≤ c₂ * k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s := by gcongr
        _ = (c₀ / (2 * M)) *
              ((1 / (2 * M)) ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) *
                k ^ (((s * t : ℕ) : ℝ) / ((r.choose 2 : ℕ) : ℝ)) * (n : ℝ) ^ s) := by
            dsimp [c₂]
            ring
        _ ≤ (c₀ / (2 * M)) *
              (k * (n : ℝ) ^ ((r : ℝ) - ((r.choose 2 : ℕ) : ℝ) / (s : ℝ)) *
                (m : ℝ) ^ (s + t - r)) := by gcongr
        _ = (c₀ / (2 * M)) * (u : ℝ) * (m : ℝ) ^ (s + t) := by
            rw [← hum_st]
            ring
        _ ≤ (G.copyCount (completeBipartiteGraph (Fin s) (Fin t)) : ℝ) := hcopy

/-- Concrete non-vacuity check: for any `u` and `2 ≤ m`, the `u` pairwise-disjoint `m`-blocks
in `Fin (u * m)` and their disjoint-clique union graph satisfy all structural hypotheses of
`union_of_cliques_kst_obstruction` with `M = 1`. -/
theorem disjoint_cliques_satisfy_obstruction_hypotheses (u m : ℕ) (hm : 2 ≤ m) :
    let n := u * m
    let block : Fin u → Finset (Fin n) := fun i ↦
      Finset.univ.filter fun x : Fin n ↦ x.val / m = i.val
    let 𝒞 : Finset (Finset (Fin n)) := Finset.univ.image block
    let G : SimpleGraph (Fin n) :=
      { Adj := fun x y ↦ x ≠ y ∧ x.val / m = y.val / m
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.symm⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
    𝒞.card = u ∧
      (∀ C ∈ 𝒞, C.card = m) ∧
      (∀ x y : Fin n, G.Adj x y ↔ x ≠ y ∧ ∃ C ∈ 𝒞, x ∈ C ∧ y ∈ C) ∧
      (∀ x y : Fin n, G.Adj x y → ((𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card : ℝ) ≤ 1) := by
  intro n block 𝒞 G
  have hm_pos : 0 < m := by omega
  have hblock_card : ∀ i : Fin u, (block i).card = m := by
    intro i
    let f : Fin m → Fin n := fun j ↦
      ⟨i.val * m + j.val, by
        dsimp only [n]
        have hi : i.val + 1 ≤ u := i.isLt
        have : (i.val + 1) * m ≤ u * m := Nat.mul_le_mul_right m hi
        nlinarith [j.isLt]⟩
    have hbij : block i = Finset.univ.image f := by
      ext x
      simp only [block, f, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
        Fin.ext_iff]
      constructor
      · intro hx
        refine ⟨⟨x.val % m, Nat.mod_lt _ hm_pos⟩, ?_⟩
        rw [← hx, Nat.mul_comm, Nat.div_add_mod]
      · rintro ⟨j, h⟩
        rw [← h, Nat.mul_comm i.val m, Nat.mul_add_div hm_pos, Nat.div_eq_of_lt j.isLt, add_zero]
    rw [hbij, Finset.card_image_of_injective _ (fun j₁ j₂ h ↦ by
      have hv : i.val * m + j₁.val = i.val * m + j₂.val := congrArg Fin.val h
      exact Fin.ext (by omega)), Finset.card_univ, Fintype.card_fin]
  have hblock_inj : Function.Injective block := by
    intro i₁ i₂ h
    obtain ⟨x, hx⟩ := Finset.card_pos.mp (by rw [hblock_card i₁]; omega : 0 < (block i₁).card)
    have hx₂ : x ∈ block i₂ := h ▸ hx
    have h1 := (Finset.mem_filter.mp hx).2
    have h2 := (Finset.mem_filter.mp hx₂).2
    exact Fin.ext (h1.symm.trans h2)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ hblock_inj, Finset.card_univ, Fintype.card_fin]
  · intro C hC
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
    exact hblock_card i
  · intro x y
    constructor
    · rintro ⟨hne, hdiv⟩
      have hi_lt : x.val / m < u := Nat.div_lt_of_lt_mul (Nat.mul_comm u m ▸ x.isLt)
      refine ⟨hne, block ⟨x.val / m, hi_lt⟩,
        Finset.mem_image.mpr ⟨⟨x.val / m, hi_lt⟩, Finset.mem_univ _, rfl⟩, ?_, ?_⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hdiv.symm⟩
    · rintro ⟨hne, C, hC, hxC, hyC⟩
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC
      have hx_eq : x.val / m = i.val := (Finset.mem_filter.mp hxC).2
      have hy_eq : y.val / m = i.val := (Finset.mem_filter.mp hyC).2
      exact ⟨hne, hx_eq.trans hy_eq.symm⟩
  · intro x y _
    have hi_lt : x.val / m < u := Nat.div_lt_of_lt_mul (Nat.mul_comm u m ▸ x.isLt)
    have hsub : (𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C) ⊆ {block ⟨x.val / m, hi_lt⟩} := by
      intro C hC
      obtain ⟨hC𝒞, hxC, _⟩ := Finset.mem_filter.mp hC
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hC𝒞
      have hi : x.val / m = i.val := (Finset.mem_filter.mp hxC).2
      rw [Finset.mem_singleton]
      congr 1
      exact Fin.ext hi.symm
    have hcard : (𝒞.filter fun C ↦ x ∈ C ∧ y ∈ C).card ≤ 1 :=
      (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)
    exact_mod_cast hcard

end MainTheorem

end Papers.arxiv_2312_08265
