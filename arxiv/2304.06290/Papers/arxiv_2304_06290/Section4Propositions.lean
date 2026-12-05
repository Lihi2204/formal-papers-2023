module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jinwon Choi, Jooyeon Park, "The minimal
   spectral radius with given independence number", arXiv:2304.06290,
   https://arxiv.org/abs/2304.06290. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06290.BicyclicMinimizer

/-!
# Section 4 Spectral Propositions for `n ≡ 0, 4 (mod 6)`

This module proves the three structural spectral-radius bounds for $n \equiv 0, 4 \pmod{6}$ in
Jinwon Choi and Jooyeon Park, *The minimal spectral radius with given independence number*
(`arXiv:2304.06290`, standard Lean axioms):

1. Strict lower bounds for connected graphs containing $C(m, q)$
   (`adjSpectralRadius_gt_of_contains_coalescedCycles_mod0`,
   `adjSpectralRadius_gt_of_contains_coalescedCycles_mod4`).
2. Lower bounds and equality characterizations for connected graphs containing $P(m, p, q)$
   (`adjSpectralRadius_ge_of_contains_thetaBicyclic_mod0`,
   `adjSpectralRadius_ge_of_contains_thetaBicyclic_mod4`).
3. Lower bounds and equality characterizations for graphs in
   $\mathbb{G}_{n, \lceil n / 2 \rceil - 1}$ whose cycles are mutually disjoint
   (`adjSpectralRadius_ge_of_disjoint_cycles_mod0`,
   `adjSpectralRadius_ge_of_disjoint_cycles_mod4`).

## Source correspondence

Corresponds to `arXiv:2304.06290` (`main.tex`, Section 4):

* Proposition 4.6 (`\label{Csub}`, lines 502–519):
  `adjSpectralRadius_gt_of_contains_coalescedCycles_mod0`,
  `adjSpectralRadius_gt_of_contains_coalescedCycles_mod4`.
* Proposition 4.7 (`\label{Psub}`, lines 523–554):
  `adjSpectralRadius_ge_of_contains_thetaBicyclic_mod0`,
  `adjSpectralRadius_ge_of_contains_thetaBicyclic_mod4`.
* Proposition 4.8 (`\label{Bsub}`, lines 558–643):
  `adjSpectralRadius_ge_of_disjoint_cycles_mod0`,
  `adjSpectralRadius_ge_of_disjoint_cycles_mod4`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_06290

open SimpleGraph

/-! ### 1. Graphs Containing `C(m, q)` for `n ≡ 0, 4 (mod 6)` -/

section CoalescedSubgraph

/-- Common lower bound for even-order graphs containing `C(m, q)`:
`ρ(P(n / 2, 1, n / 2)) < ρ(G)`. -/
private lemma adjSpectralRadius_theta_half_one_half_lt_of_contains_coalescedCycles
    {V : Type*} [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n m q : ℕ}
    (hn : 8 ≤ n) (heven : n % 2 = 0) (hcard : Fintype.card V = n)
    (hm : 3 ≤ m) (hq : 3 ≤ q) (hsub : ContainsSubgraph G (coalescedCycles m q)) :
    (thetaBicyclic (n / 2) 1 (n / 2)).adjSpectralRadius < G.adjSpectralRadius := by
  have hcard_le : m + q - 1 ≤ n := by
    have hc := hsub.card_le
    rw [card_verts_fin1_chain2 (by omega) (by omega), hcard] at hc
    exact hc
  let q' := n + 1 - m
  have hle1 : (coalescedCycles m q').adjSpectralRadius ≤ G.adjSpectralRadius :=
    (adjSpectralRadius_coalescedCycles_le_of_le hm hq le_rfl (by omega)).trans
      (adjSpectralRadius_le_of_containsSubgraph hsub)
  have hle2 : (coalescedCycles (n / 2 + 1) (n / 2)).adjSpectralRadius ≤
      (coalescedCycles m q').adjSpectralRadius :=
    (adjSpectralRadius_coalescedCycles_le_of_spread_le hm (by omega)
      (by omega) (by omega) (by omega) (by omega)).1
  have hlt : (dumbbellBicyclic (n / 2) 1 (n / 2)).adjSpectralRadius <
      (coalescedCycles (n / 2 + 1) (n / 2)).adjSpectralRadius :=
    adjSpectralRadius_dumbbellBicyclic_lt_coalescedCycles le_rfl (by omega) le_rfl
  have hPB : (thetaBicyclic (n / 2) 1 (n / 2)).adjSpectralRadius =
      (dumbbellBicyclic (n / 2) 1 (n / 2)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) le_rfl
  linarith

/-- If `n ≥ 7`, `n ≡ 0 (mod 6)`, and a graph `G` of order `n` contains `C(m, q)` as a subgraph
(`3 ≤ m, q`), then `ρ(B(k + 1, k - 1, k + 1)) < ρ(G)` where `k = ⌈n / 3⌉`. -/
theorem adjSpectralRadius_gt_of_contains_coalescedCycles_mod0 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0)
    (hcard : Fintype.card V = n) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hsub : ContainsSubgraph G (coalescedCycles m q)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius < G.adjSpectralRadius := by
  intro k
  obtain ⟨_, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hlt := adjSpectralRadius_theta_half_one_half_lt_of_contains_coalescedCycles
    (by omega) (by omega) hcard hm hq hsub
  have hval_half : IsValidThetaParams (n / 2) 1 (n / 2) := by
    rw [isValidThetaParams_iff]; omega
  have hval_opt : IsValidThetaParams k (k + 1) k := by
    rw [isValidThetaParams_iff]; omega
  have hne : ¬ Nonempty (thetaBicyclic (n / 2) 1 (n / 2) ≃g thetaBicyclic k (k + 1) k) := by
    rintro ⟨e⟩
    have hc := thetaBicyclic_iso_count_eq hval_half hval_opt e 1
    split_ifs at hc <;> omega
  have hge := (adjSpectralRadius_thetaBicyclic_ge_mod0 hval_half hk4 (by omega) hne).1
  have hPB : (thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
      (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  linarith

/-- If `n ≥ 7`, `n ≡ 4 (mod 6)`, and a graph `G` of order `n` contains `C(m, q)` as a subgraph
(`3 ≤ m, q`), then `ρ(B(k - 1, k + 1, k - 1)) < ρ(G)` where `k = ⌈n / 3⌉`. -/
theorem adjSpectralRadius_gt_of_contains_coalescedCycles_mod4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4)
    (hcard : Fintype.card V = n) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hsub : ContainsSubgraph G (coalescedCycles m q)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius < G.adjSpectralRadius := by
  intro k
  obtain ⟨_, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hlt := adjSpectralRadius_theta_half_one_half_lt_of_contains_coalescedCycles
    (by omega) (by omega) hcard hm hq hsub
  have hval_half : IsValidThetaParams (n / 2) 1 (n / 2) := by
    rw [isValidThetaParams_iff]; omega
  have hval_opt : IsValidThetaParams k (k - 1) k := by
    rw [isValidThetaParams_iff]; omega
  have hne : ¬ Nonempty (thetaBicyclic (n / 2) 1 (n / 2) ≃g thetaBicyclic k (k - 1) k) := by
    rintro ⟨e⟩
    have hc := thetaBicyclic_iso_count_eq hval_half hval_opt e 1
    split_ifs at hc <;> omega
  have hge := (adjSpectralRadius_thetaBicyclic_ge_mod4 hval_half hk4 (by omega) hne).1
  have hPB : (thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
      (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  linarith

end CoalescedSubgraph

/-! ### 2. Graphs Containing `P(m, p, q)` for `n ≡ 0, 4 (mod 6)` -/

section ThetaSubgraph

/-- If `G` has order `a + b + c - 1` (`2 ≤ a, b, c`), contains `P(a, b, c)` as a subgraph, and is
not isomorphic to `P(a, b, c)`, then `G` contains a strictly smaller valid theta graph
`P(m', p', q')` with `m' + p' + q' < a + b + c`. -/
private lemma exists_smaller_thetaBicyclic_of_contains_not_iso {V : Type*} [Fintype V]
    {G : SimpleGraph V} {a b c : ℕ} (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c)
    (hcard : Fintype.card V = a + b + c - 1)
    (hsub : ContainsSubgraph G (thetaBicyclic a b c))
    (hne : ¬ Nonempty (G ≃g thetaBicyclic a b c)) :
    ∃ m' p' q', IsValidThetaParams m' p' q' ∧ m' + p' + q' < a + b + c ∧
      ContainsSubgraph G (thetaBicyclic m' p' q') := by
  obtain ⟨f, hf⟩ := containsSubgraph_iff.mp hsub
  have hcardW : Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1)) = Fintype.card V := by
    rw [card_verts_fin2_chain3 (by omega) (by omega) (by omega), hcard]
  let eW : (Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1)) ≃ V :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcardW⟩)
  let G' : SimpleGraph (Fin 2 ⊕ Σ e : Fin 3, Fin (![a, b, c] e - 1)) := G.comap eW
  let isoG : G' ≃g G := Iso.comap eW G
  have hle : thetaBicyclic a b c ≤ G' := fun u v huv ↦ by
    change G.Adj (f u) (f v)
    exact hf ⟨f.injective.ne huv.ne, u, v, huv, rfl, rfl⟩
  have hne' : thetaBicyclic a b c ≠ G' := by
    intro hEq
    have hG' : G' ≃g thetaBicyclic a b c := hEq ▸ Iso.refl
    exact hne ⟨isoG.symm.trans hG'⟩
  obtain ⟨m', p', q', hval', hlt', hsub'⟩ :=
    exists_smaller_thetaBicyclic_of_proper_supergraph ha hb hc (lt_of_le_of_ne hle hne')
  exact ⟨m', p', q', hval', hlt', (iso_containsSubgraph_iff_left isoG).mp hsub'⟩

/-- Adding `d ≥ 1` to a maximum coordinate of `(m, p, q)` produces a strictly larger coordinate
triple `(m', p', q')` with `m' + p' + q' = m + p + q + d` whose unique strict maximum is one of the
coordinates; in particular it is never a permutation of `(k, k - 1, k)`, and is a permutation of
`(k, k + 1, k)` only when `(m, p, q) = (k, k, k)`. -/
private lemma exists_subdivided_theta_sum {m p q d : ℕ} (hval : IsValidThetaParams m p q)
    (hd : 1 ≤ d) :
    ∃ m' p' q', IsValidThetaParams m' p' q' ∧ m ≤ m' ∧ p ≤ p' ∧ q ≤ q' ∧
      (m, p, q) ≠ (m', p', q') ∧ m' + p' + q' = m + p + q + d ∧
      ((m' > p' ∧ m' > q' ∧ p' = p ∧ q' = q ∧ m' = m + d ∧ p ≤ m ∧ q ≤ m) ∨
       (p' > m' ∧ p' > q' ∧ m' = m ∧ q' = q ∧ p' = p + d ∧ m ≤ p ∧ q ≤ p) ∨
       (q' > m' ∧ q' > p' ∧ m' = m ∧ p' = p ∧ q' = q + d ∧ m ≤ q ∧ p ≤ q)) := by
  rw [isValidThetaParams_iff] at hval
  by_cases hm : p ≤ m ∧ q ≤ m
  · refine ⟨m + d, p, q, by rw [isValidThetaParams_iff]; omega, by omega, le_rfl, le_rfl,
      fun h ↦ by simp only [Prod.mk.injEq] at h; omega, by omega,
      Or.inl ⟨by omega, by omega, rfl, rfl, rfl, hm.1, hm.2⟩⟩
  · by_cases hp : m ≤ p ∧ q ≤ p
    · refine ⟨m, p + d, q, by rw [isValidThetaParams_iff]; omega, le_rfl, by omega, le_rfl,
        fun h ↦ by simp only [Prod.mk.injEq] at h; omega, by omega,
        Or.inr (Or.inl ⟨by omega, by omega, rfl, rfl, rfl, hp.1, hp.2⟩)⟩
    · refine ⟨m, p, q + d, by rw [isValidThetaParams_iff]; omega, le_rfl, le_rfl, by omega,
        fun h ↦ by simp only [Prod.mk.injEq] at h; omega, by omega,
        Or.inr (Or.inr ⟨by omega, by omega, rfl, rfl, rfl, by omega, by omega⟩)⟩

/-- Core bound for `n ≡ 0 (mod 6)` once `P* ≇ P(k, k + 1, k)` or `m + p + q < 3 * k + 1`. -/
private lemma adjSpectralRadius_ge_of_theta_mod0_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m p q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0)
    (hConn : G.Connected) (hval : IsValidThetaParams m p q)
    (hsub : ContainsSubgraph G (thetaBicyclic m p q))
    (hred : (m + p + q = 3 * ⌈(n : ℚ) / 3⌉₊ + 1 ∧
        ¬ Nonempty (thetaBicyclic m p q ≃g
          thetaBicyclic ⌈(n : ℚ) / 3⌉₊ (⌈(n : ℚ) / 3⌉₊ + 1) ⌈(n : ℚ) / 3⌉₊)) ∨
      m + p + q < 3 * ⌈(n : ℚ) / 3⌉₊ + 1) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = G.adjSpectralRadius →
        Nonempty (G ≃g thetaBicyclic (k + 1) (k - 1) (k + 1))) := by
  intro k
  obtain ⟨_, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hPB : (thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
      (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  have hle_G := adjSpectralRadius_le_of_containsSubgraph hsub
  rcases hred with ⟨hsum, hneP⟩ | hlt_sum
  · have hge := adjSpectralRadius_thetaBicyclic_ge_mod0 hval hk4 hsum hneP
    refine ⟨hPB ▸ hge.1.trans hle_G, fun heq ↦ ?_⟩
    have heq_P : (thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
        (thetaBicyclic m p q).adjSpectralRadius :=
      le_antisymm hge.1 (hPB.symm ▸ heq.symm ▸ hle_G)
    have heq_G : G.adjSpectralRadius = (thetaBicyclic m p q).adjSpectralRadius :=
      le_antisymm (heq.symm ▸ hPB ▸ hge.1) hle_G
    obtain ⟨e₁⟩ := (adjSpectralRadius_eq_iff_iso_of_containsSubgraph hConn hsub).mp heq_G
    obtain ⟨e₂⟩ := hge.2.mp heq_P
    exact ⟨e₁.trans e₂⟩
  · have hlt : (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius <
        G.adjSpectralRadius := by
      by_cases hkkk : m = k ∧ p = k ∧ q = k
      · rcases hkkk with ⟨rfl, rfl, rfl⟩
        have hdiag := adjSpectralRadius_dumbbellBicyclic_balanced_lt_diagonal (by omega : 3 ≤ k)
        have hPBk := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega : 3 ≤ k)
          (by omega : 1 ≤ k)
        linarith
      · let d := 3 * k + 1 - (m + p + q)
        obtain ⟨m', p', q', hval', hm', hp', hq', hne_tup, hsum', hmax⟩ :=
          exists_subdivided_theta_sum hval (d := d) (by omega)
        have hsum_eq : m' + p' + q' = 3 * k + 1 := by omega
        have hval_opt : IsValidThetaParams k (k + 1) k := by
          rw [isValidThetaParams_iff]; omega
        have hne_opt : ¬ Nonempty (thetaBicyclic m' p' q' ≃g thetaBicyclic k (k + 1) k) := by
          rintro ⟨e⟩
          have hck := thetaBicyclic_iso_count_eq hval' hval_opt e k
          have hR : (if k = k then 1 else 0) + (if k + 1 = k then 1 else 0) +
              (if k = k then 1 else 0) = 2 := by split_ifs <;> omega
          rw [hR] at hck
          rcases hmax with h | h | h <;> (split_ifs at hck <;> omega)
        have hge := (adjSpectralRadius_thetaBicyclic_ge_mod0 hval' hk4 hsum_eq hne_opt).1
        have hsub_lt := adjSpectralRadius_thetaBicyclic_lt_of_le hval hm' hp' hq' hne_tup
        linarith
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩

/-- Core bound for `n ≡ 4 (mod 6)` once `P* ≇ P(k, k - 1, k)` or `m + p + q < 3 * k - 1`. -/
private lemma adjSpectralRadius_ge_of_theta_mod4_aux {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m p q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4)
    (hConn : G.Connected) (hval : IsValidThetaParams m p q)
    (hsub : ContainsSubgraph G (thetaBicyclic m p q))
    (hred : (m + p + q = 3 * ⌈(n : ℚ) / 3⌉₊ - 1 ∧
        ¬ Nonempty (thetaBicyclic m p q ≃g
          thetaBicyclic ⌈(n : ℚ) / 3⌉₊ (⌈(n : ℚ) / 3⌉₊ - 1) ⌈(n : ℚ) / 3⌉₊)) ∨
      m + p + q < 3 * ⌈(n : ℚ) / 3⌉₊ - 1) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = G.adjSpectralRadius →
        Nonempty (G ≃g thetaBicyclic (k - 1) (k + 1) (k - 1))) := by
  intro k
  obtain ⟨_, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hPB : (thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
      (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  have hle_G := adjSpectralRadius_le_of_containsSubgraph hsub
  rcases hred with ⟨hsum, hneP⟩ | hlt_sum
  · have hge := adjSpectralRadius_thetaBicyclic_ge_mod4 hval hk4 hsum hneP
    refine ⟨hPB ▸ hge.1.trans hle_G, fun heq ↦ ?_⟩
    have heq_P : (thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
        (thetaBicyclic m p q).adjSpectralRadius :=
      le_antisymm hge.1 (hPB.symm ▸ heq.symm ▸ hle_G)
    have heq_G : G.adjSpectralRadius = (thetaBicyclic m p q).adjSpectralRadius :=
      le_antisymm (heq.symm ▸ hPB ▸ hge.1) hle_G
    obtain ⟨e₁⟩ := (adjSpectralRadius_eq_iff_iso_of_containsSubgraph hConn hsub).mp heq_G
    obtain ⟨e₂⟩ := hge.2.mp heq_P
    exact ⟨e₁.trans e₂⟩
  · let d := 3 * k - 1 - (m + p + q)
    obtain ⟨m', p', q', hval', hm', hp', hq', hne_tup, hsum', hmax⟩ :=
      exists_subdivided_theta_sum hval (d := d) (by omega)
    have hsum_eq : m' + p' + q' = 3 * k - 1 := by omega
    have hval_opt : IsValidThetaParams k (k - 1) k := by rw [isValidThetaParams_iff]; omega
    have hne_opt : ¬ Nonempty (thetaBicyclic m' p' q' ≃g thetaBicyclic k (k - 1) k) := by
      rintro ⟨e⟩
      have hck := thetaBicyclic_iso_count_eq hval' hval_opt e k
      have hR : (if k = k then 1 else 0) + (if k - 1 = k then 1 else 0) +
          (if k = k then 1 else 0) = 2 := by split_ifs <;> omega
      rw [hR] at hck
      rcases hmax with h | h | h <;> (split_ifs at hck <;> omega)
    have hge := (adjSpectralRadius_thetaBicyclic_ge_mod4 hval' hk4 hsum_eq hne_opt).1
    have hsub_lt := adjSpectralRadius_thetaBicyclic_lt_of_le hval hm' hp' hq' hne_tup
    have hlt : (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius <
        G.adjSpectralRadius := by linarith
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩

/-- If `n ≥ 7`, `n ≡ 0 (mod 6)`, and a connected graph `G` of order `n` not isomorphic to
`P(k, k + 1, k)` contains `P(m, p, q)` (`2 ≤ m, q`, `1 ≤ p`), then
`ρ(B(k + 1, k - 1, k + 1)) ≤ ρ(G)` with equality iff `G ≃g P(k + 1, k - 1, k + 1)`. -/
theorem adjSpectralRadius_ge_of_contains_thetaBicyclic_mod0 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m p q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0)
    (hConn : G.Connected) (hcard : Fintype.card V = n) (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hsub : ContainsSubgraph G (thetaBicyclic m p q))
    (hne : ¬ Nonempty (G ≃g thetaBicyclic ⌈(n : ℚ) / 3⌉₊ (⌈(n : ℚ) / 3⌉₊ + 1) ⌈(n : ℚ) / 3⌉₊)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = G.adjSpectralRadius ↔
        Nonempty (G ≃g thetaBicyclic (k + 1) (k - 1) (k + 1))) := by
  intro k
  obtain ⟨_, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  have hPB : (thetaBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
      (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  have hval : IsValidThetaParams m p q := by rw [isValidThetaParams_iff]; omega
  have hcard_le : m + p + q - 1 ≤ n := by
    have hc := hsub.card_le
    rw [hval.card_verts, hcard] at hc
    exact hc
  suffices hmain :
      (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
        ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = G.adjSpectralRadius →
          Nonempty (G ≃g thetaBicyclic (k + 1) (k - 1) (k + 1))) by
    exact ⟨hmain.1, ⟨hmain.2, fun ⟨e⟩ ↦ hPB.symm.trans e.adjSpectralRadius_eq.symm⟩⟩
  by_cases hlt_sum : m + p + q < 3 * k + 1
  · exact adjSpectralRadius_ge_of_theta_mod0_aux hn hmod hConn hval hsub (Or.inr hlt_sum)
  · have hsum : m + p + q = 3 * k + 1 := by omega
    by_cases hiso : Nonempty (thetaBicyclic m p q ≃g thetaBicyclic k (k + 1) k)
    · obtain ⟨eP⟩ := hiso
      have hsub_opt : ContainsSubgraph G (thetaBicyclic k (k + 1) k) :=
        (iso_containsSubgraph_iff_right eP).mp hsub
      obtain ⟨m', p', q', hval', hlt', hsub'⟩ :=
        exists_smaller_thetaBicyclic_of_contains_not_iso (by omega) (by omega) (by omega)
          (by omega) hsub_opt hne
      exact adjSpectralRadius_ge_of_theta_mod0_aux hn hmod hConn hval' hsub' (Or.inr (by omega))
    · exact adjSpectralRadius_ge_of_theta_mod0_aux hn hmod hConn hval hsub (Or.inl ⟨hsum, hiso⟩)

/-- If `n ≥ 7`, `n ≡ 4 (mod 6)`, and a connected graph `G` of order `n` not isomorphic to
`P(k, k - 1, k)` contains `P(m, p, q)` (`2 ≤ m, q`, `1 ≤ p`), then
`ρ(B(k - 1, k + 1, k - 1)) ≤ ρ(G)` with equality iff `G ≃g P(k - 1, k + 1, k - 1)`. -/
theorem adjSpectralRadius_ge_of_contains_thetaBicyclic_mod4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n m p q : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4)
    (hConn : G.Connected) (hcard : Fintype.card V = n) (hm : 2 ≤ m) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (hsub : ContainsSubgraph G (thetaBicyclic m p q))
    (hne : ¬ Nonempty (G ≃g thetaBicyclic ⌈(n : ℚ) / 3⌉₊ (⌈(n : ℚ) / 3⌉₊ - 1) ⌈(n : ℚ) / 3⌉₊)) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = G.adjSpectralRadius ↔
        Nonempty (G ≃g thetaBicyclic (k - 1) (k + 1) (k - 1))) := by
  intro k
  obtain ⟨_, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  have hPB : (thetaBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
      (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius :=
    adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (by omega) (by omega)
  have hval : IsValidThetaParams m p q := by rw [isValidThetaParams_iff]; omega
  have hcard_le : m + p + q - 1 ≤ n := by
    have hc := hsub.card_le
    rw [hval.card_verts, hcard] at hc
    exact hc
  suffices hmain :
      (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
        ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = G.adjSpectralRadius →
          Nonempty (G ≃g thetaBicyclic (k - 1) (k + 1) (k - 1))) by
    exact ⟨hmain.1, ⟨hmain.2, fun ⟨e⟩ ↦ hPB.symm.trans e.adjSpectralRadius_eq.symm⟩⟩
  by_cases hlt_sum : m + p + q < 3 * k - 1
  · exact adjSpectralRadius_ge_of_theta_mod4_aux hn hmod hConn hval hsub (Or.inr hlt_sum)
  · have hsum : m + p + q = 3 * k - 1 := by omega
    by_cases hiso : Nonempty (thetaBicyclic m p q ≃g thetaBicyclic k (k - 1) k)
    · obtain ⟨eP⟩ := hiso
      have hsub_opt : ContainsSubgraph G (thetaBicyclic k (k - 1) k) :=
        (iso_containsSubgraph_iff_right eP).mp hsub
      obtain ⟨m', p', q', hval', hlt', hsub'⟩ :=
        exists_smaller_thetaBicyclic_of_contains_not_iso (by omega) (by omega) (by omega)
          (by omega) hsub_opt hne
      exact adjSpectralRadius_ge_of_theta_mod4_aux hn hmod hConn hval' hsub' (Or.inr (by omega))
    · exact adjSpectralRadius_ge_of_theta_mod4_aux hn hmod hConn hval hsub (Or.inl ⟨hsum, hiso⟩)

end ThetaSubgraph

/-! ### 3. Graphs with Mutually Disjoint Cycles for `n ≡ 0, 4 (mod 6)` -/

section DisjointCycles

/-- Dumbbell comparison for `m + p + q = 3 * k + 1` (`4 ≤ k` even) with `Odd p` and `p ≠ k + 1`:
`ρ(B(k + 1, k - 1, k + 1)) ≤ ρ(B(m, p, q))`, with equality iff `(m, p, q) = (k + 1, k - 1, k + 1)`.
-/
private lemma dumbbell_ge_mod0_of_odd_ne {m p q k : ℕ} (hk4 : 4 ≤ k) (hk_even : Even k)
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (hsum : m + p + q = 3 * k + 1)
    (hp_odd : Odd p) (hp_ne : p ≠ k + 1) :
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤
        (dumbbellBicyclic m p q).adjSpectralRadius ∧
      ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius =
          (dumbbellBicyclic m p q).adjSpectralRadius →
        m = k + 1 ∧ p = k - 1 ∧ q = k + 1) := by
  obtain ⟨k0, rfl⟩ := hk_even
  obtain ⟨p0, rfl⟩ := hp_odd
  let s := (m + q) / 2
  have hs3 : 3 ≤ s := by omega
  have h2s : s + s = m + q := by omega
  have hsp := adjSpectralRadius_dumbbellBicyclic_le_of_spread_le hm hq hs3 hs3 hp h2s.symm
    (by omega)
  have hPB_s := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic hs3 hp
  have hval_s : IsValidThetaParams s (2 * p0 + 1) s := by rw [isValidThetaParams_iff]; omega
  have hval_opt : IsValidThetaParams (k0 + k0) (k0 + k0 + 1) (k0 + k0) := by
    rw [isValidThetaParams_iff]; omega
  have hval_tgt : IsValidThetaParams (k0 + k0 + 1) (k0 + k0 - 1) (k0 + k0 + 1) := by
    rw [isValidThetaParams_iff]; omega
  have hne_opt : ¬ Nonempty (thetaBicyclic s (2 * p0 + 1) s ≃g
      thetaBicyclic (k0 + k0) (k0 + k0 + 1) (k0 + k0)) := by
    rintro ⟨e⟩
    obtain ⟨_, hp_eq⟩ := thetaBicyclic_iso_symm_eq hval_s hval_opt e
    exact hp_ne hp_eq
  have hge := adjSpectralRadius_thetaBicyclic_ge_mod0 hval_s hk4 (by omega) hne_opt
  have hPB_tgt := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (m := k0 + k0 + 1)
    (p := k0 + k0 - 1) (by omega) (by omega)
  refine ⟨(hPB_tgt ▸ hge.1).trans ((hPB_s ▸ hsp.1)), fun heq ↦ ?_⟩
  have heq_sp : (dumbbellBicyclic s (2 * p0 + 1) s).adjSpectralRadius =
      (dumbbellBicyclic m (2 * p0 + 1) q).adjSpectralRadius :=
    le_antisymm hsp.1 (heq ▸ hPB_tgt ▸ hPB_s ▸ hge.1)
  have hmq : m = q := by
    have hsp_eq := hsp.2.mp heq_sp
    omega
  have heq_th : (thetaBicyclic (k0 + k0 + 1) (k0 + k0 - 1) (k0 + k0 + 1)).adjSpectralRadius =
      (thetaBicyclic s (2 * p0 + 1) s).adjSpectralRadius :=
    le_antisymm hge.1 (hPB_tgt.symm ▸ hPB_s.symm ▸ heq.symm ▸ hsp.1)
  obtain ⟨e⟩ := hge.2.mp heq_th
  obtain ⟨hs_eq, hp_eq⟩ := thetaBicyclic_iso_symm_eq hval_s hval_tgt e
  exact ⟨by omega, hp_eq, by omega⟩

/-- Dumbbell comparison for `m + p + q = 3 * k - 1` (`4 ≤ k` even) with `Odd p` and `p ≠ k - 1`:
`ρ(B(k - 1, k + 1, k - 1)) ≤ ρ(B(m, p, q))`, with equality iff `(m, p, q) = (k - 1, k + 1, k - 1)`.
-/
private lemma dumbbell_ge_mod4_of_odd_ne {m p q k : ℕ} (hk4 : 4 ≤ k) (hk_even : Even k)
    (hm : 3 ≤ m) (hp : 1 ≤ p) (hq : 3 ≤ q) (hsum : m + p + q = 3 * k - 1)
    (hp_odd : Odd p) (hp_ne : p ≠ k - 1) :
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤
        (dumbbellBicyclic m p q).adjSpectralRadius ∧
      ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius =
          (dumbbellBicyclic m p q).adjSpectralRadius →
        m = k - 1 ∧ p = k + 1 ∧ q = k - 1) := by
  obtain ⟨k0, rfl⟩ := hk_even
  obtain ⟨p0, rfl⟩ := hp_odd
  let s := (m + q) / 2
  have hs3 : 3 ≤ s := by omega
  have h2s : s + s = m + q := by omega
  have hsp := adjSpectralRadius_dumbbellBicyclic_le_of_spread_le hm hq hs3 hs3 hp h2s.symm
    (by omega)
  have hPB_s := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic hs3 hp
  have hval_s : IsValidThetaParams s (2 * p0 + 1) s := by rw [isValidThetaParams_iff]; omega
  have hval_opt : IsValidThetaParams (k0 + k0) (k0 + k0 - 1) (k0 + k0) := by
    rw [isValidThetaParams_iff]; omega
  have hval_tgt : IsValidThetaParams (k0 + k0 - 1) (k0 + k0 + 1) (k0 + k0 - 1) := by
    rw [isValidThetaParams_iff]; omega
  have hne_opt : ¬ Nonempty (thetaBicyclic s (2 * p0 + 1) s ≃g
      thetaBicyclic (k0 + k0) (k0 + k0 - 1) (k0 + k0)) := by
    rintro ⟨e⟩
    obtain ⟨_, hp_eq⟩ := thetaBicyclic_iso_symm_eq hval_s hval_opt e
    exact hp_ne hp_eq
  have hge := adjSpectralRadius_thetaBicyclic_ge_mod4 hval_s hk4 (by omega) hne_opt
  have hPB_tgt := adjSpectralRadius_thetaBicyclic_eq_dumbbellBicyclic (m := k0 + k0 - 1)
    (p := k0 + k0 + 1) (by omega) (by omega)
  refine ⟨(hPB_tgt ▸ hge.1).trans ((hPB_s ▸ hsp.1)), fun heq ↦ ?_⟩
  have heq_sp : (dumbbellBicyclic s (2 * p0 + 1) s).adjSpectralRadius =
      (dumbbellBicyclic m (2 * p0 + 1) q).adjSpectralRadius :=
    le_antisymm hsp.1 (heq ▸ hPB_tgt ▸ hPB_s ▸ hge.1)
  have hmq : m = q := by
    have hsp_eq := hsp.2.mp heq_sp
    omega
  have heq_th : (thetaBicyclic (k0 + k0 - 1) (k0 + k0 + 1) (k0 + k0 - 1)).adjSpectralRadius =
      (thetaBicyclic s (2 * p0 + 1) s).adjSpectralRadius :=
    le_antisymm hge.1 (hPB_tgt.symm ▸ hPB_s.symm ▸ heq.symm ▸ hsp.1)
  obtain ⟨e⟩ := hge.2.mp heq_th
  obtain ⟨hs_eq, hp_eq⟩ := thetaBicyclic_iso_symm_eq hval_s hval_tgt e
  exact ⟨by omega, hp_eq, by omega⟩

/-- Strict bound for `B(m, k + 1, q)` with `m + q = 2 * k` and `m ≠ q` (`4 ≤ k`):
`ρ(B(k + 1, k - 1, k + 1)) < ρ(B(m, k + 1, q))`. -/
private lemma dumbbell_lt_mod0_of_p_eq {m q k : ℕ} (hk4 : 4 ≤ k) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hsum : m + q = 2 * k) (hne : m ≠ q) :
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius <
      (dumbbellBicyclic m (k + 1) q).adjSpectralRadius := by
  have hsp := (adjSpectralRadius_dumbbellBicyclic_le_of_spread_le hm hq
    (by omega : 3 ≤ k + 1) (by omega : 3 ≤ k - 1) (by omega : 1 ≤ k + 1)
    (by omega) (by omega)).1
  have hsym := adjSpectralRadius_dumbbellBicyclic_symm_lt (m := k + 1) (p := k - 1)
    (by omega) (by omega) (by omega)
  linarith

/-- Strict bound for `B(m, k - 1, q)` with `m + q = 2 * k` and `m ≠ q` (`4 ≤ k`):
`ρ(B(k - 1, k + 1, k - 1)) < ρ(B(m, k - 1, q))`. -/
private lemma dumbbell_lt_mod4_of_p_eq {m q k : ℕ} (hk4 : 4 ≤ k) (hm : 3 ≤ m) (hq : 3 ≤ q)
    (hsum : m + q = 2 * k) (hne : m ≠ q) :
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius <
      (dumbbellBicyclic m (k - 1) q).adjSpectralRadius := by
  have hsp := (adjSpectralRadius_dumbbellBicyclic_le_of_spread_le hm hq
    (by omega : 3 ≤ k - 1) (by omega : 3 ≤ k + 1) (by omega : 1 ≤ k - 1)
    (by omega) (by omega)).1
  have hsym := adjSpectralRadius_dumbbellBicyclic_symm_lt (m := k - 1) (p := k + 1)
    (by omega) (by omega) (by omega)
  linarith

/-- If `n ≥ 7`, `n ≡ 0 (mod 6)`, and `G ∈ 𝔾_{n, ⌈n / 2⌉ - 1}` has mutually disjoint cycles, then
`ρ(B(k + 1, k - 1, k + 1)) ≤ ρ(G)` with equality iff `G ≃g B(k + 1, k - 1, k + 1)`. -/
theorem adjSpectralRadius_ge_of_disjoint_cycles_mod0 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 0)
    (hG : IsInG G n (⌈(n : ℚ) / 2⌉₊ - 1)) (hDisj : CyclesMutuallyDisjoint G) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = G.adjSpectralRadius ↔
        Nonempty (G ≃g dumbbellBicyclic (k + 1) (k - 1) (k + 1))) := by
  intro k
  obtain ⟨hk_even, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_zero hmod
  have hk4 : 4 ≤ k := by omega
  obtain ⟨hConn, hcard, hind⟩ := isInG_iff.mp hG
  have hEdges : Fintype.card V + 1 ≤ G.edgeFinset.card := by
    rw [hcard]
    exact card_edgeFinset_ge_of_isInG_even (by omega) (by omega) hG
  obtain ⟨m, p, q, hm, hp, hq, f, hf⟩ :=
    exists_induced_dumbbellBicyclic_of_cyclesMutuallyDisjoint hConn hEdges hDisj
  have hsub : ContainsSubgraph G (dumbbellBicyclic m p q) :=
    containsSubgraph_iff.mpr ⟨f, fun u v huv ↦ by
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
      exact (hf a b).mpr hab⟩
  have hcard_le : m + p + q - 1 ≤ n := by
    have hc := hsub.card_le
    rw [card_verts_fin2_chain3 (by omega) hp (by omega), hcard] at hc
    exact hc
  have hle_G := adjSpectralRadius_le_of_containsSubgraph hsub
  suffices hmain :
      (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
        ((dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius = G.adjSpectralRadius →
          Nonempty (G ≃g dumbbellBicyclic (k + 1) (k - 1) (k + 1))) by
    exact ⟨hmain.1, ⟨hmain.2, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq.symm⟩⟩
  by_cases hsum_eq : m + p + q = 3 * k + 1
  · -- Subcase 1a: `m + p + q = 3 * k + 1`, so `G ≃g B(m, p, q)`.
    have hcardW : Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) = Fintype.card V := by
      rw [card_verts_fin2_chain3 (by omega) hp (by omega), hcard]; omega
    let eW :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcardW⟩)
    let iso : dumbbellBicyclic m p q ≃g G :=
      { toEquiv := eW
        map_rel_iff' := fun {a b} ↦ hf a b }
    have hind_B : (dumbbellBicyclic m p q).indepNum = ⌈(n : ℚ) / 2⌉₊ - 1 := by
      rw [iso_indepNum_eq iso, hind]
    rw [indepNum_dumbbellBicyclic hm hp hq] at hind_B
    have hsum_n : m + p + q - 1 = n := by omega
    rw [hsum_n] at hind_B
    have htwo_odd : (Odd m ∧ Odd p) ∨ (Odd m ∧ Odd q) ∨ (Odd p ∧ Odd q) := by
      by_contra hno
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim, ceil_half_nat_eq] at hind_B
      omega
    have hall_odd : Odd m ∧ Odd p ∧ Odd q := by
      obtain ⟨k0, hk0⟩ := hk_even
      rcases htwo_odd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨(3 * (k0 + k0) - 2 * a - 2 * b - 1) / 2, by omega⟩⟩
      · exact ⟨⟨a, rfl⟩, ⟨(3 * (k0 + k0) - 2 * a - 2 * b - 1) / 2, by omega⟩, ⟨b, rfl⟩⟩
      · exact ⟨⟨(3 * (k0 + k0) - 2 * a - 2 * b - 1) / 2, by omega⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    by_cases hpk : p = k + 1
    · subst hpk
      have hmq_ne : m ≠ q := by
        obtain ⟨k0, hk0⟩ := hk_even
        obtain ⟨a, ha⟩ := hall_odd.1
        omega
      have hlt : (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius <
          G.adjSpectralRadius := by
        rw [← iso.adjSpectralRadius_eq]
        exact dumbbell_lt_mod0_of_p_eq hk4 hm hq (by omega) hmq_ne
      exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    · have hge := dumbbell_ge_mod0_of_odd_ne hk4 hk_even hm hp hq hsum_eq hall_odd.2.1 hpk
      rw [iso.adjSpectralRadius_eq] at hge
      refine ⟨hge.1, fun heq ↦ ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := hge.2 heq
      exact ⟨iso.symm⟩
  · -- Subcase 1b: `m + p + q < 3 * k + 1` — always strictly larger spectral radius.
    let d := 3 * k + 1 - (m + p + q)
    have hd1 : 1 ≤ d := by omega
    have hlt : (dumbbellBicyclic (k + 1) (k - 1) (k + 1)).adjSpectralRadius <
        G.adjSpectralRadius := by
      by_cases hpk : p = k ∨ p = k + 1
      · by_cases hkkk : m = k ∧ p = k ∧ q = k
        · rcases hkkk with ⟨rfl, rfl, rfl⟩
          have hind_le := indepNum_le_of_induced_embedding f hf
          rw [indepNum_dumbbellBicyclic hm hp hq, hind] at hind_le
          have hnot_odd : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_even
          have hcond : ¬ ((Odd k ∧ Odd k) ∨ (Odd k ∧ Odd k) ∨ (Odd k ∧ Odd k)) := by tauto
          rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq,
            ceil_half_nat_eq] at hind_le
          omega
        · rcases hpk with rfl | rfl
          · -- `p = k`: raise `p` to `k + 1`, put `d - 1` on `max m q`.
            by_cases hmq : m ≤ q
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                le_rfl (by omega : k ≤ k + 1) (by omega : q ≤ q + (d - 1))
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod0_of_p_eq hk4 hm (by omega : 3 ≤ q + (d - 1))
                (by omega) (by omega)
              linarith
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                (by omega : m ≤ m + (d - 1)) (by omega : k ≤ k + 1) le_rfl
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod0_of_p_eq hk4 (by omega : 3 ≤ m + (d - 1)) hq
                (by omega) (by omega)
              linarith
          · -- `p = k + 1`: put `d ≥ 1` on `max m q`.
            by_cases hmq : m ≤ q
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                le_rfl le_rfl (by omega : q ≤ q + d)
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod0_of_p_eq hk4 hm (by omega : 3 ≤ q + d)
                (by omega) (by omega)
              linarith
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                (by omega : m ≤ m + d) le_rfl le_rfl
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod0_of_p_eq hk4 (by omega : 3 ≤ m + d) hq
                (by omega) (by omega)
              linarith
      · -- `p ≠ k` and `p ≠ k + 1`: reach an odd `p' ≠ k + 1` with sum `3 * k + 1`.
        rcases Nat.even_or_odd p with hp_even | hp_odd
        · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
            (by omega : m ≤ m + (d - 1)) (by omega : p ≤ p + 1) le_rfl
            (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
          have hge := (dumbbell_ge_mod0_of_odd_ne hk4 hk_even (by omega : 3 ≤ m + (d - 1))
            (by omega : 1 ≤ p + 1) hq (by omega) hp_even.add_one (by omega)).1
          linarith
        · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
            (by omega : m ≤ m + d) le_rfl le_rfl
            (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
          have hge := (dumbbell_ge_mod0_of_odd_ne hk4 hk_even (by omega : 3 ≤ m + d)
            hp hq (by omega) hp_odd (by omega)).1
          linarith
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩

/-- If `n ≥ 7`, `n ≡ 4 (mod 6)`, and `G ∈ 𝔾_{n, ⌈n / 2⌉ - 1}` has mutually disjoint cycles, then
`ρ(B(k - 1, k + 1, k - 1)) ≤ ρ(G)` with equality iff `G ≃g B(k - 1, k + 1, k - 1)`. -/
theorem adjSpectralRadius_ge_of_disjoint_cycles_mod4 {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} (hn : 7 ≤ n) (hmod : n % 6 = 4)
    (hG : IsInG G n (⌈(n : ℚ) / 2⌉₊ - 1)) (hDisj : CyclesMutuallyDisjoint G) :
    let k := ⌈(n : ℚ) / 3⌉₊
    (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
      ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = G.adjSpectralRadius ↔
        Nonempty (G ≃g dumbbellBicyclic (k - 1) (k + 1) (k - 1))) := by
  intro k
  obtain ⟨hk_even, _, hneq⟩ := even_ceil_third_and_eq_of_mod_six_eq_four hmod
  have hk4 : 4 ≤ k := by omega
  obtain ⟨hConn, hcard, hind⟩ := isInG_iff.mp hG
  have hEdges : Fintype.card V + 1 ≤ G.edgeFinset.card := by
    rw [hcard]
    exact card_edgeFinset_ge_of_isInG_even (by omega) (by omega) hG
  obtain ⟨m, p, q, hm, hp, hq, f, hf⟩ :=
    exists_induced_dumbbellBicyclic_of_cyclesMutuallyDisjoint hConn hEdges hDisj
  have hsub : ContainsSubgraph G (dumbbellBicyclic m p q) :=
    containsSubgraph_iff.mpr ⟨f, fun u v huv ↦ by
      obtain ⟨_, a, b, hab, rfl, rfl⟩ := huv
      exact (hf a b).mpr hab⟩
  have hcard_le : m + p + q - 1 ≤ n := by
    have hc := hsub.card_le
    rw [card_verts_fin2_chain3 (by omega) hp (by omega), hcard] at hc
    exact hc
  have hle_G := adjSpectralRadius_le_of_containsSubgraph hsub
  suffices hmain :
      (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius ≤ G.adjSpectralRadius ∧
        ((dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius = G.adjSpectralRadius →
          Nonempty (G ≃g dumbbellBicyclic (k - 1) (k + 1) (k - 1))) by
    exact ⟨hmain.1, ⟨hmain.2, fun ⟨e⟩ ↦ e.adjSpectralRadius_eq.symm⟩⟩
  by_cases hsum_eq : m + p + q = 3 * k - 1
  · -- Subcase 2a: `m + p + q = 3 * k - 1`, so `G ≃g B(m, p, q)`.
    have hcardW : Fintype.card (Fin 2 ⊕ Σ e : Fin 3, Fin (![m, p, q] e - 1)) = Fintype.card V := by
      rw [card_verts_fin2_chain3 (by omega) hp (by omega), hcard]; omega
    let eW :=
      Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective, hcardW⟩)
    let iso : dumbbellBicyclic m p q ≃g G :=
      { toEquiv := eW
        map_rel_iff' := fun {a b} ↦ hf a b }
    have hind_B : (dumbbellBicyclic m p q).indepNum = ⌈(n : ℚ) / 2⌉₊ - 1 := by
      rw [iso_indepNum_eq iso, hind]
    rw [indepNum_dumbbellBicyclic hm hp hq] at hind_B
    have hsum_n : m + p + q - 1 = n := by omega
    rw [hsum_n] at hind_B
    have htwo_odd : (Odd m ∧ Odd p) ∨ (Odd m ∧ Odd q) ∨ (Odd p ∧ Odd q) := by
      by_contra hno
      rw [ite_eq_right_iff.mpr fun h ↦ (hno h).elim, ceil_half_nat_eq] at hind_B
      omega
    have hall_odd : Odd m ∧ Odd p ∧ Odd q := by
      obtain ⟨k0, hk0⟩ := hk_even
      rcases htwo_odd with ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩ | ⟨⟨a, rfl⟩, ⟨b, rfl⟩⟩
      · exact ⟨⟨a, rfl⟩, ⟨b, rfl⟩, ⟨(3 * (k0 + k0) - 2 * a - 2 * b - 3) / 2, by omega⟩⟩
      · exact ⟨⟨a, rfl⟩, ⟨(3 * (k0 + k0) - 2 * a - 2 * b - 3) / 2, by omega⟩, ⟨b, rfl⟩⟩
      · exact ⟨⟨(3 * (k0 + k0) - 2 * a - 2 * b - 3) / 2, by omega⟩, ⟨a, rfl⟩, ⟨b, rfl⟩⟩
    by_cases hpk : p = k - 1
    · subst hpk
      have hmq_ne : m ≠ q := by
        obtain ⟨k0, hk0⟩ := hk_even
        obtain ⟨a, ha⟩ := hall_odd.1
        omega
      have hlt : (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius <
          G.adjSpectralRadius := by
        rw [← iso.adjSpectralRadius_eq]
        exact dumbbell_lt_mod4_of_p_eq hk4 hm hq (by omega) hmq_ne
      exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩
    · have hge := dumbbell_ge_mod4_of_odd_ne hk4 hk_even hm hp hq hsum_eq hall_odd.2.1 hpk
      rw [iso.adjSpectralRadius_eq] at hge
      refine ⟨hge.1, fun heq ↦ ?_⟩
      obtain ⟨rfl, rfl, rfl⟩ := hge.2 heq
      exact ⟨iso.symm⟩
  · -- Subcase 2b: `m + p + q < 3 * k - 1` — always strictly larger spectral radius.
    let d := 3 * k - 1 - (m + p + q)
    have hd1 : 1 ≤ d := by omega
    have hlt : (dumbbellBicyclic (k - 1) (k + 1) (k - 1)).adjSpectralRadius <
        G.adjSpectralRadius := by
      by_cases hpk : p = k - 2 ∨ p = k - 1
      · by_cases hkkk : m = k ∧ p = k - 2 ∧ q = k
        · rcases hkkk with ⟨rfl, rfl, rfl⟩
          have hind_le := indepNum_le_of_induced_embedding f hf
          rw [indepNum_dumbbellBicyclic hm hp hq, hind] at hind_le
          have hnot_odd_k : ¬ Odd k := Nat.not_odd_iff_even.mpr hk_even
          have hnot_odd_k2 : ¬ Odd (k - 2) := by
            obtain ⟨k0, hk0⟩ := hk_even
            exact Nat.not_odd_iff_even.mpr ⟨k0 - 1, by omega⟩
          have hcond : ¬ ((Odd k ∧ Odd (k - 2)) ∨ (Odd k ∧ Odd k) ∨ (Odd (k - 2) ∧ Odd k)) := by
            tauto
          rw [ite_eq_right_iff.mpr fun h ↦ (hcond h).elim, ceil_half_nat_eq,
            ceil_half_nat_eq] at hind_le
          omega
        · rcases hpk with rfl | rfl
          · -- `p = k - 2`: raise `p` to `k - 1`, put `d - 1` on `max m q`.
            by_cases hmq : m ≤ q
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                le_rfl (by omega : k - 2 ≤ k - 1) (by omega : q ≤ q + (d - 1))
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod4_of_p_eq hk4 hm (by omega : 3 ≤ q + (d - 1))
                (by omega) (by omega)
              linarith
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                (by omega : m ≤ m + (d - 1)) (by omega : k - 2 ≤ k - 1) le_rfl
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod4_of_p_eq hk4 (by omega : 3 ≤ m + (d - 1)) hq
                (by omega) (by omega)
              linarith
          · -- `p = k - 1`: put `d ≥ 1` on `max m q`.
            by_cases hmq : m ≤ q
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                le_rfl le_rfl (by omega : q ≤ q + d)
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod4_of_p_eq hk4 hm (by omega : 3 ≤ q + d)
                (by omega) (by omega)
              linarith
            · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
                (by omega : m ≤ m + d) le_rfl le_rfl
                (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
              have hlt' := dumbbell_lt_mod4_of_p_eq hk4 (by omega : 3 ≤ m + d) hq
                (by omega) (by omega)
              linarith
      · -- `p ≠ k - 2` and `p ≠ k - 1`: reach an odd `p' ≠ k - 1` with sum `3 * k - 1`.
        rcases Nat.even_or_odd p with hp_even | hp_odd
        · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
            (by omega : m ≤ m + (d - 1)) (by omega : p ≤ p + 1) le_rfl
            (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
          have hge := (dumbbell_ge_mod4_of_odd_ne hk4 hk_even (by omega : 3 ≤ m + (d - 1))
            (by omega : 1 ≤ p + 1) hq (by omega) hp_even.add_one (by omega)).1
          linarith
        · have hsub_lt := adjSpectralRadius_dumbbellBicyclic_lt_of_le hm hp hq
            (by omega : m ≤ m + d) le_rfl le_rfl
            (fun h ↦ by simp only [Prod.mk.injEq] at h; omega)
          have hge := (dumbbell_ge_mod4_of_odd_ne hk4 hk_even (by omega : 3 ≤ m + d)
            hp hq (by omega) hp_odd (by omega)).1
          linarith
    exact ⟨hlt.le, fun heq ↦ (hlt.ne heq).elim⟩

end DisjointCycles

end Papers.arxiv_2304_06290
