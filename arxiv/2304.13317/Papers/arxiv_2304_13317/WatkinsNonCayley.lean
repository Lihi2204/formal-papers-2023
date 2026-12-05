module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Agelos Georgakopoulos, Alex Wendland, "A
   study of 2-ended graphs via harmonic functions", arXiv:2304.13317,
   https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Agelos Georgakopoulos and Alex Wendland, "A study of 2-ended graphs via harmonic functions",
arXiv:2304.13317 (v1), https://arxiv.org/abs/2304.13317v1. Original paper copyright (c) 2023
Agelos Georgakopoulos and Alex Wendland, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2304_13317/README.md.
-/

public import PaperLib.Combinatorics.ElectricalNetwork.Basic
public import Papers.arxiv_2304_13317.WatkinsGraph

/-!
# Full Automorphism Group, Layer Invariance, and Non-Cayley Property of `SimpleGraph.watkinsGraph`

Formalization under standard Lean axioms of the automorphism-group classification and non-Cayley
theorems for the cubic $2$-ended vertex-transitive graph `SimpleGraph.watkinsGraph` on
$\mathbb{Z} \times \mathbb{Z}/10\mathbb{Z}$ from Agelos Georgakopoulos and Alex Wendland,
*"A study of 2-ended graphs via harmonic functions"* (`arXiv:2304.13317v1`,
<https://arxiv.org/abs/2304.13317v1>).

Every intra-layer edge of `SimpleGraph.watkinsGraph` lies on strictly more simple $8$-cycles than
any inter-layer edge, so every graph automorphism preserves the horizontal $10$-cycle layers
$L_n = \{n\} \times \mathbb{Z}/10\mathbb{Z}$. From layer invariance we deduce non-edge-transitivity,
$\mathrm{Aut}(\Gamma) = \langle \sigma, \tau \rangle$, two-point determination on $L_0$, the point
stabilizer $\mathrm{Stab}_{\mathrm{Aut}(\Gamma)}(0, 0) = \langle \tau^{-3}\sigma\tau\sigma \rangle
\cong \mathbb{Z}/2\mathbb{Z}$, Derek Holt's defining presentation relations, non-regularity of every
vertex-transitive subgroup $T \le \mathrm{Aut}(\Gamma)$, and the existence of a connected locally
finite cubic $2$-ended vertex-transitive (and bi-Cayley) graph that is not isomorphic to any Cayley
graph.

## Main declarations

- **Layer invariance and non-edge-transitivity**:
  `SimpleGraph.watkins_fst_eq_of_adj_of_fst_eq`, `SimpleGraph.exists_image_watkinsLayer_eq`,
  `SimpleGraph.image_mem_watkinsLayerPartition`, `SimpleGraph.not_isEdgeTransitive_watkinsGraph`.
- **Full automorphism group, two-point rigidity, stabilizer, and presentation relations**:
  `SimpleGraph.watkinsSubgroup_eq_top`, `SimpleGraph.eq_of_apply_zero_one_and_zero_two`,
  `SimpleGraph.watkinsReflection`, `SimpleGraph.watkinsReflection_sq`,
  `SimpleGraph.watkinsReflection_ne_one`, `SimpleGraph.stabilizer_watkinsGraph_zero_zero`,
  `SimpleGraph.stabilizerWatkinsZeroZeroMulEquiv`,
  `SimpleGraph.natCard_stabilizer_watkinsGraph_zero_zero`, `SimpleGraph.watkinsTau_pow_ten`,
  `SimpleGraph.watkins_rel_comm_sq`, `SimpleGraph.watkins_rel_conj_tau_sq`,
  `SimpleGraph.watkins_rel_sigma_inv_sq_tau`.
- **Non-regularity of transitive subgroups and non-Cayley cubic $2$-ended vertex-transitive graph**:
  `SimpleGraph.watkinsTauTilde`, `SimpleGraph.watkinsTauTilde_apply`,
  `SimpleGraph.watkinsSigmaTilde`, `SimpleGraph.watkinsSigmaTilde_apply`,
  `SimpleGraph.not_isRegular_of_isPretransitive_watkinsGraph`,
  `SimpleGraph.not_isCayleyGraph_watkinsGraph`, `SimpleGraph.isEmpty_mulCayley_iso_watkinsGraph`,
  `SimpleGraph.watkinsGraph_cubic_twoEnded_vertexTransitive_not_isCayleyGraph`,
  `SimpleGraph.exists_cubic_twoEnded_vertexTransitive_not_isCayleyGraph`,
  `SimpleGraph.exists_cubic_twoEnded_vertexTransitive_isBiCayley_not_isCayleyGraph`.

## Source correspondence

Anchored to `2-ended.tex` (`arXiv:2304.13317v1`):
- `\label{cycle-pres}` (`2-ended.tex:455-461`): `watkins_fst_eq_of_adj_of_fst_eq`,
  `exists_image_watkinsLayer_eq`, `image_mem_watkinsLayerPartition`,
  `not_isEdgeTransitive_watkinsGraph`.
- `\label{unique-determined}` (`2-ended.tex:501-507`): `eq_of_apply_zero_one_and_zero_two`.
- Point stabilizer and $\langle \tau, \sigma \rangle = \mathrm{Aut}(\Gamma)$ (`2-ended.tex:510,
  562`): `watkinsSubgroup_eq_top`, `watkinsReflection`, `watkinsReflection_sq`,
  `watkinsReflection_ne_one`, `stabilizer_watkinsGraph_zero_zero`,
  `stabilizerWatkinsZeroZeroMulEquiv`, `natCard_stabilizer_watkinsGraph_zero_zero`.
- Defining relations of $\mathrm{Aut}(\Gamma)$ (`2-ended.tex:562`): `watkinsTau_pow_ten`,
  `watkins_rel_comm_sq`, `watkins_rel_conj_tau_sq`, `watkins_rel_sigma_inv_sq_tau`.
- Non-Cayley proof for $\Gamma$ (`2-ended.tex:513-548`): `watkinsTauTilde`,
  `watkinsTauTilde_apply`, `watkinsSigmaTilde`, `watkinsSigmaTilde_apply`,
  `not_isRegular_of_isPretransitive_watkinsGraph`, `not_isCayleyGraph_watkinsGraph`,
  `isEmpty_mulCayley_iso_watkinsGraph`.
- `\label{nonCay}` (`2-ended.tex:112-114, 552`):
  `watkinsGraph_cubic_twoEnded_vertexTransitive_not_isCayleyGraph`,
  `exists_cubic_twoEnded_vertexTransitive_not_isCayleyGraph`,
  `exists_cubic_twoEnded_vertexTransitive_isBiCayley_not_isCayleyGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2304_13317
open SimpleGraph

/-! ### 1. Layer Invariance via Simple $8$-Cycles and Non-Edge-Transitivity -/

section LayerInvariance

private def Path7 {V : Type*} (G : SimpleGraph V) (u v : V) : Type _ :=
  {p : Fin 8 → V // p 0 = u ∧ p 7 = v ∧ Function.Injective p ∧
    ∀ i : Fin 7, G.Adj (p i.castSucc) (p i.succ)}

private def path7MapIso {V : Type*} {G : SimpleGraph V} (φ : G ≃g G) (u v : V) :
    Path7 G u v ≃ Path7 G (φ u) (φ v) where
  toFun q := ⟨φ ∘ q.1, congrArg φ q.2.1, congrArg φ q.2.2.1, φ.injective.comp q.2.2.2.1,
    fun i ↦ φ.map_rel_iff.mpr (q.2.2.2.2 i)⟩
  invFun q := ⟨φ.symm ∘ q.1, by simp [q.2.1], by simp [q.2.2.1], φ.symm.injective.comp q.2.2.2.1,
    fun i ↦ φ.symm.map_rel_iff.mpr (q.2.2.2.2 i)⟩
  left_inv q := Subtype.ext (funext fun i ↦ φ.symm_apply_apply (q.1 i))
  right_inv q := Subtype.ext (funext fun i ↦ φ.apply_symm_apply (q.1 i))

private def path7Rev {V : Type*} {G : SimpleGraph V} (u v : V) :
    Path7 G u v ≃ Path7 G v u where
  toFun q := ⟨fun i ↦ q.1 i.rev, q.2.2.1, q.2.1, q.2.2.2.1.comp Fin.rev_injective, fun i ↦ by
    have h := (q.2.2.2.2 i.rev).symm
    rwa [← Fin.rev_castSucc, ← Fin.rev_succ] at h⟩
  invFun q := ⟨fun i ↦ q.1 i.rev, q.2.2.1, q.2.1, q.2.2.2.1.comp Fin.rev_injective, fun i ↦ by
    have h := (q.2.2.2.2 i.rev).symm
    rwa [← Fin.rev_castSucc, ← Fin.rev_succ] at h⟩
  left_inv q := Subtype.ext (funext fun i ↦ congrArg q.1 (Fin.rev_rev i))
  right_inv q := Subtype.ext (funext fun i ↦ congrArg q.1 (Fin.rev_rev i))

private def crossNeighbor (u : ℤ × ZMod 10) : ℤ × ZMod 10 :=
  if Odd u.2.val then (u.1 + 1, 2 * u.2) else (u.1 - 1, 3 * u.2 + 5)

private lemma watkins_adj_iff_three_neighbors (u v : ℤ × ZMod 10) :
    watkinsGraph.Adj u v ↔ v = (u.1, u.2 - 1) ∨ v = (u.1, u.2 + 1) ∨ v = crossNeighbor u := by
  have hodd : ∀ k₁ k₂ : ZMod 10,
      (∃ m : ZMod 10, k₁ = 2 * m + 1 ∧ k₂ = 4 * m + 2) ↔ Odd k₁.val ∧ k₂ = 2 * k₁ :=
    fun k₁ k₂ ↦ ⟨fun ⟨m, h1, h2⟩ ↦ h1 ▸ h2 ▸
      ⟨(by decide : ∀ m : ZMod 10, Odd (2 * m + 1).val) m, by ring⟩,
      fun ⟨hk, h2⟩ ↦ h2 ▸ (by decide : ∀ k : ZMod 10, Odd k.val →
        ∃ m : ZMod 10, k = 2 * m + 1 ∧ 2 * k = 4 * m + 2) k₁ hk⟩
  have heven : ∀ k₁ k₂ : ZMod 10,
      (∃ m : ZMod 10, k₂ = 2 * m + 1 ∧ k₁ = 4 * m + 2) ↔ ¬ Odd k₁.val ∧ k₂ = 3 * k₁ + 5 :=
    fun k₁ k₂ ↦ (hodd k₂ k₁).trans (by revert k₁ k₂; decide)
  rw [watkinsGraph_adj, hodd u.2 v.2, heven u.2 v.2]
  rcases u with ⟨n₁, k₁⟩; rcases v with ⟨n₂, k₂⟩; dsimp only [crossNeighbor]
  constructor
  · rintro (⟨rfl, rfl | rfl⟩ | ⟨rfl, hk₁, rfl⟩ | ⟨h1, hk₁, rfl⟩)
    · exact .inr (.inl rfl)
    · exact .inl (Prod.ext rfl (by ring))
    · exact .inr (.inr (by simp [hk₁]))
    · simp only [hk₁, ↓reduceIte]; exact .inr (.inr (Prod.ext (by omega) rfl))
  · rintro (h | h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, .inr (by ring)⟩
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact .inl ⟨rfl, .inl rfl⟩
    · split_ifs at h with hk₁ <;> obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      · exact .inr (.inl ⟨rfl, hk₁, rfl⟩)
      · exact .inr (.inr ⟨by omega, hk₁, rfl⟩)

private lemma fst_sub_le_one_of_adj {u v : ℤ × ZMod 10} (h : watkinsGraph.Adj u v) :
    v.1 - u.1 ≤ 1 ∧ u.1 - v.1 ≤ 1 := by
  rcases (watkinsGraph_adj u v).mp h with ⟨h1, -⟩ | ⟨h1, -⟩ | ⟨h1, -⟩ <;> omega

private lemma fst_sub_le_one_of_adj_of_adj {a b c : ℤ × ZMod 10}
    (h1 : watkinsGraph.Adj a b) (h2 : watkinsGraph.Adj b c) (hne : a ≠ c) :
    c.1 - a.1 ≤ 1 ∧ a.1 - c.1 ≤ 1 := by
  by_cases hba : a.1 = b.1
  · have hc := fst_sub_le_one_of_adj h2; omega
  · rcases (watkins_adj_iff_three_neighbors b a).mp h1.symm with ha | ha | ha
    · exact absurd (congrArg Prod.fst ha) hba
    · exact absurd (congrArg Prod.fst ha) hba
    · rcases (watkins_adj_iff_three_neighbors b c).mp h2 with hc | hc | hc
      · have hb := fst_sub_le_one_of_adj h1; have hcb := congrArg Prod.fst hc; omega
      · have hb := fst_sub_le_one_of_adj h1; have hcb := congrArg Prod.fst hc; omega
      · exact absurd (ha.trans hc.symm) hne

private def intraPathVec : Fin 5 → Fin 8 → ℤ × ZMod 10
  | 0 => fun | 0 => (0, 0) | 1 => (0, 9) | 2 => (0, 8) | 3 => (0, 7)
             | 4 => (1, 4) | 5 => (1, 3) | 6 => (1, 2) | 7 => (0, 1)
  | 1 => fun | 0 => (0, 0) | 1 => (0, 9) | 2 => (0, 8) | 3 => (-1, 9)
             | 4 => (-1, 0) | 5 => (-1, 1) | 6 => (0, 2) | 7 => (0, 1)
  | 2 => fun | 0 => (0, 0) | 1 => (0, 9) | 2 => (1, 8) | 3 => (1, 7)
             | 4 => (1, 6) | 5 => (0, 3) | 6 => (0, 2) | 7 => (0, 1)
  | 3 => fun | 0 => (0, 0) | 1 => (0, 9) | 2 => (1, 8) | 3 => (1, 9)
             | 4 => (1, 0) | 5 => (1, 1) | 6 => (1, 2) | 7 => (0, 1)
  | 4 => fun | 0 => (0, 0) | 1 => (-1, 5) | 2 => (-1, 4) | 3 => (-1, 3)
             | 4 => (-1, 2) | 5 => (-1, 1) | 6 => (0, 2) | 7 => (0, 1)

private def intraPathEmbed : Fin 5 ↪ Path7 watkinsGraph (0, 0) (0, 1) where
  toFun r := ⟨intraPathVec r,
    (by revert r; decide : ∀ r : Fin 5, intraPathVec r 0 = (0, 0)) r,
    (by revert r; decide : ∀ r : Fin 5, intraPathVec r 7 = (0, 1)) r,
    (by revert r; decide : ∀ (r : Fin 5) (i j : Fin 8),
      intraPathVec r i = intraPathVec r j → i = j) r,
    (by revert r; decide : ∀ (r : Fin 5) (i : Fin 7),
      watkinsGraph.Adj (intraPathVec r i.castSucc) (intraPathVec r i.succ)) r⟩
  inj' r₁ r₂ h := (by decide : ∀ r₁ r₂ : Fin 5, intraPathVec r₁ 4 = intraPathVec r₂ 4 → r₁ = r₂)
    r₁ r₂ (congrFun (congrArg Subtype.val h) 4)

private lemma interPath_step_two (q : Path7 watkinsGraph (0, 1) (1, 2)) :
    (q.1 1 = (0, 0) ∧ q.1 2 = (0, 9)) ∨ (q.1 1 = (0, 2) ∧ q.1 2 = (0, 3)) := by
  obtain ⟨p, hp0, hp7, hinj, hadj⟩ := q
  have hadj01 : watkinsGraph.Adj (p 0) (p 1) := hadj 0
  have hadj12 : watkinsGraph.Adj (p 1) (p 2) := hadj 1
  have hadj23 : watkinsGraph.Adj (p 2) (p 3) := hadj 2
  have hadj34 : watkinsGraph.Adj (p 3) (p 4) := hadj 3
  have hadj45 : watkinsGraph.Adj (p 4) (p 5) := hadj 4
  have hadj56 : watkinsGraph.Adj (p 5) (p 6) := hadj 5
  have hadj67 : watkinsGraph.Adj (p 6) (p 7) := hadj 6
  have h1 : p 1 = (0, 0) ∨ p 1 = (0, 2) := by
    rcases (watkins_adj_iff_three_neighbors (0, 1) (p 1)).mp (hp0 ▸ hadj01) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd (h.trans hp7.symm) fun heq ↦ by have := hinj heq; omega
  have hp6_fst : (p 6).1 = 1 := by
    rcases (watkins_adj_iff_three_neighbors (1, 2) (p 6)).mp (hp7 ▸ hadj67.symm) with h | h | h
    · exact congrArg Prod.fst h
    · exact congrArg Prod.fst h
    · exact absurd (h.trans hp0.symm) fun heq ↦ by have := hinj heq; omega
  have hno_down : ∀ k : ZMod 10, Odd k.val → crossNeighbor (-1, k) = p 1 → p 2 ≠ (-1, k) := by
    intro k hk hcross hp2
    have ha2 := (watkins_adj_iff_three_neighbors (-1, k) (p 3)).mp (hp2 ▸ hadj23)
    have hp3_even : (p 3).1 = -1 ∧ ¬ Odd (p 3).2.val := by
      rcases ha2 with h3 | h3 | h3
      · have hsnd : (p 3).2 = k - 1 := congrArg Prod.snd h3
        exact ⟨congrArg Prod.fst h3, hsnd ▸
          (by decide : ∀ k : ZMod 10, Odd k.val → ¬ Odd (k - 1).val) k hk⟩
      · have hsnd : (p 3).2 = k + 1 := congrArg Prod.snd h3
        exact ⟨congrArg Prod.fst h3, hsnd ▸
          (by decide : ∀ k : ZMod 10, Odd k.val → ¬ Odd (k + 1).val) k hk⟩
      · exact absurd (h3.trans hcross) fun heq ↦ by have := hinj heq; omega
    have hp4_le : (p 4).1 ≤ -1 := by
      rcases (watkins_adj_iff_three_neighbors (p 3) (p 4)).mp hadj34 with h4 | h4 | h4
      · have := congrArg Prod.fst h4; omega
      · have := congrArg Prod.fst h4; omega
      · have : (crossNeighbor (p 3)).1 = (p 3).1 - 1 := by simp [crossNeighbor, hp3_even.2]
        have := congrArg Prod.fst h4; omega
    have h46 := (fst_sub_le_one_of_adj_of_adj hadj45 hadj56
      (fun heq ↦ by have := hinj heq; omega)).1
    omega
  rcases h1 with hp1 | hp1
  · refine .inl ⟨hp1, ?_⟩
    rcases (watkins_adj_iff_three_neighbors (0, 0) (p 2)).mp (hp1 ▸ hadj12) with h2 | h2 | h2
    · exact h2
    · exact absurd (h2.trans hp0.symm) fun heq ↦ by have := hinj heq; omega
    · exact absurd h2 (hno_down 5 (by decide) hp1.symm)
  · refine .inr ⟨hp1, ?_⟩
    rcases (watkins_adj_iff_three_neighbors (0, 2) (p 2)).mp (hp1 ▸ hadj12) with h2 | h2 | h2
    · exact absurd (h2.trans hp0.symm) fun heq ↦ by have := hinj heq; omega
    · exact h2
    · exact absurd h2 (hno_down 1 (by decide) hp1.symm)

private lemma interPath_step_five (q : Path7 watkinsGraph (0, 1) (1, 2)) :
    (q.1 6 = (1, 1) ∧ q.1 5 = (1, 0)) ∨ (q.1 6 = (1, 3) ∧ q.1 5 = (1, 4)) := by
  obtain ⟨p, hp0, hp7, hinj, hadj⟩ := q
  have hadj12 : watkinsGraph.Adj (p 1) (p 2) := hadj 1
  have hadj23 : watkinsGraph.Adj (p 2) (p 3) := hadj 2
  have hadj34 : watkinsGraph.Adj (p 3) (p 4) := hadj 3
  have hadj45 : watkinsGraph.Adj (p 4) (p 5) := hadj 4
  have hadj56 : watkinsGraph.Adj (p 5) (p 6) := hadj 5
  have hadj67 : watkinsGraph.Adj (p 6) (p 7) := hadj 6
  have hp1_fst : (p 1).1 = 0 := by
    rcases interPath_step_two ⟨p, hp0, hp7, hinj, hadj⟩ with ⟨h, -⟩ | ⟨h, -⟩ <;>
      exact congrArg Prod.fst h
  have h6 : p 6 = (1, 1) ∨ p 6 = (1, 3) := by
    rcases (watkins_adj_iff_three_neighbors (1, 2) (p 6)).mp (hp7 ▸ hadj67.symm) with h | h | h
    · exact .inl h
    · exact .inr h
    · exact absurd (h.trans hp0.symm) fun heq ↦ by have := hinj heq; omega
  have hno_up : ∀ k : ZMod 10, ¬ Odd k.val → crossNeighbor (2, k) = p 6 → p 5 ≠ (2, k) := by
    intro k hk hcross hp5
    have ha5 := (watkins_adj_iff_three_neighbors (2, k) (p 4)).mp (hp5 ▸ hadj45.symm)
    have hp4_odd : (p 4).1 = 2 ∧ Odd (p 4).2.val := by
      rcases ha5 with h4 | h4 | h4
      · have hsnd : (p 4).2 = k - 1 := congrArg Prod.snd h4
        exact ⟨congrArg Prod.fst h4, hsnd ▸
          (by decide : ∀ k : ZMod 10, ¬ Odd k.val → Odd (k - 1).val) k hk⟩
      · have hsnd : (p 4).2 = k + 1 := congrArg Prod.snd h4
        exact ⟨congrArg Prod.fst h4, hsnd ▸
          (by decide : ∀ k : ZMod 10, ¬ Odd k.val → Odd (k + 1).val) k hk⟩
      · exact absurd (h4.trans hcross) fun heq ↦ by have := hinj heq; omega
    have hp3_ge : 2 ≤ (p 3).1 := by
      rcases (watkins_adj_iff_three_neighbors (p 4) (p 3)).mp hadj34.symm with h3 | h3 | h3
      · have := congrArg Prod.fst h3; omega
      · have := congrArg Prod.fst h3; omega
      · have : (crossNeighbor (p 4)).1 = (p 4).1 + 1 := by simp [crossNeighbor, hp4_odd.2]
        have := congrArg Prod.fst h3; omega
    have h13 := (fst_sub_le_one_of_adj_of_adj hadj12 hadj23
      (fun heq ↦ by have := hinj heq; omega)).1
    omega
  rcases h6 with hp6 | hp6
  · refine .inl ⟨hp6, ?_⟩
    rcases (watkins_adj_iff_three_neighbors (1, 1) (p 5)).mp (hp6 ▸ hadj56.symm) with h5 | h5 | h5
    · exact h5
    · exact absurd (h5.trans hp7.symm) fun heq ↦ by have := hinj heq; omega
    · exact absurd h5 (hno_up 2 (by decide) hp6.symm)
  · refine .inr ⟨hp6, ?_⟩
    rcases (watkins_adj_iff_three_neighbors (1, 3) (p 5)).mp (hp6 ▸ hadj56.symm) with h5 | h5 | h5
    · exact absurd (h5.trans hp7.symm) fun heq ↦ by have := hinj heq; omega
    · exact h5
    · exact absurd h5 (hno_up 6 (by decide) hp6.symm)

private lemma interPath_determined_by_ends (q₁ q₂ : Path7 watkinsGraph (0, 1) (1, 2))
    (h1 : q₁.1 1 = q₂.1 1) (h6 : q₁.1 6 = q₂.1 6) : q₁ = q₂ := by
  have hmid : ∀ q : Path7 watkinsGraph (0, 1) (1, 2),
      (q.1 1 = (0, 0) ∧ q.1 6 = (1, 1) → q.1 2 = (0, 9) ∧ q.1 3 = (1, 8) ∧
        q.1 4 = (1, 9) ∧ q.1 5 = (1, 0)) ∧
      (q.1 1 = (0, 0) ∧ q.1 6 = (1, 3) → q.1 2 = (0, 9) ∧ q.1 3 = (0, 8) ∧
        q.1 4 = (0, 7) ∧ q.1 5 = (1, 4)) ∧
      (q.1 1 = (0, 2) ∧ q.1 6 = (1, 1) → q.1 2 = (0, 3) ∧ q.1 3 = (0, 4) ∧
        q.1 4 = (0, 5) ∧ q.1 5 = (1, 0)) ∧
      (q.1 1 = (0, 2) ∧ q.1 6 = (1, 3) → q.1 2 = (0, 3) ∧ q.1 3 = (1, 6) ∧
        q.1 4 = (1, 5) ∧ q.1 5 = (1, 4)) := fun ⟨p, hp0, hp7, hinj, hadj⟩ ↦ by
    have hs2 := interPath_step_two ⟨p, hp0, hp7, hinj, hadj⟩
    have hs5 := interPath_step_five ⟨p, hp0, hp7, hinj, hadj⟩
    dsimp only at hs2 hs5 ⊢
    have hadj23 : watkinsGraph.Adj (p 2) (p 3) := hadj 2
    have hadj45 : watkinsGraph.Adj (p 4) (p 5) := hadj 4
    have hp3_09 : p 1 = (0, 0) → p 2 = (0, 9) → p 3 = (0, 8) ∨ p 3 = (1, 8) := fun hp1 hp2 ↦ by
      rcases (watkins_adj_iff_three_neighbors (0, 9) (p 3)).mp (hp2 ▸ hadj23) with h | h | h
      · exact .inl h
      · exact absurd (h.trans hp1.symm) fun heq ↦ by have := hinj heq; omega
      · exact .inr h
    have hp3_03 : p 1 = (0, 2) → p 2 = (0, 3) → p 3 = (0, 4) ∨ p 3 = (1, 6) := fun hp1 hp2 ↦ by
      rcases (watkins_adj_iff_three_neighbors (0, 3) (p 3)).mp (hp2 ▸ hadj23) with h | h | h
      · exact absurd (h.trans hp1.symm) fun heq ↦ by have := hinj heq; omega
      · exact .inl h
      · exact .inr h
    have hp4_10 : p 6 = (1, 1) → p 5 = (1, 0) → p 4 = (1, 9) ∨ p 4 = (0, 5) := fun hp6 hp5 ↦ by
      rcases (watkins_adj_iff_three_neighbors (1, 0) (p 4)).mp (hp5 ▸ hadj45.symm) with h | h | h
      · exact .inl h
      · exact absurd (h.trans hp6.symm) fun heq ↦ by have := hinj heq; omega
      · exact .inr h
    have hp4_14 : p 6 = (1, 3) → p 5 = (1, 4) → p 4 = (1, 5) ∨ p 4 = (0, 7) := fun hp6 hp5 ↦ by
      rcases (watkins_adj_iff_three_neighbors (1, 4) (p 4)).mp (hp5 ▸ hadj45.symm) with h | h | h
      · exact absurd (h.trans hp6.symm) fun heq ↦ by have := hinj heq; omega
      · exact .inl h
      · exact .inr h
    have ha34 : watkinsGraph.Adj (p 3) (p 4) := hadj 3
    refine ⟨?_, ?_, ?_, ?_⟩ <;> rintro ⟨ha, hb⟩
    · have hp2 : p 2 = (0, 9) := by
        rcases hs2 with ⟨-, h⟩ | ⟨h, -⟩; · exact h
        rw [ha] at h; exact absurd (Prod.mk.inj h).2 (by decide)
      have hp5 : p 5 = (1, 0) := by
        rcases hs5 with ⟨-, h⟩ | ⟨h, -⟩; · exact h
        rw [hb] at h; exact absurd (Prod.mk.inj h).2 (by decide)
      rcases hp3_09 ha hp2 with hp3 | hp3 <;> rcases hp4_10 hb hp5 with hp4 | hp4 <;>
        rw [hp3, hp4] at ha34
      · exact absurd ha34 (by decide)
      · exact absurd ha34 (by decide)
      · exact ⟨hp2, hp3, hp4, hp5⟩
      · exact absurd ha34 (by decide)
    · have hp2 : p 2 = (0, 9) := by
        rcases hs2 with ⟨-, h⟩ | ⟨h, -⟩; · exact h
        rw [ha] at h; exact absurd (Prod.mk.inj h).2 (by decide)
      have hp5 : p 5 = (1, 4) := by
        rcases hs5 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hb] at h; exact absurd (Prod.mk.inj h).2 (by decide)
        · exact h
      rcases hp3_09 ha hp2 with hp3 | hp3 <;> rcases hp4_14 hb hp5 with hp4 | hp4 <;>
        rw [hp3, hp4] at ha34
      · exact absurd ha34 (by decide)
      · exact ⟨hp2, hp3, hp4, hp5⟩
      · exact absurd ha34 (by decide)
      · exact absurd ha34 (by decide)
    · have hp2 : p 2 = (0, 3) := by
        rcases hs2 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [ha] at h; exact absurd (Prod.mk.inj h).2 (by decide)
        · exact h
      have hp5 : p 5 = (1, 0) := by
        rcases hs5 with ⟨-, h⟩ | ⟨h, -⟩; · exact h
        rw [hb] at h; exact absurd (Prod.mk.inj h).2 (by decide)
      rcases hp3_03 ha hp2 with hp3 | hp3 <;> rcases hp4_10 hb hp5 with hp4 | hp4 <;>
        rw [hp3, hp4] at ha34
      · exact absurd ha34 (by decide)
      · exact ⟨hp2, hp3, hp4, hp5⟩
      · exact absurd ha34 (by decide)
      · exact absurd ha34 (by decide)
    · have hp2 : p 2 = (0, 3) := by
        rcases hs2 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [ha] at h; exact absurd (Prod.mk.inj h).2 (by decide)
        · exact h
      have hp5 : p 5 = (1, 4) := by
        rcases hs5 with ⟨h, -⟩ | ⟨-, h⟩
        · rw [hb] at h; exact absurd (Prod.mk.inj h).2 (by decide)
        · exact h
      rcases hp3_03 ha hp2 with hp3 | hp3 <;> rcases hp4_14 hb hp5 with hp4 | hp4 <;>
        rw [hp3, hp4] at ha34
      · exact absurd ha34 (by decide)
      · exact absurd ha34 (by decide)
      · exact ⟨hp2, hp3, hp4, hp5⟩
      · exact absurd ha34 (by decide)
  have hall : q₁.1 2 = q₂.1 2 ∧ q₁.1 3 = q₂.1 3 ∧ q₁.1 4 = q₂.1 4 ∧ q₁.1 5 = q₂.1 5 := by
    rcases interPath_step_two q₁ with ⟨ha, -⟩ | ⟨ha, -⟩ <;>
      rcases interPath_step_five q₁ with ⟨hb, -⟩ | ⟨hb, -⟩
    · have c₁ := (hmid q₁).1 ⟨ha, hb⟩; have c₂ := (hmid q₂).1 ⟨h1 ▸ ha, h6 ▸ hb⟩
      exact ⟨c₁.1.trans c₂.1.symm, c₁.2.1.trans c₂.2.1.symm,
        c₁.2.2.1.trans c₂.2.2.1.symm, c₁.2.2.2.trans c₂.2.2.2.symm⟩
    · have c₁ := (hmid q₁).2.1 ⟨ha, hb⟩; have c₂ := (hmid q₂).2.1 ⟨h1 ▸ ha, h6 ▸ hb⟩
      exact ⟨c₁.1.trans c₂.1.symm, c₁.2.1.trans c₂.2.1.symm,
        c₁.2.2.1.trans c₂.2.2.1.symm, c₁.2.2.2.trans c₂.2.2.2.symm⟩
    · have c₁ := (hmid q₁).2.2.1 ⟨ha, hb⟩; have c₂ := (hmid q₂).2.2.1 ⟨h1 ▸ ha, h6 ▸ hb⟩
      exact ⟨c₁.1.trans c₂.1.symm, c₁.2.1.trans c₂.2.1.symm,
        c₁.2.2.1.trans c₂.2.2.1.symm, c₁.2.2.2.trans c₂.2.2.2.symm⟩
    · have c₁ := (hmid q₁).2.2.2 ⟨ha, hb⟩; have c₂ := (hmid q₂).2.2.2 ⟨h1 ▸ ha, h6 ▸ hb⟩
      exact ⟨c₁.1.trans c₂.1.symm, c₁.2.1.trans c₂.2.1.symm,
        c₁.2.2.1.trans c₂.2.2.1.symm, c₁.2.2.2.trans c₂.2.2.2.symm⟩
  refine Subtype.ext (funext fun i ↦ ?_)
  match i with
  | 0 => exact q₁.2.1.trans q₂.2.1.symm
  | 1 => exact h1
  | 2 => exact hall.1
  | 3 => exact hall.2.1
  | 4 => exact hall.2.2.1
  | 5 => exact hall.2.2.2
  | 6 => exact h6
  | 7 => exact q₁.2.2.1.trans q₂.2.2.1.symm

private def interPathEncode (q : Path7 watkinsGraph (0, 1) (1, 2)) : Fin 2 × Fin 2 :=
  (if q.1 1 = (0, 0) then 0 else 1, if q.1 6 = (1, 1) then 0 else 1)

private lemma interPathEncode_injective : Function.Injective interPathEncode := by
  intro q₁ q₂ h
  have he1 : (if q₁.1 1 = (0, 0) then (0 : Fin 2) else 1) =
      if q₂.1 1 = (0, 0) then 0 else 1 := congrArg Prod.fst h
  have he6 : (if q₁.1 6 = (1, 1) then (0 : Fin 2) else 1) =
      if q₂.1 6 = (1, 1) then 0 else 1 := congrArg Prod.snd h
  have h1 : q₁.1 1 = q₂.1 1 := by
    rcases interPath_step_two q₁ with ⟨ha₁, -⟩ | ⟨ha₁, -⟩ <;>
      rcases interPath_step_two q₂ with ⟨ha₂, -⟩ | ⟨ha₂, -⟩
    · exact ha₁.trans ha₂.symm
    · rw [ha₁, ha₂] at he1; exact absurd he1 (by decide)
    · rw [ha₁, ha₂] at he1; exact absurd he1 (by decide)
    · exact ha₁.trans ha₂.symm
  have h6 : q₁.1 6 = q₂.1 6 := by
    rcases interPath_step_five q₁ with ⟨hb₁, -⟩ | ⟨hb₁, -⟩ <;>
      rcases interPath_step_five q₂ with ⟨hb₂, -⟩ | ⟨hb₂, -⟩
    · exact hb₁.trans hb₂.symm
    · rw [hb₁, hb₂] at he6; exact absurd he6 (by decide)
    · rw [hb₁, hb₂] at he6; exact absurd he6 (by decide)
    · exact hb₁.trans hb₂.symm
  exact interPath_determined_by_ends q₁ q₂ h1 h6

private lemma isEmpty_path7_intra_equiv_inter :
    IsEmpty (Path7 watkinsGraph (0, 0) (0, 1) ≃ Path7 watkinsGraph (0, 1) (1, 2)) :=
  ⟨fun e ↦ by
    have hinj : Function.Injective (interPathEncode ∘ e ∘ intraPathEmbed) :=
      interPathEncode_injective.comp (e.injective.comp intraPathEmbed.injective)
    have hcard := Fintype.card_le_of_injective _ hinj
    simp at hcard⟩

private lemma exists_iso_intraLayer_edge {u v : ℤ × ZMod 10} (hadj : watkinsGraph.Adj u v)
    (hl : u.1 = v.1) :
    ∃ α : watkinsGraph ≃g watkinsGraph, α (0, 0) = u ∧ α (0, 1) = v := by
  rcases u with ⟨n, k⟩; rcases v with ⟨n', k'⟩; dsimp only at hl; subst hl
  rcases (watkinsGraph_adj (n, k) (n, k')).mp hadj with ⟨-, rfl | hsub⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · refine ⟨watkinsSigma ^ n * watkinsTau ^ (k.val : ℤ), ?_, ?_⟩
    · simp [add_comm]
    · simp only [RelIso.mul_apply, watkinsTau_zpow_zero_apply, watkinsSigma_zpow_apply, zero_add,
        Int.cast_natCast, ZMod.natCast_zmod_val]; exact Prod.ext rfl (add_comm _ _)
  · dsimp only at hsub
    let ρ := watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma
    have hρ : ∀ x : ZMod 10, ρ (0, x) = (0, -x) := watkinsReflection_zero_apply
    refine ⟨watkinsSigma ^ n * watkinsTau ^ (k.val : ℤ) * ρ, ?_, ?_⟩
    · rw [RelIso.mul_apply, hρ, neg_zero, RelIso.mul_apply, watkinsTau_zpow_zero_apply, zero_add,
        watkinsSigma_zpow_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
    · rw [RelIso.mul_apply, hρ, RelIso.mul_apply, watkinsTau_zpow_zero_apply,
        watkinsSigma_zpow_apply, zero_add, Int.cast_natCast, ZMod.natCast_zmod_val]
      exact Prod.ext rfl (by linear_combination hsub)
  · omega
  · omega

private lemma watkinsTau_sq_one_apply (k : ZMod 10) : (watkinsTau ^ 2) (1, k) = (1, k + 4) := by
  rw [sq, RelIso.mul_apply, watkinsTau_apply, watkinsTau_apply]; norm_num; ring

private lemma watkinsTau_sq_pow_one_apply :
    ∀ (b : ℕ) (k : ZMod 10), ((watkinsTau ^ 2) ^ b) (1, k) = (1, k + 4 * (b : ZMod 10))
  | 0, k => by simp
  | b + 1, k => by
    rw [pow_succ', RelIso.mul_apply, watkinsTau_sq_pow_one_apply b k, watkinsTau_sq_one_apply]
    exact Prod.ext rfl (by push_cast; ring)

private lemma exists_iso_upward_edge {n : ℤ} {k₁ k₂ : ZMod 10}
    (hm : ∃ m : ZMod 10, k₁ = 2 * m + 1 ∧ k₂ = 4 * m + 2) :
    ∃ β : watkinsGraph ≃g watkinsGraph, β (0, 1) = (n, k₁) ∧ β (1, 2) = (n + 1, k₂) := by
  obtain ⟨m, rfl, rfl⟩ := hm
  refine ⟨watkinsSigma ^ n * (watkinsTau ^ 2) ^ m.val, ?_, ?_⟩
  · have hpow : (watkinsTau ^ 2) ^ m.val = watkinsTau ^ ((2 * m.val : ℕ) : ℤ) := by
      rw [zpow_natCast, pow_mul]
    rw [RelIso.mul_apply, hpow, watkinsTau_zpow_zero_apply, watkinsSigma_zpow_apply, zero_add]
    exact Prod.ext rfl (by push_cast; rw [ZMod.natCast_zmod_val]; ring)
  · rw [RelIso.mul_apply, watkinsTau_sq_pow_one_apply, watkinsSigma_zpow_apply,
      ZMod.natCast_zmod_val]
    exact Prod.ext (by omega) (by ring)

/-- Every automorphism of `SimpleGraph.watkinsGraph` maps adjacent vertices in the same horizontal
layer to vertices in the same horizontal layer. -/
theorem watkins_fst_eq_of_adj_of_fst_eq (φ : watkinsGraph ≃g watkinsGraph) {u v : ℤ × ZMod 10}
    (hadj : watkinsGraph.Adj u v) (hl : u.1 = v.1) : (φ u).1 = (φ v).1 := by
  by_contra hne
  obtain ⟨α, hαu, hαv⟩ := exists_iso_intraLayer_edge hadj hl
  have e₁ : Path7 watkinsGraph (0, 0) (0, 1) ≃ Path7 watkinsGraph (φ u) (φ v) :=
    ((path7MapIso α (0, 0) (0, 1)).trans
      (by rw [hαu, hαv] : Path7 watkinsGraph (α (0, 0)) (α (0, 1)) ≃ Path7 watkinsGraph u v)).trans
      (path7MapIso φ u v)
  have hadj_img : watkinsGraph.Adj (φ u) (φ v) := φ.map_rel_iff.mpr hadj
  rcases (watkinsGraph_adj (φ u) (φ v)).mp hadj_img with ⟨heq, -⟩ | ⟨hup, hm⟩ | ⟨hdn, hm⟩
  · exact hne heq
  · obtain ⟨β, hβ1, hβ2⟩ := exists_iso_upward_edge (n := (φ u).1) hm
    have heq_v : φ v = ((φ u).1 + 1, (φ v).2) := Prod.ext hup rfl
    have e₂ : Path7 watkinsGraph (0, 1) (1, 2) ≃ Path7 watkinsGraph (φ u) (φ v) :=
      (path7MapIso β (0, 1) (1, 2)).trans (by rw [hβ1, hβ2, ← heq_v])
    exact isEmpty_path7_intra_equiv_inter.false (e₁.trans e₂.symm)
  · obtain ⟨β, hβ1, hβ2⟩ := exists_iso_upward_edge (n := (φ v).1) hm
    have heq_u : φ u = ((φ v).1 + 1, (φ u).2) := Prod.ext hdn rfl
    have e₂ : Path7 watkinsGraph (0, 1) (1, 2) ≃ Path7 watkinsGraph (φ v) (φ u) :=
      (path7MapIso β (0, 1) (1, 2)).trans (by rw [hβ1, hβ2, ← heq_u])
    exact isEmpty_path7_intra_equiv_inter.false ((e₁.trans (path7Rev (φ u) (φ v))).trans e₂.symm)

private lemma watkins_fst_eq_on_layer (φ : watkinsGraph ≃g watkinsGraph) (n : ℤ)
    (k₁ k₂ : ZMod 10) : (φ (n, k₁)).1 = (φ (n, k₂)).1 := by
  have hnat : ∀ d : ℕ, (φ (n, (d : ZMod 10))).1 = (φ (n, 0)).1 := by
    intro d; induction d with
    | zero => simp
    | succ d ih =>
      have hadj : watkinsGraph.Adj (n, (d : ZMod 10)) (n, ((d + 1 : ℕ) : ZMod 10)) :=
        (watkinsGraph_adj _ _).mpr (.inl ⟨rfl, .inl (by push_cast; rfl)⟩)
      exact (watkins_fst_eq_of_adj_of_fst_eq φ hadj rfl).symm.trans ih
  simpa only [ZMod.natCast_zmod_val] using (hnat k₁.val).trans (hnat k₂.val).symm

/-- Every automorphism of `SimpleGraph.watkinsGraph` maps each horizontal $10$-cycle layer
`watkinsLayer n` onto some horizontal $10$-cycle layer `watkinsLayer m`. -/
theorem exists_image_watkinsLayer_eq (φ : watkinsGraph ≃g watkinsGraph) (n : ℤ) :
    ∃ m : ℤ, φ '' watkinsLayer n = watkinsLayer m := by
  let m : ℤ := (φ (n, 0)).1
  let k₀ : ZMod 10 := (φ (n, 0)).2
  have hφ0 : φ (n, 0) = (m, k₀) := Prod.ext rfl rfl
  refine ⟨m, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨⟨n', k⟩, hn', rfl⟩
    rw [mem_watkinsLayer_iff] at hn' ⊢
    dsimp only at hn'; rw [hn']
    exact watkins_fst_eq_on_layer φ n k 0
  · rintro ⟨m', k'⟩ hm'
    rw [mem_watkinsLayer_iff] at hm'
    dsimp only at hm'; subst hm'
    refine ⟨φ.symm (m, k'), ?_, φ.apply_symm_apply (m, k')⟩
    rw [mem_watkinsLayer_iff]
    exact (watkins_fst_eq_on_layer φ.symm m k' k₀).trans
      (by rw [show φ.symm (m, k₀) = (n, 0) from hφ0 ▸ φ.symm_apply_apply (n, 0)])

/-- Every automorphism of `SimpleGraph.watkinsGraph` preserves the horizontal layer partition
`SimpleGraph.watkinsLayerPartition`. -/
theorem image_mem_watkinsLayerPartition (φ : watkinsGraph ≃g watkinsGraph)
    {C : Set (ℤ × ZMod 10)} (hC : C ∈ watkinsLayerPartition) :
    φ '' C ∈ watkinsLayerPartition := by
  obtain ⟨n, rfl⟩ := mem_watkinsLayerPartition_iff.mp hC
  obtain ⟨m, hm⟩ := exists_image_watkinsLayer_eq φ n
  exact mem_watkinsLayerPartition_iff.mpr ⟨m, hm.symm⟩

/-- `SimpleGraph.watkinsGraph` is not edge-transitive: no automorphism maps an intra-layer edge to
an inter-layer edge. -/
theorem not_isEdgeTransitive_watkinsGraph : ¬ watkinsGraph.IsEdgeTransitive := by
  intro het
  have hadj₁ : watkinsGraph.Adj (0, 0) (0, 1) :=
    (watkinsGraph_adj (0, 0) (0, 1)).mpr (.inl ⟨rfl, .inl rfl⟩)
  have hadj₂ : watkinsGraph.Adj (0, 1) (1, 2) :=
    (watkinsGraph_adj (0, 1) (1, 2)).mpr (.inr (.inl ⟨rfl, 0, rfl, rfl⟩))
  obtain ⟨φ, hφ⟩ := het hadj₁ hadj₂
  have heq := watkins_fst_eq_of_adj_of_fst_eq φ hadj₁ rfl
  rcases Sym2.eq_iff.mp hφ with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> rw [h1, h2] at heq <;> omega

end LayerInvariance

/-! ### 2. Full Automorphism Group, Two-Point Rigidity, Stabilizer, and Defining Relations -/

section FullAutomorphismGroup

/-- The subgroup `SimpleGraph.watkinsSubgroup` generated by $\sigma$ and $\tau$ is the entire
automorphism group $\mathrm{Aut}(\Gamma)$ of `SimpleGraph.watkinsGraph`. -/
theorem watkinsSubgroup_eq_top : watkinsSubgroup = ⊤ := by
  ext φ
  simp only [Subgroup.mem_top, iff_true]
  obtain ⟨_, hm⟩ := exists_image_watkinsLayer_eq φ 0
  exact mem_watkinsSubgroup_of_map_layer hm

private lemma fixes_step_on_layer_zero {ψ : watkinsGraph ≃g watkinsGraph} {k : ZMod 10}
    (hk : ψ (0, k) = (0, k)) (hk1 : ψ (0, k + 1) = (0, k + 1)) :
    ψ (0, k + 2) = (0, k + 2) := by
  have hfst : (ψ (0, k + 2)).1 = 0 :=
    (watkins_fst_eq_on_layer ψ 0 (k + 2) k).trans (congrArg Prod.fst hk)
  have heq : ψ (0, k + 2) = (0, (ψ (0, k + 2)).2) := Prod.ext hfst rfl
  have hadj : watkinsGraph.Adj (ψ (0, k + 1)) (ψ (0, k + 2)) :=
    ψ.map_rel_iff.mpr ((watkinsGraph_adj _ _).mpr (.inl ⟨rfl, .inl (by ring)⟩))
  rw [hk1, heq] at hadj
  rcases (watkinsGraph_adj (0, k + 1) (0, (ψ (0, k + 2)).2)).mp hadj with
    ⟨-, h1 | h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · dsimp only at h1
    have hsnd : (ψ (0, k + 2)).2 = k + 2 := by linear_combination h1
    rwa [hsnd] at heq
  · dsimp only at h1
    have hsnd : (ψ (0, k + 2)).2 = k := by linear_combination -h1
    rw [hsnd] at heq
    have hinj := (Prod.mk.inj (ψ.injective (heq.trans hk.symm))).2
    exact absurd (show (2 : ZMod 10) = 0 by linear_combination hinj) (by decide)
  · omega
  · omega

/-- Every automorphism of `SimpleGraph.watkinsGraph` is uniquely determined by its values at
$(0, 1)$ and $(0, 2)$. -/
theorem eq_of_apply_zero_one_and_zero_two {φ χ : watkinsGraph ≃g watkinsGraph}
    (h1 : φ (0, 1) = χ (0, 1)) (h2 : φ (0, 2) = χ (0, 2)) : φ = χ := by
  let ψ : watkinsGraph ≃g watkinsGraph := χ⁻¹ * φ
  have hψ1 : ψ (0, 1) = (0, 1) := by change χ.symm (φ (0, 1)) = (0, 1); rw [h1, χ.symm_apply_apply]
  have hψ2 : ψ (0, 2) = (0, 2) := by change χ.symm (φ (0, 2)) = (0, 2); rw [h2, χ.symm_apply_apply]
  have hnat : ∀ d : ℕ, ψ (0, 1 + (d : ZMod 10)) = (0, 1 + (d : ZMod 10)) ∧
      ψ (0, 2 + (d : ZMod 10)) = (0, 2 + (d : ZMod 10)) := by
    intro d; induction d with
    | zero => simpa using ⟨hψ1, hψ2⟩
    | succ d ih =>
      have hstep := fixes_step_on_layer_zero ih.1
        ((show (1 : ZMod 10) + d + 1 = 2 + d by ring) ▸ ih.2)
      refine ⟨(show (1 : ZMod 10) + ((d + 1 : ℕ) : ZMod 10) = 2 + d by push_cast; ring) ▸ ih.2,
        (show (2 : ZMod 10) + ((d + 1 : ℕ) : ZMod 10) = 1 + d + 2 by push_cast; ring) ▸ hstep⟩
  refine eq_of_eqOn_watkinsLayer (a := 0) fun ⟨n, k⟩ hn ↦ ?_
  rw [mem_watkinsLayer_iff] at hn; dsimp only at hn; subst hn
  have hk : ψ (0, k) = (0, k) := by
    simpa only [ZMod.natCast_zmod_val, add_sub_cancel] using (hnat (k - 1).val).1
  change χ.symm (φ (0, k)) = (0, k) at hk
  simpa using congrArg χ hk

/-- The reflection automorphism $\rho = \tau^{-3}\sigma\tau\sigma$ of `SimpleGraph.watkinsGraph`
fixing $(0, 0)$ and sending $(0, k) \mapsto (0, -k)$ on $L_0$. -/
@[expose] def watkinsReflection : watkinsGraph ≃g watkinsGraph :=
  watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma

theorem watkinsReflection_def :
    watkinsReflection = watkinsTau⁻¹ ^ 3 * watkinsSigma * watkinsTau * watkinsSigma := rfl

@[simp, grind =] theorem watkinsReflection_apply_zero (k : ZMod 10) :
    watkinsReflection (0, k) = (0, -k) :=
  watkinsReflection_zero_apply k

/-- `SimpleGraph.watkinsReflection` is an involution (`watkinsReflection ^ 2 = 1`). -/
theorem watkinsReflection_sq : watkinsReflection ^ 2 = 1 := by
  refine eq_of_apply_zero_one_and_zero_two ?_ ?_ <;>
    simp [sq, RelIso.mul_apply]

/-- `SimpleGraph.watkinsReflection` is non-trivial (`watkinsReflection ≠ 1`). -/
theorem watkinsReflection_ne_one : watkinsReflection ≠ 1 := by
  intro h
  have h1 : watkinsReflection (0, 1) = (0, 1) := congrArg (fun g ↦ g (0, 1)) h
  rw [watkinsReflection_apply_zero] at h1
  exact absurd (Prod.mk.inj h1).2 (by decide)

private lemma eq_one_or_watkinsReflection_of_apply_zero_zero {φ : watkinsGraph ≃g watkinsGraph}
    (h0 : φ (0, 0) = (0, 0)) : φ = 1 ∨ φ = watkinsReflection := by
  have hfst : ∀ k : ZMod 10, (φ (0, k)).1 = 0 := fun k ↦
    (watkins_fst_eq_on_layer φ 0 k 0).trans (congrArg Prod.fst h0)
  have heq1 : φ (0, 1) = (0, (φ (0, 1)).2) := Prod.ext (hfst 1) rfl
  have heq2 : φ (0, 2) = (0, (φ (0, 2)).2) := Prod.ext (hfst 2) rfl
  have hadj01 : watkinsGraph.Adj (0, 0) (0, (φ (0, 1)).2) := by
    have h := φ.map_rel_iff.mpr ((watkinsGraph_adj (0, 0) (0, 1)).mpr (.inl ⟨rfl, .inl rfl⟩))
    rwa [h0, heq1] at h
  have hadj12 : watkinsGraph.Adj (0, (φ (0, 1)).2) (0, (φ (0, 2)).2) := by
    have h := φ.map_rel_iff.mpr ((watkinsGraph_adj (0, 1) (0, 2)).mpr (.inl ⟨rfl, .inl rfl⟩))
    rwa [heq1, heq2] at h
  have hne20 : (φ (0, 2)).2 ≠ 0 := fun hz ↦ by
    rw [hz] at heq2
    exact absurd (Prod.mk.inj (φ.injective (heq2.trans h0.symm))).2 (by decide)
  rcases (watkinsGraph_adj (0, 0) (0, (φ (0, 1)).2)).mp hadj01 with
    ⟨-, h1 | h1⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
  · dsimp only at h1
    have hk1 : (φ (0, 1)).2 = 1 := by linear_combination h1
    rw [hk1] at hadj12 heq1
    rcases (watkinsGraph_adj (0, 1) (0, (φ (0, 2)).2)).mp hadj12 with
      ⟨-, h2 | h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
    · dsimp only at h2
      have hk2 : (φ (0, 2)).2 = 2 := by linear_combination h2
      rw [hk2] at heq2
      exact .inl (eq_of_apply_zero_one_and_zero_two heq1 heq2)
    · dsimp only at h2; exact absurd (by linear_combination -h2) hne20
    · omega
    · omega
  · dsimp only at h1
    have hk1 : (φ (0, 1)).2 = -1 := by linear_combination -h1
    rw [hk1] at hadj12 heq1
    rcases (watkinsGraph_adj (0, -1) (0, (φ (0, 2)).2)).mp hadj12 with
      ⟨-, h2 | h2⟩ | ⟨h2, -⟩ | ⟨h2, -⟩
    · dsimp only at h2; exact absurd (by linear_combination h2) hne20
    · dsimp only at h2
      have hk2 : (φ (0, 2)).2 = -2 := by linear_combination -h2
      rw [hk2] at heq2
      refine .inr (eq_of_apply_zero_one_and_zero_two ?_ ?_)
      · exact heq1.trans (watkinsReflection_apply_zero 1).symm
      · exact heq2.trans (watkinsReflection_apply_zero 2).symm
    · omega
    · omega
  · omega
  · omega

/-- The stabilizer in $\mathrm{Aut}(\Gamma)$ of $(0, 0)$ is generated by
`SimpleGraph.watkinsReflection` ($\mathrm{Stab}_{\mathrm{Aut}(\Gamma)}(0, 0) =
\langle \tau^{-3}\sigma\tau\sigma \rangle$). -/
theorem stabilizer_watkinsGraph_zero_zero :
    MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10)) =
      Subgroup.zpowers watkinsReflection := by
  refine le_antisymm ?_ (Subgroup.zpowers_le.mpr ?_)
  · intro φ hφ
    rcases eq_one_or_watkinsReflection_of_apply_zero_zero hφ with rfl | rfl
    · exact one_mem _
    · exact Subgroup.mem_zpowers watkinsReflection
  · change watkinsReflection (0, 0) = (0, 0)
    simp

/-- Explicit isomorphism $\mathrm{Stab}_{\mathrm{Aut}(\Gamma)}(0, 0) \simeq_*
\mathrm{Multiplicative}(\mathbb{Z}/2\mathbb{Z})$. -/
@[expose] def stabilizerWatkinsZeroZeroMulEquiv :
    MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10)) ≃*
      Multiplicative (ZMod 2) where
  toFun g := if g.1 (0, 1) = (0, 1) then 1 else Multiplicative.ofAdd 1
  invFun x := if x.toAdd = 0 then 1 else
    ⟨watkinsReflection, by change watkinsReflection (0, 0) = (0, 0); simp⟩
  left_inv g := by
    rcases eq_one_or_watkinsReflection_of_apply_zero_zero g.2 with hg | hg
    · apply Subtype.ext; simp only [hg]
      have h1 : (1 : watkinsGraph ≃g watkinsGraph) (0, 1) = (0, 1) := rfl
      simp [h1]
    · apply Subtype.ext; simp only [hg]
      have hneg1 : (-1 : ZMod 10) ≠ 1 := by decide
      simp [hneg1]
  right_inv x := by
    rcases (by decide : ∀ a : Multiplicative (ZMod 2),
        a = 1 ∨ a = Multiplicative.ofAdd 1) x with rfl | rfl <;> decide
  map_mul' g₁ g₂ := by
    have h1_eval : (1 : watkinsGraph ≃g watkinsGraph) (0, 1) = (0, 1) := rfl
    rcases eq_one_or_watkinsReflection_of_apply_zero_zero g₁.2 with hg₁ | hg₁ <;>
      rcases eq_one_or_watkinsReflection_of_apply_zero_zero g₂.2 with hg₂ | hg₂
    · have hm : (g₁ * g₂).1 = 1 := by simp [hg₁, hg₂]
      simp [hg₁, hg₂, hm, h1_eval]
    · have hm : (g₁ * g₂).1 = watkinsReflection := by simp [hg₁, hg₂]
      simp [hg₁, hg₂, hm, h1_eval]
    · have hm : (g₁ * g₂).1 = watkinsReflection := by simp [hg₁, hg₂]
      simp [hg₁, hg₂, hm, h1_eval]
    · have hm : (g₁ * g₂).1 = 1 := by
        change g₁.1 * g₂.1 = 1; rw [hg₁, hg₂, ← sq, watkinsReflection_sq]
      simp only [hg₁, hg₂, hm, h1_eval, watkinsReflection_apply_zero, ↓reduceIte]; decide

theorem stabilizerWatkinsZeroZeroMulEquiv_def
    (g : MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10))) :
    stabilizerWatkinsZeroZeroMulEquiv g =
      if g.1 (0, 1) = (0, 1) then 1 else Multiplicative.ofAdd 1 := rfl

@[simp, grind =] theorem stabilizerWatkinsZeroZeroMulEquiv_apply
    (g : MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10))) :
    stabilizerWatkinsZeroZeroMulEquiv g =
      if g.1 (0, 1) = (0, 1) then 1 else Multiplicative.ofAdd 1 := rfl

@[simp, grind =] theorem stabilizerWatkinsZeroZeroMulEquiv_symm_apply
    (x : Multiplicative (ZMod 2)) :
    (stabilizerWatkinsZeroZeroMulEquiv.symm x).1 =
      if x.toAdd = 0 then 1 else watkinsReflection := by
  change (if x.toAdd = 0 then
    (1 : MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10))) else
    ⟨watkinsReflection, _⟩).1 = _
  split_ifs <;> rfl

/-- The point stabilizer $\mathrm{Stab}_{\mathrm{Aut}(\Gamma)}(0, 0)$ has order $2$. -/
theorem natCard_stabilizer_watkinsGraph_zero_zero :
    Nat.card (MulAction.stabilizer (watkinsGraph ≃g watkinsGraph) ((0 : ℤ), (0 : ZMod 10))) = 2 :=
  (Nat.card_congr stabilizerWatkinsZeroZeroMulEquiv.toEquiv).trans (by simp)

/-- First defining relation of $\mathrm{Aut}(\Gamma)$: $\tau^{10} = 1$. -/
theorem watkinsTau_pow_ten : watkinsTau ^ 10 = 1 := by
  refine eq_of_apply_zero_one_and_zero_two ?_ ?_ <;> decide

/-- Second defining relation of $\mathrm{Aut}(\Gamma)$: $(\tau^{-1}\sigma\tau\sigma)^2 = 1$. -/
theorem watkins_rel_comm_sq :
    (watkinsTau⁻¹ * watkinsSigma * watkinsTau * watkinsSigma) ^ 2 = 1 := by
  refine eq_of_apply_zero_one_and_zero_two ?_ ?_ <;> decide

/-- Third defining relation of $\mathrm{Aut}(\Gamma)$: $\sigma^{-1}\tau^2\sigma\tau^{-4} = 1$. -/
theorem watkins_rel_conj_tau_sq :
    watkinsSigma⁻¹ * watkinsTau ^ 2 * watkinsSigma * watkinsTau ^ (-4 : ℤ) = 1 := by
  refine eq_of_apply_zero_one_and_zero_two ?_ ?_ <;> decide

/-- Fourth defining relation of $\mathrm{Aut}(\Gamma)$: $(\sigma^{-2}\tau)^2 = 1$. -/
theorem watkins_rel_sigma_inv_sq_tau :
    (watkinsSigma ^ (-2 : ℤ) * watkinsTau) ^ 2 = 1 := by
  refine eq_of_apply_zero_one_and_zero_two ?_ ?_ <;> decide

end FullAutomorphismGroup

/-! ### 3. Non-Regularity of Transitive Subgroups and Non-Cayley Theorem -/

section NonCayley

/-- The auxiliary layer-flipping automorphism $\tilde{\tau} = \sigma\tau\sigma$ of
`SimpleGraph.watkinsGraph` sending $(0, 1) \mapsto (0, 2)$ and $(0, 2) \mapsto (0, 1)$. -/
@[expose] def watkinsTauTilde : watkinsGraph ≃g watkinsGraph :=
  watkinsSigma * watkinsTau * watkinsSigma

theorem watkinsTauTilde_def : watkinsTauTilde = watkinsSigma * watkinsTau * watkinsSigma := rfl

@[simp, grind =] theorem watkinsTauTilde_apply (n : ℤ) (k : ZMod 10) :
    watkinsTauTilde (n, k) =
      if n % 4 = 0 then (-n, 3 - k) else if n % 4 = 1 then (-n, k - 1)
      else if n % 4 = 2 then (-n, 7 - k) else (-n, k + 1) := by
  rw [watkinsTauTilde_def, RelIso.mul_apply, RelIso.mul_apply, watkinsSigma_apply n k,
    watkinsTau_apply]
  split_ifs
  all_goals try omega
  all_goals rw [watkinsSigma_apply]; refine Prod.ext (by omega) ?_
  · rfl
  · rfl
  · dsimp only; linear_combination (by decide : (10 : ZMod 10) = 0)
  · rfl

/-- The auxiliary twisted-shift automorphism $\tilde{\sigma} = \sigma\tau^{-1}\sigma\tau\sigma$ of
`SimpleGraph.watkinsGraph` sending $(0, 1) \mapsto (1, 1)$ and $(0, 2) \mapsto (1, 0)$. -/
@[expose] def watkinsSigmaTilde : watkinsGraph ≃g watkinsGraph :=
  watkinsSigma * watkinsTau⁻¹ * watkinsSigma * watkinsTau * watkinsSigma

theorem watkinsSigmaTilde_def :
    watkinsSigmaTilde = watkinsSigma * watkinsTau⁻¹ * watkinsSigma * watkinsTau * watkinsSigma :=
  rfl

@[simp, grind =] theorem watkinsSigmaTilde_apply (n : ℤ) (k : ZMod 10) :
    watkinsSigmaTilde (n, k) =
      if n % 4 = 0 then (n + 1, 2 - k) else if n % 4 = 1 then (n + 1, 4 - k)
      else if n % 4 = 2 then (n + 1, 8 - k) else (n + 1, 6 - k) := by
  have happ : watkinsSigmaTilde (n, k) =
      watkinsSigma (watkinsTau.symm (watkinsTauTilde (n, k))) := by
    simp only [watkinsSigmaTilde_def, watkinsTauTilde_def, mul_assoc]; rfl
  rw [happ, watkinsTauTilde_apply]
  split_ifs
  all_goals try omega
  all_goals rw [watkinsTau_symm_apply]; split_ifs; all_goals try omega
  all_goals rw [watkinsSigma_apply]; exact Prod.ext (by omega) (by ring)

private lemma not_isRegular_of_fixes_and_moves {T : Subgroup (watkinsGraph ≃g watkinsGraph)}
    {w : watkinsGraph ≃g watkinsGraph} (hw : w ∈ T) {x y : ℤ × ZMod 10}
    (hfix : w x = x) (hmove : w y ≠ y) : ¬ MulAction.IsRegular T (ℤ × ZMod 10) := fun hreg ↦ by
  have heq1 : (⟨w, hw⟩ : T) = 1 :=
    (MulAction.isSemiregular_iff_eq_one_of_smul_eq T _).mp hreg.isSemiregular ⟨w, hw⟩ x hfix
  exact hmove (congrArg (fun g : T ↦ g.1 y) heq1)

/-- No vertex-transitive subgroup $T \le \mathrm{Aut}(\Gamma)$ acts regularly on the vertex set of
`SimpleGraph.watkinsGraph`. -/
theorem not_isRegular_of_isPretransitive_watkinsGraph
    (T : Subgroup (watkinsGraph ≃g watkinsGraph))
    (hT : MulAction.IsPretransitive T (ℤ × ZMod 10)) :
    ¬ MulAction.IsRegular T (ℤ × ZMod 10) := by
  obtain ⟨⟨σ', hσ'⟩, hσ'1⟩ := hT.exists_smul_eq (0, 1) (1, 1)
  obtain ⟨⟨τ', hτ'⟩, hτ'1⟩ := hT.exists_smul_eq (0, 1) (0, 2)
  change σ' (0, 1) = (1, 1) at hσ'1
  change τ' (0, 1) = (0, 2) at hτ'1
  have hadj12 : watkinsGraph.Adj (0, 1) (0, 2) :=
    (watkinsGraph_adj (0, 1) (0, 2)).mpr (.inl ⟨rfl, .inl rfl⟩)
  have hτ'_or : τ' = watkinsTau ∨ τ' = watkinsTauTilde := by
    have hfst : (τ' (0, 2)).1 = 0 :=
      (watkins_fst_eq_of_adj_of_fst_eq τ' hadj12 rfl).symm.trans (congrArg Prod.fst hτ'1)
    have heq2 : τ' (0, 2) = (0, (τ' (0, 2)).2) := Prod.ext hfst rfl
    have hadj := τ'.map_rel_iff.mpr hadj12
    rw [hτ'1, heq2] at hadj
    rcases (watkinsGraph_adj (0, 2) (0, (τ' (0, 2)).2)).mp hadj with
      ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · dsimp only at h
      have hsnd : (τ' (0, 2)).2 = 3 := by linear_combination h
      rw [hsnd] at heq2
      exact .inl (eq_of_apply_zero_one_and_zero_two (hτ'1.trans (by decide))
        (heq2.trans (by decide)))
    · dsimp only at h
      have hsnd : (τ' (0, 2)).2 = 1 := by linear_combination -h
      rw [hsnd] at heq2
      exact .inr (eq_of_apply_zero_one_and_zero_two (hτ'1.trans (by decide))
        (heq2.trans (by decide)))
    · omega
    · omega
  have hσ'_or : σ' = watkinsSigma ∨ σ' = watkinsSigmaTilde := by
    have hfst : (σ' (0, 2)).1 = 1 :=
      (watkins_fst_eq_of_adj_of_fst_eq σ' hadj12 rfl).symm.trans (congrArg Prod.fst hσ'1)
    have heq2 : σ' (0, 2) = (1, (σ' (0, 2)).2) := Prod.ext hfst rfl
    have hadj := σ'.map_rel_iff.mpr hadj12
    rw [hσ'1, heq2] at hadj
    rcases (watkinsGraph_adj (1, 1) (1, (σ' (0, 2)).2)).mp hadj with
      ⟨-, h | h⟩ | ⟨h, -⟩ | ⟨h, -⟩
    · dsimp only at h
      have hsnd : (σ' (0, 2)).2 = 2 := by linear_combination h
      rw [hsnd] at heq2
      exact .inl (eq_of_apply_zero_one_and_zero_two (hσ'1.trans (by decide))
        (heq2.trans (by decide)))
    · dsimp only at h
      have hsnd : (σ' (0, 2)).2 = 0 := by linear_combination -h
      rw [hsnd] at heq2
      exact .inr (eq_of_apply_zero_one_and_zero_two (hσ'1.trans (by decide))
        (heq2.trans (by decide)))
    · omega
    · omega
  rcases hσ'_or with rfl | rfl <;> rcases hτ'_or with rfl | rfl
  · refine not_isRegular_of_fixes_and_moves
      (mul_mem (mul_mem (mul_mem (pow_mem (inv_mem hτ') 3) hσ') hτ') hσ')
      (x := (0, 0)) (y := (0, 1)) (by decide) (by decide)
  · refine not_isRegular_of_fixes_and_moves (mul_mem (mul_mem (mul_mem hτ' hσ') hτ') hσ')
      (x := (0, 2)) (y := (0, 0)) (by decide) (by decide)
  · refine not_isRegular_of_fixes_and_moves (mul_mem (mul_mem (mul_mem hτ' hσ') hτ') hσ')
      (x := (0, 3)) (y := (0, 0)) (by decide) (by decide)
  · refine not_isRegular_of_fixes_and_moves (mul_mem (mul_mem (mul_mem hτ' hσ') hτ') hσ')
      (x := (0, 9)) (y := (0, 0)) (by decide) (by decide)

/-- `SimpleGraph.watkinsGraph` is not a Cayley graph. -/
theorem not_isCayleyGraph_watkinsGraph : ¬ (IsCayleyGraph watkinsGraph) := by
  rw [isCayleyGraph_iff_exists_isRegular]
  rintro ⟨R, hReg⟩
  exact not_isRegular_of_isPretransitive_watkinsGraph R hReg.isPretransitive hReg

/-- For any group `M` (in any universe) and any subset `S : Set M`, there is no graph isomorphism
between `SimpleGraph.mulCayley S` and `SimpleGraph.watkinsGraph`. -/
theorem isEmpty_mulCayley_iso_watkinsGraph {M : Type*} [Group M] (S : Set M) :
    IsEmpty (mulCayley S ≃g watkinsGraph) :=
  ⟨fun e ↦
    let ⟨R, hReg⟩ := exists_isRegular_of_mulCayley_iso e
    not_isRegular_of_isPretransitive_watkinsGraph R hReg.isPretransitive hReg⟩

/-- `SimpleGraph.watkinsGraph` is a connected cubic ($3$-regular) $2$-ended vertex-transitive graph
that is not isomorphic to any Cayley graph. -/
theorem watkinsGraph_cubic_twoEnded_vertexTransitive_not_isCayleyGraph :
    watkinsGraph.Connected ∧ watkinsGraph.IsRegularOfDegree 3 ∧ watkinsGraph.endCount = 2 ∧
      watkinsGraph.IsVertexTransitive ∧ ¬ (IsCayleyGraph watkinsGraph) :=
  ⟨connected_watkinsGraph, isRegularOfDegree_three_watkinsGraph, endCount_watkinsGraph,
    isVertexTransitive_watkinsGraph, not_isCayleyGraph_watkinsGraph⟩

/-- Existence of a connected locally finite cubic ($3$-regular) $2$-ended vertex-transitive graph
that is not isomorphic to any Cayley graph. -/
theorem exists_cubic_twoEnded_vertexTransitive_not_isCayleyGraph :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.endCount = 2 ∧
        G.IsVertexTransitive ∧ ¬ (IsCayleyGraph G) :=
  ⟨ℤ × ZMod 10, watkinsGraph, instLocallyFiniteWatkinsGraph,
    watkinsGraph_cubic_twoEnded_vertexTransitive_not_isCayleyGraph⟩

/-- Existence of a connected locally finite cubic ($3$-regular) $2$-ended vertex-transitive
bi-Cayley graph that is not isomorphic to any Cayley graph. -/
theorem exists_cubic_twoEnded_vertexTransitive_isBiCayley_not_isCayleyGraph :
    ∃ (V : Type) (G : SimpleGraph V) (_ : G.LocallyFinite),
      G.Connected ∧ G.IsRegularOfDegree 3 ∧ G.endCount = 2 ∧
        G.IsVertexTransitive ∧ (IsBiCayley G) ∧ ¬ (IsCayleyGraph G) :=
  ⟨ℤ × ZMod 10, watkinsGraph, instLocallyFiniteWatkinsGraph,
    connected_watkinsGraph, isRegularOfDegree_three_watkinsGraph, endCount_watkinsGraph,
    isVertexTransitive_watkinsGraph, isBiCayley_watkinsGraph, not_isCayleyGraph_watkinsGraph⟩

end NonCayley

end Papers.arxiv_2304_13317
