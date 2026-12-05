module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yongtao Li, Lihua Feng, Yuejian Peng, "A
   Spectral Extremal Problem on Non-Bipartite Triangle-Free Graphs", arXiv:2304.00716v2,
   https://arxiv.org/abs/2304.00716, DOI: https://doi.org/10.37236/12009. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.SubdividedBipartiteExt
public import Papers.arxiv_2304_00716.Defs
public import Papers.arxiv_2304_00716.ForbiddenDefs
public import Papers.arxiv_2304_00716.LocalStructure
import PaperLib.Combinatorics.SimpleGraph.OddGirth
import PaperLib.Combinatorics.SimpleGraph.SmallInducedCycle
import PaperLib.Combinatorics.SpectralGraph.SpectralOperations
import Mathlib.Tactic.FinCases

/-!
# Structural Helpers and Graph Isomorphisms for Section 4 Case Analysis

This module provides reusable induced-subgraph exclusion lemmas (`T_2, L_1, L_2, L_3`), the
degree-`1` pendant rotation contradiction lemma `not_two_pendant_hosts`, generic graph-isomorphism
builders (`isoBlowupC5`, `isoSkTwoPendant`, `isoSubdividedTwoSided`), and the handshaking edge
count lemma `card_edgeFinset_of_blowup_pendant` used in the Case 1 and Case 2 analyses of
`arXiv:2304.00716v2`.

## Source correspondence

* Structural auxiliary steps for Section 4 (`2023-11-29-non-bipartite_triangle-free.tex`, lines
  1148–1372): `not_T2_of_adj_pendants`, `not_L1_of_partial_adj`, `not_L2_of_mixed_pendants`,
  `not_L3_of_adj`, `not_two_pendant_hosts`, `isoBlowupC5`, `isoSkTwoPendant`,
  `isoSubdividedTwoSided`, `card_edgeFinset_of_blowup_pendant`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2304_00716

/-! ### 1. Induced Subgraph Exclusions Around $C_5$ -/

private lemma inj3' {V : Type*} {x y z : V} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    Function.Injective (![x, y, z] : Fin 3 → V) := fun a b h ↦ by
  fin_cases a <;> fin_cases b <;> dsimp at h <;> first
    | rfl | exact absurd h hxy | exact absurd h.symm hxy | exact absurd h hxz
    | exact absurd h.symm hxz | exact absurd h hyz | exact absurd h.symm hyz

/-- Exclusion of two adjacent `C_5`-pendants attached at vertices `0` and `2` via `T_2`. -/
theorem not_T2_of_adj_pendants {V : Type*} {H : SimpleGraph V} (hT2 : IsEmpty (graphT2 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hxy : x ≠ y)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0) (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 2)
    (hxy_adj : H.Adj x y) : False :=
  not_c5_ext (k := 2) hT2 f ![x, y] (fun r ↦ by fin_cases r; exacts [hx, hy]) (inj2 hxy)
    (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide) | exact iff_of_true (by decide) hxy_adj)

/-- Exclusion of a `1`-pendant adjacent to one `{0, 2}`-neighbor and not another via `L_1`. -/
theorem not_L1_of_partial_adj {V : Type*} {H : SimpleGraph V} (hL1 : IsEmpty (graphL1 ↪g H))
    (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H) {x₁ x₂ z : V}
    (hx₁ : ∀ i : Fin 5, f i ≠ x₁) (hx₂ : ∀ i : Fin 5, f i ≠ x₂) (hz : ∀ i : Fin 5, f i ≠ z)
    (hx₁₂ : x₁ ≠ x₂) (hx₁z : x₁ ≠ z) (hx₂z : x₂ ≠ z)
    (hx₁S : ∀ i : Fin 5, H.Adj x₁ (f i) ↔ i = 0 ∨ i = 2)
    (hx₂S : ∀ i : Fin 5, H.Adj x₂ (f i) ↔ i = 0 ∨ i = 2)
    (hzS : ∀ i : Fin 5, H.Adj z (f i) ↔ i = 1)
    (hx₁z_adj : H.Adj x₁ z) (hnx₂z : ¬ H.Adj x₂ z) : False :=
  not_c5_ext (k := 3) hL1 f ![x₁, x₂, z] (fun r ↦ by fin_cases r; exacts [hx₁, hx₂, hz])
    (inj3' hx₁₂ hx₁z hx₂z) (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hx₁S]; fin_cases i <;> decide
      · rw [H.adj_comm, hx₂S]; fin_cases i <;> decide
      · rw [H.adj_comm, hzS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_false (by decide) fun hadj ↦
          not_tri hcf ((hx₁S 0).mpr (.inl rfl)) ((hx₂S 0).mpr (.inl rfl)).symm hadj
      | exact iff_of_true (by decide) hx₁z_adj
      | exact iff_of_false (by decide) hnx₂z)

/-- Exclusion of two `1`-pendants where one is adjacent to a `{0, 2}`-neighbor and one is not,
via `L_2`. -/
theorem not_L2_of_mixed_pendants {V : Type*} {H : SimpleGraph V}
    (hL2 : IsEmpty (graphL2 ↪g H)) (hcf : H.CliqueFree 3) (f : SimpleGraph.cycleGraph 5 ↪g H)
    {x z₁ z₂ : V} (hx : ∀ i : Fin 5, f i ≠ x) (hz₁ : ∀ i : Fin 5, f i ≠ z₁)
    (hz₂ : ∀ i : Fin 5, f i ≠ z₂) (hxz₁ : x ≠ z₁) (hxz₂ : x ≠ z₂) (hz₁₂ : z₁ ≠ z₂)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hz₁S : ∀ i : Fin 5, H.Adj z₁ (f i) ↔ i = 1) (hz₂S : ∀ i : Fin 5, H.Adj z₂ (f i) ↔ i = 1)
    (hxz₁_adj : H.Adj x z₁) (hnxz₂ : ¬ H.Adj x z₂) : False :=
  not_c5_ext (k := 3) hL2 f ![x, z₁, z₂] (fun r ↦ by fin_cases r; exacts [hx, hz₁, hz₂])
    (inj3' hxz₁ hxz₂ hz₁₂) (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hz₁S]; fin_cases i <;> decide
      · rw [H.adj_comm, hz₂S]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_true (by decide) hxz₁_adj
      | exact iff_of_false (by decide) hnxz₂
      | exact iff_of_false (by decide) fun hadj ↦
          not_tri hcf ((hz₁S 1).mpr rfl) ((hz₂S 1).mpr rfl).symm hadj)

/-- Exclusion of `{0, 2}` and `{1, 3}` neighbors together with a `1`-pendant adjacent to the
`{0, 2}`-neighbor via `L_3`. -/
theorem not_L3_of_adj {V : Type*} {H : SimpleGraph V} (hL3 : IsEmpty (graphL3 ↪g H))
    (f : SimpleGraph.cycleGraph 5 ↪g H) {x y z : V}
    (hx : ∀ i : Fin 5, f i ≠ x) (hy : ∀ i : Fin 5, f i ≠ y) (hz : ∀ i : Fin 5, f i ≠ z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hxS : ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hyS : ∀ i : Fin 5, H.Adj y (f i) ↔ i = 1 ∨ i = 3)
    (hxy_adj : H.Adj x y) (hzS : ∀ i : Fin 5, H.Adj z (f i) ↔ i = 1)
    (hxz_adj : H.Adj x z) (hnyz : ¬ H.Adj y z) : False :=
  not_c5_ext (k := 3) hL3 f ![x, y, z] (fun r ↦ by fin_cases r; exacts [hx, hy, hz])
    (inj3' hxy hxz hyz) (fun a b _ ↦ by fin_cases a <;> fin_cases b <;> decide)
    (fun r i ↦ by
      fin_cases r <;> dsimp
      · rw [H.adj_comm, hxS]; fin_cases i <;> decide
      · rw [H.adj_comm, hyS]; fin_cases i <;> decide
      · rw [H.adj_comm, hzS]; fin_cases i <;> decide)
    (fun r s h ↦ by fin_cases r <;> fin_cases s <;> dsimp <;> first
      | exact absurd h (by decide)
      | exact iff_of_true (by decide) hxy_adj
      | exact iff_of_true (by decide) hxz_adj
      | exact iff_of_false (by decide) hnyz)

/-- Rotating a degree-`1` pendant vertex outside an induced `C_5` onto another vertex of equal or
larger Perron entry strictly increases the spectral radius while preserving size,
triangle-freeness, and non-bipartiteness, contradicting `IsSpectralExtremal`. -/
theorem not_two_pendant_hosts {V : Type*} [Fintype V] {m : ℕ} {H : SimpleGraph V}
    [DecidableRel H.Adj] (hconn : H.Connected) (hH_ext : IsSpectralExtremal m H)
    (f : SimpleGraph.cycleGraph 5 ↪g H) {a b p q : V} (hab : a ≠ b)
    (hp_f : ∀ i : Fin 5, f i ≠ p) (hq_f : ∀ i : Fin 5, f i ≠ q)
    (hp_nb : ∀ w, H.Adj p w ↔ w = a) (hq_nb : ∀ w, H.Adj q w ↔ w = b)
    (hpb : p ≠ b) (hqa : q ≠ a) : False := by
  classical
  rcases (isTriangleFreeNonBipartiteOfSize_iff m H).mp
    ((isSpectralExtremal_iff m H).mp hH_ext).1 with ⟨hcf, _, hm_eq⟩
  obtain ⟨x, hx_pos, -, hx_eig⟩ := hconn.exists_pos_unit_eigenvector_adjSpectralRadius
  have hrot : ∀ {u v w : V}, u ≠ v → (∀ i : Fin 5, f i ≠ w) → (∀ z, H.Adj w z ↔ z = v) →
      w ≠ u → x v ≤ x u → False := fun {u v w} huv hw_f hw_nb hwu hle ↦ by
    let H' := H.rotateEdges u v {w}
    have hwv : H.Adj w v := (hw_nb v).mpr rfl
    have hnwu : ¬ H.Adj w u := fun h ↦ huv ((hw_nb u).mp h)
    have hS : ({w} : Set V) ⊆ H.neighborSet v \ insert u (H.neighborSet u) := by
      rintro z rfl
      exact ⟨hwv.symm, fun h ↦ h.elim hwu (fun h1 ↦ hnwu h1.symm)⟩
    have hρ_lt := SimpleGraph.adjSpectralRadius_lt_rotateEdges hx_pos hx_eig hle hS ⟨w, rfl⟩
    have hm_H' : H'.edgeFinset.card = m := by
      rw [H.rotateEdges_card_edgeFinset u v {w}, hm_eq]
    have hdeg1 : ∀ z, H'.Adj w z → z = u := fun z h ↦ by
      rw [SimpleGraph.rotateEdges_adj] at h
      rcases h with ⟨hwz, hndel⟩ | ⟨hwu', _⟩ | ⟨rfl, _⟩
      · obtain rfl := (hw_nb z).mp hwz
        exact absurd (Or.inr ⟨rfl, rfl, hwv.symm, hwu, fun h ↦ hnwu h.symm⟩) hndel
      · exact absurd hwu' hwu
      · rfl
    have hcf_H' : H'.CliqueFree 3 := fun t ht ↦ by
      obtain ⟨a', b', c', hab', hac', hbc', rfl⟩ := Finset.card_eq_three.mp ht.card_eq
      have h1 := ht.isClique (by simp) (by simp) hab'
      have h2 := ht.isClique (by simp) (by simp) hbc'
      have h3 := ht.isClique (by simp) (by simp) hac'
      have hnw : a' ≠ w ∧ b' ≠ w ∧ c' ≠ w :=
        ⟨fun ha ↦ hbc' ((hdeg1 b' (ha ▸ h1)).trans (hdeg1 c' (ha ▸ h3)).symm),
         fun hb ↦ hac' ((hdeg1 a' (hb ▸ h1.symm)).trans (hdeg1 c' (hb ▸ h2)).symm),
         fun hc ↦ hab' ((hdeg1 a' (hc ▸ h3.symm)).trans (hdeg1 b' (hc ▸ h2.symm)).symm)⟩
      have fold : ∀ {y z : V}, y ≠ w → z ≠ w → H'.Adj y z → H.Adj y z := fun hy hz hyz ↦ by
        rw [SimpleGraph.rotateEdges_adj] at hyz
        rcases hyz with ⟨h, _⟩ | ⟨_, hz', _⟩ | ⟨_, hy', _⟩
        exacts [h, absurd hz' hz, absurd hy' hy]
      exact not_tri hcf (fold hnw.1 hnw.2.1 h1) (fold hnw.2.1 hnw.2.2 h2)
        (fold hnw.1 hnw.2.2 h3)
    have hnb_H' : ¬ H'.IsBipartite := fun ⟨col⟩ ↦
      SimpleGraph.not_isBipartite_cycleGraph_odd 1 ⟨col.comp ⟨f, fun {i j} hij ↦ by
        rw [SimpleGraph.rotateEdges_adj]; left; refine ⟨f.map_rel_iff.mpr hij, ?_⟩
        rintro (⟨_, hjw, _⟩ | ⟨_, hiw, _⟩)
        exacts [hw_f j hjw, hw_f i hiw]⟩⟩
    exact hρ_lt.not_ge (hH_ext.adjSpectralRadius_le H'
      ((isTriangleFreeNonBipartiteOfSize_iff m H').mpr ⟨hcf_H', hnb_H', hm_H'⟩))
  rcases le_total (x a) (x b) with h | h
  · exact hrot hab.symm hp_f hp_nb hpb h
  · exact hrot hab hq_f hq_nb hqa h

/-! ### 2. Structural Graph Isomorphisms and Handshaking Edge Count -/

/-- Generic isomorphism onto a graph on `Fin 4 ⊕ Fin k ⊕ α` obtained from `C_5` by blowing up
vertex `1` into `B` (size `k`) and adding a set `P` (`P ≃ α`). -/
noncomputable def isoBlowupC5 {V α : Type*} {H : SimpleGraph V}
    {k : ℕ} {G₀ : SimpleGraph (Fin 4 ⊕ Fin k ⊕ α)} (u : Fin 4 → V) (hu : Function.Injective u)
    {B P : Finset V} (eB : B ≃ Fin k) (eP : P ≃ α)
    (hdis_uB : ∀ a, u a ∉ B) (hdis_uP : ∀ a, u a ∉ P) (hdis_BP : Disjoint B P)
    (hcov : ∀ w : V, (∃ a : Fin 4, u a = w) ∨ w ∈ B ∨ w ∈ P)
    (huu : ∀ a b : Fin 4, H.Adj (u a) (u b) ↔ G₀.Adj (.inl a) (.inl b))
    (huB : ∀ a : Fin 4, ∀ b : B, H.Adj (u a) b.1 ↔ G₀.Adj (.inl a) (.inr (.inl (eB b))))
    (huP : ∀ a : Fin 4, ∀ p : P, H.Adj (u a) p.1 ↔ G₀.Adj (.inl a) (.inr (.inr (eP p))))
    (hBB : ∀ b₁ b₂ : B, H.Adj b₁.1 b₂.1 ↔ G₀.Adj (.inr (.inl (eB b₁))) (.inr (.inl (eB b₂))))
    (hBP : ∀ b : B, ∀ p : P, H.Adj b.1 p.1 ↔ G₀.Adj (.inr (.inl (eB b))) (.inr (.inr (eP p))))
    (hPP : ∀ p₁ p₂ : P, H.Adj p₁.1 p₂.1 ↔ G₀.Adj (.inr (.inr (eP p₁))) (.inr (.inr (eP p₂)))) :
    H ≃g G₀ := by
  let inv : Fin 4 ⊕ Fin k ⊕ α → V := fun
    | .inl a => u a
    | .inr (.inl j) => (eB.symm j).1
    | .inr (.inr r) => (eP.symm r).1
  have hinv_inj : Function.Injective inv := fun x y hxy ↦ by
    rcases x with a | j | r <;> rcases y with b | j' | r' <;> dsimp [inv] at hxy
    · exact congrArg Sum.inl (hu hxy)
    · exact absurd (hxy ▸ (eB.symm j').2) (hdis_uB a)
    · exact absurd (hxy ▸ (eP.symm r').2) (hdis_uP a)
    · exact absurd (hxy.symm ▸ (eB.symm j).2) (hdis_uB b)
    · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (eB.symm.injective (Subtype.ext hxy))
    · exact absurd (hxy ▸ (eP.symm r').2) (Finset.disjoint_left.mp hdis_BP (eB.symm j).2)
    · exact absurd (hxy.symm ▸ (eP.symm r).2) (hdis_uP b)
    · exact absurd (hxy.symm ▸ (eP.symm r).2) (Finset.disjoint_left.mp hdis_BP (eB.symm j').2)
    · exact congrArg (fun z ↦ Sum.inr (Sum.inr z)) (eP.symm.injective (Subtype.ext hxy))
  have hinv_surj : Function.Surjective inv := fun w ↦ by
    rcases hcov w with ⟨a, rfl⟩ | hwB | hwP
    · exact ⟨.inl a, rfl⟩
    · exact ⟨.inr (.inl (eB ⟨w, hwB⟩)), by simp [inv]⟩
    · exact ⟨.inr (.inr (eP ⟨w, hwP⟩)), by simp [inv]⟩
  let eqv : (Fin 4 ⊕ Fin k ⊕ α) ≃ V := Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩
  refine RelIso.symm ⟨eqv, fun {x y} ↦ ?_⟩
  change H.Adj (inv x) (inv y) ↔ G₀.Adj x y
  rcases x with a | j | r <;> rcases y with b | j' | r' <;> dsimp [inv]
  · exact huu a b
  · simpa using huB a (eB.symm j')
  · simpa using huP a (eP.symm r')
  · rw [H.adj_comm, G₀.adj_comm]; simpa using huB b (eB.symm j)
  · simpa using hBB (eB.symm j) (eB.symm j')
  · simpa using hBP (eB.symm j) (eP.symm r')
  · rw [H.adj_comm, G₀.adj_comm]; simpa using huP b (eP.symm r)
  · rw [H.adj_comm, G₀.adj_comm]; simpa using hBP (eB.symm j') (eP.symm r)
  · simpa using hPP (eP.symm r) (eP.symm r')

/-- Build an equivalence `B ≃ Fin k` mapping a distinguished element `b₀ ∈ B` to `0`. -/
noncomputable def equivFinZeroOfMem {V : Type*} {B : Finset V} {k : ℕ}
    (hk : B.card = k) {b₀ : V} (hb₀ : b₀ ∈ B) :
    {e : B ≃ Fin k // e ⟨b₀, hb₀⟩ = ⟨0, by have := Finset.card_pos.mpr ⟨b₀, hb₀⟩; omega⟩} := by
  classical
  have hk_pos : 0 < k := by have := Finset.card_pos.mpr ⟨b₀, hb₀⟩; omega
  let e₀ : B ≃ Fin k := B.equivFinOfCardEq hk
  let j₀ : Fin k := e₀ ⟨b₀, hb₀⟩
  let z₀ : Fin k := ⟨0, hk_pos⟩
  exact ⟨e₀.trans (Equiv.swap j₀ z₀), by simp [j₀, z₀]⟩

/-- Isomorphism onto `SK_{2, b}` with `α` pendants attached to `inl 0` (covers `L_m` and `G_4`). -/
noncomputable def isoSkTwoPendant {V α : Type*} {H : SimpleGraph V}
    {b : ℕ} {G₀ : SimpleGraph (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α)}
    (hb2 : 2 ≤ b) (f : SimpleGraph.cycleGraph 5 ↪g H) {X P : Finset V}
    (hX_card : X.card + 2 = b) (eP : P ≃ α)
    (hdis_fX : ∀ i : Fin 5, f i ∉ X) (hdis_fP : ∀ i : Fin 5, f i ∉ P) (hdis_XP : Disjoint X P)
    (hcov : ∀ w : V, (∃ i : Fin 5, f i = w) ∨ w ∈ X ∨ w ∈ P)
    (hX_S : ∀ x ∈ X, ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (hXX : ∀ x₁ ∈ X, ∀ x₂ ∈ X, ¬ H.Adj x₁ x₂)
    (hP_nb : ∀ p ∈ P, ∀ w : V, H.Adj p w ↔ w = f 0)
    (hG1 : ∀ x y, G₀.Adj (.inl x) (.inl y) ↔
      (SimpleGraph.subdividedCompleteBipartite 2 b).Adj x y)
    (hG2 : ∀ x r, G₀.Adj (.inl x) (.inr r) ↔ x = .inl 0)
    (hG3 : ∀ r s, ¬ G₀.Adj (.inr r) (.inr s)) : H ≃g G₀ := by
  classical
  let eX : X ≃ Fin X.card := X.equivFin
  let inv : SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α → V := fun
    | .inl (.inl i) => if i.1 = 0 then f 0 else f 2
    | .inl (.inr (.inl j)) =>
        if hj0 : j.1 = 0 then f 3
        else if hj1 : j.1 = 1 then f 1
        else (eX.symm ⟨j.1 - 2, by have := j.2; omega⟩).1
    | .inl (.inr (.inr ())) => f 4
    | .inr r => (eP.symm r).1
  have hinv_inj : Function.Injective inv := by
    intro x y hxy
    rcases x with (i | j | ⟨⟩) | r <;> rcases y with (i' | j' | ⟨⟩) | r'
    · fin_cases i <;> fin_cases i' <;> dsimp [inv] at hxy
      · rfl
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · rfl
    · dsimp [inv] at hxy; split_ifs at hxy with hi hj0 hj1 hj0' hj1'
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (eX.symm _).2) (hdis_fX 0)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (eX.symm _).2) (hdis_fX 2)
    · fin_cases i <;> dsimp [inv] at hxy <;> exact absurd (f.injective hxy) (by decide)
    · fin_cases i <;> dsimp [inv] at hxy <;> exact absurd (hxy ▸ (eP.symm r').2) (hdis_fP _)
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj1 hi hi hi
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy.symm ▸ (eX.symm _).2) (hdis_fX 0)
      · exact absurd (hxy.symm ▸ (eX.symm _).2) (hdis_fX 2)
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj0' hj1' hj1 hj0' hj1' hj0' hj1'
      · exact congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inl z))) (Fin.ext (by omega))
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (eX.symm _).2) (hdis_fX 3)
      · exact absurd (f.injective hxy) (by decide)
      · exact congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inl z))) (Fin.ext (by omega))
      · exact absurd (hxy ▸ (eX.symm _).2) (hdis_fX 1)
      · exact absurd (hxy.symm ▸ (eX.symm _).2) (hdis_fX 3)
      · exact absurd (hxy.symm ▸ (eX.symm _).2) (hdis_fX 1)
      · have hval : j.1 - 2 = j'.1 - 2 := by
          simpa using congrArg Fin.val (eX.symm.injective (Subtype.ext hxy))
        exact congrArg (fun z ↦ Sum.inl (Sum.inr (Sum.inl z))) (Fin.ext (by omega))
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy.symm ▸ (eX.symm _).2) (hdis_fX 4)
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj1
      · exact absurd (hxy ▸ (eP.symm r').2) (hdis_fP 3)
      · exact absurd (hxy ▸ (eP.symm r').2) (hdis_fP 1)
      · exact absurd (hxy ▸ (eP.symm r').2) (Finset.disjoint_left.mp hdis_XP (eX.symm _).2)
    · fin_cases i' <;> dsimp [inv] at hxy <;> exact absurd (f.injective hxy) (by decide)
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (eX.symm _).2) (hdis_fX 4)
    · rfl
    · dsimp [inv] at hxy; exact absurd (hxy ▸ (eP.symm r').2) (hdis_fP 4)
    · fin_cases i' <;> dsimp [inv] at hxy <;> exact absurd (hxy.symm ▸ (eP.symm r).2) (hdis_fP _)
    · dsimp [inv] at hxy; split_ifs at hxy with hj0 hj1
      · exact absurd (hxy.symm ▸ (eP.symm r).2) (hdis_fP 3)
      · exact absurd (hxy.symm ▸ (eP.symm r).2) (hdis_fP 1)
      · exact absurd (hxy.symm ▸ (eP.symm r).2) (Finset.disjoint_left.mp hdis_XP (eX.symm _).2)
    · dsimp [inv] at hxy; exact absurd (hxy.symm ▸ (eP.symm r).2) (hdis_fP 4)
    · exact congrArg Sum.inr (eP.symm.injective (Subtype.ext hxy))
  have hinv_surj : Function.Surjective inv := fun w ↦ by
    rcases hcov w with ⟨i, rfl⟩ | hwX | hwP
    · fin_cases i
      · exact ⟨.inl (.inl 0), rfl⟩
      · exact ⟨.inl (.inr (.inl ⟨1, by omega⟩)), by simp [inv]⟩
      · exact ⟨.inl (.inl 1), rfl⟩
      · exact ⟨.inl (.inr (.inl ⟨0, by omega⟩)), by simp [inv]⟩
      · exact ⟨.inl (.inr (.inr ())), rfl⟩
    · let t := eX ⟨w, hwX⟩
      refine ⟨.inl (.inr (.inl ⟨t.1 + 2, by have := t.2; omega⟩)), ?_⟩
      have h0 : ¬ (t.1 + 2 = 0) := by omega
      have h1 : ¬ (t.1 + 2 = 1) := by omega
      simp only [inv, h0, h1, ↓reduceDIte, Nat.add_sub_cancel]
      exact congrArg Subtype.val (eX.symm_apply_apply ⟨w, hwX⟩)
    · exact ⟨.inr (eP ⟨w, hwP⟩), by simp [inv]⟩
  let eqv : (SimpleGraph.SubdividedBipartiteVert 2 b ⊕ α) ≃ V :=
    Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩
  have hG2' : ∀ r x, G₀.Adj (.inr r) (.inl x) ↔ x = .inl 0 := fun r x ↦ by
    rw [G₀.adj_comm, hG2]
  have hP_inv : ∀ r x, H.Adj (inv (.inl x)) (eP.symm r).1 ↔ x = .inl 0 := fun r x ↦ by
    rw [H.adj_comm, hP_nb _ (eP.symm r).2]
    exact ⟨fun h ↦ by
      have h0 : inv (.inl (.inl 0)) = f 0 := rfl
      exact Sum.inl.inj (hinv_inj (h.trans h0.symm)), fun h ↦ by subst h; rfl⟩
  refine RelIso.symm ⟨eqv, fun {x y} ↦ ?_⟩
  change H.Adj (inv x) (inv y) ↔ G₀.Adj x y
  rcases x with u | r <;> rcases y with v | s
  · rw [hG1]
    rcases u with i | j | ⟨⟩ <;> rcases v with i' | j' | ⟨⟩
    · fin_cases i <;> fin_cases i' <;> dsimp [inv] <;>
        exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide))
          (fun h ↦ SimpleGraph.subdividedCompleteBipartite_adj_inl_inl _ _ h)
    · rw [SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inl]
      fin_cases i <;> dsimp [inv] <;> split_ifs with hj0 hj1
      · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by simp [hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp [hj0])
      · exact iff_of_true ((hX_S _ (eX.symm _).2 0).mpr (.inl rfl)).symm (by simp [hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp)
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp)
      · exact iff_of_true ((hX_S _ (eX.symm _).2 2).mpr (.inr rfl)).symm (by simp)
    · rw [SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inr]
      fin_cases i <;> dsimp [inv] <;> rw [f.map_rel_iff] <;> decide
    · rw [H.adj_comm, SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inl]
      fin_cases i' <;> dsimp [inv] <;> split_ifs with hj0 hj1
      · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by simp [hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp [hj0])
      · exact iff_of_true ((hX_S _ (eX.symm _).2 0).mpr (.inl rfl)).symm (by simp [hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp)
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp)
      · exact iff_of_true ((hX_S _ (eX.symm _).2 2).mpr (.inr rfl)).symm (by simp)
    · simp only [SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inl, iff_false]
      dsimp [inv]; split_ifs with hj0 hj0' hj1' hj1 hj0' hj1' hj0' hj1'
      · exact H.loopless.irrefl _
      · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
      · exact fun h ↦ absurd ((hX_S _ (eX.symm _).2 3).mp h.symm) (by decide)
      · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
      · exact H.loopless.irrefl _
      · exact fun h ↦ absurd ((hX_S _ (eX.symm _).2 1).mp h.symm) (by decide)
      · exact fun h ↦ absurd ((hX_S _ (eX.symm _).2 3).mp h) (by decide)
      · exact fun h ↦ absurd ((hX_S _ (eX.symm _).2 1).mp h) (by decide)
      · exact hXX _ (eX.symm _).2 _ (eX.symm _).2
    · rw [SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inr]
      dsimp [inv]; split_ifs with hj0 hj1
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) hj0
      · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) hj0
      · exact iff_of_false (fun h ↦ absurd ((hX_S _ (eX.symm _).2 4).mp h) (by decide)) hj0
    · rw [SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inl]
      fin_cases i' <;> dsimp [inv] <;> rw [f.map_rel_iff] <;> decide
    · rw [H.adj_comm, SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inr_inl]
      dsimp [inv]; split_ifs with hj0 hj1
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) hj0
      · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) hj0
      · exact iff_of_false (fun h ↦ absurd ((hX_S _ (eX.symm _).2 4).mp h) (by decide)) hj0
    · simp
  · rw [hG2]; exact hP_inv s u
  · rw [hG2', H.adj_comm]; exact hP_inv r v
  · exact iff_of_false (fun h ↦ hdis_fP 0 (((hP_nb _ (eP.symm r).2 _).mp h) ▸ (eP.symm s).2))
      (hG3 r s)

/-- Isomorphism onto `SK_{a, b}` in Subcase 1.2 (`V = S ∪ N_{0,2} ∪ N_{1,3}`,
`a = N_{0,2}.card + 2`, `b = N_{1,3}.card + 2`). -/
noncomputable def isoSubdividedTwoSided {V : Type*} {H : SimpleGraph V}
    (f : SimpleGraph.cycleGraph 5 ↪g H) {N₀₂ N₁₃ : Finset V}
    (hdis_f0 : ∀ i : Fin 5, f i ∉ N₀₂) (hdis_f1 : ∀ i : Fin 5, f i ∉ N₁₃)
    (hdis_01 : Disjoint N₀₂ N₁₃)
    (hcov : ∀ w : V, (∃ i : Fin 5, f i = w) ∨ w ∈ N₀₂ ∨ w ∈ N₁₃)
    (h0_S : ∀ x ∈ N₀₂, ∀ i : Fin 5, H.Adj x (f i) ↔ i = 0 ∨ i = 2)
    (h1_S : ∀ y ∈ N₁₃, ∀ i : Fin 5, H.Adj y (f i) ↔ i = 1 ∨ i = 3)
    (h00 : ∀ x₁ ∈ N₀₂, ∀ x₂ ∈ N₀₂, ¬ H.Adj x₁ x₂)
    (h11 : ∀ y₁ ∈ N₁₃, ∀ y₂ ∈ N₁₃, ¬ H.Adj y₁ y₂)
    (h01 : ∀ x ∈ N₀₂, ∀ y ∈ N₁₃, H.Adj x y) :
    H ≃g SimpleGraph.subdividedCompleteBipartite (N₀₂.card + 2) (N₁₃.card + 2) := by
  classical
  let e0 : N₀₂ ≃ Fin N₀₂.card := N₀₂.equivFin
  let e1 : N₁₃ ≃ Fin N₁₃.card := N₁₃.equivFin
  let inv : SimpleGraph.SubdividedBipartiteVert (N₀₂.card + 2) (N₁₃.card + 2) → V := fun
    | .inl i =>
        if hi0 : i.1 = 0 then f 3
        else if hi1 : i.1 = 1 then f 1
        else (e0.symm ⟨i.1 - 2, by have := i.2; omega⟩).1
    | .inr (.inl j) =>
        if hj0 : j.1 = 0 then f 0
        else if hj1 : j.1 = 1 then f 2
        else (e1.symm ⟨j.1 - 2, by have := j.2; omega⟩).1
    | .inr (.inr ()) => f 4
  have hinv_inj : Function.Injective inv := by
    intro x y hxy
    rcases x with i | j | ⟨⟩ <;> rcases y with i' | j' | ⟨⟩ <;> dsimp [inv] at hxy
    · split_ifs at hxy with h0 h0' h1' h1 h0' h1' h0' h1'
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e0.symm _).2) (hdis_f0 3)
      · exact absurd (f.injective hxy) (by decide)
      · exact congrArg Sum.inl (Fin.ext (by omega))
      · exact absurd (hxy ▸ (e0.symm _).2) (hdis_f0 1)
      · exact absurd (hxy.symm ▸ (e0.symm _).2) (hdis_f0 3)
      · exact absurd (hxy.symm ▸ (e0.symm _).2) (hdis_f0 1)
      · have hv : i.1 - 2 = i'.1 - 2 := by
          simpa using congrArg Fin.val (e0.symm.injective (Subtype.ext hxy))
        exact congrArg Sum.inl (Fin.ext (by omega))
    · split_ifs at hxy with h0 h0' h1' h1 h0' h1' h0' h1'
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e1.symm _).2) (hdis_f1 3)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e1.symm _).2) (hdis_f1 1)
      · exact absurd (hxy.symm ▸ (e0.symm _).2) (hdis_f0 0)
      · exact absurd (hxy.symm ▸ (e0.symm _).2) (hdis_f0 2)
      · exact absurd (hxy ▸ (e1.symm _).2) (Finset.disjoint_left.mp hdis_01 (e0.symm _).2)
    · split_ifs at hxy with h0 h1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy.symm ▸ (e0.symm _).2) (hdis_f0 4)
    · split_ifs at hxy with h0 h0' h1' h1 h0' h1' h0' h1'
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e0.symm _).2) (hdis_f0 0)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e0.symm _).2) (hdis_f0 2)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (hdis_f1 3)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (hdis_f1 1)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (Finset.disjoint_left.mp hdis_01 (e0.symm _).2)
    · split_ifs at hxy with h0 h0' h1' h1 h0' h1' h0' h1'
      · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Fin.ext (by omega))
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e1.symm _).2) (hdis_f1 0)
      · exact absurd (f.injective hxy) (by decide)
      · exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Fin.ext (by omega))
      · exact absurd (hxy ▸ (e1.symm _).2) (hdis_f1 2)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (hdis_f1 0)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (hdis_f1 2)
      · have hv : j.1 - 2 = j'.1 - 2 := by
          simpa using congrArg Fin.val (e1.symm.injective (Subtype.ext hxy))
        exact congrArg (fun z ↦ Sum.inr (Sum.inl z)) (Fin.ext (by omega))
    · split_ifs at hxy with h0 h1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy.symm ▸ (e1.symm _).2) (hdis_f1 4)
    · split_ifs at hxy with h0 h1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e0.symm _).2) (hdis_f0 4)
    · split_ifs at hxy with h0 h1
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (f.injective hxy) (by decide)
      · exact absurd (hxy ▸ (e1.symm _).2) (hdis_f1 4)
    · rfl
  have hinv_surj : Function.Surjective inv := fun w ↦ by
    rcases hcov w with ⟨i, rfl⟩ | hw0 | hw1
    · fin_cases i
      · exact ⟨.inr (.inl ⟨0, by omega⟩), by simp [inv]⟩
      · exact ⟨.inl ⟨1, by omega⟩, by simp [inv]⟩
      · exact ⟨.inr (.inl ⟨1, by omega⟩), by simp [inv]⟩
      · exact ⟨.inl ⟨0, by omega⟩, by simp [inv]⟩
      · exact ⟨.inr (.inr ()), rfl⟩
    · let t := e0 ⟨w, hw0⟩
      refine ⟨.inl ⟨t.1 + 2, by have := t.2; omega⟩, ?_⟩
      have h0 : ¬ (t.1 + 2 = 0) := by omega
      have h1 : ¬ (t.1 + 2 = 1) := by omega
      simp only [inv, h0, h1, ↓reduceDIte, Nat.add_sub_cancel]
      exact congrArg Subtype.val (e0.symm_apply_apply ⟨w, hw0⟩)
    · let t := e1 ⟨w, hw1⟩
      refine ⟨.inr (.inl ⟨t.1 + 2, by have := t.2; omega⟩), ?_⟩
      have h0 : ¬ (t.1 + 2 = 0) := by omega
      have h1 : ¬ (t.1 + 2 = 1) := by omega
      simp only [inv, h0, h1, ↓reduceDIte, Nat.add_sub_cancel]
      exact congrArg Subtype.val (e1.symm_apply_apply ⟨w, hw1⟩)
  let eqv := Equiv.ofBijective inv ⟨hinv_inj, hinv_surj⟩
  have hAB : ∀ i j, H.Adj (inv (.inl i)) (inv (.inr (.inl j))) ↔ ¬ (i.1 = 0 ∧ j.1 = 0) :=
    fun i j ↦ by
      dsimp [inv]; split_ifs with hi0 hj0 hj1 hi1 hj0' hj1' hj0' hj1'
      · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) (by simp [hi0, hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp [hi0, hj0])
      · exact iff_of_true (((h1_S _ (e1.symm _).2 3).mpr (.inr rfl)).symm) (by simp [hi0, hj0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp [hi0])
      · exact iff_of_true (f.map_rel_iff.mpr (by decide)) (by simp [hi0])
      · exact iff_of_true (((h1_S _ (e1.symm _).2 1).mpr (.inl rfl)).symm) (by simp [hi0])
      · exact iff_of_true ((h0_S _ (e0.symm _).2 0).mpr (.inl rfl)) (by simp [hi0])
      · exact iff_of_true ((h0_S _ (e0.symm _).2 2).mpr (.inr rfl)) (by simp [hi0])
      · exact iff_of_true (h01 _ (e0.symm _).2 _ (e1.symm _).2) (by simp [hi0])
  have hA4 : ∀ i, H.Adj (inv (.inl i)) (f 4) ↔ i.1 = 0 := fun i ↦ by
    dsimp [inv]; split_ifs with hi0 hi1
    · exact iff_of_true (f.map_rel_iff.mpr (by decide)) hi0
    · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) hi0
    · exact iff_of_false (fun h ↦ absurd ((h0_S _ (e0.symm _).2 4).mp h) (by decide)) hi0
  have hB4 : ∀ j, H.Adj (inv (.inr (.inl j))) (f 4) ↔ j.1 = 0 := fun j ↦ by
    dsimp [inv]; split_ifs with hj0 hj1
    · exact iff_of_true (f.map_rel_iff.mpr (by decide)) hj0
    · exact iff_of_false (fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)) hj0
    · exact iff_of_false (fun h ↦ absurd ((h1_S _ (e1.symm _).2 4).mp h) (by decide)) hj0
  refine RelIso.symm ⟨eqv, fun {x y} ↦ ?_⟩
  change H.Adj (inv x) (inv y) ↔ (SimpleGraph.subdividedCompleteBipartite _ _).Adj x y
  rcases x with i | j | ⟨⟩ <;> rcases y with i' | j' | ⟨⟩
  · simp only [SimpleGraph.subdividedCompleteBipartite_adj_inl_inl, iff_false]
    dsimp [inv]; split_ifs with h0 h0' h1' h1 h0' h1' h0' h1'
    · exact H.loopless.irrefl _
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact fun h ↦ absurd ((h0_S _ (e0.symm _).2 3).mp h.symm) (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact H.loopless.irrefl _
    · exact fun h ↦ absurd ((h0_S _ (e0.symm _).2 1).mp h.symm) (by decide)
    · exact fun h ↦ absurd ((h0_S _ (e0.symm _).2 3).mp h) (by decide)
    · exact fun h ↦ absurd ((h0_S _ (e0.symm _).2 1).mp h) (by decide)
    · exact h00 _ (e0.symm _).2 _ (e0.symm _).2
  · rw [SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inl]; exact hAB i j'
  · rw [SimpleGraph.subdividedCompleteBipartite_adj_inl_inr_inr]; exact hA4 i
  · rw [H.adj_comm, SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inl]; exact hAB i' j
  · simp only [SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inl, iff_false]
    dsimp [inv]; split_ifs with h0 h0' h1' h1 h0' h1' h0' h1'
    · exact H.loopless.irrefl _
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact fun h ↦ absurd ((h1_S _ (e1.symm _).2 0).mp h.symm) (by decide)
    · exact fun h ↦ absurd (f.map_rel_iff.mp h) (by decide)
    · exact H.loopless.irrefl _
    · exact fun h ↦ absurd ((h1_S _ (e1.symm _).2 2).mp h.symm) (by decide)
    · exact fun h ↦ absurd ((h1_S _ (e1.symm _).2 0).mp h) (by decide)
    · exact fun h ↦ absurd ((h1_S _ (e1.symm _).2 2).mp h) (by decide)
    · exact h11 _ (e1.symm _).2 _ (e1.symm _).2
  · rw [SimpleGraph.subdividedCompleteBipartite_adj_inr_inl_inr_inr]; exact hB4 j
  · rw [H.adj_comm, SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inl]; exact hA4 i'
  · rw [H.adj_comm, SimpleGraph.subdividedCompleteBipartite_adj_inr_inr_inr_inl]; exact hB4 j'
  · simp

/-- Edge count via the handshaking lemma on a disjoint partition `U ∪ B ∪ P` (`U = im(u)` of size
`4`, `u 0, u 1` of degree `B.card + 1`, `u 2, u 3` of degree `2`). -/
theorem card_edgeFinset_of_blowup_pendant {V : Type*} [Fintype V]
    {H : SimpleGraph V} [DecidableRel H.Adj] (u : Fin 4 → V) (hu : Function.Injective u)
    {B P : Finset V} (hdis_uB : ∀ a, u a ∉ B) (hdis_uP : ∀ a, u a ∉ P) (hdis_BP : Disjoint B P)
    (hcov : ∀ w : V, (∃ a : Fin 4, u a = w) ∨ w ∈ B ∨ w ∈ P)
    (hU : ∀ a, H.degree (u a) = if a = 0 ∨ a = 1 then B.card + 1 else 2)
    (hB_sum : ∑ b ∈ B, H.degree b = 2 * B.card + ∑ p ∈ P, H.degree p) :
    H.edgeFinset.card = 2 * B.card + 3 + ∑ p ∈ P, H.degree p := by
  classical
  let U : Finset V := Finset.univ.image u
  have hdis_UB : Disjoint U B := Finset.disjoint_left.mpr fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; exact hdis_uB a
  have hdis_UP : Disjoint U P := Finset.disjoint_left.mpr fun w hw ↦ by
    rcases Finset.mem_image.mp hw with ⟨a, _, rfl⟩; exact hdis_uP a
  have huniv : (Finset.univ : Finset V) = U ∪ (B ∪ P) := by
    ext w; simp only [Finset.mem_univ, Finset.mem_union, true_iff, U, Finset.mem_image]
    rcases hcov w with ⟨a, rfl⟩ | h | h
    · exact .inl ⟨a, trivial, rfl⟩
    · exact .inr (.inl h)
    · exact .inr (.inr h)
  have h2m := H.sum_degrees_eq_twice_card_edges
  rw [huniv, Finset.sum_union (Finset.disjoint_union_right.mpr ⟨hdis_UB, hdis_UP⟩),
    Finset.sum_union hdis_BP, Finset.sum_image (fun a _ b _ h ↦ hu h)] at h2m
  have hU_sum : ∑ a : Fin 4, H.degree (u a) = 2 * B.card + 6 := by
    simp only [hU, Fin.sum_univ_four, Fin.isValue, Fin.reduceEq, or_self, or_true, true_or,
      ↓reduceIte]
    omega
  omega

end Papers.arxiv_2304_00716
