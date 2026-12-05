module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lixiang Chen, Edwin R. van Dam, Changjiang
   Bu, "Spectra of power hypergraphs and signed graphs via parity-closed walks",
   arXiv:2302.10496 (v1), https://arxiv.org/abs/2302.10496v1, DOI:
   https://doi.org/10.1016/j.jcta.2024.105909. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SkewSpectrum.MatchingSachs
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Papers.arxiv_2302_10496.Defs
public import Papers.arxiv_2302_10496.PowerDefs
public import Papers.arxiv_2302_10496.WalkDefs

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Signed-Graph Characteristic Polynomials, Spectral Radius, and Parity-Closed Walks

This module proves the signed-graph spectral results and parity-closed walk identities used
throughout `arXiv:2302.10496` under standard Lean axioms:

1. **Godsil–Gutman theorem**: `matchingPoly_eq_avg_signedCharpoly`, expressing the matching
   polynomial of `G` as the arithmetic mean of `signedCharpoly ℝ G π` over all signings `π`.
2. **Spectral radius and switching classes of signed graphs**: Stanić's balanced spanning
   subgraph bound (`exists_balanced_spanning_subgraph_maxEigenvalue_le`), bipartiteness and
   acyclicity characterizations (`isSwitchingEquiv_posSign_negSign_iff_isBipartite`,
   `isBalancedSign_of_isAcyclic`), the extremal spectral radius characterization for connected
   graphs (`signedSpectralRadius_le_adjSpectralRadius`,
   `signedSpectralRadius_eq_adjSpectralRadius_iff`,
   `isRoot_signedCharpoly_adjSpectralRadius_iff`,
   `isRoot_signedCharpoly_neg_adjSpectralRadius_iff`), switching-orbit cardinalities
   (`card_balancedSign_of_connected`, `card_antiBalancedSign_of_connected`), and simplicity of
   `±G.adjSpectralRadius` (`rootMultiplicity_signedCharpoly_adjSpectralRadius_of_connected`,
   `rootMultiplicity_signedCharpoly_adjSpectralRadius`,
   `rootMultiplicity_signedCharpoly_neg_adjSpectralRadius`).
3. **Parity-closed walks and signed spectral moments**:
   `parityClosedWalkCount_eq_avg_signedSpectralMoment`.
4. **Motif formula for power spectral moments**: `powerMomentFormula` and its specialization
   `powerMomentFormula_two` at `k = 2`.
-/

@[expose] public section

namespace Papers.arxiv_2302_10496

open scoped Finset Matrix Polynomial

/-! ### 1. Godsil–Gutman Theorem -/

/-- A permutation `σ` is a matching involution of `G` if every moved vertex `u` is adjacent to
`σ u` and satisfies `σ (σ u) = u`. -/
private def IsMatchingPerm {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (σ : Equiv.Perm V) : Prop :=
  ∀ u ∈ σ.support, G.Adj (σ u) u ∧ σ (σ u) = u

/-- The unordered edge set associated with a permutation `σ`, obtained by mapping each moved
vertex `u` to the unordered pair `s(u, σ u)`. -/
private def matchingOfPerm {V : Type*} [Fintype V] [DecidableEq V] (σ : Equiv.Perm V) :
    Finset (Sym2 V) :=
  σ.support.image fun v ↦ s(v, σ v)

/-- Transposition exchanging the two endpoints of an unordered pair `e : Sym2 V`. -/
private def swapEdge {V : Type*} [DecidableEq V] (e : Sym2 V) : Equiv.Perm V :=
  Sym2.lift ⟨Equiv.swap, fun _ _ ↦ Equiv.swap_comm _ _⟩ e

private theorem swapEdge_mk {V : Type*} [DecidableEq V] (u v : V) :
    swapEdge s(u, v) = Equiv.swap u v := rfl

private theorem isKMatching_matchingOfPerm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {σ : Equiv.Perm V} (hσ : IsMatchingPerm G σ) :
    G.IsKMatching #σ.support (matchingOfPerm σ) := by
  refine ⟨?_, ?_, ?_⟩
  · intro e he
    rcases Finset.mem_image.mp he with ⟨v, hv, rfl⟩
    exact G.mem_edgeSet.mpr (hσ v hv).1.symm
  · intro e₁ he₁ e₂ he₂ hne
    rcases Finset.mem_image.mp he₁ with ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp he₂ with ⟨v, hv, rfl⟩
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Sym2.mem_toFinset] at hx₁ hx₂
    have hxu : s(x, σ x) = s(u, σ u) := by
      rcases Sym2.mem_iff.mp hx₁ with rfl | rfl
      · rfl
      · rw [(hσ u hu).2, Sym2.eq_swap]
    have hxv : s(x, σ x) = s(v, σ v) := by
      rcases Sym2.mem_iff.mp hx₂ with rfl | rfl
      · rfl
      · rw [(hσ v hv).2, Sym2.eq_swap]
    exact hne (hxu.symm.trans hxv)
  · congr 1
    ext x
    simp only [Finset.mem_biUnion, matchingOfPerm, Finset.mem_image, Sym2.mem_toFinset]
    constructor
    · rintro ⟨_, ⟨u, hu, rfl⟩, hx⟩
      rcases Sym2.mem_iff.mp hx with rfl | rfl
      · exact hu
      · exact Equiv.Perm.mem_support.mpr fun h ↦
          (Equiv.Perm.mem_support.mp hu) (h.symm.trans (hσ u hu).2)
    · intro hx
      exact ⟨s(x, σ x), ⟨x, hx, rfl⟩, Sym2.mem_mk_left x (σ x)⟩

private theorem sign_eq_neg_one_pow_card_matchingOfPerm {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} :
    ∀ n : ℕ, ∀ σ : Equiv.Perm V, #σ.support = n → IsMatchingPerm G σ →
      Equiv.Perm.sign σ = (-1 : ℤˣ) ^ #(matchingOfPerm σ) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro σ hcard hσ
    by_cases hempty : σ.support = ∅
    · have hσ1 : σ = 1 := Equiv.Perm.support_eq_empty_iff.mp hempty
      subst hσ1
      simp [matchingOfPerm]
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
      set v : V := σ u
      have huv : u ≠ v := (Equiv.Perm.mem_support.mp hu).symm
      have hv : v ∈ σ.support :=
        Equiv.Perm.mem_support.mpr fun h ↦ huv ((hσ u hu).2.symm.trans h)
      set τ : Equiv.Perm V := Equiv.swap u v * σ
      have hτ_u : τ u = u := by simp [τ, v]
      have hτ_v : τ v = v := by simp [τ, v, (hσ u hu).2]
      have hτ_other : ∀ x : V, x ≠ u → x ≠ v → τ x = σ x := by
        intro x hxu hxv
        have hσxu : σ x ≠ u := fun h ↦
          hxv (σ.injective (h.trans (hσ u hu).2.symm))
        have hσxv : σ x ≠ v := fun h ↦ hxu (σ.injective h)
        change Equiv.swap u v (σ x) = σ x
        exact Equiv.swap_apply_of_ne_of_ne hσxu hσxv
      have hτ_supp : τ.support = (σ.support.erase u).erase v := by
        ext x
        simp only [Equiv.Perm.mem_support, Finset.mem_erase]
        by_cases hxu : x = u
        · subst hxu; simp [hτ_u]
        · by_cases hxv : x = v
          · subst hxv; simp [hτ_v]
          · simp [hxu, hxv, hτ_other x hxu hxv]
      have hτ_match : IsMatchingPerm G τ := by
        intro x hx
        rw [hτ_supp, Finset.mem_erase, Finset.mem_erase] at hx
        rcases hx with ⟨hxv, hxu, hxσ⟩
        have hσxu : σ x ≠ u := fun h ↦ hxv (by rw [← (hσ x hxσ).2, h])
        have hσxv : σ x ≠ v := fun h ↦ hxu (σ.injective h)
        rw [hτ_other x hxu hxv, hτ_other (σ x) hσxu hσxv]
        exact hσ x hxσ
      have hτ_lt : #τ.support < n := by
        rw [← hcard, hτ_supp]
        have hv_mem : v ∈ σ.support.erase u := Finset.mem_erase.mpr ⟨huv.symm, hv⟩
        calc
          #((σ.support.erase u).erase v) < #(σ.support.erase u) :=
            Finset.card_erase_lt_of_mem hv_mem
          _ < #σ.support := Finset.card_erase_lt_of_mem hu
      have hMτ : matchingOfPerm τ = (matchingOfPerm σ).erase s(u, v) := by
        ext e
        simp only [matchingOfPerm, Finset.mem_image, Finset.mem_erase]
        constructor
        · rintro ⟨x, hx, rfl⟩
          rw [hτ_supp, Finset.mem_erase, Finset.mem_erase] at hx
          rcases hx with ⟨hxv, hxu, hxσ⟩
          rw [hτ_other x hxu hxv]
          refine ⟨?_, ⟨x, hxσ, rfl⟩⟩
          intro heq
          rcases Sym2.eq_iff.mp heq with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact hxu rfl
          · exact hxv rfl
        · rintro ⟨hne, ⟨x, hxσ, rfl⟩⟩
          have hxu : x ≠ u := fun h ↦ hne (by subst h; rfl)
          have hxv : x ≠ v := fun h ↦ hne (by subst h; rw [(hσ u hu).2, Sym2.eq_swap])
          refine ⟨x, ?_, by rw [hτ_other x hxu hxv]⟩
          rw [hτ_supp, Finset.mem_erase, Finset.mem_erase]
          exact ⟨hxv, hxu, hxσ⟩
      have huv_mem : s(u, v) ∈ matchingOfPerm σ := Finset.mem_image.mpr ⟨u, hu, rfl⟩
      have hcardM : #(matchingOfPerm σ) = #(matchingOfPerm τ) + 1 := by
        rw [hMτ, Finset.card_erase_add_one huv_mem]
      have hσ_eq : σ = Equiv.swap u v * τ := by simp [τ, ← mul_assoc]
      rw [hcardM, pow_succ', ← ih #τ.support hτ_lt τ rfl hτ_match, ← Equiv.Perm.sign_swap huv,
        ← map_mul, ← hσ_eq]

private theorem matchingOfPerm_injOn {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {σ₁ σ₂ : Equiv.Perm V} (h₁ : IsMatchingPerm G σ₁) (h₂ : IsMatchingPerm G σ₂)
    (heq : matchingOfPerm σ₁ = matchingOfPerm σ₂) : σ₁ = σ₂ := by
  ext u
  have hsupp : σ₁.support = σ₂.support := by
    have hb₁ : (matchingOfPerm σ₁).biUnion Sym2.toFinset = σ₁.support := by
      ext x
      simp only [Finset.mem_biUnion, matchingOfPerm, Finset.mem_image, Sym2.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hy
        · exact Equiv.Perm.mem_support.mpr fun h ↦
            (Equiv.Perm.mem_support.mp hy) (h.symm.trans (h₁ y hy).2)
      · intro hx; exact ⟨s(x, σ₁ x), ⟨x, hx, rfl⟩, Sym2.mem_mk_left x (σ₁ x)⟩
    have hb₂ : (matchingOfPerm σ₂).biUnion Sym2.toFinset = σ₂.support := by
      ext x
      simp only [Finset.mem_biUnion, matchingOfPerm, Finset.mem_image, Sym2.mem_toFinset]
      constructor
      · rintro ⟨_, ⟨y, hy, rfl⟩, hx⟩
        rcases Sym2.mem_iff.mp hx with rfl | rfl
        · exact hy
        · exact Equiv.Perm.mem_support.mpr fun h ↦
            (Equiv.Perm.mem_support.mp hy) (h.symm.trans (h₂ y hy).2)
      · intro hx; exact ⟨s(x, σ₂ x), ⟨x, hx, rfl⟩, Sym2.mem_mk_left x (σ₂ x)⟩
    rw [← hb₁, ← hb₂, heq]
  by_cases hu : u ∈ σ₁.support
  · have hmem : s(u, σ₁ u) ∈ matchingOfPerm σ₂ := heq ▸ Finset.mem_image.mpr ⟨u, hu, rfl⟩
    rcases Finset.mem_image.mp hmem with ⟨v, hv, hpair⟩
    rcases Sym2.eq_iff.mp hpair with ⟨hvu, h⟩ | ⟨hvu, h⟩
    · rw [← h, hvu]
    · calc
        σ₁ u = v := hvu.symm
        _ = σ₂ (σ₂ v) := (h₂ v hv).2.symm
        _ = σ₂ u := congrArg σ₂ h
  · have hu₂ : u ∉ σ₂.support := hsupp ▸ hu
    rw [Equiv.Perm.notMem_support.mp hu, Equiv.Perm.notMem_support.mp hu₂]

private theorem exists_matchingPerm_of_isKMatching {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {k : ℕ} {M : Finset (Sym2 V)} (hM : G.IsKMatching k M) :
    ∃ σ : Equiv.Perm V, IsMatchingPerm G σ ∧ #σ.support = k ∧ matchingOfPerm σ = M := by
  have haux : ∀ S : Finset (Sym2 V),
      (∀ e ∈ S, e ∈ G.edgeSet) →
      (∀ ⦃e₁⦄, e₁ ∈ S → ∀ ⦃e₂⦄, e₂ ∈ S → e₁ ≠ e₂ → Disjoint e₁.toFinset e₂.toFinset) →
      ∃ σ : Equiv.Perm V, IsMatchingPerm G σ ∧ σ.support = S.biUnion Sym2.toFinset ∧
        matchingOfPerm σ = S := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _ _
      exact ⟨1, fun u hu ↦ by simp at hu, by simp, by simp [matchingOfPerm]⟩
    | @insert e S heS ih =>
      intro hedges hdisj
      obtain ⟨σ', hσ', hsupp', hM'⟩ := ih (fun x hx ↦ hedges x (Finset.mem_insert_of_mem hx))
        (fun _ hx₁ _ hx₂ hne ↦
          hdisj (Finset.mem_insert_of_mem hx₁) (Finset.mem_insert_of_mem hx₂) hne)
      induction e using Sym2.ind with
      | _ a b =>
        have hab_adj : G.Adj a b := G.mem_edgeSet.mp (hedges s(a, b) (Finset.mem_insert_self _ _))
        have hab : a ≠ b := G.ne_of_adj hab_adj
        have hdisj_ab : Disjoint s(a, b).toFinset σ'.support := by
          rw [hsupp', Finset.disjoint_biUnion_right]
          intro e' he'
          exact hdisj (Finset.mem_insert_self _ _) (Finset.mem_insert_of_mem he')
            (fun h ↦ heS (h ▸ he'))
        have ha_not : a ∉ σ'.support :=
          Finset.disjoint_left.mp hdisj_ab (Sym2.mem_toFinset.mpr (Sym2.mem_mk_left a b))
        have hb_not : b ∉ σ'.support :=
          Finset.disjoint_left.mp hdisj_ab (Sym2.mem_toFinset.mpr (Sym2.mem_mk_right a b))
        set σ : Equiv.Perm V := Equiv.swap a b * σ'
        have hσ_a : σ a = b := by simp [σ, Equiv.Perm.notMem_support.mp ha_not]
        have hσ_b : σ b = a := by simp [σ, Equiv.Perm.notMem_support.mp hb_not]
        have hσ_other : ∀ x : V, x ≠ a → x ≠ b → σ x = σ' x := by
          intro x hxa hxb
          by_cases hx : x ∈ σ'.support
          · have hσ'x : σ' x ∈ σ'.support :=
              Equiv.Perm.mem_support.mpr fun h ↦
                (Equiv.Perm.mem_support.mp hx) (h.symm.trans (hσ' x hx).2)
            have h1 : σ' x ≠ a := fun h ↦ ha_not (h ▸ hσ'x)
            have h2 : σ' x ≠ b := fun h ↦ hb_not (h ▸ hσ'x)
            exact Equiv.swap_apply_of_ne_of_ne h1 h2
          · simp [σ, Equiv.Perm.notMem_support.mp hx, Equiv.swap_apply_of_ne_of_ne hxa hxb]
        have hsupp : σ.support = (insert s(a, b) S).biUnion Sym2.toFinset := by
          rw [Finset.biUnion_insert, ← hsupp']
          ext x
          simp only [Equiv.Perm.mem_support, Finset.mem_union, Sym2.mem_toFinset, Sym2.mem_iff]
          by_cases hxa : x = a
          · subst hxa; simp [hσ_a, hab.symm]
          · by_cases hxb : x = b
            · subst hxb; simp [hσ_b, hab]
            · simp [hxa, hxb, hσ_other x hxa hxb]
        have hmatch : IsMatchingPerm G σ := by
          intro x hx
          by_cases hxa : x = a
          · subst hxa; exact ⟨by rw [hσ_a]; exact hab_adj.symm, by rw [hσ_a, hσ_b]⟩
          · by_cases hxb : x = b
            · subst hxb; exact ⟨by rw [hσ_b]; exact hab_adj, by rw [hσ_b, hσ_a]⟩
            · have hx' : x ∈ σ'.support := by
                rw [Equiv.Perm.mem_support, hσ_other x hxa hxb] at hx
                exact Equiv.Perm.mem_support.mpr hx
              have hσ'x : σ' x ∈ σ'.support :=
                Equiv.Perm.mem_support.mpr fun h ↦
                  (Equiv.Perm.mem_support.mp hx') (h.symm.trans (hσ' x hx').2)
              have h1 : σ' x ≠ a := fun h ↦ ha_not (h ▸ hσ'x)
              have h2 : σ' x ≠ b := fun h ↦ hb_not (h ▸ hσ'x)
              rw [hσ_other x hxa hxb, hσ_other (σ' x) h1 h2]
              exact hσ' x hx'
        have hMσ : matchingOfPerm σ = insert s(a, b) S := by
          rw [← hM']
          ext e'
          simp only [matchingOfPerm, Finset.mem_image, Finset.mem_insert]
          constructor
          · rintro ⟨x, hx, rfl⟩
            by_cases hxa : x = a
            · subst hxa; exact Or.inl (by rw [hσ_a])
            · by_cases hxb : x = b
              · subst hxb; exact Or.inl (by rw [hσ_b, Sym2.eq_swap])
              · refine Or.inr ⟨x, ?_, by rw [hσ_other x hxa hxb]⟩
                rw [Equiv.Perm.mem_support, hσ_other x hxa hxb] at hx
                exact Equiv.Perm.mem_support.mpr hx
          · rintro (rfl | ⟨x, hx', rfl⟩)
            · exact ⟨a, Equiv.Perm.mem_support.mpr (by rw [hσ_a]; exact hab.symm), by rw [hσ_a]⟩
            · have hxa : x ≠ a := fun h ↦ ha_not (h ▸ hx')
              have hxb : x ≠ b := fun h ↦ hb_not (h ▸ hx')
              refine ⟨x, ?_, by rw [hσ_other x hxa hxb]⟩
              rw [Equiv.Perm.mem_support, hσ_other x hxa hxb]
              exact Equiv.Perm.mem_support.mp hx'
        exact ⟨σ, hmatch, hsupp, hMσ⟩
  obtain ⟨σ, hσ, hsupp, hMσ⟩ := haux M hM.1 hM.2.1
  exact ⟨σ, hσ, hsupp ▸ hM.2.2, hMσ⟩

private theorem sum_edgeSign_prod_signedAdjMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (σ : Equiv.Perm V)
    [Decidable (IsMatchingPerm G σ)] :
    (∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) =
      if IsMatchingPerm G σ then (2 : ℝ) ^ #G.edgeFinset else 0 := by
  classical
  by_cases hmatch : IsMatchingPerm G σ
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hmatch h]
    have hprod : ∀ π : EdgeSign G,
        ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v = 1 := by
      intro π
      rw [← Finset.prod_fiberwise_of_maps_to (g := fun v ↦ s(v, σ v))
        (t := matchingOfPerm σ) (fun v hv ↦ Finset.mem_image.mpr ⟨v, hv, rfl⟩)]
      refine Finset.prod_eq_one fun e he ↦ ?_
      rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
      have huv : u ≠ σ u := (Equiv.Perm.mem_support.mp hu).symm
      have hv : σ u ∈ σ.support :=
        Equiv.Perm.mem_support.mpr fun h ↦ huv ((hmatch u hu).2.symm.trans h)
      have hfib : (σ.support.filter fun v ↦ s(v, σ v) = s(u, σ u)) = {u, σ u} := by
        ext x
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨_, hx⟩
          rcases Sym2.eq_iff.mp hx with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl)
          · exact ⟨hu, rfl⟩
          · exact ⟨hv, by rw [(hmatch u hu).2, Sym2.eq_swap]⟩
      rw [hfib, Finset.prod_pair huv,
        signedAdjMatrix_apply_of_adj ℝ G π (hmatch u hu).1,
        signedAdjMatrix_apply_of_adj ℝ G π (hmatch (σ u) hv).1]
      have he1 : (⟨s(σ u, u), G.mem_edgeSet.mpr (hmatch u hu).1⟩ : G.edgeSet) =
          ⟨s(σ (σ u), σ u), G.mem_edgeSet.mpr (hmatch (σ u) hv).1⟩ := by
        apply Subtype.ext
        change s(σ u, u) = s(σ (σ u), σ u)
        rw [(hmatch u hu).2, Sym2.eq_swap]
      rw [he1, units_int_cast_mul_self]
    simp only [hprod, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
      fintypeCard_edgeSign G]
    push_cast
    rfl
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hmatch]
    by_cases hadj : ∀ u ∈ σ.support, G.Adj (σ u) u
    · have hex : ∃ u ∈ σ.support, σ (σ u) ≠ u := by
        by_contra h
        push Not at h
        exact hmatch fun u hu ↦ ⟨hadj u hu, h u hu⟩
      rcases hex with ⟨u, hu, hne2⟩
      set e₀ : G.edgeSet := ⟨s(σ u, u), G.mem_edgeSet.mpr (hadj u hu)⟩
      set flip : EdgeSign G ≃ EdgeSign G :=
        { toFun := fun π e ↦ if e = e₀ then -π e else π e
          invFun := fun π e ↦ if e = e₀ then -π e else π e
          left_inv := fun π ↦ by ext e; by_cases h : e = e₀ <;> simp [h]
          right_inv := fun π ↦ by ext e; by_cases h : e = e₀ <;> simp [h] }
      have hflip : ∀ π : EdgeSign G,
          ∏ v ∈ σ.support, signedAdjMatrix ℝ G (flip π) (σ v) v =
            -(∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) := by
        intro π
        rw [← Finset.mul_prod_erase _ _ hu, ← Finset.mul_prod_erase _ _ hu]
        have hu_eq : signedAdjMatrix ℝ G (flip π) (σ u) u = -signedAdjMatrix ℝ G π (σ u) u := by
          rw [signedAdjMatrix_apply_of_adj ℝ G (flip π) (hadj u hu),
            signedAdjMatrix_apply_of_adj ℝ G π (hadj u hu)]
          change (((if e₀ = e₀ then -π e₀ else π e₀ : ℤˣ) : ℤ) : ℝ) = -(((π e₀ : ℤ) : ℝ))
          simp
        have hrest : ∏ v ∈ σ.support.erase u, signedAdjMatrix ℝ G (flip π) (σ v) v =
            ∏ v ∈ σ.support.erase u, signedAdjMatrix ℝ G π (σ v) v := by
          refine Finset.prod_congr rfl fun v hv ↦ ?_
          have hvu : v ≠ u := (Finset.mem_erase.mp hv).1
          have hv' : v ∈ σ.support := (Finset.mem_erase.mp hv).2
          rw [signedAdjMatrix_apply_of_adj ℝ G (flip π) (hadj v hv'),
            signedAdjMatrix_apply_of_adj ℝ G π (hadj v hv')]
          have hne_e : (⟨s(σ v, v), G.mem_edgeSet.mpr (hadj v hv')⟩ : G.edgeSet) ≠ e₀ := by
            intro h
            have hs : s(σ v, v) = s(σ u, u) := congrArg Subtype.val h
            rcases Sym2.eq_iff.mp hs with ⟨_, rfl⟩ | ⟨h1, rfl⟩
            · exact hvu rfl
            · exact hne2 h1
          change (((if (⟨s(σ v, v), _⟩ : G.edgeSet) = e₀ then _ else _ : ℤˣ) : ℤ) : ℝ) = _
          simp [hne_e]
        rw [hu_eq, hrest, neg_mul]
      have hsum_neg : (∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) =
          -(∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) := by
        calc
          ∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v
              = ∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G (flip π) (σ v) v :=
                  (Fintype.sum_equiv flip _ _ fun _ ↦ rfl).symm
          _ = ∑ π : EdgeSign G, -(∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) :=
                  Finset.sum_congr rfl fun π _ ↦ hflip π
          _ = -(∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) :=
                  Finset.sum_neg_distrib _
      linarith
    · push Not at hadj
      rcases hadj with ⟨u, hu, hnotadj⟩
      refine Finset.sum_eq_zero fun π _ ↦ ?_
      exact Finset.prod_eq_zero hu (signedAdjMatrix_apply_of_not_adj ℝ G π hnotadj)

private theorem signedCharpoly_eq_sum_perm {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (π : EdgeSign G) :
    signedCharpoly ℝ G π =
      ∑ σ : Equiv.Perm V,
        Polynomial.monomial (Fintype.card V - #σ.support)
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ #σ.support *
            ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) := by
  rw [signedCharpoly_def, Matrix.charpoly, Matrix.det_apply]
  refine Finset.sum_congr rfl fun σ _ ↦ ?_
  have hprod : ∏ v : V, Matrix.charmatrix (signedAdjMatrix ℝ G π) (σ v) v =
      Polynomial.C ((-1 : ℝ) ^ #σ.support * ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) *
        Polynomial.X ^ (Fintype.card V - #σ.support) := by
    rw [← Finset.prod_mul_prod_compl σ.support]
    have h1 : ∏ v ∈ σ.support, Matrix.charmatrix (signedAdjMatrix ℝ G π) (σ v) v =
        Polynomial.C ((-1 : ℝ) ^ #σ.support *
          ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) := by
      have hterm : ∀ v ∈ σ.support,
          Matrix.charmatrix (signedAdjMatrix ℝ G π) (σ v) v =
            Polynomial.C (-1 : ℝ) * Polynomial.C (signedAdjMatrix ℝ G π (σ v) v) := by
        intro v hv
        rw [Matrix.charmatrix_apply_ne _ _ _ (Equiv.Perm.mem_support.mp hv)]
        simp
      rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, Finset.prod_const, ← map_pow,
        ← map_prod, ← map_mul]
    have h2 : ∏ v ∈ σ.supportᶜ, Matrix.charmatrix (signedAdjMatrix ℝ G π) (σ v) v =
        Polynomial.X ^ (Fintype.card V - #σ.support) := by
      have hterm : ∀ v ∈ σ.supportᶜ,
          Matrix.charmatrix (signedAdjMatrix ℝ G π) (σ v) v = Polynomial.X := by
        intro v hv
        have hfix : σ v = v := Equiv.Perm.notMem_support.mp (Finset.mem_compl.mp hv)
        rw [hfix, Matrix.charmatrix_apply_eq, signedAdjMatrix_diag, map_zero, sub_zero]
      rw [Finset.prod_congr rfl hterm, Finset.prod_const, Finset.card_compl]
    rw [h1, h2]
  rw [hprod, Units.smul_def, zsmul_eq_mul, ← Polynomial.C_eq_intCast, ← mul_assoc, ← map_mul,
    ← mul_assoc, Polynomial.C_mul_X_pow_eq_monomial]

/-- Godsil–Gutman theorem: the matching polynomial of `G` equals the arithmetic mean of the
characteristic polynomials of all signed graphs with underlying graph `G`. -/
theorem matchingPoly_eq_avg_signedCharpoly {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.matchingPoly =
      ((2 : ℝ)⁻¹ ^ #G.edgeFinset) • ∑ π : EdgeSign G, signedCharpoly ℝ G π := by
  classical
  have hsum : ∑ π : EdgeSign G, signedCharpoly ℝ G π =
      ∑ σ : Equiv.Perm V,
        Polynomial.monomial (Fintype.card V - #σ.support)
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ #σ.support *
            ∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) := by
    simp_rw [signedCharpoly_eq_sum_perm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun σ _ ↦ ?_
    rw [← map_sum (Polynomial.monomial _), ← Finset.mul_sum]
  rw [hsum, Finset.smul_sum]
  have hterm : ∀ σ : Equiv.Perm V,
      ((2 : ℝ)⁻¹ ^ #G.edgeFinset) •
        Polynomial.monomial (Fintype.card V - #σ.support)
          (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ #σ.support *
            ∑ π : EdgeSign G, ∏ v ∈ σ.support, signedAdjMatrix ℝ G π (σ v) v) =
      if IsMatchingPerm G σ then
        Polynomial.monomial (Fintype.card V - #σ.support) ((-1 : ℝ) ^ (#σ.support / 2))
      else 0 := by
    intro σ
    rw [sum_edgeSign_prod_signedAdjMatrix, Polynomial.smul_monomial, smul_eq_mul]
    split_ifs with hσ
    · congr 1
      have hM := isKMatching_matchingOfPerm hσ
      have hsign := sign_eq_neg_one_pow_card_matchingOfPerm #σ.support σ rfl hσ
      have hcardM : #(matchingOfPerm σ) = #σ.support / 2 := by
        have h2 := hM.two_mul_card_eq; omega
      have hneg : (-1 : ℝ) ^ #σ.support = 1 := Even.neg_one_pow hM.even
      have hinv : (2 : ℝ)⁻¹ ^ #G.edgeFinset * (2 : ℝ) ^ #G.edgeFinset = 1 := by
        rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_pow]
      have hsignR : ((Equiv.Perm.sign σ : ℤ) : ℝ) = (-1 : ℝ) ^ (#σ.support / 2) := by
        rw [hsign, hcardM]
        simp
      calc
        (2 : ℝ)⁻¹ ^ #G.edgeFinset *
            (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ #σ.support * (2 : ℝ) ^ #G.edgeFinset)
            = ((2 : ℝ)⁻¹ ^ #G.edgeFinset * (2 : ℝ) ^ #G.edgeFinset) *
                (((Equiv.Perm.sign σ : ℤ) : ℝ) * (-1 : ℝ) ^ #σ.support) := by ring
        _ = (-1 : ℝ) ^ (#σ.support / 2) := by rw [hinv, hsignR, hneg, one_mul, mul_one]
    · simp
  simp_rw [hterm, ← Finset.sum_filter]
  rw [SimpleGraph.matchingPoly_def]
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun σ : Equiv.Perm V ↦ #σ.support)
    (t := Finset.range (Fintype.card V + 1))
    (fun σ _ ↦ Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.card_le_univ _)))]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hconst : ∀ σ ∈ (Finset.univ.filter fun σ : Equiv.Perm V ↦ IsMatchingPerm G σ).filter
      (fun σ ↦ #σ.support = k),
      Polynomial.monomial (Fintype.card V - #σ.support) ((-1 : ℝ) ^ (#σ.support / 2)) =
        Polynomial.monomial (Fintype.card V - k) ((-1 : ℝ) ^ (k / 2)) := by
    intro σ hσ
    rw [(Finset.mem_filter.mp hσ).2]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul,
    ← Polynomial.C_eq_natCast, Polynomial.C_mul_monomial, mul_comm, SimpleGraph.matchingCount_def]
  congr 2
  exact_mod_cast (Finset.card_bij (fun σ _ ↦ matchingOfPerm σ)
    (fun σ hσ ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
      rw [SimpleGraph.mem_kMatchings_iff, ← hσ.2]
      exact isKMatching_matchingOfPerm hσ.1)
    (fun σ₁ hσ₁ σ₂ hσ₂ heq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ₁ hσ₂
      exact matchingOfPerm_injOn hσ₁.1 hσ₂.1 heq)
    (fun M hM ↦ by
      obtain ⟨σ, hσ, hcard, hMσ⟩ :=
        exists_matchingPerm_of_isKMatching (SimpleGraph.mem_kMatchings_iff.mp hM)
      exact ⟨σ, by simp [hσ, hcard], hMσ⟩)).symm

/-! ### 2. Spectral Radius, Switching Classes, and Multiplicity of `±ρ(G)` -/

/-- Stanić's balanced spanning subgraph bound: every signed graph `G_π` contains a balanced
spanning subgraph `H` whose adjacency spectral radius is at least the largest eigenvalue of
`G_π`. -/
theorem exists_balanced_spanning_subgraph_maxEigenvalue_le {V : Type*} [Fintype V]
    [Nonempty V] (G : SimpleGraph V) (π : EdgeSign G) :
    ∃ (H : SimpleGraph V) (hHG : H ≤ G) (_ : DecidableRel H.Adj),
      IsBalancedSign H (restrictSign hHG π) ∧
        (isSymm_signedAdjMatrix ℝ G π).maxEigenvalue ≤ H.adjSpectralRadius := by
  classical
  have hsym := isSymm_signedAdjMatrix ℝ G π
  obtain ⟨x, hxx, hx_eig⟩ := hsym.exists_unit_eigenvector_maxEigenvalue
  set s : V → ℤˣ := fun v ↦ if 0 ≤ x v then 1 else -1
  set π' : EdgeSign G := switchSign s π
  set y : V → ℝ := fun v ↦ |x v|
  have hsy : ∀ v : V, ((s v : ℤ) : ℝ) * y v = x v := by
    intro v
    dsimp only [s, y]
    split_ifs with h
    · simp [abs_of_nonneg h]
    · simp [abs_of_neg (lt_of_not_ge h)]
  have hyy : y ⬝ᵥ y = 1 := by
    calc
      y ⬝ᵥ y = ∑ v : V, |x v| * |x v| := rfl
      _ = ∑ v : V, x v * x v := Finset.sum_congr rfl fun v _ ↦ by
            rw [← sq, sq_abs, sq]
      _ = x ⬝ᵥ x := rfl
      _ = 1 := hxx
  have hy_ne : y ≠ 0 := by
    intro h0
    rw [h0, dotProduct_zero] at hyy
    norm_num at hyy
  let H : SimpleGraph V :=
    { Adj := fun u v ↦ ∃ h : G.Adj u v, π' ⟨s(u, v), G.mem_edgeSet.mpr h⟩ = 1
      symm := ⟨fun u v ⟨h, hp⟩ ↦ ⟨h.symm, by
        have he : (⟨s(v, u), G.mem_edgeSet.mpr h.symm⟩ : G.edgeSet) =
            ⟨s(u, v), G.mem_edgeSet.mpr h⟩ := Subtype.ext Sym2.eq_swap
        rw [he, hp]⟩⟩
      loopless := ⟨fun v ⟨h, _⟩ ↦ G.loopless.irrefl v h⟩ }
  have hHG : H ≤ G := fun _ _ h ↦ h.1
  let dH : DecidableRel H.Adj := Classical.decRel H.Adj
  have hbal : IsBalancedSign H (restrictSign hHG π) := by
    rw [isBalancedSign_iff]
    refine ⟨s, ?_⟩
    funext ⟨e, he⟩
    have h1 : restrictSign hHG π' ⟨e, he⟩ = 1 := by
      rw [restrictSign_apply]
      induction e using Sym2.ind with
      | _ u v =>
        rcases H.mem_edgeSet.mp he with ⟨huv, hp⟩
        exact hp
    calc
      restrictSign hHG π ⟨e, he⟩
          = restrictSign hHG (switchSign s π') ⟨e, he⟩ := by rw [switchSign_self]
      _ = switchSign s (restrictSign hHG π') ⟨e, he⟩ := by rw [restrictSign_switchSign]
      _ = switchSign s (posSign H) ⟨e, he⟩ := by
            rw [switchSign_apply, switchSign_apply, h1, posSign_apply]
  have hquad : y ⬝ᵥ (signedAdjMatrix ℝ G π' *ᵥ y) = hsym.maxEigenvalue * (y ⬝ᵥ y) := by
    set D : Matrix V V ℝ := Matrix.diagonal (fun v ↦ ((s v : ℤ) : ℝ))
    have hDy : D *ᵥ y = x := by
      ext v
      simp [D, Matrix.mulVec_diagonal, hsy v]
    have hytD : y ᵥ* D = x := by
      ext v
      simp only [D, Matrix.vecMul_diagonal]
      rw [mul_comm, hsy v]
    rw [signedAdjMatrix_switchSign ℝ G s π]
    change y ⬝ᵥ ((D * signedAdjMatrix ℝ G π * D) *ᵥ y) = hsym.maxEigenvalue * (y ⬝ᵥ y)
    rw [Matrix.mul_assoc, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hDy,
      Matrix.dotProduct_mulVec, hytD, hx_eig, dotProduct_smul, smul_eq_mul, hxx, hyy]
  have hle_mat : ∀ u v : V, signedAdjMatrix ℝ G π' u v ≤ H.adjMatrix ℝ u v := by
    intro u v
    by_cases huv : G.Adj u v
    · rw [signedAdjMatrix_apply_of_adj ℝ G π' huv]
      rcases Int.units_eq_one_or (π' ⟨s(u, v), G.mem_edgeSet.mpr huv⟩) with hp | hp
      · have hHuv : H.Adj u v := ⟨huv, hp⟩
        simp [hp, hHuv]
      · simp only [hp, Units.val_neg, Units.val_one, Int.cast_neg, Int.cast_one]
        by_cases hHuv : H.Adj u v <;> simp [hHuv]
    · have hnotH : ¬ H.Adj u v := fun h ↦ huv (hHG h)
      rw [signedAdjMatrix_apply_of_not_adj ℝ G π' huv]
      simp [hnotH]
  have hle_quad : hsym.maxEigenvalue * (y ⬝ᵥ y) ≤ y ⬝ᵥ (H.adjMatrix ℝ *ᵥ y) := by
    rw [← hquad]
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ ?_
    have hnn : 0 ≤ y u * y v := mul_nonneg (abs_nonneg _) (abs_nonneg _)
    calc
      y u * (signedAdjMatrix ℝ G π' u v * y v)
          = (y u * y v) * signedAdjMatrix ℝ G π' u v := by ring
      _ ≤ (y u * y v) * H.adjMatrix ℝ u v :=
            mul_le_mul_of_nonneg_left (hle_mat u v) hnn
      _ = y u * (H.adjMatrix ℝ u v * y v) := by ring
  exact ⟨H, hHG, dH, hbal, SimpleGraph.le_adjSpectralRadius_of_dotProduct_mulVec hy_ne hle_quad⟩

/-- The all-positive and all-negative signings of `G` are switching equivalent if and only if
`G` is bipartite. -/
theorem isSwitchingEquiv_posSign_negSign_iff_isBipartite {V : Type*} (G : SimpleGraph V) :
    IsSwitchingEquiv G (posSign G) (negSign G) ↔ G.IsBipartite := by
  rw [isSwitchingEquiv_iff, SimpleGraph.isBipartite_iff_exists_isBipartiteWith]
  constructor
  · rintro ⟨s, hs⟩
    refine ⟨{ v : V | s v = 1 }, { v : V | s v = -1 }, ?_, ?_⟩
    · rw [Set.disjoint_left]
      intro v h1 h2
      exact absurd (h1.symm.trans h2) (by decide)
    · intro u v huv
      have hpair := congrFun hs ⟨s(u, v), G.mem_edgeSet.mpr huv⟩
      simp only [negSign_apply, switchSign_apply, vertPairSign_mk, posSign_apply, mul_one] at hpair
      rcases Int.units_eq_one_or (s u) with hu | hu <;>
        rcases Int.units_eq_one_or (s v) with hv | hv
      · simp [hu, hv] at hpair
      · exact Or.inl ⟨hu, hv⟩
      · exact Or.inr ⟨hu, hv⟩
      · simp [hu, hv] at hpair
  · rintro ⟨A, B, hdisj, hbip⟩
    classical
    refine ⟨fun v ↦ if v ∈ A then 1 else -1, ?_⟩
    ext ⟨e, he⟩
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := G.mem_edgeSet.mp he
      simp only [negSign_apply, switchSign_apply, vertPairSign_mk, posSign_apply, mul_one]
      rcases hbip huv with ⟨huA, hvB⟩ | ⟨huB, hvA⟩
      · have hvA : v ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h hvB
        simp [huA, hvA]
      · have huA : u ∉ A := fun h ↦ Set.disjoint_left.mp hdisj h huB
        simp [huA, hvA]

/-- Product of edge signs along a walk in `G`. -/
private def walkEdgeSign {V : Type*} {G : SimpleGraph V} (π : EdgeSign G) :
    ∀ {u v : V}, G.Walk u v → ℤˣ
  | _, _, .nil => 1
  | _, _, .cons h p => π ⟨s(_, _), G.mem_edgeSet.mpr h⟩ * walkEdgeSign π p

private theorem walkEdgeSign_append {V : Type*} {G : SimpleGraph V} (π : EdgeSign G)
    {u v w : V} (p : G.Walk u v) (q : G.Walk v w) :
    walkEdgeSign π (p.append q) = walkEdgeSign π p * walkEdgeSign π q := by
  induction p with
  | nil => simp [walkEdgeSign]
  | cons h _ ih => simp [walkEdgeSign, ih, mul_assoc]

private theorem walkEdgeSign_concat {V : Type*} {G : SimpleGraph V} (π : EdgeSign G)
    {u v w : V} (p : G.Walk u v) (h : G.Adj v w) :
    walkEdgeSign π (p.concat h) = walkEdgeSign π p * π ⟨s(v, w), G.mem_edgeSet.mpr h⟩ := by
  rw [SimpleGraph.Walk.concat_eq_append, walkEdgeSign_append]
  simp [walkEdgeSign]

/-- Every signing of an acyclic simple graph is balanced. -/
theorem isBalancedSign_of_isAcyclic {V : Type*} {G : SimpleGraph V} (hG : G.IsAcyclic)
    (π : EdgeSign G) : IsBalancedSign G π := by
  classical
  let root : V → V := fun v ↦ (G.connectedComponentMk v).out
  have hreach : ∀ v : V, G.Reachable (root v) v := fun v ↦
    SimpleGraph.ConnectedComponent.exact (Quot.out_eq (G.connectedComponentMk v))
  let pathTo : ∀ v : V, G.Path (root v) v := fun v ↦ (hreach v).some.toPath
  rw [isBalancedSign_iff]
  refine ⟨fun v ↦ walkEdgeSign π (pathTo v).1, ?_⟩
  funext ⟨e, he⟩
  induction e using Sym2.ind with
  | _ u v =>
    have huv : G.Adj u v := G.mem_edgeSet.mp he
    simp only [switchSign_apply, vertPairSign_mk, posSign_apply, mul_one]
    have hcomp : G.connectedComponentMk u = G.connectedComponentMk v :=
      SimpleGraph.ConnectedComponent.sound huv.reachable
    have hroot : root u = root v := congrArg Quot.out hcomp
    set pu : G.Path (root u) u := pathTo u
    set pv : G.Path (root u) v := hroot ▸ pathTo v
    have hspv : walkEdgeSign π (pathTo v).1 = walkEdgeSign π pv.1 := by
      have haux : ∀ {a b : V} (hab : a = b) (p : G.Path b v),
          walkEdgeSign π p.1 = walkEdgeSign π (hab ▸ p).1 := by
        rintro a _ rfl p; rfl
      exact haux hroot (pathTo v)
    rw [hspv]
    by_cases hv : v ∈ pu.1.support
    · have htake : pu.1.takeUntil v hv = pv.1 :=
        congrArg Subtype.val
          ((hG.subsingleton_path _ _).elim ⟨pu.1.takeUntil v hv, pu.2.takeUntil hv⟩ pv)
      have hu_not : u ∉ pv.1.support := by
        rw [← htake]
        intro hu_mem
        have hdecomp := SimpleGraph.Walk.take_spec pu.1 hv
        have hlen : (pu.1.takeUntil v hv).length < pu.1.length := by
          have hne : v ≠ u := huv.ne.symm
          have hdrop_ne : ¬ (pu.1.dropUntil v hv).Nil := by
            have hnil_eq : ∀ {a b : V} {q : G.Walk a b}, q.Nil → a = b := by
              rintro _ _ _ ⟨⟩; rfl
            exact fun hnil ↦ hne (hnil_eq hnil)
          have hpos : 0 < (pu.1.dropUntil v hv).length :=
            SimpleGraph.Walk.not_nil_iff_lt_length.mp hdrop_ne
          have hadd := congrArg SimpleGraph.Walk.length hdecomp
          rw [SimpleGraph.Walk.length_append] at hadd
          omega
        have htake_u : (pu.1.takeUntil v hv).takeUntil u hu_mem = pu.1 :=
          congrArg Subtype.val
            ((hG.subsingleton_path _ _).elim
              ⟨(pu.1.takeUntil v hv).takeUntil u hu_mem, (pu.2.takeUntil hv).takeUntil hu_mem⟩ pu)
        have hle := SimpleGraph.Walk.length_takeUntil_le_length (pu.1.takeUntil v hv) hu_mem
        rw [htake_u] at hle
        omega
      have hcat : (pv.1.concat huv.symm).IsPath :=
        pv.2.concat hu_not huv.symm
      have heq : pu.1 = pv.1.concat huv.symm :=
        congrArg Subtype.val ((hG.subsingleton_path _ _).elim pu ⟨pv.1.concat huv.symm, hcat⟩)
      have hswap : (⟨s(v, u), G.mem_edgeSet.mpr huv.symm⟩ : G.edgeSet) =
          ⟨s(u, v), he⟩ := Subtype.ext Sym2.eq_swap
      rw [heq, walkEdgeSign_concat, hswap, mul_right_comm, units_int_mul_self, one_mul]
    · have hcat : (pu.1.concat huv).IsPath := pu.2.concat hv huv
      have heq : pv.1 = pu.1.concat huv :=
        congrArg Subtype.val ((hG.subsingleton_path _ _).elim pv ⟨pu.1.concat huv, hcat⟩)
      rw [heq, walkEdgeSign_concat, ← mul_assoc, units_int_mul_self, one_mul]

/-- Spectral radius of any signing of a connected graph is at most `G.adjSpectralRadius`. -/
theorem signedSpectralRadius_le_adjSpectralRadius {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G) :
    signedSpectralRadius G π ≤ G.adjSpectralRadius := by
  have : Nonempty V := hG.nonempty
  rw [signedSpectralRadius_eq_max_maxEigenvalue_opp]
  refine max_le ?_ ?_
  · obtain ⟨H, hHG, dH, _, hle⟩ := exists_balanced_spanning_subgraph_maxEigenvalue_le G π
    exact hle.trans (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG)
  · obtain ⟨H, hHG, dH, _, hle⟩ :=
      exists_balanced_spanning_subgraph_maxEigenvalue_le G (oppSign π)
    exact hle.trans (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG)

/-- Equality `ρ(G_π) = ρ(G)` holds for a connected graph `G` if and only if `G_π` is switching
equivalent to `G_+` or `G_-`. -/
theorem signedSpectralRadius_eq_adjSpectralRadius_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G) :
    signedSpectralRadius G π = G.adjSpectralRadius ↔
      IsSwitchingEquiv G (posSign G) π ∨ IsSwitchingEquiv G (negSign G) π := by
  have : Nonempty V := hG.nonempty
  constructor
  · intro heq
    rw [signedSpectralRadius_eq_max_maxEigenvalue_opp] at heq
    have h1 : (isSymm_signedAdjMatrix ℝ G π).maxEigenvalue ≤ G.adjSpectralRadius := by
      obtain ⟨H, hHG, dH, _, hle⟩ := exists_balanced_spanning_subgraph_maxEigenvalue_le G π
      exact hle.trans (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG)
    have h2 : (isSymm_signedAdjMatrix ℝ G (oppSign π)).maxEigenvalue ≤ G.adjSpectralRadius := by
      obtain ⟨H, hHG, dH, _, hle⟩ :=
        exists_balanced_spanning_subgraph_maxEigenvalue_le G (oppSign π)
      exact hle.trans (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG)
    rcases max_choice (isSymm_signedAdjMatrix ℝ G π).maxEigenvalue
        (isSymm_signedAdjMatrix ℝ G (oppSign π)).maxEigenvalue with hm | hm
    · rw [hm] at heq
      obtain ⟨H, hHG, dH, hbal, hle⟩ := exists_balanced_spanning_subgraph_maxEigenvalue_le G π
      have hrho : @SimpleGraph.adjSpectralRadius V _ H dH = G.adjSpectralRadius :=
        le_antisymm (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG) (heq ▸ hle)
      have hH_eq : H = G :=
        (@SimpleGraph.Connected.adjSpectralRadius_eq_iff_eq_of_le_right V _ H G dH _ hG hHG).mp
          hrho
      subst hH_eq
      have hres : restrictSign hHG π = π := by ext e; simp
      rw [hres, isBalancedSign_def] at hbal
      exact Or.inl hbal
    · rw [hm] at heq
      obtain ⟨H, hHG, dH, hbal, hle⟩ :=
        exists_balanced_spanning_subgraph_maxEigenvalue_le G (oppSign π)
      have hrho : @SimpleGraph.adjSpectralRadius V _ H dH = G.adjSpectralRadius :=
        le_antisymm (@SimpleGraph.adjSpectralRadius_mono V _ H G dH _ hHG) (heq ▸ hle)
      have hH_eq : H = G :=
        (@SimpleGraph.Connected.adjSpectralRadius_eq_iff_eq_of_le_right V _ H G dH _ hG hHG).mp
          hrho
      subst hH_eq
      have hres : restrictSign hHG (oppSign π) = oppSign π := by ext e; simp
      rw [hres, isBalancedSign_def] at hbal
      have hopp := hbal.oppSign
      rw [oppSign_posSign, oppSign_oppSign] at hopp
      exact Or.inr hopp
  · rw [isSwitchingEquiv_iff, isSwitchingEquiv_iff]
    rintro (⟨s, rfl⟩ | ⟨s, rfl⟩)
    · rw [signedSpectralRadius_switchSign, signedSpectralRadius_posSign]
    · rw [signedSpectralRadius_switchSign, ← oppSign_posSign, signedSpectralRadius_oppSign,
        signedSpectralRadius_posSign]

private theorem isRoot_signedCharpoly_iff_exists_eigenvalue {V : Type*} [Fintype V]
    [DecidableEq V] (G : SimpleGraph V) (π : EdgeSign G) (r : ℝ) :
    (signedCharpoly ℝ G π).IsRoot r ↔
      ∃ i : Fin (Fintype.card V), signedAdjEigenvalues G π i = r := by
  rw [Polynomial.IsRoot, signedCharpoly_real_eq_prod, Polynomial.eval_prod,
    Finset.prod_eq_zero_iff]
  simp only [Finset.mem_univ, true_and, Polynomial.eval_sub, Polynomial.eval_X,
    Polynomial.eval_C, sub_eq_zero]
  simp only [eq_comm]

/-- For a connected graph `G`, `G.adjSpectralRadius` is a root of `signedCharpoly ℝ G π` if and
only if `π` is switching equivalent to `posSign G`. -/
theorem isRoot_signedCharpoly_adjSpectralRadius_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G) :
    (signedCharpoly ℝ G π).IsRoot G.adjSpectralRadius ↔ IsSwitchingEquiv G (posSign G) π := by
  have hne : Nonempty V := hG.nonempty
  constructor
  · intro hroot
    obtain ⟨i, hi⟩ := (isRoot_signedCharpoly_iff_exists_eigenvalue G π _).mp hroot
    have hrho : signedSpectralRadius G π = G.adjSpectralRadius := by
      refine le_antisymm (signedSpectralRadius_le_adjSpectralRadius hG π) ?_
      calc
        G.adjSpectralRadius = |G.adjSpectralRadius| :=
          (abs_of_nonneg G.adjSpectralRadius_nonneg).symm
        _ = |signedAdjEigenvalues G π i| := by rw [hi]
        _ ≤ signedSpectralRadius G π := abs_signedAdjEigenvalues_le_signedSpectralRadius G π i
    rcases (signedSpectralRadius_eq_adjSpectralRadius_iff hG π).mp hrho with hpos | hneg
    · exact hpos
    · rcases isSwitchingEquiv_iff.mp hneg with ⟨s, rfl⟩
      have hev : signedAdjEigenvalues G (negSign G) i = G.adjSpectralRadius := by
        rwa [signedAdjEigenvalues_switchSign] at hi
      rw [← oppSign_posSign, signedAdjEigenvalues_oppSign, signedAdjEigenvalues_posSign] at hev
      have hrev : G.adjEigenvalues (Fin.rev i) = -G.adjSpectralRadius := by linarith
      set last : Fin (Fintype.card V) :=
        ⟨Fintype.card V - 1, Nat.sub_lt (Fintype.card_pos_iff.mpr hne) Nat.one_pos⟩
      have hlast_le : G.adjEigenvalues last ≤ G.adjEigenvalues (Fin.rev i) := by
        rw [SimpleGraph.adjEigenvalues_def]
        exact (G.isHermitian_adjMatrix (R := ℝ)).eigenvalues₀_antitone (by
          change (Fin.rev i).1 ≤ Fintype.card V - 1
          omega)
      have hlast_ge : -G.adjSpectralRadius ≤ G.adjEigenvalues last :=
        G.neg_adjSpectralRadius_le_adjEigenvalues last
      have hlast_eq : G.adjEigenvalues last = -G.adjSpectralRadius :=
        le_antisymm (hlast_le.trans hrev.le) hlast_ge
      have hbip : G.IsBipartite :=
        hG.adjEigenvalues_last_eq_neg_adjSpectralRadius_iff_isBipartite.mp hlast_eq
      exact ((isSwitchingEquiv_posSign_negSign_iff_isBipartite G).mpr hbip).trans
        (isSwitchingEquiv_iff.mpr ⟨s, rfl⟩)
  · intro h
    rcases isSwitchingEquiv_iff.mp h with ⟨s, rfl⟩
    rw [signedCharpoly_switchSign, isRoot_signedCharpoly_iff_exists_eigenvalue]
    refine ⟨⟨0, Fintype.card_pos⟩, ?_⟩
    rw [signedAdjEigenvalues_posSign, ← SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero]

/-- For a connected graph `G`, `-G.adjSpectralRadius` is a root of `signedCharpoly ℝ G π` if and
only if `π` is switching equivalent to `negSign G`. -/
theorem isRoot_signedCharpoly_neg_adjSpectralRadius_iff {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G) :
    (signedCharpoly ℝ G π).IsRoot (-G.adjSpectralRadius) ↔ IsSwitchingEquiv G (negSign G) π := by
  have hroot : (signedCharpoly ℝ G π).IsRoot (-G.adjSpectralRadius) ↔
      (signedCharpoly ℝ G (oppSign π)).IsRoot G.adjSpectralRadius := by
    rw [Polynomial.IsRoot, Polynomial.IsRoot, signedCharpoly_oppSign_eval]
    have hne : (-1 : ℝ) ^ Fintype.card V ≠ 0 := pow_ne_zero _ (by norm_num)
    simp [hne]
  rw [hroot, isRoot_signedCharpoly_adjSpectralRadius_iff hG (oppSign π)]
  constructor
  · intro h
    have h' := h.oppSign
    rwa [oppSign_posSign, oppSign_oppSign] at h'
  · intro h
    have h' := h.oppSign
    rwa [oppSign_negSign] at h'

/-- On a connected graph `G`, the balanced switching class has cardinality `2 ^ (|V| - 1)`. -/
theorem card_balancedSign_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) [Fintype { π : EdgeSign G // IsSwitchingEquiv G (posSign G) π }] :
    Fintype.card { π : EdgeSign G // IsSwitchingEquiv G (posSign G) π } =
      2 ^ (Fintype.card V - 1) := by
  classical
  obtain ⟨v₀⟩ := hG.nonempty
  let toSign : ({ v : V // v ≠ v₀ } → ℤˣ) →
      { π : EdgeSign G // IsSwitchingEquiv G (posSign G) π } :=
    fun f ↦
      let s : V → ℤˣ := fun v ↦ if hv : v = v₀ then 1 else f ⟨v, hv⟩
      ⟨switchSign s (posSign G), isSwitchingEquiv_iff.mpr ⟨s, rfl⟩⟩
  have hbij : Function.Bijective toSign := by
    constructor
    · intro f₁ f₂ h
      let s₁ : V → ℤˣ := fun v ↦ if hv : v = v₀ then 1 else f₁ ⟨v, hv⟩
      let s₂ : V → ℤˣ := fun v ↦ if hv : v = v₀ then 1 else f₂ ⟨v, hv⟩
      have hsw : switchSign s₁ (posSign G) = switchSign s₂ (posSign G) :=
        congrArg Subtype.val h
      have hwalk : ∀ {u w : V}, G.Walk u w → s₁ u = s₂ u → s₁ w = s₂ w := by
        intro u w p
        induction p with
        | nil => exact id
        | @cons a b c hab _ ih =>
          intro ha
          have hedge := congrFun hsw ⟨s(a, b), G.mem_edgeSet.mpr hab⟩
          simp only [switchSign_apply, vertPairSign_mk, posSign_apply, mul_one] at hedge
          rw [ha] at hedge
          exact ih (mul_left_cancel hedge)
      have hs_eq : ∀ v : V, s₁ v = s₂ v := fun v ↦
        (hG.preconnected v₀ v).elim fun p ↦ hwalk p (by simp [s₁, s₂])
      funext ⟨v, hv⟩
      have h1 := hs_eq v
      simp only [s₁, s₂, hv, ↓reduceDIte] at h1
      exact h1
    · rintro ⟨π, hπ⟩
      rcases isSwitchingEquiv_iff.mp hπ with ⟨s, rfl⟩
      let s' : V → ℤˣ := fun v ↦ s v₀ * s v
      refine ⟨fun x ↦ s' x.1, Subtype.ext ?_⟩
      funext ⟨e, he⟩
      induction e using Sym2.ind with
      | _ u v =>
        simp only [toSign, switchSign_apply, vertPairSign_mk, posSign_apply, mul_one]
        have hval : ∀ w : V, (if hw : w = v₀ then (1 : ℤˣ) else s' w) = s' w := by
          intro w
          split_ifs with hw
          · subst hw; simp [s']
          · rfl
        rw [hval u, hval v]
        dsimp only [s']
        calc
          s v₀ * s u * (s v₀ * s v) = (s v₀ * s v₀) * (s u * s v) := by
            rw [mul_mul_mul_comm]
          _ = s u * s v := by rw [units_int_mul_self, one_mul]
  rw [← Fintype.card_of_bijective hbij, Fintype.card_fun]
  have hu : Fintype.card ℤˣ = 2 := by decide
  have hc : Fintype.card { v : V // v ≠ v₀ } = Fintype.card V - 1 := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_eq]
  rw [hu, hc]

/-- On a connected graph `G`, the anti-balanced switching class has cardinality `2 ^ (|V| - 1)`. -/
theorem card_antiBalancedSign_of_connected {V : Type*} [Fintype V] {G : SimpleGraph V}
    (hG : G.Connected) [Fintype { π : EdgeSign G // IsSwitchingEquiv G (negSign G) π }] :
    Fintype.card { π : EdgeSign G // IsSwitchingEquiv G (negSign G) π } =
      2 ^ (Fintype.card V - 1) := by
  classical
  let e : { π : EdgeSign G // IsSwitchingEquiv G (posSign G) π } ≃
      { π : EdgeSign G // IsSwitchingEquiv G (negSign G) π } :=
    { toFun := fun x ↦ ⟨oppSign x.1, by simpa using x.2.oppSign⟩
      invFun := fun x ↦ ⟨oppSign x.1, by simpa using x.2.oppSign⟩
      left_inv := fun x ↦ Subtype.ext (oppSign_oppSign x.1)
      right_inv := fun x ↦ Subtype.ext (oppSign_oppSign x.1) }
  rw [← Fintype.card_congr e, card_balancedSign_of_connected hG]

/-- Every nonzero eigenvector of `G.adjMatrix ℝ` for `G.adjSpectralRadius` on a connected graph
`G` has all coordinates nonzero. -/
private theorem ne_zero_of_adjMatrix_mulVec_eq_adjSpectralRadius_smul {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) {u : V → ℝ} (hu : u ≠ 0)
    (heig : G.adjMatrix ℝ *ᵥ u = G.adjSpectralRadius • u) (v : V) : u v ≠ 0 := by
  have : Nonempty V := hG.nonempty
  set w : V → ℝ := fun x ↦ |u x|
  have hw_nn : ∀ x : V, 0 ≤ w x := fun x ↦ abs_nonneg _
  have hw_ne : w ≠ 0 := fun h0 ↦ hu (funext fun x ↦ abs_eq_zero.mp (congrFun h0 x))
  have hww : w ⬝ᵥ w = u ⬝ᵥ u := Finset.sum_congr rfl fun x _ ↦ by
    change |u x| * |u x| = u x * u x
    rw [← sq, sq_abs, sq]
  have hle1 : G.adjSpectralRadius * (w ⬝ᵥ w) ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
    calc
      G.adjSpectralRadius * (w ⬝ᵥ w) = u ⬝ᵥ (G.adjMatrix ℝ *ᵥ u) := by
        rw [heig, dotProduct_smul, smul_eq_mul, hww]
      _ ≤ w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) := by
        simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
        refine Finset.sum_le_sum fun x _ ↦ Finset.sum_le_sum fun y _ ↦ ?_
        have hA_nn : 0 ≤ G.adjMatrix ℝ x y := by by_cases h : G.Adj x y <;> simp [h]
        calc
          u x * (G.adjMatrix ℝ x y * u y)
              = G.adjMatrix ℝ x y * (u x * u y) := by ring
          _ ≤ G.adjMatrix ℝ x y * (|u x| * |u y|) :=
                mul_le_mul_of_nonneg_left
                  (by rw [← abs_mul]; exact le_abs_self _) hA_nn
          _ = w x * (G.adjMatrix ℝ x y * w y) := by ring
  have hle2 : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) ≤ G.adjSpectralRadius * (w ⬝ᵥ w) :=
    G.adjSpectralRadius_dotProduct_mulVec_le w
  have hsym := G.isSymm_adjMatrix (α := ℝ)
  have hdot : w ⬝ᵥ (G.adjMatrix ℝ *ᵥ w) = hsym.maxEigenvalue * (w ⬝ᵥ w) := by
    rw [← G.adjSpectralRadius_eq_maxEigenvalue]
    exact le_antisymm hle2 hle1
  have hweig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
    rw [G.adjSpectralRadius_eq_maxEigenvalue]
    exact hsym.mulVec_eq_maxEigenvalue_smul_of_dotProduct hdot
  exact abs_pos.mp (hG.pos_of_adjMatrix_mulVec_eq_smul hw_nn hw_ne hweig v)

/-- On a connected graph `G`, `G.adjSpectralRadius` is a simple root of the characteristic
polynomial of `G_+`. -/
theorem rootMultiplicity_signedCharpoly_adjSpectralRadius_of_connected {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) :
    (signedCharpoly ℝ G (posSign G)).rootMultiplicity G.adjSpectralRadius = 1 := by
  have : Nonempty V := hG.nonempty
  obtain ⟨v₀⟩ := hG.nonempty
  rw [← Polynomial.count_roots, roots_signedCharpoly_real, Multiset.count_map]
  have hcard_eq : Multiset.card
      (Multiset.filter (fun i : Fin (Fintype.card V) ↦
        G.adjSpectralRadius = signedAdjEigenvalues G (posSign G) i) Finset.univ.val) =
      #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        signedAdjEigenvalues G (posSign G) i = G.adjSpectralRadius) := by
    change #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      G.adjSpectralRadius = signedAdjEigenvalues G (posSign G) i) = _
    congr 1; ext i; simp [eq_comm]
  rw [hcard_eq]
  have hfilt : (Finset.univ.filter fun i : Fin (Fintype.card V) ↦
      signedAdjEigenvalues G (posSign G) i = G.adjSpectralRadius) = {⟨0, Fintype.card_pos⟩} := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
      signedAdjEigenvalues_posSign]
    constructor
    · intro hi
      by_contra hi0
      have hH := G.isHermitian_adjMatrix (R := ℝ)
      let e := Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card V))
      set j₀ : V := e ⟨0, Fintype.card_pos⟩
      set j₁ : V := e i
      have hjne : j₀ ≠ j₁ := fun h ↦ hi0 (e.injective h).symm
      set u₀ : V → ℝ := (hH.eigenvectorBasis j₀).ofLp
      set u₁ : V → ℝ := (hH.eigenvectorBasis j₁).ofLp
      have heig0 : G.adjMatrix ℝ *ᵥ u₀ = G.adjSpectralRadius • u₀ := by
        have h := hH.mulVec_eigenvectorBasis j₀
        have hev0 : hH.eigenvalues j₀ = G.adjSpectralRadius := by
          rw [SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero,
            SimpleGraph.adjEigenvalues_def]
          simp [Matrix.IsHermitian.eigenvalues, j₀, e]
        simpa [u₀, hev0] using h
      have heig1 : G.adjMatrix ℝ *ᵥ u₁ = G.adjSpectralRadius • u₁ := by
        have h := hH.mulVec_eigenvectorBasis j₁
        have hev1 : hH.eigenvalues j₁ = G.adjSpectralRadius := by
          simpa [SimpleGraph.adjEigenvalues_def, Matrix.IsHermitian.eigenvalues, j₁, e] using hi
        simpa [u₁, hev1] using h
      have hu₀_norm : u₀ ⬝ᵥ u₀ = 1 := by
        have h : inner ℝ (hH.eigenvectorBasis j₀) (hH.eigenvectorBasis j₀) = 1 := by
          rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 j₀, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        exact h
      have hu₁_norm : u₁ ⬝ᵥ u₁ = 1 := by
        have h : inner ℝ (hH.eigenvectorBasis j₁) (hH.eigenvectorBasis j₁) = 1 := by
          rw [real_inner_self_eq_norm_sq, hH.eigenvectorBasis.orthonormal.1 j₁, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial] at h
        exact h
      have horth : u₀ ⬝ᵥ u₁ = 0 := by
        have h := hH.eigenvectorBasis.orthonormal.2 hjne
        simpa [u₀, u₁, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, mul_comm] using h
      have hu₀_ne : u₀ ≠ 0 := fun h0 ↦ by
        rw [h0, dotProduct_zero] at hu₀_norm; norm_num at hu₀_norm
      have hu₀_v₀ : u₀ v₀ ≠ 0 :=
        ne_zero_of_adjMatrix_mulVec_eq_adjSpectralRadius_smul hG hu₀_ne heig0 v₀
      set t : ℝ := -(u₁ v₀) / (u₀ v₀)
      set w : V → ℝ := u₁ + t • u₀
      have hw_eig : G.adjMatrix ℝ *ᵥ w = G.adjSpectralRadius • w := by
        simp only [w, Matrix.mulVec_add, Matrix.mulVec_smul, heig1, heig0, smul_add,
          smul_comm t G.adjSpectralRadius]
      have hw_v₀ : w v₀ = 0 := by
        simp only [w, t, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        field_simp [hu₀_v₀]
        ring
      have hw_zero : w = 0 := by
        by_contra hw_ne
        exact ne_zero_of_adjMatrix_mulVec_eq_adjSpectralRadius_smul hG hw_ne hw_eig v₀ hw_v₀
      have hu₁_eq : u₁ = (-t) • u₀ := by
        ext v
        have hv := congrFun hw_zero v
        simp only [w, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul] at hv
        simp only [Pi.smul_apply, smul_eq_mul]
        linarith
      have ht0 : -t = 0 := by
        simpa [hu₁_eq, dotProduct_smul, smul_eq_mul, hu₀_norm] using horth.symm
      rw [hu₁_eq, ht0, zero_smul, dotProduct_zero] at hu₁_norm
      norm_num at hu₁_norm
    · rintro rfl
      exact (SimpleGraph.adjSpectralRadius_eq_adjEigenvalues_zero G).symm
  rw [hfilt, Finset.card_singleton]

/-- Root multiplicity of `G.adjSpectralRadius` in `signedCharpoly ℝ G π` for a connected graph:
`1` if `π` is balanced and `0` otherwise. -/
theorem rootMultiplicity_signedCharpoly_adjSpectralRadius {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G)
    [Decidable (IsSwitchingEquiv G (posSign G) π)] :
    (signedCharpoly ℝ G π).rootMultiplicity G.adjSpectralRadius =
      if IsSwitchingEquiv G (posSign G) π then 1 else 0 := by
  split_ifs with h
  · rw [← signedCharpoly_isSwitchingEquiv ℝ h]
    exact rootMultiplicity_signedCharpoly_adjSpectralRadius_of_connected hG
  · exact Polynomial.rootMultiplicity_eq_zero
      (mt (isRoot_signedCharpoly_adjSpectralRadius_iff hG π).mp h)

/-- Root multiplicity of `-G.adjSpectralRadius` in `signedCharpoly ℝ G π` for a connected graph:
`1` if `π` is switching equivalent to `negSign G` and `0` otherwise. -/
theorem rootMultiplicity_signedCharpoly_neg_adjSpectralRadius {V : Type*} [Fintype V]
    [DecidableEq V] {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.Connected) (π : EdgeSign G)
    [Decidable (IsSwitchingEquiv G (negSign G) π)] :
    (signedCharpoly ℝ G π).rootMultiplicity (-G.adjSpectralRadius) =
      if IsSwitchingEquiv G (negSign G) π then 1 else 0 := by
  have hmult : (signedCharpoly ℝ G π).rootMultiplicity (-G.adjSpectralRadius) =
      (signedCharpoly ℝ G (oppSign π)).rootMultiplicity G.adjSpectralRadius := by
    rw [← Polynomial.count_roots, ← Polynomial.count_roots,
      roots_signedCharpoly_real, roots_signedCharpoly_real, Multiset.count_map, Multiset.count_map]
    change #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        -G.adjSpectralRadius = signedAdjEigenvalues G π i) =
      #(Finset.univ.filter fun i : Fin (Fintype.card V) ↦
        G.adjSpectralRadius = signedAdjEigenvalues G (oppSign π) i)
    refine Finset.card_bij (fun i _ ↦ Fin.rev i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi ⊢
      rw [signedAdjEigenvalues_oppSign, Fin.rev_rev, ← hi, neg_neg]
    · intro i _ j _ h
      exact Fin.rev_injective h
    · intro j hj
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
      refine ⟨Fin.rev j, ?_, Fin.rev_rev j⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [signedAdjEigenvalues_oppSign] at hj
      linarith
  rw [hmult]
  classical
  rw [rootMultiplicity_signedCharpoly_adjSpectralRadius hG (oppSign π)]
  have hiff : IsSwitchingEquiv G (posSign G) (oppSign π) ↔ IsSwitchingEquiv G (negSign G) π := by
    constructor
    · intro h; simpa using h.oppSign
    · intro h; simpa using h.oppSign
  by_cases h : IsSwitchingEquiv G (negSign G) π
  · simp only [h, hiff.mpr h, ↓reduceIte]
  · simp only [h, mt hiff.mp h, ↓reduceIte]

/-! ### 3. Parity-Closed Walks via Spectral Moments of Signed Graphs -/

/-- Entrywise walk expansion of matrix powers `A ^ d`. -/
private theorem matrix_pow_apply_eq_sum_walks {V : Type*} [Fintype V] [DecidableEq V]
    (A : Matrix V V ℂ) :
    ∀ (d : ℕ) (u v : V),
      (A ^ d) u v =
        ∑ f : { f : Fin (d + 1) → V // f 0 = u ∧ f (Fin.last d) = v },
          ∏ t : Fin d, A (f.1 t.castSucc) (f.1 t.succ)
  | 0, u, v => by
    rw [pow_zero, Matrix.one_apply]
    by_cases huv : u = v
    · subst huv
      let _ : Unique { f : Fin 1 → V // f 0 = u ∧ f (Fin.last 0) = u } :=
        { default := ⟨fun _ ↦ u, rfl, rfl⟩
          uniq := fun f ↦ Subtype.ext (funext fun i ↦ by rw [Fin.eq_zero i, f.2.1]) }
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, Fintype.sum_unique]
      simp
    · let _ : IsEmpty { f : Fin 1 → V // f 0 = u ∧ f (Fin.last 0) = v } :=
        ⟨fun f ↦ huv (f.2.1.symm.trans f.2.2)⟩
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h huv, Fintype.sum_empty]
  | d + 1, u, v => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks A d, Finset.sum_mul]
    rw [← Fintype.sum_sigma']
    let e : (Σ x : V, { f : Fin (d + 1) → V // f 0 = u ∧ f (Fin.last d) = x }) ≃
        { g : Fin (d + 2) → V // g 0 = u ∧ g (Fin.last (d + 1)) = v } :=
      { toFun := fun ⟨_, f⟩ ↦
          ⟨Fin.snoc (α := fun _ ↦ V) f.1 v,
            by simpa [Fin.snoc_zero] using f.2.1,
            by simp [Fin.snoc_last]⟩
        invFun := fun g ↦
          ⟨g.1 (Fin.last d).castSucc,
            ⟨Fin.init g.1,
              by simpa [Fin.init] using g.2.1,
              rfl⟩⟩
        left_inv := fun ⟨x, ⟨f, hf0, hfl⟩⟩ ↦ by
          subst hfl
          have hlast : Fin.snoc (α := fun _ ↦ V) f v (Fin.last d).castSucc = f (Fin.last d) :=
            Fin.snoc_castSucc (α := fun _ ↦ V) v f (Fin.last d)
          refine Sigma.ext hlast ?_
          exact (Subtype.heq_iff_coe_eq (fun _ ↦ by dsimp only; rw [hlast])).mpr
            (Fin.init_snoc (α := fun _ ↦ V) v f)
        right_inv := fun g ↦ by
          apply Subtype.ext
          funext i
          refine Fin.lastCases ?_ ?_ i
          · simp [Fin.snoc_last, g.2.2]
          · intro j
            simp [Fin.snoc_castSucc, Fin.init] }
    refine Fintype.sum_equiv e _ _ fun ⟨x, f⟩ ↦ ?_
    change (∏ t : Fin d, A (f.1 t.castSucc) (f.1 t.succ)) * A x v =
      ∏ t : Fin (d + 1),
        A (Fin.snoc (α := fun _ ↦ V) f.1 v t.castSucc)
          (Fin.snoc (α := fun _ ↦ V) f.1 v t.succ)
    rw [Fin.prod_univ_castSucc]
    congr 1
    · refine Finset.prod_congr rfl fun t _ ↦ ?_
      rw [Fin.snoc_castSucc, Fin.succ_castSucc, Fin.snoc_castSucc]
    · simp [Fin.snoc_castSucc, Fin.snoc_last, f.2.2]

/-- Closed-walk expansion of `signedSpectralMoment G π d`. -/
private theorem signedSpectralMoment_eq_sum_closedWalk {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (π : EdgeSign G) (d : ℕ) :
    signedSpectralMoment G π d =
      ∑ w : ClosedWalkOfLength G d,
        ∏ e : G.edgeSet, ((π e : ℤ) : ℂ) ^ walkEdgeCount w e.1 := by
  classical
  rw [signedSpectralMoment_def, Matrix.trace]
  simp_rw [Matrix.diag, matrix_pow_apply_eq_sum_walks]
  rw [← Fintype.sum_sigma']
  let eC : (Σ u : V, { f : Fin (d + 1) → V // f 0 = u ∧ f (Fin.last d) = u }) ≃
      { f : Fin (d + 1) → V // f 0 = f (Fin.last d) } :=
    { toFun := fun ⟨_, f⟩ ↦ ⟨f.1, f.2.1.trans f.2.2.symm⟩
      invFun := fun g ↦ ⟨g.1 0, ⟨g.1, rfl, g.2.symm⟩⟩
      left_inv := fun ⟨u, ⟨f, hf0, hfl⟩⟩ ↦ by subst hf0; rfl
      right_inv := fun _ ↦ rfl }
  trans (∑ g : { f : Fin (d + 1) → V // f 0 = f (Fin.last d) },
      ∏ t : Fin d, signedAdjMatrix ℂ G π (g.1 t.castSucc) (g.1 t.succ))
  · exact Fintype.sum_equiv eC _ _ fun _ ↦ rfl
  have hzero : ∀ g : { f : Fin (d + 1) → V // f 0 = f (Fin.last d) },
      (¬ ∀ t : Fin d, G.Adj (g.1 t.castSucc) (g.1 t.succ)) →
      (∏ t : Fin d, signedAdjMatrix ℂ G π (g.1 t.castSucc) (g.1 t.succ)) = 0 := by
    intro g hnot
    push Not at hnot
    rcases hnot with ⟨t, ht⟩
    exact Finset.prod_eq_zero (Finset.mem_univ t) (signedAdjMatrix_apply_of_not_adj ℂ G π ht)
  rw [← Finset.sum_subset (Finset.subset_univ (Finset.univ.filter fun
      g : { f : Fin (d + 1) → V // f 0 = f (Fin.last d) } ↦
        ∀ t : Fin d, G.Adj (g.1 t.castSucc) (g.1 t.succ)))
    (fun g _ hg ↦ hzero g (by simpa using hg))]
  refine Finset.sum_bij (fun g hg ↦ ⟨g.1, g.2, (Finset.mem_filter.mp hg).2⟩)
    (fun _ _ ↦ Finset.mem_univ _)
    (fun g₁ _ g₂ _ h ↦ Subtype.ext (congrArg (Subtype.val : ClosedWalkOfLength G d → _) h))
    (fun w _ ↦ ⟨⟨w.1, w.2.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, w.2.2⟩, rfl⟩) ?_
  intro g hg
  set w : ClosedWalkOfLength G d := ⟨g.1, g.2, (Finset.mem_filter.mp hg).2⟩
  have hstep : ∀ t : Fin d,
      signedAdjMatrix ℂ G π (g.1 t.castSucc) (g.1 t.succ) =
        ((π ⟨s(w.1 t.castSucc, w.1 t.succ), G.mem_edgeSet.mpr (w.2.2 t)⟩ : ℤ) : ℂ) :=
    fun t ↦ signedAdjMatrix_apply_of_adj ℂ G π (w.2.2 t)
  simp_rw [hstep]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun t : Fin d ↦
      (⟨s(w.1 t.castSucc, w.1 t.succ), G.mem_edgeSet.mpr (w.2.2 t)⟩ : G.edgeSet))
    (t := Finset.univ) (fun _ _ ↦ Finset.mem_univ _)]
  refine Finset.prod_congr rfl fun e _ ↦ ?_
  have hconst : ∀ t ∈ Finset.univ.filter (fun t : Fin d ↦
      (⟨s(w.1 t.castSucc, w.1 t.succ), G.mem_edgeSet.mpr (w.2.2 t)⟩ : G.edgeSet) = e),
      ((π ⟨s(w.1 t.castSucc, w.1 t.succ), G.mem_edgeSet.mpr (w.2.2 t)⟩ : ℤ) : ℂ) =
        ((π e : ℤ) : ℂ) := by
    intro t ht
    rw [(Finset.mem_filter.mp ht).2]
  rw [Finset.prod_congr rfl hconst, Finset.prod_const]
  congr 1
  rw [walkEdgeCount_def]
  congr 1
  ext t
  simp [Subtype.ext_iff]

/-- The number of parity-closed walks of length `d` in `G` equals the arithmetic mean of the
`d`-th spectral moments of all signed graphs with underlying graph `G`. -/
theorem parityClosedWalkCount_eq_avg_signedSpectralMoment {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (d : ℕ) :
    (parityClosedWalkCount G d : ℂ) =
      ((2 : ℂ)⁻¹ ^ #G.edgeFinset) * ∑ π : EdgeSign G, signedSpectralMoment G π d := by
  classical
  have hswap : ∑ π : EdgeSign G, signedSpectralMoment G π d =
      ∑ w : ClosedWalkOfLength G d,
        ∑ π : EdgeSign G, ∏ e : G.edgeSet, ((π e : ℤ) : ℂ) ^ walkEdgeCount w e.1 := by
    simp_rw [signedSpectralMoment_eq_sum_closedWalk]
    rw [Finset.sum_comm]
  have hinner : ∀ w : ClosedWalkOfLength G d,
      (∑ π : EdgeSign G, ∏ e : G.edgeSet, ((π e : ℤ) : ℂ) ^ walkEdgeCount w e.1) =
        if IsParityClosedWalk w then (2 : ℂ) ^ #G.edgeFinset else 0 := by
    intro w
    have hpi : (∑ π : EdgeSign G, ∏ e : G.edgeSet, ((π e : ℤ) : ℂ) ^ walkEdgeCount w e.1) =
        ∏ e : G.edgeSet, ∑ u : ℤˣ, ((u : ℤ) : ℂ) ^ walkEdgeCount w e.1 := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr (by ext π; simp) fun _ _ ↦ rfl
    rw [hpi]
    have hfactor : ∀ e : G.edgeSet,
        (∑ u : ℤˣ, ((u : ℤ) : ℂ) ^ walkEdgeCount w e.1) =
          if Even (walkEdgeCount w e.1) then (2 : ℂ) else 0 := by
      intro e
      have huniv : (Finset.univ : Finset ℤˣ) = {1, -1} := by decide
      rw [huniv, Finset.sum_pair (by decide : (1 : ℤˣ) ≠ -1)]
      simp only [Units.val_one, Int.cast_one, one_pow, Units.val_neg, Int.cast_neg]
      by_cases hev : Even (walkEdgeCount w e.1)
      · rw [hev.neg_one_pow, ite_eq_left_iff.mpr fun h ↦ absurd hev h]
        norm_num
      · have hodd : Odd (walkEdgeCount w e.1) := Nat.not_even_iff_odd.mp hev
        rw [hodd.neg_one_pow, ite_eq_right_iff.mpr fun h ↦ absurd h hev]
        norm_num
    simp_rw [hfactor]
    by_cases hp : IsParityClosedWalk w
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hp h]
      have hall : ∀ e : G.edgeSet, (if Even (walkEdgeCount w e.1) then (2 : ℂ) else 0) = 2 :=
        fun e ↦ ite_eq_left_iff.mpr fun h ↦ absurd (isParityClosedWalk_iff.mp hp e.1) h
      simp_rw [hall]
      rw [Finset.prod_const, Finset.card_univ]
      have hc : Fintype.card G.edgeSet = #G.edgeFinset := by
        rw [← Set.toFinset_card]; rfl
      rw [hc]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hp]
      have hex : ∃ e : G.edgeSet, ¬ Even (walkEdgeCount w e.1) := by
        by_contra hall
        push Not at hall
        refine hp (isParityClosedWalk_iff.mpr fun e ↦ ?_)
        by_cases he : e ∈ G.edgeSet
        · exact hall ⟨e, he⟩
        · rw [walkEdgeCount_eq_zero_of_not_mem w he]
          exact Even.zero
      rcases hex with ⟨e, he⟩
      exact Finset.prod_eq_zero (Finset.mem_univ e) (ite_eq_right_iff.mpr fun h ↦ absurd h he)
  rw [hswap]
  simp_rw [hinner]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul,
    ← parityClosedWalkCount_def G d]
  have hinv : (2 : ℂ)⁻¹ ^ #G.edgeFinset * (2 : ℂ) ^ #G.edgeFinset = 1 := by
    rw [← mul_pow, inv_mul_cancel₀ (by norm_num : (2 : ℂ) ≠ 0), one_pow]
  calc
    (parityClosedWalkCount G d : ℂ)
        = ((2 : ℂ)⁻¹ ^ #G.edgeFinset * (2 : ℂ) ^ #G.edgeFinset) *
            (parityClosedWalkCount G d : ℂ) := by rw [hinv, one_mul]
    _ = (2 : ℂ)⁻¹ ^ #G.edgeFinset *
          ((parityClosedWalkCount G d : ℂ) * (2 : ℂ) ^ #G.edgeFinset) := by ring

/-! ### 4. Motif Formula for Power Spectral Moments -/

/-- The motif-weighted parity-closed walk sum $\mathcal{S}_d(k)$ for a simple graph `G`. -/
noncomputable def powerMomentFormula {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k d : ℕ) : ℝ :=
  if k ∣ d then
    ((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) *
      ∑ m : GraphMotif G (d / k),
        powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
          (motifCoveringParityWalkCount m (2 * (d / k)) : ℝ) *
          (subgraphIsoCount G m : ℝ)
  else 0

/-- Unapplied definition of `powerMomentFormula`. -/
theorem powerMomentFormula_def {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (k d : ℕ) :
    powerMomentFormula G k d =
      if k ∣ d then
        ((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) *
          ∑ m : GraphMotif G (d / k),
            powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
              (motifCoveringParityWalkCount m (2 * (d / k)) : ℝ) *
              (subgraphIsoCount G m : ℝ)
      else 0 := by rfl

/-- When `k` does not divide `d`, `powerMomentFormula G k d = 0`. -/
@[simp]
theorem powerMomentFormula_of_not_dvd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d : ℕ} (h : ¬ k ∣ d) :
    powerMomentFormula G k d = 0 := by
  rw [powerMomentFormula_def, ite_eq_right_iff.mpr fun hd ↦ absurd hd h]

/-- Explicit evaluation of `powerMomentFormula G k d` when `k ∣ d`. -/
theorem powerMomentFormula_of_dvd {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {k d : ℕ} (h : k ∣ d) :
    powerMomentFormula G k d =
      ((k - 1 : ℝ) ^ (Fintype.card V + #G.edgeFinset * (k - 2) - 1)) *
        ∑ m : GraphMotif G (d / k),
          powerMomentWeight (motifVertCard m) (motifEdgeCard m) k *
            (motifCoveringParityWalkCount m (2 * (d / k)) : ℝ) *
            (subgraphIsoCount G m : ℝ) := by
  rw [powerMomentFormula_def, ite_eq_left_iff.mpr fun hd ↦ absurd h hd]

/-- At `k = 2` and `1 ≤ d`, `powerMomentFormula G 2 d` recovers `parityClosedWalkCount G d`. -/
theorem powerMomentFormula_two {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) :
    powerMomentFormula G 2 d = (parityClosedWalkCount G d : ℝ) := by
  by_cases h2 : 2 ∣ d
  · rw [powerMomentFormula_of_dvd G h2]
    have hpre : (((2 : ℕ) : ℝ) - 1) ^ (Fintype.card V + #G.edgeFinset * (2 - 2) - 1) = 1 := by
      norm_num
    have hmul : 2 * (d / 2) = d := Nat.mul_div_cancel' h2
    rw [hpre, one_mul, hmul]
    simp only [powerMomentWeight_two, one_mul]
    rw [parityClosedWalkCount_eq_sum_graphMotif G hd]
    push_cast
    rfl
  · rw [powerMomentFormula_of_not_dvd G h2]
    have hodd : Odd d := Nat.not_even_iff_odd.mp fun hev ↦ h2 (even_iff_two_dvd.mp hev)
    rw [parityClosedWalkCount_eq_zero_of_odd G hodd, Nat.cast_zero]

end Papers.arxiv_2302_10496
