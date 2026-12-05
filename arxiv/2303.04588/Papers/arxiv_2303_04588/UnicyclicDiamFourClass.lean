module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qianfen Liao, Weijun Liu, "The group vertex
   magicness of unicyclic and bicyclic graphs", arXiv:2303.04588,
   https://arxiv.org/abs/2303.04588. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04588.UnicyclicSmallDiam
public import Papers.arxiv_2303_04588.UnicyclicDiamFourH2
public import Papers.arxiv_2303_04588.UnicyclicDiamFourSun

import Mathlib.Tactic.FinCases

/-!
# Classification of Group Vertex Magic Unicyclic Graphs of Diameter `4` (`arXiv:2303.04588v2`)

Formalizes Theorem 3.12 (end of Section 3, lines 461–473) of Qianfen Liao and Weijun Liu,
*The group vertex magicness of unicyclic graphs and bicyclic graphs* (`arXiv:2303.04588v2`),
together with verified pure-cycle counterexamples (`cycleGraph 8` and `cycleGraph 9`) and the
four-parameter `H_4` repair. All results are proved under standard Lean axioms.

## Main declarations

- `thm_3_12_counterexample_cycleGraph_eight`, `thm_3_12_counterexample_cycleGraph_nine`
- `thm_3_12_unicyclic_diam_four_params_iff`
- `thm_3_12_unicyclic_diam_four_with_pendant_iff`
- `thm_3_12_unicyclic_diam_four_isGroupVertexMagic_iff`

## Source correspondence

Section 3, Theorem 3.12 (lines 461–473) of
`The-group-vertex-magicness-of-unicyclic-and-bicyclic-graphs.tex`
(`arXiv:2303.04588v2`).

## Formalization Notes

1. Theorem 3.12 omits the pure cycles `cycleGraph 8` (`C_8`) and `cycleGraph 9` (`C_9`), both of
   which are unicyclic of diameter `4` and `2`-regular hence group vertex magic
   (`thm_3_12_counterexample_cycleGraph_eight`, `thm_3_12_counterexample_cycleGraph_nine`).
2. Theorem 3.12 item (ii) writes `H_4(p_1, p_2, p_3)` with `1 ≤ i ≤ 3` for the `4`-cycle
   generalized sun depicted as `H_4(p_1, p_2, p_3, p_4)` in Figure 3; here
   `unicyclicH4` carries all four odd pendant counts `(p_1, p_2, p_3, p_4)`.

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2303_04588

open SimpleGraph

private lemma cycleGraph_isUnicyclic_class {k : ℕ} (hk : 3 ≤ k) : (cycleGraph k).IsUnicyclic := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isUnicyclic_iff]
  refine ⟨connected_cycleGraph_add_one, ?_⟩
  have hsum : ∑ v : Fin (m + 3), (cycleGraph (m + 3)).degree v = 2 * (m + 3) := by
    simp [cycleGraph_degree_three_le, mul_comm]
  have h2 := (cycleGraph (m + 3)).sum_degrees_eq_twice_card_edges
  rw [Fintype.card_fin]
  omega

private lemma cycleGraph_not_isPendant_class {k : ℕ} (hk : 3 ≤ k) (v : Fin k) :
    ¬ (cycleGraph k).IsPendant v := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, k = m + 3 := ⟨k - 3, by omega⟩
  rw [isPendant_iff, cycleGraph_degree_three_le]
  omega

private lemma unicyclicH4_not_iso_cycleGraph {n p₁ p₂ p₃ p₄ : ℕ} (hn : 8 ≤ n) :
    ¬ Nonempty (cycleGraph n ≃g unicyclicH4 p₁ p₂ p₃ p₄) := by
  rintro ⟨e⟩
  by_cases hsum : p₁ + p₂ + p₃ + p₄ = 0
  · have hp1 : p₁ = 0 := by omega
    have hp2 : p₂ = 0 := by omega
    have hp3 : p₃ = 0 := by omega
    have hp4 : p₄ = 0 := by omega
    subst hp1; subst hp2; subst hp3; subst hp4
    have hcard := Fintype.card_congr e.toEquiv
    have hcardL : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hcardR : Fintype.card (Fin 4 ⊕ Σ w : Fin 4, Fin (![0, 0, 0, 0] w)) = 4 := by
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_four]
    omega
  · have hex : ∃ i : Fin 4, 0 < (![p₁, p₂, p₃, p₄] : Fin 4 → ℕ) i := by
      rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄) with h1 | h2 | h3 | h4
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩
      · exact ⟨3, h4⟩
    obtain ⟨i, hi⟩ := hex
    have hp := isPendant_attachPendants_inr (cycleGraph 4) ![p₁, p₂, p₃, p₄] ⟨i, ⟨0, hi⟩⟩
    exact cycleGraph_not_isPendant_class (by omega)
      (e.symm (Sum.inr ⟨i, ⟨0, hi⟩⟩)) ((e.symm.isPendant_iff _).mpr hp)

private lemma unicyclicH6_not_iso_cycleGraph {n p₁ p₂ p₃ p₄ p₅ : ℕ} (hn : 8 ≤ n) :
    ¬ Nonempty (cycleGraph n ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅) := by
  rintro ⟨e⟩
  by_cases hsum : p₁ + p₂ + p₃ + p₄ + p₅ = 0
  · have hp1 : p₁ = 0 := by omega
    have hp2 : p₂ = 0 := by omega
    have hp3 : p₃ = 0 := by omega
    have hp4 : p₄ = 0 := by omega
    have hp5 : p₅ = 0 := by omega
    subst hp1; subst hp2; subst hp3; subst hp4; subst hp5
    have hcard := Fintype.card_congr e.toEquiv
    have hcardL : Fintype.card (Fin n) = n := Fintype.card_fin n
    have hcardR : Fintype.card (Fin 5 ⊕ Σ w : Fin 5, Fin (![0, 0, 0, 0, 0] w)) = 5 := by
      simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_five]
    omega
  · have hex : ∃ i : Fin 5, 0 < (![p₁, p₂, p₃, p₄, p₅] : Fin 5 → ℕ) i := by
      rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃ ∨ 0 < p₄ ∨ 0 < p₅) with
        h1 | h2 | h3 | h4 | h5
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩
      · exact ⟨3, h4⟩
      · exact ⟨4, h5⟩
    obtain ⟨i, hi⟩ := hex
    have hp := isPendant_attachPendants_inr (cycleGraph 5) ![p₁, p₂, p₃, p₄, p₅] ⟨i, ⟨0, hi⟩⟩
    exact cycleGraph_not_isPendant_class (by omega)
      (e.symm (Sum.inr ⟨i, ⟨0, hi⟩⟩)) ((e.symm.isPendant_iff _).mpr hp)

private lemma unicyclicH2_not_iso_cycleGraph {n k : ℕ} {q : Fin k → ℕ} {p₁ p₂ p₃ : ℕ}
    (hn : 8 ≤ n) : ¬ Nonempty (cycleGraph n ≃g unicyclicH2 k q p₁ p₂ p₃) := by
  rintro ⟨e⟩
  by_cases hp123 : p₁ + p₂ + p₃ = 0
  · have hp1 : p₁ = 0 := by omega
    have hp2 : p₂ = 0 := by omega
    have hp3 : p₃ = 0 := by omega
    subst hp1; subst hp2; subst hp3
    rcases Nat.eq_zero_or_pos k with rfl | hk
    · have hcard := Fintype.card_congr e.toEquiv
      have hcardL : Fintype.card (Fin n) = n := Fintype.card_fin n
      have hcardR : Fintype.card ((Fin 3 ⊕ Fin 0) ⊕
          Σ w : Fin 3 ⊕ Fin 0, Fin (Sum.elim ![0, 0, 0] q w)) = 3 := by
        simp [Fintype.card_sum, Fintype.card_sigma, Fin.sum_univ_three]
      omega
    · let i0 : Fin k := ⟨0, hk⟩
      by_cases hq0 : q i0 = 0
      · have hdeg : (unicyclicH2 k q 0 0 0).degree (Sum.inl (Sum.inr i0)) = 1 := by
          rw [degree_stemHub_inr, hq0]
        have hp : (unicyclicH2 k q 0 0 0).IsPendant (Sum.inl (Sum.inr i0)) :=
          isPendant_iff.mpr hdeg
        exact cycleGraph_not_isPendant_class (by omega)
          (e.symm (Sum.inl (Sum.inr i0))) ((e.symm.isPendant_iff _).mpr hp)
      · have hq_pos : 0 < Sum.elim ![0, 0, 0] q (Sum.inr i0) := by change 0 < q i0; omega
        have hp := isPendant_attachPendants_inr (stemHubCore (cycleGraph 3) 0 k)
          (Sum.elim ![0, 0, 0] q) ⟨Sum.inr i0, ⟨0, hq_pos⟩⟩
        exact cycleGraph_not_isPendant_class (by omega)
          (e.symm (Sum.inr ⟨Sum.inr i0, ⟨0, hq_pos⟩⟩)) ((e.symm.isPendant_iff _).mpr hp)
  · have hex : ∃ u : Fin 3, 0 < Sum.elim ![p₁, p₂, p₃] q (Sum.inl u) := by
      rcases (by omega : 0 < p₁ ∨ 0 < p₂ ∨ 0 < p₃) with h1 | h2 | h3
      · exact ⟨0, h1⟩
      · exact ⟨1, h2⟩
      · exact ⟨2, h3⟩
    obtain ⟨u, hu⟩ := hex
    have hp := isPendant_attachPendants_inr (stemHubCore (cycleGraph 3) 0 k)
      (Sum.elim ![p₁, p₂, p₃] q) ⟨Sum.inl u, ⟨0, hu⟩⟩
    exact cycleGraph_not_isPendant_class (by omega)
      (e.symm (Sum.inr ⟨Sum.inl u, ⟨0, hu⟩⟩)) ((e.symm.isPendant_iff _).mpr hp)

/-- Counterexample to literal Theorem 3.12: `cycleGraph 8` (`C_8`) is unicyclic of diameter `4`
and group vertex magic, yet is not isomorphic to any `unicyclicH2`, `unicyclicH4`, or
`unicyclicH6`. -/
theorem thm_3_12_counterexample_cycleGraph_eight :
    (cycleGraph 8).IsUnicyclic ∧ (cycleGraph 8).diam = 4 ∧
      (cycleGraph 8).IsGroupVertexMagic ∧
      ¬ (∃ (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ),
          Nonempty (cycleGraph 8 ≃g unicyclicH2 k q p₁ p₂ p₃)) ∧
      ¬ (∃ p₁ p₂ p₃ p₄ : ℕ, Nonempty (cycleGraph 8 ≃g unicyclicH4 p₁ p₂ p₃ p₄)) ∧
      ¬ (∃ p₁ p₂ p₃ p₄ p₅ : ℕ, Nonempty (cycleGraph 8 ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅)) :=
  ⟨cycleGraph_isUnicyclic_class (by omega), diam_cycleGraph (by omega),
    isGroupVertexMagic_cycleGraph (by omega),
    fun ⟨_, _, _, _, _, he⟩ ↦ unicyclicH2_not_iso_cycleGraph (by omega) he,
    fun ⟨_, _, _, _, he⟩ ↦ unicyclicH4_not_iso_cycleGraph (by omega) he,
    fun ⟨_, _, _, _, _, he⟩ ↦ unicyclicH6_not_iso_cycleGraph (by omega) he⟩

/-- Counterexample to literal Theorem 3.12: `cycleGraph 9` (`C_9`) is unicyclic of diameter `4`
and group vertex magic, yet is not isomorphic to any `unicyclicH2`, `unicyclicH4`, or
`unicyclicH6`. -/
theorem thm_3_12_counterexample_cycleGraph_nine :
    (cycleGraph 9).IsUnicyclic ∧ (cycleGraph 9).diam = 4 ∧
      (cycleGraph 9).IsGroupVertexMagic ∧
      ¬ (∃ (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ),
          Nonempty (cycleGraph 9 ≃g unicyclicH2 k q p₁ p₂ p₃)) ∧
      ¬ (∃ p₁ p₂ p₃ p₄ : ℕ, Nonempty (cycleGraph 9 ≃g unicyclicH4 p₁ p₂ p₃ p₄)) ∧
      ¬ (∃ p₁ p₂ p₃ p₄ p₅ : ℕ, Nonempty (cycleGraph 9 ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅)) :=
  ⟨cycleGraph_isUnicyclic_class (by omega), diam_cycleGraph (by omega),
    isGroupVertexMagic_cycleGraph (by omega),
    fun ⟨_, _, _, _, _, he⟩ ↦ unicyclicH2_not_iso_cycleGraph (by omega) he,
    fun ⟨_, _, _, _, he⟩ ↦ unicyclicH4_not_iso_cycleGraph (by omega) he,
    fun ⟨_, _, _, _, _, he⟩ ↦ unicyclicH6_not_iso_cycleGraph (by omega) he⟩

/-- Parameter characterization for Theorem 3.12 on unicyclic graphs of diameter `4` possessing at
least one pendant vertex. -/
theorem thm_3_12_unicyclic_diam_four_params_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 4)
    (hpend : ∃ v : V, G.IsPendant v) :
    G.IsGroupVertexMagic ↔
      (∃ (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ),
        1 ≤ k ∧ Odd p₂ ∧ Odd p₃ ∧ 2 ≤ p₁ ∧ Odd (k + p₁) ∧
          (∀ i : Fin k, 2 ≤ q i ∧ Even (q i)) ∧
          Nonempty (G ≃g unicyclicH2 k q p₁ p₂ p₃)) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧
        Nonempty (G ≃g unicyclicH4 p₁ p₂ p₃ p₄)) ∨
      (∃ p₁ p₂ p₃ p₄ p₅ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧ Odd p₅ ∧
        Nonempty (G ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅)) := by
  refine ⟨fun hMagic ↦ ?_, fun h ↦ ?_⟩
  · rcases unicyclic_zmod_two_diam_le_four_dichotomy hUni (by omega)
        (hMagic.isVertexMagic (ZMod 2)) with
        ⟨k, hk3, ⟨e⟩⟩ | hSun | ⟨_, k, q, p₁, p₂, p₃, hk, hq, ⟨e⟩⟩
    · obtain ⟨v, hv⟩ := hpend
      exact False.elim (cycleGraph_not_isPendant_class hk3 (e v) ((e.isPendant_iff v).mpr hv))
    · obtain ⟨k, count, hk3, hpos, ⟨e⟩⟩ := isGeneralizedSun_iff_exists_iso_attachPendants.mp hSun
      have hodd : ∀ i : Fin k, Odd (count i) :=
        (attachPendants_cycleGraph_isGroupVertexMagic_iff hk3 count hpos).mp
          (e.isGroupVertexMagic_iff.mp hMagic)
      have hall_pos : ∀ i : Fin k, 1 ≤ count i := fun i ↦ by obtain ⟨r, hr⟩ := hodd i; omega
      have hdk : k / 2 + 2 = 4 := by
        rw [← diam_attachPendants_cycleGraph_of_forall_pos hk3 hall_pos, iso_diam_eq e, hdiam]
      rcases (by omega : k = 4 ∨ k = 5) with rfl | rfl
      · have hc_eq : count = ![count 0, count 1, count 2, count 3] := by
          ext i; fin_cases i <;> rfl
        exact Or.inr (Or.inl ⟨count 0, count 1, count 2, count 3,
          hodd 0, hodd 1, hodd 2, hodd 3,
          ⟨e.trans (attachPendantsCongr (Iso.refl (G := cycleGraph 4))
            fun w ↦ congrFun hc_eq w)⟩⟩)
      · have hc_eq : count = ![count 0, count 1, count 2, count 3, count 4] := by
          ext i; fin_cases i <;> rfl
        exact Or.inr (Or.inr ⟨count 0, count 1, count 2, count 3, count 4,
          hodd 0, hodd 1, hodd 2, hodd 3, hodd 4,
          ⟨e.trans (attachPendantsCongr (Iso.refl (G := cycleGraph 5))
            fun w ↦ congrFun hc_eq w)⟩⟩)
    · obtain ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩ :=
        (cor_3_8_unicyclicH2_params_iff hk hq p₁ p₂ p₃).mp (e.isGroupVertexMagic_iff.mp hMagic)
      exact Or.inl ⟨k, q, p₁, p₂, p₃, hk, ho₂, ho₃, hp₁2, hokp₁, hq_even, ⟨e⟩⟩
  · rcases h with ⟨k, q, p₁, p₂, p₃, hk, ho₂, ho₃, hp₁2, hokp₁, hq_even, ⟨e⟩⟩ |
        ⟨p₁, p₂, p₃, p₄, ho₁, ho₂, ho₃, ho₄, ⟨e⟩⟩ |
        ⟨p₁, p₂, p₃, p₄, p₅, ho₁, ho₂, ho₃, ho₄, ho₅, ⟨e⟩⟩
    · have hq : ∀ i : Fin k, 1 ≤ q i := fun i ↦ by have := (hq_even i).1; omega
      exact e.isGroupVertexMagic_iff.mpr
        ((cor_3_8_unicyclicH2_params_iff hk hq p₁ p₂ p₃).mpr
          ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩)
    · have hp₁ : 0 < p₁ := by obtain ⟨r, hr⟩ := ho₁; omega
      exact e.isGroupVertexMagic_iff.mpr
        ((unicyclicH4_isGroupVertexMagic_iff (by omega)).mpr ⟨ho₁, ho₂, ho₃, ho₄⟩)
    · have hp₁ : 0 < p₁ := by obtain ⟨r, hr⟩ := ho₁; omega
      exact e.isGroupVertexMagic_iff.mpr
        ((unicyclicH6_isGroupVertexMagic_iff (by omega)).mpr ⟨ho₁, ho₂, ho₃, ho₄, ho₅⟩)

/-- Theorem 3.12 (`H_2`, `H_4`, `H_6` form) for unicyclic graphs of diameter `4` possessing at
least one pendant vertex. -/
theorem thm_3_12_unicyclic_diam_four_with_pendant_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 4)
    (hpend : ∃ v : V, G.IsPendant v) :
    G.IsGroupVertexMagic ↔
      (∃ (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ),
        1 ≤ k ∧ (∀ i : Fin k, 1 ≤ q i) ∧ Odd p₂ ∧ Odd p₃ ∧
          (Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 0))) ∧
            (unicyclicH2 k q p₁ p₂ p₃).IsStrongSupportVertex (Sum.inl (Sum.inl 0))) ∧
          (∀ i : Fin k, Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inr i))) ∧
            (unicyclicH2 k q p₁ p₂ p₃).IsStrongSupportVertex (Sum.inl (Sum.inr i))) ∧
          Nonempty (G ≃g unicyclicH2 k q p₁ p₂ p₃)) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧
        Nonempty (G ≃g unicyclicH4 p₁ p₂ p₃ p₄)) ∨
      (∃ p₁ p₂ p₃ p₄ p₅ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧ Odd p₅ ∧
        Nonempty (G ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅)) := by
  rw [thm_3_12_unicyclic_diam_four_params_iff hUni hdiam hpend]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases h with ⟨k, q, p₁, p₂, p₃, hk, ho₂, ho₃, hp₁2, hokp₁, hq_even, ⟨e⟩⟩ | h4 | h6
    · have hq : ∀ i : Fin k, 1 ≤ q i := fun i ↦ by have := (hq_even i).1; omega
      have hMagicH2 := (cor_3_8_unicyclicH2_params_iff hk hq p₁ p₂ p₃).mpr
        ⟨ho₂, ho₃, hp₁2, hokp₁, hq_even⟩
      obtain ⟨_, _, hv1, hu⟩ := (cor_3_8_unicyclicH2_isGroupVertexMagic_iff hk hq p₁ p₂ p₃).mp
        hMagicH2
      exact Or.inl ⟨k, q, p₁, p₂, p₃, hk, hq, ho₂, ho₃, hv1, hu, ⟨e⟩⟩
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h6)
  · rcases h with ⟨k, q, p₁, p₂, p₃, hk, hq, ho₂, ho₃, hv1, hu, ⟨e⟩⟩ | h4 | h6
    · have hp₂_pos : 0 < p₂ := by obtain ⟨r, hr⟩ := ho₂; omega
      have hp₃_pos : 0 < p₃ := by obtain ⟨r, hr⟩ := ho₃; omega
      have hv2 : Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 1))) ∧
          (unicyclicH2 k q p₁ p₂ p₃).IsSupportVertex (Sum.inl (Sum.inl 1)) := by
        have hdeg : (unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 1)) = 2 + p₂ := by
          simpa [cycleGraph_degree_three_le] using
            degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 1
        refine ⟨by rw [hdeg]; obtain ⟨r, hr⟩ := ho₂; exact ⟨r + 1, by omega⟩, ?_⟩
        exact isSupportVertex_iff.mpr ⟨Sum.inr ⟨Sum.inl 1, ⟨0, hp₂_pos⟩⟩,
          (attachPendants_adj_inl_inr _ _ _ _).mpr rfl, isLeaf_attachPendants_inr _ _ _⟩
      have hv3 : Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 2))) ∧
          (unicyclicH2 k q p₁ p₂ p₃).IsSupportVertex (Sum.inl (Sum.inl 2)) := by
        have hdeg : (unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 2)) = 2 + p₃ := by
          simpa [cycleGraph_degree_three_le] using
            degree_stemHub_inl (cycleGraph 3) 0 ![p₁, p₂, p₃] q 2
        refine ⟨by rw [hdeg]; obtain ⟨r, hr⟩ := ho₃; exact ⟨r + 1, by omega⟩, ?_⟩
        exact isSupportVertex_iff.mpr ⟨Sum.inr ⟨Sum.inl 2, ⟨0, hp₃_pos⟩⟩,
          (attachPendants_adj_inl_inr _ _ _ _).mpr rfl, isLeaf_attachPendants_inr _ _ _⟩
      have hMagicH2 := (cor_3_8_unicyclicH2_isGroupVertexMagic_iff hk hq p₁ p₂ p₃).mpr
        ⟨hv2, hv3, hv1, hu⟩
      obtain ⟨ho₂', ho₃', hp₁2, hokp₁, hq_even⟩ :=
        (cor_3_8_unicyclicH2_params_iff hk hq p₁ p₂ p₃).mp hMagicH2
      exact Or.inl ⟨k, q, p₁, p₂, p₃, hk, ho₂', ho₃', hp₁2, hokp₁, hq_even, ⟨e⟩⟩
    · exact Or.inr (Or.inl h4)
    · exact Or.inr (Or.inr h6)

/-- Complete characterization of group vertex magic unicyclic graphs of diameter `4`: `G` is group
vertex magic if and only if `G` is isomorphic to `cycleGraph 8`, `cycleGraph 9`, or one of the
valid diameter-`4` families `unicyclicH2`, `unicyclicH4` (with four odd parameters), or
`unicyclicH6`. -/
theorem thm_3_12_unicyclic_diam_four_isGroupVertexMagic_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hUni : G.IsUnicyclic) (hdiam : G.diam = 4) :
    G.IsGroupVertexMagic ↔
      Nonempty (G ≃g cycleGraph 8) ∨ Nonempty (G ≃g cycleGraph 9) ∨
      (∃ (k : ℕ) (q : Fin k → ℕ) (p₁ p₂ p₃ : ℕ),
        1 ≤ k ∧ (∀ i : Fin k, 1 ≤ q i) ∧ Odd p₂ ∧ Odd p₃ ∧
          (Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inl 0))) ∧
            (unicyclicH2 k q p₁ p₂ p₃).IsStrongSupportVertex (Sum.inl (Sum.inl 0))) ∧
          (∀ i : Fin k, Odd ((unicyclicH2 k q p₁ p₂ p₃).degree (Sum.inl (Sum.inr i))) ∧
            (unicyclicH2 k q p₁ p₂ p₃).IsStrongSupportVertex (Sum.inl (Sum.inr i))) ∧
          Nonempty (G ≃g unicyclicH2 k q p₁ p₂ p₃)) ∨
      (∃ p₁ p₂ p₃ p₄ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧
        Nonempty (G ≃g unicyclicH4 p₁ p₂ p₃ p₄)) ∨
      (∃ p₁ p₂ p₃ p₄ p₅ : ℕ, Odd p₁ ∧ Odd p₂ ∧ Odd p₃ ∧ Odd p₄ ∧ Odd p₅ ∧
        Nonempty (G ≃g unicyclicH6 p₁ p₂ p₃ p₄ p₅)) := by
  by_cases hpend : ∃ v : V, G.IsPendant v
  · rw [thm_3_12_unicyclic_diam_four_with_pendant_iff hUni hdiam hpend]
    obtain ⟨v, hv⟩ := hpend
    refine ⟨fun h ↦ Or.inr (Or.inr h), fun h ↦ ?_⟩
    rcases h with h8 | h9 | hRest
    · obtain ⟨e⟩ := h8
      exact False.elim
        (cycleGraph_not_isPendant_class (by omega) (e v) ((e.isPendant_iff v).mpr hv))
    · obtain ⟨e⟩ := h9
      exact False.elim
        (cycleGraph_not_isPendant_class (by omega) (e v) ((e.isPendant_iff v).mpr hv))
    · exact hRest
  · push Not at hpend
    obtain ⟨m, hm3, ⟨e⟩⟩ := isUnicyclic_and_forall_not_isPendant_iff_iso_cycleGraph.mp
      ⟨hUni, hpend⟩
    have hdk : m / 2 = 4 := by rw [← diam_cycleGraph hm3, iso_diam_eq e, hdiam]
    refine ⟨fun _ ↦ ?_, fun h ↦ ?_⟩
    · rcases (by omega : m = 8 ∨ m = 9) with rfl | rfl
      · exact Or.inl ⟨e⟩
      · exact Or.inr (Or.inl ⟨e⟩)
    · rcases h with h8 | h9 | ⟨k, q, p₁, p₂, p₃, hk, hq, _, _, _, _, ⟨eH2⟩⟩ |
          ⟨p₁, p₂, p₃, p₄, ho₁, _, _, _, ⟨eH4⟩⟩ |
          ⟨p₁, p₂, p₃, p₄, p₅, ho₁, _, _, _, _, ⟨eH6⟩⟩
      · obtain ⟨e8⟩ := h8
        exact e8.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))
      · obtain ⟨e9⟩ := h9
        exact e9.isGroupVertexMagic_iff.mpr (isGroupVertexMagic_cycleGraph (by omega))
      · exact False.elim (hpend (eH2.symm (Sum.inr ⟨Sum.inr ⟨0, hk⟩, ⟨0, hq ⟨0, hk⟩⟩⟩))
          ((eH2.symm.isPendant_iff _).mpr (isPendant_attachPendants_inr _ _ _)))
      · have hp₁ : 0 < p₁ := by obtain ⟨r, hr⟩ := ho₁; omega
        exact False.elim (hpend (eH4.symm (Sum.inr ⟨0, ⟨0, hp₁⟩⟩))
          ((eH4.symm.isPendant_iff _).mpr (isPendant_attachPendants_inr _ _ _)))
      · have hp₁ : 0 < p₁ := by obtain ⟨r, hr⟩ := ho₁; omega
        exact False.elim (hpend (eH6.symm (Sum.inr ⟨0, ⟨0, hp₁⟩⟩))
          ((eH6.symm.isPendant_iff _).mpr (isPendant_attachPendants_inr _ _ _)))

end Papers.arxiv_2303_04588
