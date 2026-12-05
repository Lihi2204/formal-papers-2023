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
public import Papers.arxiv_2312_08265.RandomCliqueModel

import Mathlib.Data.Finset.Powerset
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Combinatorics.SimpleGraph.Counting

/-!
# `F`-Coverings and Expected Copy Counts in `G_{u, m, n}` (`arXiv:2312.08265`)

This module formalizes the `F`-covering upper-bound machinery of Dubroff–Gunby–Narayanan–Spiro,
*Clique Supersaturation* (`Temp_Clique_Supersaturation.tex`,
`arXiv:2312.08265`, SIAM J. Discrete Math. 2025), Subsection 3.1, isolated inside `namespace
Papers.arxiv_2312_08265`.

## Main declarations

- `IsFCovering`, `isFCovering_def`, `isFCovering_iff`: minimal `m`-subset coverings of a subgraph
  `Ftilde ⊆ K_n`.
- `AllCliquesSelected`, `allCliquesSelected_def`: event `ℬ(𝒞)` that all `C ∈ 𝒞` are active.
- `coveringPairsCard`: the random variable `Z(F, G_{u,m,n})`.
- `exists_covering_of_subgraph_le_randomCliqueGraph`: existence of an `Ftilde`-covering for any
  subgraph `Ftilde ⊆ G_{u,m,n}(ω)`.
- `copyCount_le_coveringPairsCard`: deterministic bound
  `N(F, G_{u,m,n}) ≤ Z(F, G_{u,m,n})`.
- `expected_coveringPairsCard_bound`: expected `Z(F, G_{u,m,n})` upper bound
  for `2`-balanced graphs `F`.
- `expected_copyCount_randomCliqueGraph_bound`: expected `N(F, G_{u,m,n})`
  upper bound for `2`-balanced graphs `F`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_08265

open Filter Finset SimpleGraph MeasureTheory ProbabilityTheory
open scoped unitInterval ENNReal NNReal Topology Asymptotics

local instance instIsProbabilityMeasureRandomCliqueExp (u : ℝ) (m n : ℕ) :
    IsProbabilityMeasure (randomCliqueMeasure u m n) := by
  unfold randomCliqueMeasure; infer_instance

/-! ### `F`-Coverings and Expected Copy Count Bounds -/

section FCoveringAndExpectation

/-- A finset `𝒞` of `m`-subsets of `Fin n` is an `Ftilde`-covering if every `C ∈ 𝒞` has
cardinality `m`, every edge of `Ftilde` is contained in some `C ∈ 𝒞`, every `C ∈ 𝒞` contains at
least one edge of `Ftilde`, and distinct `C, C' ∈ 𝒞` have distinct intersections with
`Ftilde.verts`. -/
def IsFCovering {n : ℕ} (m : ℕ) (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (𝒞 : Finset (Finset (Fin n))) : Prop :=
  (∀ C ∈ 𝒞, C.card = m) ∧
    (∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ C ∈ 𝒞, u ∈ C ∧ v ∈ C) ∧
    (∀ C ∈ 𝒞, ∃ u v : Fin n, Ftilde.Adj u v ∧ u ∈ C ∧ v ∈ C) ∧
    (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
      (C : Set (Fin n)) ∩ Ftilde.verts ≠ (C' : Set (Fin n)) ∩ Ftilde.verts)

/-- Definitional unfolding of `IsFCovering`. -/
lemma isFCovering_def {n : ℕ} (m : ℕ) (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (𝒞 : Finset (Finset (Fin n))) :
    IsFCovering m Ftilde 𝒞 =
      ((∀ C ∈ 𝒞, C.card = m) ∧
        (∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ C ∈ 𝒞, u ∈ C ∧ v ∈ C) ∧
        (∀ C ∈ 𝒞, ∃ u v : Fin n, Ftilde.Adj u v ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
          (C : Set (Fin n)) ∩ Ftilde.verts ≠ (C' : Set (Fin n)) ∩ Ftilde.verts)) := rfl

/-- Characterization of `IsFCovering`. -/
@[simp]
theorem isFCovering_iff {n : ℕ} (m : ℕ) (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (𝒞 : Finset (Finset (Fin n))) :
    IsFCovering m Ftilde 𝒞 ↔
      (∀ C ∈ 𝒞, C.card = m) ∧
        (∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ C ∈ 𝒞, u ∈ C ∧ v ∈ C) ∧
        (∀ C ∈ 𝒞, ∃ u v : Fin n, Ftilde.Adj u v ∧ u ∈ C ∧ v ∈ C) ∧
        (∀ C ∈ 𝒞, ∀ C' ∈ 𝒞, C ≠ C' →
          (C : Set (Fin n)) ∩ Ftilde.verts ≠ (C' : Set (Fin n)) ∩ Ftilde.verts) :=
  Iff.rfl

/-- Event `ℬ(𝒞)` that every `m`-subset `C ∈ 𝒞` is selected in `ω`. -/
def AllCliquesSelected {n : ℕ} (m : ℕ) (𝒞 : Finset (Finset (Fin n)))
    (ω : CliqueSampleSpace n m) : Prop :=
  ∀ C ∈ 𝒞, ∃ hC : C.card = m, ω ⟨C, hC⟩ = true

/-- Definitional unfolding of `AllCliquesSelected`. -/
lemma allCliquesSelected_def {n : ℕ} (m : ℕ) (𝒞 : Finset (Finset (Fin n)))
    (ω : CliqueSampleSpace n m) :
    AllCliquesSelected m 𝒞 ω = (∀ C ∈ 𝒞, ∃ hC : C.card = m, ω ⟨C, hC⟩ = true) := rfl

/-- The number `Z(F, G_{u,m,n})` of pairs `(Ftilde, 𝒞)` where `Ftilde` is a subgraph of `K_n`
isomorphic to `F` and `𝒞` is an `Ftilde`-covering with every `C ∈ 𝒞` selected in `ω`. -/
noncomputable def coveringPairsCard {W : Type*} (F : SimpleGraph W)
    {n : ℕ} (m : ℕ) (ω : CliqueSampleSpace n m) : ℕ :=
  Set.ncard {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
    Nonempty (F ≃g p.1.coe) ∧ IsFCovering m p.1 p.2 ∧ AllCliquesSelected m p.2 ω}

/-- Every subgraph `H` of `randomCliqueGraph m ω` admits an `H.map (Hom.ofLE le_top)`-covering
whose cliques are all selected in `ω`. -/
lemma exists_covering_of_subgraph_le_randomCliqueGraph {n m : ℕ}
    {ω : CliqueSampleSpace n m} (H : (randomCliqueGraph m ω).Subgraph) :
    let Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph := H.map (Hom.ofLE le_top)
    ∃ 𝒞 : Finset (Finset (Fin n)), IsFCovering m Ftilde 𝒞 ∧ AllCliquesSelected m 𝒞 ω := by
  classical
  intro Ftilde
  have hadj_iff : ∀ u v : Fin n, Ftilde.Adj u v ↔ H.Adj u v := fun u v ↦ by
    simp [Ftilde, Subgraph.map_adj]
  have hex_edge (e : Ftilde.edgeSet) : ∃ u v : Fin n, Ftilde.Adj u v ∧ s(u, v) = e.1 := by
    induction e with | mk s hs => induction s using Sym2.ind with | _ u v => exact ⟨u, v, hs, rfl⟩
  let witness (e : Ftilde.edgeSet) : {C : Finset (Fin n) // C.card = m} :=
    let u := (hex_edge e).choose; let v := (hex_edge e).choose_spec.choose
    (H.adj_sub ((hadj_iff u v).mp (hex_edge e).choose_spec.choose_spec.1)).2.choose
  have hwitness_spec (e : Ftilde.edgeSet) :
      ω (witness e) = true ∧ ∀ x ∈ e.1, x ∈ (witness e).1 := by
    let u := (hex_edge e).choose; let v := (hex_edge e).choose_spec.choose
    have hsp := (H.adj_sub ((hadj_iff u v).mp
      (hex_edge e).choose_spec.choose_spec.1)).2.choose_spec
    refine ⟨hsp.1, fun x hx ↦ ?_⟩
    rw [← (hex_edge e).choose_spec.choose_spec.2, Sym2.mem_iff] at hx
    rcases hx with rfl | rfl
    · exact hsp.2.1
    · exact hsp.2.2
  let 𝒞₀ : Finset (Finset (Fin n)) := Finset.univ.image (fun e : Ftilde.edgeSet ↦ (witness e).1)
  have h𝒞₀_cov : ∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ C ∈ 𝒞₀, u ∈ C ∧ v ∈ C := by
    intro u v huv; let e : Ftilde.edgeSet := ⟨s(u, v), huv⟩
    exact ⟨(witness e).1, Finset.mem_image_of_mem _ (Finset.mem_univ e),
      (hwitness_spec e).2 u (Sym2.mem_mk_left u v), (hwitness_spec e).2 v (Sym2.mem_mk_right u v)⟩
  let CovProp (𝒞 : Finset (Finset (Fin n))) : Prop :=
    𝒞 ⊆ 𝒞₀ ∧ ∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ C ∈ 𝒞, u ∈ C ∧ v ∈ C
  have hmin : ∀ k : ℕ, ∀ 𝒞 : Finset (Finset (Fin n)), #𝒞 = k → CovProp 𝒞 →
      ∃ 𝒞' : Finset (Finset (Fin n)), CovProp 𝒞' ∧ ∀ C ∈ 𝒞', ¬CovProp (𝒞'.erase C) := by
    intro k; refine Nat.strong_induction_on k fun k ih 𝒞 hk h𝒞 ↦ ?_
    by_cases hred : ∃ C ∈ 𝒞, CovProp (𝒞.erase C)
    · obtain ⟨C, hC, h𝒞'⟩ := hred
      exact ih #(𝒞.erase C) (by rw [← hk]; exact Finset.card_erase_lt_of_mem hC) (𝒞.erase C) rfl h𝒞'
    · push Not at hred; exact ⟨𝒞, h𝒞, hred⟩
  obtain ⟨𝒞, ⟨h𝒞_sub, h𝒞_cov⟩, h𝒞_min⟩ := hmin #𝒞₀ 𝒞₀ rfl ⟨Subset.refl _, h𝒞₀_cov⟩
  refine ⟨𝒞, ⟨fun C hC ↦ ?_, h𝒞_cov, fun C hC ↦ ?_, fun C hC C' hC' hne heq ↦ ?_⟩, fun C hC ↦ ?_⟩
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (h𝒞_sub hC); exact (witness e).2
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (h𝒞_sub hC)
    induction e with | mk s hs => induction s using Sym2.ind with | _ u v =>
      exact ⟨u, v, hs, (hwitness_spec ⟨s(u, v), hs⟩).2 u (Sym2.mem_mk_left u v),
        (hwitness_spec ⟨s(u, v), hs⟩).2 v (Sym2.mem_mk_right u v)⟩
  · refine h𝒞_min C hC ⟨(Finset.erase_subset C 𝒞).trans h𝒞_sub, fun u v huv ↦ ?_⟩
    obtain ⟨D, hD, huD, hvD⟩ := h𝒞_cov huv
    by_cases hDC : D = C
    · subst hDC
      have huC' : u ∈ (C' : Set (Fin n)) ∩ Ftilde.verts := heq ▸ ⟨huD, Ftilde.edge_vert huv⟩
      have hvC' : v ∈ (C' : Set (Fin n)) ∩ Ftilde.verts := heq ▸ ⟨hvD, Ftilde.edge_vert huv.symm⟩
      exact ⟨C', Finset.mem_erase.mpr ⟨hne.symm, hC'⟩, huC'.1, hvC'.1⟩
    · exact ⟨D, Finset.mem_erase.mpr ⟨hDC, hD⟩, huD, hvD⟩
  · obtain ⟨e, _, rfl⟩ := Finset.mem_image.mp (h𝒞_sub hC)
    exact ⟨(witness e).2, (hwitness_spec e).1⟩

/-- **Covering upper bound on `F`-copies**: for every sample `ω`,
`(randomCliqueGraph m ω).copyCount F ≤ coveringPairsCard F m ω`. -/
theorem copyCount_le_coveringPairsCard {W : Type*} (F : SimpleGraph W)
    {n : ℕ} (m : ℕ) (ω : CliqueSampleSpace n m) :
    (randomCliqueGraph m ω).copyCount F ≤ coveringPairsCard F m ω := by
  classical
  have hcopy_le : (randomCliqueGraph m ω).copyCount F ≤
      #(Finset.univ.filter fun H : (randomCliqueGraph m ω).Subgraph ↦ Nonempty (F ≃g H.coe)) := by
    unfold copyCount; convert le_rfl
  refine hcopy_le.trans ?_
  rw [coveringPairsCard, ← Set.ncard_coe_finset, ← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  let G := randomCliqueGraph m ω
  let ι : G →g (⊤ : SimpleGraph (Fin n)) := Hom.ofLE le_top
  refine Nat.card_le_card_of_injective
    (fun H : ↑(Finset.univ.filter fun H : G.Subgraph ↦ Nonempty (F ≃g H.coe) : Set G.Subgraph) ↦
      let hex := exists_covering_of_subgraph_le_randomCliqueGraph (n := n) (m := m) (ω := ω) H.1
      (⟨(H.1.map ι, Classical.choose hex), by
        have hH := Finset.mem_filter.mp H.2
        have hiso : H.1.coe ≃g (H.1.map ι).coe :=
          Copy.isoSubgraphMap ⟨ι, Function.injective_id⟩ H.1
        exact ⟨⟨hH.2.some.trans hiso⟩, Classical.choose_spec hex⟩⟩ :
        {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) //
          Nonempty (F ≃g p.1.coe) ∧ IsFCovering m p.1 p.2 ∧ AllCliquesSelected m p.2 ω}))
    (fun H₁ H₂ heq ↦ Subtype.ext ?_)
  have hmap : H₁.1.map ι = H₂.1.map ι := congrArg (fun p ↦ p.1.1) heq
  ext u v
  · have h1 := Set.ext_iff.mp (congrArg Subgraph.verts hmap) u
    simpa [Subgraph.map_verts, ι] using h1
  · have h1 := congrArg (fun K ↦ K.Adj u v) hmap
    simpa [Subgraph.map_adj, ι] using iff_of_eq h1

private def IsValidCoveringType {n : ℕ} (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph)
    (𝒜 : Finset (Finset (Fin n))) : Prop :=
  (∀ A ∈ 𝒜, (A : Set (Fin n)) ⊆ Ftilde.verts) ∧
    (∀ ⦃u v : Fin n⦄, Ftilde.Adj u v → ∃ A ∈ 𝒜, u ∈ A ∧ v ∈ A) ∧
    (∀ A ∈ 𝒜, ∃ u v : Fin n, Ftilde.Adj u v ∧ u ∈ A ∧ v ∈ A)

private noncomputable def coveringWeight (u : ℝ) (m n : ℕ)
    (𝒜 : Finset (Finset (Fin n))) : ℝ :=
  u ^ #𝒜 * ((m : ℝ) / (n : ℝ)) ^ (∑ A ∈ 𝒜, #A)

private lemma sym2_pair_lift_injective {α : Type*} [DecidableEq α] :
    Function.Injective (Sym2.lift ⟨fun x y : α ↦ ({x, y} : Finset α),
      fun _ _ ↦ Finset.pair_comm _ _⟩) := by
  intro e₁ e₂
  refine Sym2.ind (fun a₁ b₁ ↦ Sym2.ind (fun a₂ b₂ heq ↦ ?_) e₂) e₁
  simp only [Sym2.lift_mk] at heq
  have ha₁ : a₁ ∈ ({a₂, b₂} : Finset α) := heq ▸ Finset.mem_insert_self _ _
  have hb₁ : b₁ ∈ ({a₂, b₂} : Finset α) :=
    heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
  simp only [Finset.mem_insert, Finset.mem_singleton] at ha₁ hb₁
  rcases ha₁ with h1 | h1 <;> rcases hb₁ with h2 | h2
  · rw [h1, h2] at heq ⊢
    have hb₂ : b₂ ∈ ({a₂, b₂} : Finset α) := by simp
    rw [← heq] at hb₂; simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at hb₂; rw [hb₂]
  · rw [h1, h2]
  · rw [h1, h2]; exact Sym2.eq_swap
  · rw [h1, h2] at heq ⊢
    have ha₂ : a₂ ∈ ({a₂, b₂} : Finset α) := by simp
    rw [← heq] at ha₂; simp only [Finset.mem_insert, Finset.mem_singleton, or_self] at ha₂; rw [ha₂]

private lemma ncard_edgeSet_iso_coe {W : Type*} {F : SimpleGraph W}
    {n : ℕ} {Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph} (φ : F ≃g Ftilde.coe) :
    Ftilde.coe.edgeSet.ncard = F.edgeSet.ncard := by
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  refine Nat.card_congr (Equiv.ofBijective φ.symm.toCopy.mapEdgeSet
    ⟨φ.symm.toCopy.mapEdgeSet.injective, fun ⟨e, he⟩ ↦ ?_⟩)
  induction e using Sym2.ind with | _ a b =>
  exact ⟨⟨s(φ a, φ b), φ.map_rel_iff.mpr he⟩, Subtype.ext (by simp [Copy.mapEdgeSet])⟩

private lemma coveringWeight_le_of_valid {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {n m : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) {u : ℝ} (hu : 0 < u)
    (hum2 : u * (m : ℝ) ^ 2 < (n : ℝ) ^ 2)
    (hcrit : 1 < u * ((m : ℝ) / (n : ℝ)) ^
      (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)))
    {Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph} (φ : F ≃g Ftilde.coe)
    {𝒜 : Finset (Finset (Fin n))} (h𝒜 : IsValidCoveringType Ftilde 𝒜) :
    coveringWeight u m n 𝒜 ≤ (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by
  classical
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmn_pos : (0 : ℝ) < (m : ℝ) / (n : ℝ) := div_pos (Nat.cast_pos.mpr hm1) hn_pos
  have hmn_le1 : (m : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (by exact_mod_cast hmn)
  have hum2_lt1 : u * ((m : ℝ) / (n : ℝ)) ^ 2 < 1 := by
    rw [div_pow, ← mul_div_assoc, div_lt_one (pow_pos hn_pos 2)]; exact hum2
  let pot (ℬ : Finset (Finset (Fin n))) : ℕ :=
    #ℬ + (Fintype.card W).choose 2 * ∑ D ∈ ℬ, (#D - 2)
  have main_ind : ∀ k : ℕ, ∀ ℬ : Finset (Finset (Fin n)),
      pot ℬ = k → IsValidCoveringType Ftilde ℬ →
        coveringWeight u m n ℬ ≤ (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by
    intro k; refine Nat.strong_induction_on k fun k ih ℬ hk hℬ ↦ ?_
    obtain ⟨hℬ_sub, hℬ_cov, hℬ_edge⟩ := hℬ
    by_cases hover_ex : ∃ A ∈ ℬ, ∃ B ∈ ℬ, A ≠ B ∧ 2 ≤ #(A ∩ B)
    · obtain ⟨A, hA, B, hB, hAB, hI2⟩ := hover_ex
      let ℬ' : Finset (Finset (Fin n)) := ((ℬ.erase A).erase B) ∪ {A ∪ B}
      have hB_eraseA : B ∈ ℬ.erase A := Finset.mem_erase.mpr ⟨hAB.symm, hB⟩
      have hcard_er : #((ℬ.erase A).erase B) + 2 = #ℬ := by
        rw [Finset.card_erase_of_mem hB_eraseA, Finset.card_erase_of_mem hA]
        have := Finset.card_pos.mpr ⟨A, hA⟩
        have hpos2 := Finset.card_pos.mpr ⟨B, hB_eraseA⟩
        rw [Finset.card_erase_of_mem hA] at hpos2; omega
      have hsum_er : (∑ D ∈ (ℬ.erase A).erase B, #D) + #(A ∪ B) + #(A ∩ B) = ∑ D ∈ ℬ, #D := by
        have h1 := Finset.add_sum_erase (ℬ.erase A) Finset.card hB_eraseA
        have h2 := Finset.add_sum_erase ℬ Finset.card hA
        have h3 := Finset.card_union_add_card_inter A B; omega
      have hsum2_ℬ' : (∑ D ∈ ℬ', (#D - 2)) ≤ ∑ D ∈ ℬ, (#D - 2) := by
        have h1 := Finset.sum_union_inter
          (s₁ := (ℬ.erase A).erase B) (s₂ := {A ∪ B}) (f := fun D ↦ #D - 2)
        dsimp only [ℬ']; simp only [Finset.sum_singleton] at h1
        have h2 := Finset.add_sum_erase (ℬ.erase A) (fun D ↦ #D - 2) hB_eraseA
        have h3 := Finset.add_sum_erase ℬ (fun D ↦ #D - 2) hA
        have h4 := Finset.card_union_add_card_inter A B; omega
      have hℬ'_valid : IsValidCoveringType Ftilde ℬ' := by
        refine ⟨fun D hD ↦ ?_, fun x y hxy ↦ ?_, fun D hD ↦ ?_⟩
        · dsimp only [ℬ'] at hD; rw [Finset.union_singleton, Finset.mem_insert] at hD
          rcases hD with rfl | hD
          · rw [Finset.coe_union]; exact Set.union_subset (hℬ_sub A hA) (hℬ_sub B hB)
          · exact hℬ_sub D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))
        · obtain ⟨D, hD, hxD, hyD⟩ := hℬ_cov hxy
          by_cases hDA : D = A
          · subst hDA; exact ⟨D ∪ B, by simp [ℬ'],
              Finset.mem_union.mpr (Or.inl hxD), Finset.mem_union.mpr (Or.inl hyD)⟩
          · by_cases hDB : D = B
            · subst hDB; exact ⟨A ∪ D, by simp [ℬ'],
                Finset.mem_union.mpr (Or.inr hxD), Finset.mem_union.mpr (Or.inr hyD)⟩
            · refine ⟨D, ?_, hxD, hyD⟩
              dsimp only [ℬ']; rw [Finset.union_singleton, Finset.mem_insert]
              exact Or.inr (Finset.mem_erase.mpr ⟨hDB, Finset.mem_erase.mpr ⟨hDA, hD⟩⟩)
        · dsimp only [ℬ'] at hD; rw [Finset.union_singleton, Finset.mem_insert] at hD
          rcases hD with rfl | hD
          · obtain ⟨x, y, hxy, hxA, hyA⟩ := hℬ_edge A hA
            exact ⟨x, y, hxy, Finset.mem_union.mpr (Or.inl hxA), Finset.mem_union.mpr (Or.inl hyA)⟩
          · exact hℬ_edge D (Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hD))
      have hnn : 0 ≤ u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D := by positivity
      by_cases hAB_mem : A ∪ B ∈ (ℬ.erase A).erase B
      · have hℬ'_eq : ℬ' = (ℬ.erase A).erase B :=
          Finset.union_eq_left.mpr (Finset.singleton_subset_iff.mpr hAB_mem)
        have hcard_ℬ' : #ℬ = #ℬ' + 2 := by rw [hℬ'_eq]; omega
        have hpot_lt : pot ℬ' < k := by
          rw [← hk]; dsimp only [pot]
          have := Nat.mul_le_mul_left ((Fintype.card W).choose 2) hsum2_ℬ'; omega
        have hsum_eq2 : (∑ D ∈ ℬ', #D) + (#A + #B) = ∑ D ∈ ℬ, #D := by
          have h3 := Finset.card_union_add_card_inter A B; rw [hℬ'_eq]; omega
        have hAB4 : 4 ≤ #A + #B := by
          have h3 := Finset.card_union_add_card_inter A B
          have : #(A ∩ B) ≤ #(A ∪ B) := Finset.card_le_card Finset.inter_subset_union
          omega
        have hm_pow2 : ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ, #D) ≤
            ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ', #D) * ((m : ℝ) / (n : ℝ)) ^ 4 := by
          rw [← hsum_eq2, pow_add]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_of_le_one hmn_pos.le hmn_le1 hAB4) (by positivity)
        have hstep2 : u ^ 2 * ((m : ℝ) / (n : ℝ)) ^ 4 ≤ 1 := by
          have hsq : u ^ 2 * ((m : ℝ) / (n : ℝ)) ^ 4 = (u * ((m : ℝ) / (n : ℝ)) ^ 2) ^ 2 := by ring
          rw [hsq]
          exact pow_le_one₀ (by positivity) hum2_lt1.le
        have hw_le : coveringWeight u m n ℬ ≤ coveringWeight u m n ℬ' := by
          unfold coveringWeight
          calc u ^ #ℬ * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ, #D
              ≤ (u ^ #ℬ' * u ^ 2) * (((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ', #D) *
                  ((m : ℝ) / (n : ℝ)) ^ 4) := by
                rw [hcard_ℬ', pow_add]; gcongr
            _ = (u ^ 2 * ((m : ℝ) / (n : ℝ)) ^ 4) *
                  (u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D) := by ring
            _ ≤ 1 * (u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D) :=
                mul_le_mul_of_nonneg_right hstep2 hnn
            _ = u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D := one_mul _
        exact hw_le.trans (ih (pot ℬ') hpot_lt ℬ' rfl hℬ'_valid)
      · have hcard_ℬ' : #ℬ = #ℬ' + 1 := by
          dsimp only [ℬ']; rw [Finset.union_singleton, Finset.card_insert_of_notMem hAB_mem]; omega
        have hsum_ℬ'_le : (∑ D ∈ ℬ', #D) + #(A ∩ B) ≤ ∑ D ∈ ℬ, #D := by
          have h1 := Finset.sum_union_inter
            (s₁ := (ℬ.erase A).erase B) (s₂ := {A ∪ B}) (f := Finset.card)
          dsimp only [ℬ']; simp only [Finset.sum_singleton] at h1; omega
        have hpot_lt : pot ℬ' < k := by
          rw [← hk]; dsimp only [pot]
          have := Nat.mul_le_mul_left ((Fintype.card W).choose 2) hsum2_ℬ'; omega
        have hm_pow : ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ, #D) ≤
            ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ', #D) * ((m : ℝ) / (n : ℝ)) ^ #(A ∩ B) := by
          rw [← pow_add]; exact pow_le_pow_of_le_one hmn_pos.le hmn_le1 hsum_ℬ'_le
        have hstep : u * ((m : ℝ) / (n : ℝ)) ^ #(A ∩ B) ≤ 1 :=
          (mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hmn_pos.le hmn_le1 hI2) hu.le).trans
            hum2_lt1.le
        have hw_le : coveringWeight u m n ℬ ≤ coveringWeight u m n ℬ' := by
          unfold coveringWeight
          calc u ^ #ℬ * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ, #D
              ≤ (u ^ #ℬ' * u) * (((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ', #D) *
                  ((m : ℝ) / (n : ℝ)) ^ #(A ∩ B)) := by
                rw [hcard_ℬ', pow_succ]; gcongr
            _ = (u * ((m : ℝ) / (n : ℝ)) ^ #(A ∩ B)) *
                  (u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D) := by ring
            _ ≤ 1 * (u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D) :=
                mul_le_mul_of_nonneg_right hstep hnn
            _ = u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ', #D := one_mul _
        exact hw_le.trans (ih (pot ℬ') hpot_lt ℬ' rfl hℬ'_valid)
    by_cases hbig : ∃ A ∈ ℬ, 3 ≤ #A
    · obtain ⟨A, hA, hA3⟩ := hbig
      let J : (⊤ : SimpleGraph (Fin n)).Subgraph := Ftilde.induce (A : Set (Fin n))
      let ℰ : Finset (Finset (Fin n)) :=
        J.edgeSet.toFinset.image (Sym2.lift ⟨fun x y ↦ ({x, y} : Finset (Fin n)),
          fun _ _ ↦ Finset.pair_comm _ _⟩)
      have hℰ_card : #ℰ = J.coe.edgeSet.ncard := by
        rw [Finset.card_image_of_injective _ sym2_pair_lift_injective, ← Set.ncard_coe_finset,
          Set.coe_toFinset, ← J.image_coe_edgeSet_coe]
        exact Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective)
      have hℰ_mem_iff : ∀ D : Finset (Fin n), D ∈ ℰ ↔
          ∃ x ∈ A, ∃ y ∈ A, Ftilde.Adj x y ∧ D = {x, y} := by
        intro D; dsimp only [ℰ]; rw [Finset.mem_image]
        refine ⟨?_, ?_⟩
        · rintro ⟨e, he, rfl⟩; rw [Set.mem_toFinset] at he
          induction e using Sym2.ind with | _ x y =>
          simp only [J, Subgraph.mem_edgeSet, Subgraph.induce_adj] at he
          exact ⟨x, he.1, y, he.2.1, he.2.2, rfl⟩
        · rintro ⟨x, hx, y, hy, hxy, rfl⟩
          exact ⟨s(x, y), Set.mem_toFinset.mpr
            (by simp [J, Subgraph.mem_edgeSet, Subgraph.induce_adj, hx, hy, hxy]), rfl⟩
      have hℰ_disj : Disjoint (ℬ.erase A) ℰ := by
        rw [Finset.disjoint_left]; intro D hD_er hD_ℰ
        obtain ⟨hDA, hDℬ⟩ := Finset.mem_erase.mp hD_er
        obtain ⟨x, hxA, y, hyA, hxy, hDeq⟩ := (hℰ_mem_iff D).mp hD_ℰ
        have h2 : 2 ≤ #(D ∩ A) := by
          rw [hDeq, ← Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ hxy))]
          exact Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> exact Finset.mem_inter.mpr ⟨by simp, ‹_›⟩
        exact hover_ex ⟨D, hDℬ, A, hA, hDA, h2⟩
      have hℰ_pos : 1 ≤ #ℰ := by
        obtain ⟨x, y, hxy, hxA, hyA⟩ := hℬ_edge A hA
        exact Finset.card_pos.mpr ⟨{x, y}, (hℰ_mem_iff {x, y}).mpr ⟨x, hxA, y, hyA, hxy, rfl⟩⟩
      let ℬ' : Finset (Finset (Fin n)) := (ℬ.erase A) ∪ ℰ
      have hcard_ℬ' : #ℬ' + 1 = #ℬ + #ℰ := by
        dsimp only [ℬ']; rw [Finset.card_union_of_disjoint hℰ_disj, Finset.card_erase_of_mem hA]
        have := Finset.card_pos.mpr ⟨A, hA⟩; omega
      have hsum_ℬ' : (∑ D ∈ ℬ', #D) + #A = (∑ D ∈ ℬ, #D) + 2 * #ℰ := by
        dsimp only [ℬ']; rw [Finset.sum_union hℰ_disj]
        have := Finset.add_sum_erase ℬ Finset.card hA
        have hsum_ℰ : ∑ D ∈ ℰ, #D = 2 * #ℰ := by
          have : ∀ D ∈ ℰ, #D = 2 := fun D hD ↦ by
            obtain ⟨x, _, y, _, hxy, rfl⟩ := (hℰ_mem_iff D).mp hD
            exact Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ hxy))
          rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]
        omega
      have hsum2_ℬ' : (∑ D ∈ ℬ', (#D - 2)) + (#A - 2) = ∑ D ∈ ℬ, (#D - 2) := by
        dsimp only [ℬ']; rw [Finset.sum_union hℰ_disj]
        have := Finset.add_sum_erase ℬ (fun D ↦ #D - 2) hA
        have hsum2_ℰ : ∑ D ∈ ℰ, (#D - 2) = 0 := Finset.sum_eq_zero fun D hD ↦ by
          obtain ⟨x, _, y, _, hxy, rfl⟩ := (hℰ_mem_iff D).mp hD
          rw [Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ hxy)), tsub_self]
        omega
      have hF_le : F.edgeSet.ncard ≤ (Fintype.card W).choose 2 := by
        rw [← F.coe_edgeFinset, Set.ncard_coe_finset]; exact F.card_edgeFinset_le_card_choose_two
      have hℰ_le_choose : #ℰ ≤ (Fintype.card W).choose 2 := by
        let f_v : J.verts → Ftilde.verts := fun v ↦ ⟨v.1, hℬ_sub A hA v.2⟩
        have hinj_v : Function.Injective f_v :=
          fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : Ftilde.verts → Fin n) h)
        have himg : J.coe.edgeSet.image (Sym2.map f_v) ⊆ Ftilde.coe.edgeSet := by
          rintro _ ⟨e, he, rfl⟩; induction e using Sym2.ind with | _ a b => exact he.2.2
        have hsub_le : J.coe.edgeSet.ncard ≤ Ftilde.coe.edgeSet.ncard :=
          (Set.ncard_image_of_injective J.coe.edgeSet (Sym2.map.injective hinj_v)).symm.trans_le
            (Set.ncard_le_ncard himg)
        rw [hℰ_card]; rw [ncard_edgeSet_iso_coe φ] at hsub_le; omega
      have hpot_lt : pot ℬ' < k := by
        rw [← hk]; dsimp only [pot]
        have h1 : (Fintype.card W).choose 2 * (∑ D ∈ ℬ', (#D - 2)) + (Fintype.card W).choose 2 ≤
            (Fintype.card W).choose 2 * ∑ D ∈ ℬ, (#D - 2) := by
          rw [← hsum2_ℬ', Nat.mul_add]
          exact Nat.add_le_add_left (Nat.le_mul_of_pos_right _ (by omega : 1 ≤ #A - 2)) _
        omega
      have hℬ'_valid : IsValidCoveringType Ftilde ℬ' := by
        refine ⟨fun D hD ↦ ?_, fun x y hxy ↦ ?_, fun D hD ↦ ?_⟩
        · dsimp only [ℬ'] at hD; rcases Finset.mem_union.mp hD with hD | hD
          · exact hℬ_sub D (Finset.mem_of_mem_erase hD)
          · obtain ⟨x, hxA, y, hyA, _, rfl⟩ := (hℰ_mem_iff D).mp hD
            intro z hz; simp only [Finset.coe_pair, Set.mem_insert_iff, Set.mem_singleton_iff] at hz
            rcases hz with rfl | rfl
            · exact hℬ_sub A hA hxA
            · exact hℬ_sub A hA hyA
        · obtain ⟨D, hD, hxD, hyD⟩ := hℬ_cov hxy
          by_cases hDA : D = A
          · subst hDA; exact ⟨{x, y}, Finset.mem_union.mpr (Or.inr
              ((hℰ_mem_iff {x, y}).mpr ⟨x, hxD, y, hyD, hxy, rfl⟩)),
              Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
          · exact ⟨D, Finset.mem_union.mpr (Or.inl (Finset.mem_erase.mpr ⟨hDA, hD⟩)), hxD, hyD⟩
        · dsimp only [ℬ'] at hD; rcases Finset.mem_union.mp hD with hD | hD
          · exact hℬ_edge D (Finset.mem_of_mem_erase hD)
          · obtain ⟨x, _, y, _, hxy, rfl⟩ := (hℰ_mem_iff D).mp hD
            exact ⟨x, y, hxy, Finset.mem_insert_self _ _,
              Finset.mem_insert_of_mem (Finset.mem_singleton_self _)⟩
      have hw_le : coveringWeight u m n ℬ ≤ coveringWeight u m n ℬ' := by
        unfold coveringWeight
        have hc1 : #ℬ' = #ℬ + (#ℰ - 1) := by omega
        have hsumR : ((∑ D ∈ ℬ', #D : ℕ) : ℝ) =
            ((∑ D ∈ ℬ, #D : ℕ) : ℝ) + (2 * (#ℰ : ℝ) - (#A : ℝ)) := by
          have hR : (((∑ D ∈ ℬ', #D) + #A : ℕ) : ℝ) = (((∑ D ∈ ℬ, #D) + 2 * #ℰ : ℕ) : ℝ) :=
            congrArg Nat.cast hsum_ℬ'
          push_cast at hR ⊢; linarith
        have hrew : u ^ #ℬ' * ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ', #D) =
            (u ^ #ℬ * ((m : ℝ) / (n : ℝ)) ^ (∑ D ∈ ℬ, #D)) *
              (u ^ (#ℰ - 1) * ((m : ℝ) / (n : ℝ)) ^ (2 * (#ℰ : ℝ) - (#A : ℝ))) := by
          rw [hc1, pow_add, ← Real.rpow_natCast ((m : ℝ) / (n : ℝ)) (∑ D ∈ ℬ', #D),
            ← Real.rpow_natCast ((m : ℝ) / (n : ℝ)) (∑ D ∈ ℬ, #D), hsumR,
            Real.rpow_add hmn_pos]; ring
        have hfactor : 1 ≤ u ^ (#ℰ - 1) * ((m : ℝ) / (n : ℝ)) ^ (2 * (#ℰ : ℝ) - (#A : ℝ)) := by
          by_cases hℰ1 : #ℰ = 1
          · rw [hℰ1]; simp only [tsub_self, pow_zero, one_mul, Nat.cast_one, mul_one]
            have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
            exact Real.one_le_rpow_of_pos_of_le_one_of_nonpos hmn_pos hmn_le1 (by linarith)
          · have hℰ2 : 2 ≤ #ℰ := by omega
            let S_W : Finset W := A.attach.image fun x ↦ φ.symm ⟨x.1, hℬ_sub A hA x.2⟩
            have hSW_card : #S_W = #A := by
              rw [Finset.card_image_of_injective A.attach (fun _ _ h ↦ Subtype.ext
                (congrArg (Subtype.val : Ftilde.verts → Fin n) (φ.symm.injective h))),
                Finset.card_attach]
            have hSW_edges : #ℰ ≤ ((⊤ : F.Subgraph).induce (S_W : Set W)).coe.edgeSet.ncard := by
              rw [hℰ_card]
              let g_edge : J.coe.edgeSet → ((⊤ : F.Subgraph).induce (S_W : Set W)).coe.edgeSet :=
                fun e ↦ ⟨Sym2.map (fun x : J.verts ↦ (⟨φ.symm ⟨x.1, hℬ_sub A hA x.2⟩,
                  Finset.mem_coe.mpr (Finset.mem_image.mpr
                    ⟨⟨x.1, x.2⟩, Finset.mem_attach _ _, rfl⟩)⟩ : S_W)) e.1, by
                  rcases e with ⟨e, he⟩; induction e using Sym2.ind with | _ a b =>
                  let a' : S_W := ⟨φ.symm ⟨a.1, hℬ_sub A hA a.2⟩,
                    Finset.mem_coe.mpr
                      (Finset.mem_image.mpr ⟨⟨a.1, a.2⟩, Finset.mem_attach _ _, rfl⟩)⟩
                  let b' : S_W := ⟨φ.symm ⟨b.1, hℬ_sub A hA b.2⟩,
                    Finset.mem_coe.mpr
                      (Finset.mem_image.mpr ⟨⟨b.1, b.2⟩, Finset.mem_attach _ _, rfl⟩)⟩
                  refine ⟨a'.2, b'.2, φ.symm.map_rel_iff.mpr ?_⟩
                  exact (Ftilde.coe_adj ⟨a.1, hℬ_sub A hA a.2⟩ ⟨b.1, hℬ_sub A hA b.2⟩).mpr he.2.2⟩
              have hcard_le := Fintype.card_le_of_injective g_edge fun e₁ e₂ h ↦ by
                rcases e₁ with ⟨e₁, he₁⟩; rcases e₂ with ⟨e₂, he₂⟩; apply Subtype.ext
                induction e₁ using Sym2.ind with | _ a₁ b₁ =>
                induction e₂ using Sym2.ind with | _ a₂ b₂ =>
                change s(a₁, b₁) = s(a₂, b₂)
                have hmap : s(φ.symm ⟨a₁.1, hℬ_sub A hA a₁.2⟩, φ.symm ⟨b₁.1, hℬ_sub A hA b₁.2⟩) =
                    s(φ.symm ⟨a₂.1, hℬ_sub A hA a₂.2⟩, φ.symm ⟨b₂.1, hℬ_sub A hA b₂.2⟩) :=
                  congrArg (Sym2.map Subtype.val) (congrArg Subtype.val h)
                rw [Sym2.eq_iff] at hmap
                rcases hmap with ⟨h1, h2⟩ | ⟨h1, h2⟩
                · have ha12 : a₁ = a₂ := Subtype.ext
                    (congrArg (Subtype.val : Ftilde.verts → Fin n)
                      (φ.symm.injective h1))
                  have hb12 : b₁ = b₂ := Subtype.ext
                    (congrArg (Subtype.val : Ftilde.verts → Fin n)
                      (φ.symm.injective h2))
                  rw [ha12, hb12]
                · have ha12 : a₁ = b₂ := Subtype.ext
                    (congrArg (Subtype.val : Ftilde.verts → Fin n)
                      (φ.symm.injective h1))
                  have hb12 : b₁ = a₂ := Subtype.ext
                    (congrArg (Subtype.val : Ftilde.verts → Fin n)
                      (φ.symm.injective h2))
                  rw [ha12, hb12, Sym2.eq_swap]
              rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq,
                Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
              exact hcard_le
            have hbal_S := hbal ((⊤ : F.Subgraph).induce (S_W : Set W))
              (by simp only [Subgraph.induce_verts, Set.ncard_coe_finset, hSW_card]; exact hA3)
            simp only [Subgraph.induce_verts, Set.ncard_coe_finset, hSW_card] at hbal_S
            have hℰ_le_ind : (#ℰ : ℝ) - 1 ≤
                (((⊤ : F.Subgraph).induce (S_W : Set W)).coe.edgeSet.ncard : ℝ) - 1 :=
              sub_le_sub_right (by exact_mod_cast hSW_edges) 1
            have hA2_pos : (0 : ℝ) < (#A : ℝ) - 2 := by
              have : (3 : ℝ) ≤ (#A : ℝ) := by exact_mod_cast hA3
              linarith
            have hbal_comb := (div_le_div_of_nonneg_right hℰ_le_ind hA2_pos.le).trans hbal_S
            have hv3 : (3 : ℝ) ≤ (Fintype.card W : ℝ) := by
              have : 3 ≤ Fintype.card W := by
                by_contra hlt
                have h1 : F.edgeSet.ncard ≤ 1 := by
                  rcases (by omega : Fintype.card W = 0 ∨ Fintype.card W = 1 ∨
                    Fintype.card W = 2) with h | h | h <;>
                  · rw [h] at hF_le; exact hF_le.trans (by decide)
                omega
              exact_mod_cast this
            have hden2 : (0 : ℝ) < (Fintype.card W : ℝ) - 2 := by linarith
            rw [Nat.card_eq_fintype_card, div_le_div_iff₀ hA2_pos hden2] at hbal_comb
            have hexp_le :
                2 * (#ℰ : ℝ) - (#A : ℝ) ≤ ((#ℰ - 1 : ℕ) : ℝ) *
                  (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)) := by
              rw [Nat.cast_sub (by omega : 1 ≤ #ℰ), Nat.cast_one]
              have hfe1 : (0 : ℝ) < (F.edgeSet.ncard : ℝ) - 1 := by
                have : (2 : ℝ) ≤ (F.edgeSet.ncard : ℝ) := by exact_mod_cast he
                linarith
              rw [← sub_nonneg] at hbal_comb ⊢
              have halg : ((#ℰ : ℝ) - 1) * (2 - ((Fintype.card W : ℝ) - 2) /
                  ((F.edgeSet.ncard : ℝ) - 1)) - (2 * (#ℰ : ℝ) - (#A : ℝ)) =
                  (((F.edgeSet.ncard : ℝ) - 1) * ((#A : ℝ) - 2) -
                    ((#ℰ : ℝ) - 1) * ((Fintype.card W : ℝ) - 2)) /
                      ((F.edgeSet.ncard : ℝ) - 1) := by field_simp [hfe1.ne']; ring
              rw [halg]; exact div_nonneg hbal_comb hfe1.le
            have hrpow := Real.rpow_le_rpow_of_exponent_ge hmn_pos hmn_le1 hexp_le
            calc (1 : ℝ) = 1 ^ (#ℰ - 1) := (one_pow _).symm
              _ ≤ (u * ((m : ℝ) / (n : ℝ)) ^
                    (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1))) ^ (#ℰ - 1) :=
                  pow_le_pow_left₀ zero_le_one hcrit.le _
              _ = u ^ (#ℰ - 1) * ((m : ℝ) / (n : ℝ)) ^ (((#ℰ - 1 : ℕ) : ℝ) *
                    (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1))) := by
                  rw [mul_pow, ← Real.rpow_natCast (((m : ℝ) / (n : ℝ)) ^ _),
                    ← Real.rpow_mul hmn_pos.le]; congr 1; ring
              _ ≤ u ^ (#ℰ - 1) * ((m : ℝ) / (n : ℝ)) ^ (2 * (#ℰ : ℝ) - (#A : ℝ)) :=
                  mul_le_mul_of_nonneg_left hrpow (by positivity)
        rw [hrew]; nlinarith [show 0 ≤ u ^ #ℬ * ((m : ℝ) / (n : ℝ)) ^ ∑ D ∈ ℬ, #D by positivity]
      exact hw_le.trans (ih (pot ℬ') hpot_lt ℬ' rfl hℬ'_valid)
    push Not at hbig
    have hℬ_all_two : ∀ A ∈ ℬ, #A = 2 := fun A hA ↦ by
      obtain ⟨x, y, hxy, hxA, hyA⟩ := hℬ_edge A hA
      have h2 : 2 ≤ #A :=
        (Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ hxy))).symm.trans_le
          (Finset.card_le_card fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl <;> assumption)
      have := hbig A hA; omega
    have hℬ_eq_edges : ℬ = Ftilde.edgeSet.toFinset.image
        (Sym2.lift ⟨fun x y ↦ ({x, y} : Finset (Fin n)), fun _ _ ↦ Finset.pair_comm _ _⟩) := by
      ext A; simp only [Finset.mem_image, Set.mem_toFinset]
      refine ⟨fun hA ↦ ?_, fun ⟨e, he, hEq⟩ ↦ ?_⟩
      · obtain ⟨x, y, hxy, hxA, hyA⟩ := hℬ_edge A hA
        have hsub : ({x, y} : Finset (Fin n)) ⊆ A := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        exact ⟨s(x, y), hxy, by
          rw [Sym2.lift_mk]
          exact Finset.eq_of_subset_of_card_le hsub
            (by rw [Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ hxy)),
              hℬ_all_two A hA])⟩
      · rw [← hEq]; induction e using Sym2.ind with | _ x y =>
        rw [Sym2.lift_mk]
        obtain ⟨D, hD, hxD, hyD⟩ := hℬ_cov he
        have hsub : ({x, y} : Finset (Fin n)) ⊆ D := fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl <;> assumption
        have heq := Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair (fun h : x = y ↦ Ftilde.loopless.irrefl x (h ▸ he)),
            hℬ_all_two D hD])
        simpa [heq] using hD
    have hcard_ℬ : #ℬ = F.edgeSet.ncard := by
      rw [hℬ_eq_edges, Finset.card_image_of_injective _ sym2_pair_lift_injective,
        ← Set.ncard_coe_finset, Set.coe_toFinset, ← Ftilde.image_coe_edgeSet_coe,
        Set.ncard_image_of_injective _ (Sym2.map.injective Subtype.val_injective),
        ncard_edgeSet_iso_coe φ]
    have hsum_ℬ : ∑ A ∈ ℬ, #A = 2 * F.edgeSet.ncard := by
      rw [Finset.sum_congr rfl hℬ_all_two, Finset.sum_const, smul_eq_mul, mul_comm, hcard_ℬ]
    unfold coveringWeight; rw [hcard_ℬ, hsum_ℬ, pow_mul]
    exact le_of_eq <| by
      calc u ^ F.edgeSet.ncard * (((m : ℝ) / (n : ℝ)) ^ 2) ^ F.edgeSet.ncard
          = (u * ((m : ℝ) / (n : ℝ)) ^ 2) ^ F.edgeSet.ncard := (mul_pow _ _ _).symm
        _ = (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by
            congr 1; rw [div_pow, div_eq_mul_inv, show (-2 : ℝ) = -((2 : ℕ) : ℝ) by norm_num,
              Real.rpow_neg hn_pos.le, Real.rpow_natCast]; ring
  exact main_ind (pot 𝒜) 𝒜 rfl h𝒜

/-- Probability that every `m`-subset in a finset `𝒞` of `m`-subsets is selected. -/
lemma measureReal_allCliquesSelected_finset (u : ℝ) (m n : ℕ)
    (𝒞 : Finset (Finset (Fin n))) (hcard : ∀ C ∈ 𝒞, C.card = m) :
    (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω} =
      (randomCliqueProb u m n : ℝ) ^ #𝒞 := by
  let fS : {C : Finset (Fin n) // C ∈ 𝒞} → {C : Finset (Fin n) // C.card = m} :=
    fun C ↦ ⟨C.1, hcard C.1 C.2⟩
  let S : Finset {C : Finset (Fin n) // C.card = m} := 𝒞.attach.image fS
  have hScard : #S = #𝒞 := by
    rw [Finset.card_image_of_injective 𝒞.attach (fun a b h ↦
      Subtype.ext (congrArg (Subtype.val : {C : Finset (Fin n) // C.card = m} → _) h)),
      Finset.card_attach]
  have hset : {ω : CliqueSampleSpace n m | AllCliquesSelected m 𝒞 ω} =
      {ω : CliqueSampleSpace n m | ∀ C ∈ S, ω C = true} := by
    ext ω; simp only [Set.mem_ofPred_eq, AllCliquesSelected, S, Finset.mem_image,
      Finset.mem_attach, true_and, Subtype.exists, forall_exists_index]
    exact ⟨fun hall _ x hx hEq ↦ hEq ▸ (hall x hx).2,
      fun hall x hx ↦ ⟨hcard x hx, hall ⟨x, hcard x hx⟩ x hx rfl⟩⟩
  rw [hset, measureReal_allCliquesSelected u m n S, hScard]

private noncomputable def coveringFinset (m n : ℕ)
    (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph) : Finset (Finset (Finset (Fin n))) := by
  classical
  exact ((Finset.univ : Finset (Fin n)).powersetCard m).powerset.filter (IsFCovering m Ftilde)

private lemma mem_coveringFinset_iff {m n : ℕ} {Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph}
    {𝒞 : Finset (Finset (Fin n))} :
    𝒞 ∈ coveringFinset m n Ftilde ↔ IsFCovering m Ftilde 𝒞 := by
  classical
  unfold coveringFinset
  simp only [Finset.mem_filter, Finset.mem_powerset, and_iff_right_iff_imp]
  exact fun hcov C hC ↦ Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcov.1 C hC⟩

private lemma coveringPairs_sum_le_of_fixed_subgraph {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {u : ℝ} {m n : ℕ} (hm1 : 1 ≤ m) (hmn : m ≤ n) (hu_pos : 0 < u)
    (hum2 : u * (m : ℝ) ^ 2 < (n : ℝ) ^ 2)
    (hcrit : 1 < u * ((m : ℝ) / (n : ℝ)) ^
      (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)))
    (Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph) (hFtilde : Nonempty (F ≃g Ftilde.coe)) :
    (∑ 𝒞 ∈ coveringFinset m n Ftilde,
      (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}) ≤
    (2 : ℝ) ^ (2 ^ Fintype.card W) *
      (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by
  classical
  have hn_pos : 1 ≤ n := by omega
  obtain ⟨φ⟩ := hFtilde
  let V_F : Finset (Fin n) := Ftilde.verts.toFinset
  have hVF_card : #V_F = Fintype.card W := by
    rw [Set.toFinset_card]; exact (Fintype.card_congr φ.toEquiv).symm
  let ValidFams : Finset (Finset (Finset (Fin n))) :=
    V_F.powerset.powerset.filter (fun 𝒜 ↦ IsValidCoveringType Ftilde 𝒜)
  have hValidFams_card : (#ValidFams : ℝ) ≤ (2 : ℝ) ^ (2 ^ Fintype.card W) := by
    have hnat : #ValidFams ≤ 2 ^ (2 ^ Fintype.card W) :=
      (Finset.card_filter_le _ _).trans_eq (by simp [Finset.card_powerset, hVF_card])
    exact_mod_cast hnat
  let CovsOfType (𝒜 : Finset (Finset (Fin n))) : Finset (Finset (Finset (Fin n))) :=
    (coveringFinset m n Ftilde).filter (fun 𝒞 ↦ 𝒞.image (fun C ↦ C ∩ V_F) = 𝒜)
  have hmaps : ∀ 𝒞 ∈ coveringFinset m n Ftilde, 𝒞.image (fun C ↦ C ∩ V_F) ∈ ValidFams := by
    intro 𝒞 h𝒞; obtain ⟨_, h2, h3, _⟩ := mem_coveringFinset_iff.mp h𝒞
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr fun A hA ↦ ?_, ⟨fun A hA ↦ ?_,
      fun x y hxy ↦ ?_, fun A hA ↦ ?_⟩⟩
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hA
      exact Finset.mem_powerset.mpr Finset.inter_subset_right
    · obtain ⟨C, _, rfl⟩ := Finset.mem_image.mp hA
      exact fun z hz ↦ Set.mem_toFinset.mp (Finset.mem_inter.mp hz).2
    · obtain ⟨C, hC, hxC, hyC⟩ := h2 hxy
      exact ⟨C ∩ V_F, Finset.mem_image_of_mem _ hC,
        Finset.mem_inter.mpr ⟨hxC, Set.mem_toFinset.mpr (Ftilde.edge_vert hxy)⟩,
        Finset.mem_inter.mpr ⟨hyC, Set.mem_toFinset.mpr (Ftilde.edge_vert hxy.symm)⟩⟩
    · obtain ⟨C, hC, rfl⟩ := Finset.mem_image.mp hA
      obtain ⟨x, y, hxy, hxC, hyC⟩ := h3 C hC
      exact ⟨x, y, hxy,
        Finset.mem_inter.mpr ⟨hxC, Set.mem_toFinset.mpr (Ftilde.edge_vert hxy)⟩,
        Finset.mem_inter.mpr ⟨hyC, Set.mem_toFinset.mpr (Ftilde.edge_vert hxy.symm)⟩⟩
  have hpartition :
      (∑ 𝒞 ∈ coveringFinset m n Ftilde,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}) =
      ∑ 𝒜 ∈ ValidFams, ∑ 𝒞 ∈ CovsOfType 𝒜,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω} :=
    (Finset.sum_fiberwise_of_maps_to hmaps _).symm
  have htype_bound (𝒜 : Finset (Finset (Fin n))) (h𝒜 : 𝒜 ∈ ValidFams) :
      (∑ 𝒞 ∈ CovsOfType 𝒜,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}) ≤
        coveringWeight u m n 𝒜 := by
    let Ext (A : Finset (Fin n)) : Finset (Finset (Fin n)) :=
      ((Finset.univ : Finset (Fin n)).powersetCard m).filter (fun C ↦ A ⊆ C)
    have hExt_card (A : Finset (Fin n)) :
        (#(Ext A) : ℝ) ≤ (n.choose m : ℝ) * ((m : ℝ) / (n : ℝ)) ^ #A := by
      by_cases hAm : #A ≤ m
      · let e : Ext A ≃
            Finset.univ.filter (fun C : {C : Finset (Fin n) // C.card = m} ↦ A ⊆ C.1) :=
          { toFun := fun C ↦ ⟨⟨C.1, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp C.2).1).2⟩,
              Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp C.2).2⟩⟩
            invFun := fun C ↦ ⟨C.1.1, Finset.mem_filter.mpr
              ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, C.1.2⟩,
                (Finset.mem_filter.mp C.2).2⟩⟩
            left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
        rw [← Fintype.card_coe, Fintype.card_congr e, Fintype.card_coe,
          card_mSubsets_superset hAm]
        exact choose_sub_le_choose_mul_pow_div hAm hmn hn_pos
      · have hemp : Ext A = ∅ := by
          ext C; simp only [Ext, Finset.mem_filter, Finset.mem_powersetCard,
            Finset.notMem_empty, iff_false]
          rintro ⟨⟨_, hCm⟩, hAC⟩; have := Finset.card_le_card hAC; omega
        rw [hemp, Finset.card_empty, Nat.cast_zero]; positivity
    let choosePre (𝒞 : CovsOfType 𝒜) (A : Finset (Fin n)) (hA : A ∈ 𝒜) : Finset (Fin n) :=
      have hmemA : ∃ C ∈ 𝒞.1, C ∩ V_F = A := by
        have h1 : A ∈ 𝒞.1.image (fun C ↦ C ∩ V_F) := by
          rw [(Finset.mem_filter.mp 𝒞.2).2]; exact hA
        exact Finset.mem_image.mp h1
      Classical.choose hmemA
    have hchoosePre_mem (𝒞 : CovsOfType 𝒜) (A : Finset (Fin n)) (hA : A ∈ 𝒜) :
        choosePre 𝒞 A hA ∈ 𝒞.1 := by
      have hmemA : ∃ C ∈ 𝒞.1, C ∩ V_F = A := by
        have h1 : A ∈ 𝒞.1.image (fun C ↦ C ∩ V_F) := by
          rw [(Finset.mem_filter.mp 𝒞.2).2]; exact hA
        exact Finset.mem_image.mp h1
      exact (Classical.choose_spec hmemA).1
    have hchoosePre_inter (𝒞 : CovsOfType 𝒜) (A : Finset (Fin n)) (hA : A ∈ 𝒜) :
        choosePre 𝒞 A hA ∩ V_F = A := by
      have hmemA : ∃ C ∈ 𝒞.1, C ∩ V_F = A := by
        have h1 : A ∈ 𝒞.1.image (fun C ↦ C ∩ V_F) := by
          rw [(Finset.mem_filter.mp 𝒞.2).2]; exact hA
        exact Finset.mem_image.mp h1
      exact (Classical.choose_spec hmemA).2
    let pick (𝒞 : CovsOfType 𝒜) (A : 𝒜) : Ext A.1 := by
      have hcov := mem_coveringFinset_iff.mp (Finset.mem_filter.mp 𝒞.2).1
      exact ⟨choosePre 𝒞 A.1 A.2, Finset.mem_filter.mpr
        ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcov.1 _ (hchoosePre_mem 𝒞 A.1 A.2)⟩,
          (hchoosePre_inter 𝒞 A.1 A.2).symm.trans_subset Finset.inter_subset_left⟩⟩
    let A_of (𝒞 : CovsOfType 𝒜) (D : Finset (Fin n)) (hD : D ∈ 𝒞.1) : 𝒜 :=
      ⟨D ∩ V_F, by rw [← (Finset.mem_filter.mp 𝒞.2).2]; exact Finset.mem_image_of_mem _ hD⟩
    have hpick_of_mem (𝒞 : CovsOfType 𝒜) (D : Finset (Fin n)) (hD : D ∈ 𝒞.1) :
        (pick 𝒞 (A_of 𝒞 D hD)).1 = D := by
      by_contra hneD
      have hC₀_eq : choosePre 𝒞 (A_of 𝒞 D hD).1 (A_of 𝒞 D hD).2 ∩ V_F = D ∩ V_F :=
        hchoosePre_inter 𝒞 (A_of 𝒞 D hD).1 (A_of 𝒞 D hD).2
      have hset_eq : (choosePre 𝒞 (A_of 𝒞 D hD).1 (A_of 𝒞 D hD).2 : Set (Fin n)) ∩ Ftilde.verts =
          (D : Set (Fin n)) ∩ Ftilde.verts := by
        ext x; have := Finset.ext_iff.mp hC₀_eq x; simpa [V_F] using this
      have hcov := mem_coveringFinset_iff.mp (Finset.mem_filter.mp 𝒞.2).1
      exact hcov.2.2.2 _ (hchoosePre_mem 𝒞 (A_of 𝒞 D hD).1 (A_of 𝒞 D hD).2) D hD hneD hset_eq
    have hpick_inj : Function.Injective pick := by
      intro 𝒞₁ 𝒞₂ heq; apply Subtype.ext; ext C
      have hsym : ∀ 𝒞ₐ 𝒞b : CovsOfType 𝒜, pick 𝒞ₐ = pick 𝒞b → C ∈ 𝒞ₐ.1 → C ∈ 𝒞b.1 := by
        intro 𝒞ₐ 𝒞b h12 hC
        let A := A_of 𝒞ₐ C hC
        have hval : (pick 𝒞ₐ A).1 = (pick 𝒞b A).1 := congrArg Subtype.val (congrFun h12 A)
        have hCeq : C = choosePre 𝒞b A.1 A.2 := (hpick_of_mem 𝒞ₐ C hC).symm.trans hval
        rw [hCeq]; exact hchoosePre_mem 𝒞b A.1 A.2
      exact ⟨hsym 𝒞₁ 𝒞₂ heq, hsym 𝒞₂ 𝒞₁ heq.symm⟩
    have hCovs_card : (#(CovsOfType 𝒜) : ℝ) ≤
        (n.choose m : ℝ) ^ #𝒜 * ((m : ℝ) / (n : ℝ)) ^ (∑ A ∈ 𝒜, #A) := by
      have hnat : #(CovsOfType 𝒜) ≤ ∏ A : 𝒜, #(Ext A.1) :=
        (Fintype.card_coe _).symm.trans_le
          ((Fintype.card_le_of_injective pick hpick_inj).trans_eq (by simp [Fintype.card_pi]))
      calc (#(CovsOfType 𝒜) : ℝ) ≤ ∏ A : 𝒜, (#(Ext A.1) : ℝ) := by exact_mod_cast hnat
        _ = ∏ A ∈ 𝒜, (#(Ext A) : ℝ) := Finset.prod_coe_sort 𝒜 (fun A ↦ (#(Ext A) : ℝ))
        _ ≤ ∏ A ∈ 𝒜, ((n.choose m : ℝ) * ((m : ℝ) / (n : ℝ)) ^ #A) := by
            gcongr with A _
            exact hExt_card A
        _ = (n.choose m : ℝ) ^ #𝒜 * ((m : ℝ) / (n : ℝ)) ^ (∑ A ∈ 𝒜, #A) := by
            rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_pow_eq_pow_sum]
    have hterm_prob (𝒞 : Finset (Finset (Fin n))) (h𝒞 : 𝒞 ∈ CovsOfType 𝒜) :
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω} ≤
          (u / (n.choose m : ℝ)) ^ #𝒜 := by
      obtain ⟨h𝒞_mem, himg⟩ := Finset.mem_filter.mp h𝒞
      have hcov := mem_coveringFinset_iff.mp h𝒞_mem
      have hcard_eq : #𝒞 = #𝒜 := by
        rw [← himg]; refine (Finset.card_image_of_injOn fun C₁ hC₁ C₂ hC₂ heq ↦ ?_).symm
        by_contra hne
        have hset_eq : (C₁ : Set (Fin n)) ∩ Ftilde.verts =
            (C₂ : Set (Fin n)) ∩ Ftilde.verts := by
          ext x; have := Finset.ext_iff.mp heq x; simpa [V_F] using this
        exact hcov.2.2.2 C₁ hC₁ C₂ hC₂ hne hset_eq
      rw [measureReal_allCliquesSelected_finset u m n 𝒞 hcov.1, hcard_eq]
      exact pow_le_pow_left₀ (unitInterval.nonneg _) (randomCliqueProb_le_div hu_pos.le m n) _
    have hchoose_pos : (0 : ℝ) < (n.choose m : ℝ) := Nat.cast_pos.mpr (Nat.choose_pos hmn)
    calc ∑ 𝒞 ∈ CovsOfType 𝒜, (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}
        ≤ (#(CovsOfType 𝒜) : ℝ) * (u / (n.choose m : ℝ)) ^ #𝒜 := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]; exact Finset.sum_le_sum hterm_prob
      _ ≤ ((n.choose m : ℝ) ^ #𝒜 * ((m : ℝ) / (n : ℝ)) ^ (∑ A ∈ 𝒜, #A)) *
            (u / (n.choose m : ℝ)) ^ #𝒜 := by gcongr
      _ = coveringWeight u m n 𝒜 := by
          unfold coveringWeight
          have hpow_ne : (n.choose m : ℝ) ^ #𝒜 ≠ 0 := (pow_pos hchoose_pos #𝒜).ne'
          rw [mul_right_comm, div_pow, mul_div_cancel₀ _ hpow_ne]
  rw [hpartition]
  calc ∑ 𝒜 ∈ ValidFams, ∑ 𝒞 ∈ CovsOfType 𝒜,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}
      ≤ ∑ 𝒜 ∈ ValidFams, coveringWeight u m n 𝒜 := Finset.sum_le_sum htype_bound
    _ ≤ (#ValidFams : ℝ) * (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by
        rw [← nsmul_eq_mul, ← Finset.sum_const]
        exact Finset.sum_le_sum fun 𝒜 h𝒜 ↦
          coveringWeight_le_of_valid hbal he hm1 hmn hu_pos hum2 hcrit φ
            (Finset.mem_filter.mp h𝒜).2
    _ ≤ (2 : ℝ) ^ (2 ^ Fintype.card W) *
          (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard := by gcongr

private def subgraphOfEmb {W : Type*} {n : ℕ} (F : SimpleGraph W) (f : W ↪ Fin n) :
    (⊤ : SimpleGraph (Fin n)).Subgraph where
  verts := Set.range f
  Adj u v := ∃ a b : W, f a = u ∧ f b = v ∧ F.Adj a b
  adj_sub := by rintro u v ⟨a, b, rfl, rfl, h⟩; exact f.injective.ne (F.ne_of_adj h)
  edge_vert := by rintro u v ⟨a, _, rfl, _, _⟩; exact ⟨a, rfl⟩
  symm := ⟨fun _ _ ⟨a, b, ha, hb, h⟩ ↦ ⟨b, a, hb, ha, h.symm⟩⟩

private lemma mem_range_subgraphOfEmb_iff {W : Type*} {n : ℕ} {F : SimpleGraph W}
    {Ftilde : (⊤ : SimpleGraph (Fin n)).Subgraph} :
    (∃ f : W ↪ Fin n, subgraphOfEmb F f = Ftilde) ↔ Nonempty (F ≃g Ftilde.coe) := by
  refine ⟨fun ⟨f, hf⟩ ↦ ?_, fun ⟨φ⟩ ↦ ?_⟩
  · subst hf
    refine ⟨{ toFun := fun w ↦ ⟨f w, ⟨w, rfl⟩⟩
              invFun := fun x ↦ x.2.choose
              left_inv := fun w ↦
                f.injective (⟨f w, ⟨w, rfl⟩⟩ : (subgraphOfEmb F f).verts).2.choose_spec
              right_inv := fun x ↦ Subtype.ext x.2.choose_spec
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    simp only [Subgraph.coe_adj, subgraphOfEmb]
    exact ⟨fun ⟨a', b', ha, hb, h⟩ ↦ f.injective ha ▸ f.injective hb ▸ h,
      fun h ↦ ⟨a, b, rfl, rfl, h⟩⟩
  · let f : W ↪ Fin n := ⟨fun w ↦ (φ w).1, fun a b h ↦ φ.injective (Subtype.ext h)⟩
    refine ⟨f, ?_⟩
    ext u v
    · simp only [subgraphOfEmb, Set.mem_range, f]
      exact ⟨fun ⟨w, hw⟩ ↦ hw ▸ (φ w).2, fun hu ↦ ⟨φ.symm ⟨u, hu⟩,
        congrArg Subtype.val (φ.apply_symm_apply ⟨u, hu⟩)⟩⟩
    · simp only [subgraphOfEmb, f]
      refine ⟨fun ⟨a, b, ha, hb, hab⟩ ↦ ?_, fun huv ↦ ?_⟩
      · subst ha hb; exact (Ftilde.coe_adj (φ a) (φ b)).mp (φ.map_rel_iff.mpr hab)
      · refine ⟨φ.symm ⟨u, Ftilde.edge_vert huv⟩, φ.symm ⟨v, Ftilde.edge_vert huv.symm⟩,
          congrArg Subtype.val (φ.apply_symm_apply _),
          congrArg Subtype.val (φ.apply_symm_apply _), φ.symm.map_rel_iff.mpr ?_⟩
        exact (Ftilde.coe_adj _ _).mpr huv

/-- **Expected `F`-covering count upper bound**: for a `2`-balanced graph
`F` with `e(F) ≥ 2`, `m ≤ n`, `u * m ^ 2 < n ^ 2`, and `1 < u * (m / n) ^ (2 - (v(F)-2)/(e(F)-1))`,
`E[Z(F, G_{u,m,n})] ≤ 2 ^ (2 ^ v(F)) * (u * m ^ 2 * n ^ (-2)) ^ e(F) * n ^ v(F)`. -/
theorem expected_coveringPairsCard_bound {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {u : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hum2 : u * (m : ℝ) ^ 2 < (n : ℝ) ^ 2)
    (hcrit : 1 < u * ((m : ℝ) / (n : ℝ)) ^
      (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1))) :
    ∫ ω, (coveringPairsCard F m ω : ℝ) ∂(randomCliqueMeasure u m n) ≤
      (2 : ℝ) ^ (2 ^ Fintype.card W) *
        (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard *
        (n : ℝ) ^ Fintype.card W := by
  classical
  have hu_pos : 0 < u := by
    by_contra hle; push Not at hle
    have h1 := mul_nonpos_of_nonpos_of_nonneg hle
      (Real.rpow_nonneg (div_nonneg (Nat.cast_nonneg m) (Nat.cast_nonneg n))
        (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1)))
    linarith
  have hn_pos : 1 ≤ n := by
    by_contra h0; have hn0 : n = 0 := by omega
    subst hn0; simp at hum2; linarith [show (0 : ℝ) ≤ u * (m : ℝ) ^ 2 by positivity]
  by_cases hm0 : m = 0
  · subst hm0
    have hcov0 : ∀ ω : CliqueSampleSpace n 0, coveringPairsCard F 0 ω = 0 := by
      intro ω; unfold coveringPairsCard; rw [Set.ncard_eq_zero]
      ext ⟨Ftilde, 𝒞⟩; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      rintro ⟨⟨φ⟩, ⟨hcard, hcov, _, _⟩, _⟩
      obtain ⟨e, heF⟩ := Set.nonempty_of_ncard_ne_zero (by omega : F.edgeSet.ncard ≠ 0)
      induction e using Sym2.ind with | _ a b =>
      obtain ⟨C, hC, haC, _⟩ := hcov (φ.map_rel_iff.mpr heF)
      rw [Finset.card_eq_zero.mp (hcard C hC)] at haC; exact Finset.notMem_empty _ haC
    have hint0 : ∫ ω, (coveringPairsCard F 0 ω : ℝ) ∂(randomCliqueMeasure u 0 n) = 0 := by
      have hfn : (fun ω : CliqueSampleSpace n 0 ↦ (coveringPairsCard F 0 ω : ℝ)) = fun _ ↦ 0 :=
        funext fun ω ↦ by simp [hcov0 ω]
      rw [hfn, integral_zero]
    rw [hint0]; positivity
  have hm1 : 1 ≤ m := by omega
  let CopiesF : Finset ((⊤ : SimpleGraph (Fin n)).Subgraph) :=
    (Finset.univ : Finset (W ↪ Fin n)).image (subgraphOfEmb F)
  have hCopiesF_mem_iff : ∀ Ftilde, Ftilde ∈ CopiesF ↔ Nonempty (F ≃g Ftilde.coe) := fun Ftilde ↦ by
    simp only [CopiesF, Finset.mem_image, Finset.mem_univ, true_and, mem_range_subgraphOfEmb_iff]
  have hCopiesF_card : (#CopiesF : ℝ) ≤ (n : ℝ) ^ Fintype.card W := by
    have h1 : #CopiesF ≤ n ^ Fintype.card W := by
      calc #CopiesF ≤ #(Finset.univ : Finset (W ↪ Fin n)) := Finset.card_image_le
        _ = Fintype.card (W ↪ Fin n) := Finset.card_univ
        _ = n.descFactorial (Fintype.card W) := by
            rw [Fintype.card_embedding_eq, Fintype.card_fin]
        _ ≤ n ^ Fintype.card W := Nat.descFactorial_le_pow _ _
    exact_mod_cast h1
  have hZ_sum : ∀ ω : CliqueSampleSpace n m,
      (coveringPairsCard F m ω : ℝ) =
        ∑ Ftilde ∈ CopiesF,
          ∑ 𝒞 ∈ coveringFinset m n Ftilde,
            ({ω' : CliqueSampleSpace n m | AllCliquesSelected m 𝒞 ω'}.indicator
              (fun _ ↦ (1 : ℝ)) ω) := by
    intro ω; unfold coveringPairsCard
    let S_fin := CopiesF.biUnion fun Ftilde ↦
      ((coveringFinset m n Ftilde).filter (fun 𝒞 ↦ AllCliquesSelected m 𝒞 ω)).image
        (fun 𝒞 ↦ (Ftilde, 𝒞))
    have hset_eq : {p : (⊤ : SimpleGraph (Fin n)).Subgraph × Finset (Finset (Fin n)) |
        Nonempty (F ≃g p.1.coe) ∧ IsFCovering m p.1 p.2 ∧ AllCliquesSelected m p.2 ω} =
        (S_fin : Set _) := by
      ext ⟨Ftilde, 𝒞⟩
      simp only [Set.mem_ofPred_eq, Finset.mem_coe, S_fin, Finset.mem_biUnion, Finset.mem_image,
        Finset.mem_filter, Prod.mk.injEq, hCopiesF_mem_iff, mem_coveringFinset_iff]
      exact ⟨fun ⟨h1, h2, h3⟩ ↦ ⟨Ftilde, h1, 𝒞, ⟨h2, h3⟩, rfl, rfl⟩,
        fun ⟨_, h1, _, ⟨h2, h3⟩, rfl, rfl⟩ ↦ ⟨h1, h2, h3⟩⟩
    have hcard_eq : #S_fin = ∑ Ftilde ∈ CopiesF,
        #((coveringFinset m n Ftilde).filter (fun 𝒞 ↦ AllCliquesSelected m 𝒞 ω)) := by
      rw [Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun Ftilde _ ↦ ?_
        exact Finset.card_image_of_injective _ fun _ _ h ↦ (Prod.mk.inj h).2
      · intro F₁ _ F₂ _ hne
        dsimp [Function.onFun]
        rw [Finset.disjoint_left]; intro p hp₁ hp₂
        rcases Finset.mem_image.mp hp₁ with ⟨_, _, hEq₁⟩
        rcases Finset.mem_image.mp hp₂ with ⟨_, _, hEq₂⟩
        exact hne (Prod.mk.inj (hEq₁.trans hEq₂.symm)).1
    rw [hset_eq, Set.ncard_coe_finset, hcard_eq, Nat.cast_sum]
    refine Finset.sum_congr rfl fun Ftilde _ ↦ ?_
    rw [Finset.card_filter, Nat.cast_sum]
    exact Finset.sum_congr rfl fun 𝒞 _ ↦ by by_cases hsel : AllCliquesSelected m 𝒞 ω <;> simp [hsel]
  simp_rw [hZ_sum]; rw [integral_finset_sum_finite]
  have hswap :
      (∑ Ftilde ∈ CopiesF, ∫ ω, ∑ 𝒞 ∈ coveringFinset m n Ftilde,
        ({ω' : CliqueSampleSpace n m | AllCliquesSelected m 𝒞 ω'}.indicator
          (fun _ ↦ (1 : ℝ)) ω) ∂(randomCliqueMeasure u m n)) =
      ∑ Ftilde ∈ CopiesF, ∑ 𝒞 ∈ coveringFinset m n Ftilde,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω} := by
    refine Finset.sum_congr rfl fun Ftilde _ ↦ ?_
    rw [integral_finset_sum_finite]
    refine Finset.sum_congr rfl fun 𝒞 _ ↦ ?_
    rw [integral_indicator_const (1 : ℝ) MeasurableSet.of_discrete, smul_eq_mul, mul_one]
  rw [hswap]
  calc ∑ Ftilde ∈ CopiesF, ∑ 𝒞 ∈ coveringFinset m n Ftilde,
        (randomCliqueMeasure u m n).real {ω | AllCliquesSelected m 𝒞 ω}
      ≤ (#CopiesF : ℝ) * ((2 : ℝ) ^ (2 ^ Fintype.card W) *
          (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard) := by
          rw [← nsmul_eq_mul, ← Finset.sum_const]
          exact Finset.sum_le_sum fun Ftilde hFtilde ↦
            coveringPairs_sum_le_of_fixed_subgraph hbal he hm1 hmn hu_pos hum2 hcrit Ftilde
              ((hCopiesF_mem_iff Ftilde).mp hFtilde)
    _ ≤ (n : ℝ) ^ Fintype.card W * ((2 : ℝ) ^ (2 ^ Fintype.card W) *
          (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard) := by gcongr
    _ = (2 : ℝ) ^ (2 ^ Fintype.card W) *
          (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard *
          (n : ℝ) ^ Fintype.card W := by ring

/-- **Expected `F`-copy count upper bound in `G_{u, m, n}`**: under the same
hypotheses as `expected_coveringPairsCard_bound`,
`E[N(F, G_{u,m,n})] ≤ 2 ^ (2 ^ v(F)) * (u * m ^ 2 * n ^ (-2)) ^ e(F) * n ^ v(F)`. -/
theorem expected_copyCount_randomCliqueGraph_bound {W : Type*} [Fintype W] {F : SimpleGraph W}
    (hbal : IsTwoBalanced F) (he : 2 ≤ F.edgeSet.ncard)
    {u : ℝ} {m n : ℕ} (hmn : m ≤ n)
    (hum2 : u * (m : ℝ) ^ 2 < (n : ℝ) ^ 2)
    (hcrit : 1 < u * ((m : ℝ) / (n : ℝ)) ^
      (2 - ((Fintype.card W : ℝ) - 2) / ((F.edgeSet.ncard : ℝ) - 1))) :
    ∫ ω, ((randomCliqueGraph m ω).copyCount F : ℝ) ∂(randomCliqueMeasure u m n) ≤
      (2 : ℝ) ^ (2 ^ Fintype.card W) *
        (u * (m : ℝ) ^ 2 * (n : ℝ) ^ (-2 : ℝ)) ^ F.edgeSet.ncard *
        (n : ℝ) ^ Fintype.card W :=
  (integral_mono Integrable.of_finite Integrable.of_finite fun ω ↦
    by exact_mod_cast copyCount_le_coveringPairsCard F m ω).trans
    (expected_coveringPairsCard_bound hbal he hmn hum2 hcrit)

end FCoveringAndExpectation

end Papers.arxiv_2312_08265
