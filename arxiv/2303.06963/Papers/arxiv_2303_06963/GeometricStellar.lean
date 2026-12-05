module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommaso Flaminio, Sara Ugolini, "Encoding
   de Finetti's coherence within Lukasiewicz logic and MV-algebras", arXiv:2303.06963,
   https://arxiv.org/abs/2303.06963. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_06963.LocalReduction

import TauCeti.Analysis.Convex.OpenSimplex

/-!
# Section 5.1 (Preliminaries): Geometric Stellar Subdivision of Simplicial Complexes

Constructs the geometric stellar subdivision `stellarComplex K hτ hcard hq` of a finite geometric
simplicial complex `K` in `Fin n → ℝ` along a face `τ ∈ K.faces` (`2 ≤ τ.card`) with interior
point `q ∈ intrinsicInterior ℝ (convexHull ℝ τ)`, providing the simplicial refinement machinery
for Section 5.1 of Flaminio and Ugolini (*Encoding de Finetti's coherence within Łukasiewicz logic
and MV-algebras*, `arXiv:2303.06963`):
- preservation of underlying space (`space_stellarComplex`), face finiteness
  (`finite_faces_stellarComplex`), and vertex containment (`vertices_stellarComplex_subset`);
- simplex refinement (`stellarComplex_convexHull_subset`) and open-simplex carrier inclusion
  (`stellarComplex_intrinsicInterior_subset`);
- preservation of compatibility with any finite family of polyhedra `PolyhedronOfForms (S j)`
  (`stellarComplex_compat`).

## Main declarations

- `Papers.arxiv_2303_06963.stellarFaces`
- `Papers.arxiv_2303_06963.stellarComplex`
- `Papers.arxiv_2303_06963.space_stellarComplex`
- `Papers.arxiv_2303_06963.finite_faces_stellarComplex`
- `Papers.arxiv_2303_06963.stellarComplex_compat`

## Source correspondence

- Section 5.1 preliminaries and Theorem 5.2 (, `main.tex:830-848`) —
  geometric stellar-subdivision infrastructure used in `FareyUnimodular` and `CabrerMundici` to
  prove star-shaped rational polyhedron projectivity from first principles.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2303_06963

section GeometricStellarSubdivision

open Geometry

private lemma affineIndependent_sum_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset E} (hind : AffineIndependent ℝ ((↑) : s → E)) {w : E → ℝ}
    (hsum : ∑ x ∈ s, w x = 0) (hlin : ∑ x ∈ s, w x • x = 0) : ∀ x ∈ s, w x = 0 := by
  intro x hx
  have hsum' : ∑ y ∈ s.attach, w y.1 = 0 := by
    simpa [Finset.sum_attach s w] using hsum
  have hvs : (s.attach.weightedVSub ((↑) : s → E) (fun y ↦ w y.1)) = 0 := by
    rw [Finset.weightedVSub_eq_linear_combination _ hsum']
    simpa [Finset.sum_attach s (fun y ↦ w y • y)] using hlin
  exact hind s.attach (fun y ↦ w y.1) hsum' hvs ⟨x, hx⟩ (Finset.mem_attach s ⟨x, hx⟩)

private lemma affineIndependent_weights_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset E} (hind : AffineIndependent ℝ ((↑) : s → E)) {α β : E → ℝ}
    (hα_supp : ∀ y, y ∉ s → α y = 0) (hβ_supp : ∀ y, y ∉ s → β y = 0)
    (hα_sum : ∑ y ∈ s, α y = 1) (hβ_sum : ∑ y ∈ s, β y = 1)
    (heq : ∑ y ∈ s, α y • y = ∑ y ∈ s, β y • y) : α = β := by
  ext y
  by_cases hy : y ∈ s
  · have hzero := affineIndependent_sum_eq_zero hind (w := fun z ↦ α z - β z)
      (by simp [Finset.sum_sub_distrib, hα_sum, hβ_sum])
      (by simp_rw [sub_smul, Finset.sum_sub_distrib, heq, sub_self]) y hy
    exact sub_eq_zero.mp hzero
  · rw [hα_supp y hy, hβ_supp y hy]

/-- Membership in `convexHull ℝ (s : Set E)` characterized by extended weight functions `E → ℝ`
vanishing outside `s`. -/
theorem mem_convexHull_finset_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {s : Finset E} {x : E} :
    x ∈ convexHull ℝ (s : Set E) ↔ ∃ w : E → ℝ, (∀ y, 0 ≤ w y) ∧
      (∀ y, y ∉ s → w y = 0) ∧ ∑ y ∈ s, w y = 1 ∧ ∑ y ∈ s, w y • y = x := by
  classical
  constructor
  · intro hx
    rw [s.convexHull_eq] at hx
    obtain ⟨w, hw0, hw1, hcomb⟩ := hx
    refine ⟨fun y ↦ if y ∈ s then w y else 0, fun y ↦ ?_, fun y hy ↦ by simp [hy], ?_, ?_⟩
    · by_cases hy : y ∈ s
      · simp only [hy, ↓reduceIte]; exact hw0 y hy
      · simp only [hy, ↓reduceIte, le_rfl]
    · refine (Finset.sum_congr rfl fun y hy ↦ by simp [hy]).trans hw1
    · rw [← hcomb, Finset.centerMass_eq_of_sum_1 _ _ hw1]
      exact Finset.sum_congr rfl fun y hy ↦ by simp [hy]
  · rintro ⟨w, hw0, _, hw1, hcomb⟩
    rw [s.convexHull_eq]
    refine ⟨w, fun y _ ↦ hw0 y, hw1, ?_⟩
    rw [Finset.centerMass_eq_of_sum_1 _ _ hw1]
    exact hcomb

/-- A point `q` in the intrinsic interior of `convexHull ℝ τ` admits strictly positive weights on
`τ` summing to `1` and vanishing outside `τ`. -/
theorem convexHull_witness_of_mem_intrinsicInterior {n : ℕ} {τ : Finset (Fin n → ℝ)}
    (hind : AffineIndependent ℝ ((↑) : τ → Fin n → ℝ)) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    ∃ μ : (Fin n → ℝ) → ℝ, (∀ y ∈ τ, 0 < μ y) ∧ (∀ y, y ∉ τ → μ y = 0) ∧
      ∑ y ∈ τ, μ y = 1 ∧ ∑ y ∈ τ, μ y • y = q := by
  classical
  have hrange : Set.range ((↑) : τ → Fin n → ℝ) = (τ : Set (Fin n → ℝ)) := Subtype.range_coe
  rw [← hrange, hind.mem_intrinsicInterior_convexHull_iff] at hq
  obtain ⟨w, hw0, hw1, hcomb⟩ := hq
  refine ⟨fun y ↦ if h : y ∈ τ then w ⟨y, h⟩ else 0, fun y hy ↦ by simpa [hy] using hw0 ⟨y, hy⟩,
    fun y hy ↦ by simp [hy], ?_, ?_⟩
  · have hs : ∑ y ∈ τ, (if h : y ∈ τ then w ⟨y, h⟩ else 0) = ∑ x : τ, w x := by
      rw [← Finset.sum_attach τ (fun y ↦ if h : y ∈ τ then w ⟨y, h⟩ else 0)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
    exact hs.trans hw1
  · rw [Finset.affineCombination_eq_linear_combination _ _ _ hw1] at hcomb
    have hs : ∑ y ∈ τ, (if h : y ∈ τ then w ⟨y, h⟩ else 0) • y = ∑ x : τ, w x • x.1 := by
      rw [← Finset.sum_attach τ (fun y ↦ (if h : y ∈ τ then w ⟨y, h⟩ else 0) • y)]
      exact Finset.sum_congr rfl fun x _ ↦ by simp [x.2]
    exact hs.trans hcomb

/-- An intrinsic-interior point `q` of a face `τ ∈ K.faces` of size `≥ 2` is not a vertex of `K`. -/
theorem not_mem_vertices_of_mem_intrinsicInterior {n : ℕ}
    (K : SimplicialComplex ℝ (Fin n → ℝ)) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    q ∉ K.vertices := by
  classical
  intro hqv
  have hqf : {q} ∈ K.faces := K.mem_vertices.mp hqv
  have hqτ : q ∈ convexHull ℝ (({q} : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) ∩
      convexHull ℝ (τ : Set (Fin n → ℝ)) :=
    ⟨subset_convexHull ℝ _ (by simp), intrinsicInterior_subset hq⟩
  have hinter := K.inter_subset_convexHull hqf hτ hqτ
  rw [← Finset.coe_inter] at hinter
  have hne : (({q} ∩ τ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)).Nonempty :=
    convexHull_nonempty_iff.mp ⟨q, hinter⟩
  obtain ⟨z, hz⟩ := hne
  have hzq : z = q := Finset.mem_singleton.mp (Finset.mem_inter.mp hz).1
  have hq_in_τ : q ∈ τ := hzq ▸ (Finset.mem_inter.mp hz).2
  obtain ⟨μ, hμ_pos, hμ_supp, hμ_sum, hμ_comb⟩ :=
    convexHull_witness_of_mem_intrinsicInterior (K.indep hτ) hq
  let δ : (Fin n → ℝ) → ℝ := fun y ↦ if y = q then 1 else 0
  have hδ_supp : ∀ y, y ∉ τ → δ y = 0 := fun y hy ↦ by
    have hyq : y ≠ q := fun heq ↦ hy (heq ▸ hq_in_τ)
    simp [δ, hyq]
  have hδ_sum : ∑ y ∈ τ, δ y = 1 := by simp [δ, Finset.sum_ite_eq', hq_in_τ]
  have hδ_comb : ∑ y ∈ τ, δ y • y = q := by simp [δ, Finset.sum_ite_eq', hq_in_τ]
  have heq := affineIndependent_weights_eq (K.indep hτ) hδ_supp hμ_supp hδ_sum hμ_sum
    (hδ_comb.trans hμ_comb.symm)
  obtain ⟨b, hbτ, hbq⟩ : ∃ b ∈ τ, b ≠ q := by
    by_contra hall; push Not at hall
    have hsub : τ ⊆ {q} := fun y hy ↦ Finset.mem_singleton.mpr (hall y hy)
    have hle := Finset.card_le_card hsub
    rw [Finset.card_singleton] at hle
    omega
  have h0 : δ b = 0 := by simp [δ, hbq]
  have hpos : 0 < μ b := hμ_pos b hbτ
  have hval := congrFun heq b
  linarith

/-- Any interior point `q` of a face `τ` of size `≥ 2` belongs to no face of `K`. -/
theorem not_mem_faces_of_mem_intrinsicInterior {n : ℕ}
    (K : SimplicialComplex ℝ (Fin n → ℝ)) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))))
    {F : Finset (Fin n → ℝ)} (hF : F ∈ K.faces) : q ∉ F := fun hqF ↦
  not_mem_vertices_of_mem_intrinsicInterior K hτ hcard hq
    (K.mem_vertices.mpr (K.down_closed hF (Finset.singleton_subset_iff.mpr hqF)
      (Finset.singleton_nonempty q)))

/-- Faces of the geometric stellar subdivision of `K` at face `τ` with interior point `q`. -/
def stellarFaces {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ)) (τ : Finset (Fin n → ℝ))
    (q : Fin n → ℝ) : Set (Finset (Fin n → ℝ)) :=
  {s | s.Nonempty ∧
    ((q ∉ s ∧ s ∈ K.faces ∧ ¬ τ ⊆ s) ∨
      (q ∈ s ∧ ¬ τ ⊆ s.erase q ∧ (s.erase q) ∪ τ ∈ K.faces))}

/-- Definitional unfolding of `stellarFaces`. -/
theorem stellarFaces_def {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ)) (τ : Finset (Fin n → ℝ))
    (q : Fin n → ℝ) :
    stellarFaces K τ q = {s | s.Nonempty ∧
      ((q ∉ s ∧ s ∈ K.faces ∧ ¬ τ ⊆ s) ∨
        (q ∈ s ∧ ¬ τ ⊆ s.erase q ∧ (s.erase q) ∪ τ ∈ K.faces))} := rfl

private lemma stellar_lift_weight {n : ℕ} {τ s : Finset (Fin n → ℝ)} {q x : Fin n → ℝ}
    {μ w : (Fin n → ℝ) → ℝ} (hq_not_τ : q ∉ τ)
    (hμ_nn : ∀ y, 0 ≤ μ y) (hμ_supp : ∀ y, y ∉ τ → μ y = 0)
    (hμ_sum : ∑ y ∈ τ, μ y = 1) (hμ_comb : ∑ y ∈ τ, μ y • y = q)
    (hw0 : ∀ y, 0 ≤ w y) (hw_supp : ∀ y, y ∉ s → w y = 0)
    (hw_sum : ∑ y ∈ s, w y = 1) (hw_comb : ∑ y ∈ s, w y • y = x) :
    let liftFace := if q ∈ s then (s.erase q) ∪ τ else s
    let liftWt : (Fin n → ℝ) → ℝ := fun y ↦ (if y = q then 0 else w y) + w q * μ y
    (∀ y, 0 ≤ liftWt y) ∧ (∀ y, y ∉ liftFace → liftWt y = 0) ∧
      ∑ y ∈ liftFace, liftWt y = 1 ∧ ∑ y ∈ liftFace, liftWt y • y = x := by
  classical
  intro liftFace liftWt
  refine ⟨fun y ↦ add_nonneg (by split_ifs <;> [exact le_rfl; exact hw0 y])
    (mul_nonneg (hw0 q) (hμ_nn y)), fun y hy ↦ ?_, ?_, ?_⟩
  · by_cases hyq : y = q
    · rw [hyq]; simp [liftWt, hμ_supp q hq_not_τ]
    · by_cases hqs : q ∈ s
      · dsimp only [liftFace] at hy
        simp only [hqs, ↓reduceIte, Finset.mem_union, not_or] at hy
        have hys : y ∉ s := fun hmem ↦ hy.1 (Finset.mem_erase.mpr ⟨hyq, hmem⟩)
        simp [liftWt, hyq, hw_supp y hys, hμ_supp y hy.2]
      · dsimp only [liftFace] at hy
        simp only [hqs, ↓reduceIte] at hy
        simp [liftWt, hyq, hw_supp y hy, hw_supp q hqs]
  · by_cases hqs : q ∈ s
    · dsimp only [liftFace]
      simp only [hqs, ↓reduceIte]
      have hL : ∑ y ∈ (s.erase q) ∪ τ, (if y = q then 0 else w y) = ∑ y ∈ s.erase q, w y := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
        · intro y hyu hy_not
          have hyq : y ≠ q := by
            rcases Finset.mem_union.mp hyu with h1 | h2
            · exact False.elim (hy_not h1)
            · exact fun heq ↦ hq_not_τ (heq ▸ h2)
          have hys : y ∉ s := fun hmem ↦ hy_not (Finset.mem_erase.mpr ⟨hyq, hmem⟩)
          simp [hyq, hw_supp y hys]
      have hR : ∑ y ∈ (s.erase q) ∪ τ, w q * μ y = w q := by
        rw [← Finset.mul_sum, ← Finset.sum_subset Finset.subset_union_right]
        · rw [hμ_sum, mul_one]
        · intro y _ hyτ; exact hμ_supp y hyτ
      have hadd : ∑ y ∈ s.erase q, w y + w q = 1 := by
        rw [add_comm, Finset.add_sum_erase s w hqs, hw_sum]
      simp only [liftWt, Finset.sum_add_distrib, hL, hR, hadd]
    · dsimp only [liftFace]
      simp only [hqs, ↓reduceIte]
      have hwq : w q = 0 := hw_supp q hqs
      calc ∑ y ∈ s, ((if y = q then 0 else w y) + w q * μ y)
          = ∑ y ∈ s, w y := Finset.sum_congr rfl fun y hy ↦ by
              have hyq : y ≠ q := fun heq ↦ hqs (heq ▸ hy)
              simp [hyq, hwq]
        _ = 1 := hw_sum
  · by_cases hqs : q ∈ s
    · dsimp only [liftFace]
      simp only [hqs, ↓reduceIte]
      have hL : ∑ y ∈ (s.erase q) ∪ τ, (if y = q then 0 else w y) • y =
          ∑ y ∈ s.erase q, w y • y := by
        rw [← Finset.sum_subset Finset.subset_union_left]
        · refine Finset.sum_congr rfl fun y hy ↦ by simp [Finset.ne_of_mem_erase hy]
        · intro y hyu hy_not
          have hyq : y ≠ q := by
            rcases Finset.mem_union.mp hyu with h1 | h2
            · exact False.elim (hy_not h1)
            · exact fun heq ↦ hq_not_τ (heq ▸ h2)
          have hys : y ∉ s := fun hmem ↦ hy_not (Finset.mem_erase.mpr ⟨hyq, hmem⟩)
          simp [hyq, hw_supp y hys]
      have hR : ∑ y ∈ (s.erase q) ∪ τ, (w q * μ y) • y = w q • q := by
        simp_rw [mul_smul, ← Finset.smul_sum]
        congr 1
        rw [← Finset.sum_subset Finset.subset_union_right]
        · exact hμ_comb
        · intro y _ hyτ; simp [hμ_supp y hyτ]
      have hadd : ∑ y ∈ s.erase q, w y • y + w q • q = x := by
        rw [add_comm, Finset.add_sum_erase s (fun y ↦ w y • y) hqs, hw_comb]
      simp_rw [liftWt, add_smul, Finset.sum_add_distrib, hL, hR, hadd]
    · dsimp only [liftFace]
      simp only [hqs, ↓reduceIte]
      have hwq : w q = 0 := hw_supp q hqs
      calc ∑ y ∈ s, ((if y = q then 0 else w y) + w q * μ y) • y
          = ∑ y ∈ s, w y • y := Finset.sum_congr rfl fun y hy ↦ by
              have hyq : y ≠ q := fun heq ↦ hqs (heq ▸ hy)
              simp [hyq, hwq]
        _ = x := hw_comb

/-- Geometric stellar subdivision `stellarComplex K hτ hcard hq` of a simplicial complex `K` along
a face `τ ∈ K.faces` (`2 ≤ τ.card`) with interior point
`q ∈ intrinsicInterior ℝ (convexHull ℝ τ)`. -/
noncomputable def stellarComplex {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    SimplicialComplex ℝ (Fin n → ℝ) where
  faces := stellarFaces K τ q
  isRelLowerSet_faces := by
    classical
    intro s hs
    refine ⟨hs.1, fun t hts ht ↦ ⟨ht, ?_⟩⟩
    rcases hs.2 with ⟨hqs, hsK, hnt⟩ | ⟨hqs, hnt, huK⟩
    · exact Or.inl ⟨fun hqt ↦ hqs (hts hqt), K.down_closed hsK hts ht,
        fun hτt ↦ hnt (hτt.trans hts)⟩
    · by_cases hqt : q ∈ t
      · have hte : t.erase q ⊆ s.erase q := Finset.erase_subset_erase q hts
        refine Or.inr ⟨hqt, fun hτt ↦ hnt (hτt.trans hte), ?_⟩
        exact K.down_closed huK (Finset.union_subset_union_left hte)
          (Finset.Nonempty.mono Finset.subset_union_right (K.nonempty_of_mem_faces hτ))
      · refine Or.inl ⟨hqt, ?_, fun hτt ↦ hnt (fun x hx ↦ Finset.mem_erase.mpr
            ⟨fun hxq ↦ hqt (hxq ▸ hτt hx), hts (hτt hx)⟩)⟩
        have hts' : t ⊆ (s.erase q) ∪ τ :=
          (Finset.subset_erase.mpr ⟨hts, hqt⟩).trans Finset.subset_union_left
        exact K.down_closed huK hts' ht
  indep := by
    classical
    intro s hs
    rcases hs.2 with ⟨_, hsK, _⟩ | ⟨hqs, hnt, huK⟩
    · exact K.indep hsK
    · obtain ⟨μ, hμ_pos, hμ_supp, hμ_sum, hμ_comb⟩ :=
        convexHull_witness_of_mem_intrinsicInterior (K.indep hτ) hq
      have hq_not_u : q ∉ (s.erase q) ∪ τ :=
        not_mem_faces_of_mem_intrinsicInterior K hτ hcard hq huK
      rw [affineIndependent_iff]
      intro u w hsum hvs i hi
      let wf : (Fin n → ℝ) → ℝ := fun x ↦
        if h : x ∈ s then if ⟨x, h⟩ ∈ u then w ⟨x, h⟩ else 0 else 0
      have hsum_s : ∑ x ∈ s, wf x = 0 := by
        have hsub : u ⊆ s.attach := fun y _ ↦ Finset.mem_attach s y
        have h1 : ∑ x ∈ s, wf x = ∑ y ∈ s.attach, wf y.1 := (Finset.sum_attach s wf).symm
        have h2 : ∑ y ∈ s.attach, wf y.1 = ∑ y ∈ u, w y := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun y hy ↦ by simp [wf, y.2, hy]
          · intro y _ hyu; simp [wf, y.2, hyu]
        exact (h1.trans h2).trans hsum
      have hcomb_s : ∑ x ∈ s, wf x • x = 0 := by
        have hsub : u ⊆ s.attach := fun y _ ↦ Finset.mem_attach s y
        have h1 : ∑ x ∈ s, wf x • x = ∑ y ∈ s.attach, wf y.1 • y.1 :=
          (Finset.sum_attach s (fun x ↦ wf x • x)).symm
        have h2 : ∑ y ∈ s.attach, wf y.1 • y.1 = ∑ y ∈ u, w y • y.1 := by
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun y hy ↦ by simp [wf, y.2, hy]
          · intro y _ hyu; simp [wf, y.2, hyu]
        exact (h1.trans h2).trans hvs
      let F := (s.erase q) ∪ τ
      let w' : (Fin n → ℝ) → ℝ := fun x ↦
        (if x ∈ s.erase q then wf x else 0) + wf q * μ x
      have hsum_F : ∑ x ∈ F, w' x = 0 := by
        have hF1 : ∑ x ∈ F, (if x ∈ s.erase q then wf x else 0) = ∑ x ∈ s.erase q, wf x := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          · intro x _ hx; simp [hx]
        have hF2 : ∑ x ∈ F, wf q * μ x = wf q * ∑ x ∈ τ, μ x := by
          rw [← Finset.mul_sum, ← Finset.sum_subset Finset.subset_union_right]
          intro x _ hx; exact hμ_supp x hx
        have hadd : ∑ x ∈ s.erase q, wf x + wf q = ∑ x ∈ s, wf x := by
          rw [add_comm, Finset.add_sum_erase s wf hqs]
        simp only [w', Finset.sum_add_distrib, hF1, hF2, hμ_sum, mul_one, hadd, hsum_s]
      have hcomb_F : ∑ x ∈ F, w' x • x = 0 := by
        have hF1 : ∑ x ∈ F, (if x ∈ s.erase q then wf x else 0) • x =
            ∑ x ∈ s.erase q, wf x • x := by
          rw [← Finset.sum_subset Finset.subset_union_left]
          · refine Finset.sum_congr rfl fun x hx ↦ by simp [hx]
          · intro x _ hx; simp [hx]
        have hF2 : ∑ x ∈ F, (wf q * μ x) • x = wf q • ∑ x ∈ τ, μ x • x := by
          simp_rw [mul_smul, ← Finset.smul_sum]
          congr 1
          rw [← Finset.sum_subset Finset.subset_union_right]
          intro x _ hx; simp [hμ_supp x hx]
        have hadd : ∑ x ∈ s.erase q, wf x • x + wf q • q = ∑ x ∈ s, wf x • x := by
          rw [add_comm, Finset.add_sum_erase s (fun x ↦ wf x • x) hqs]
        simp_rw [w', add_smul, Finset.sum_add_distrib, hF1, hF2, hμ_comb, hadd, hcomb_s]
      have hw'_zero := affineIndependent_sum_eq_zero (K.indep huK) hsum_F hcomb_F
      obtain ⟨u₀, hu₀τ, hu₀_not⟩ : ∃ u₀ ∈ τ, u₀ ∉ s.erase q := by
        by_contra hall; push Not at hall; exact hnt hall
      have hw'_u₀ := hw'_zero u₀ (Finset.mem_union_right _ hu₀τ)
      have hwfq : wf q = 0 := by
        dsimp only [w'] at hw'_u₀
        simp only [hu₀_not, ↓reduceIte, zero_add, mul_eq_zero] at hw'_u₀
        exact hw'_u₀.resolve_right (hμ_pos u₀ hu₀τ).ne'
      have hwf_zero : ∀ x ∈ s, wf x = 0 := by
        intro x hxs
        by_cases hxq : x = q
        · exact hxq ▸ hwfq
        · have hx_er : x ∈ s.erase q := Finset.mem_erase.mpr ⟨hxq, hxs⟩
          have hw'_x := hw'_zero x (Finset.mem_union_left _ hx_er)
          dsimp only [w'] at hw'_x
          simpa only [hx_er, ↓reduceIte, hwfq, zero_mul, add_zero] using hw'_x
      have hwfi := hwf_zero i.1 i.2
      simpa [wf, i.2, hi] using hwfi
  inter_subset_convexHull := by
    classical
    intro s₁ s₂ hs₁ hs₂ x ⟨hx₁, hx₂⟩
    obtain ⟨μ, hμ_pos, hμ_supp, hμ_sum, hμ_comb⟩ :=
      convexHull_witness_of_mem_intrinsicInterior (K.indep hτ) hq
    have hμ_nn : ∀ y, 0 ≤ μ y := fun y ↦ by
      by_cases hy : y ∈ τ
      · exact (hμ_pos y hy).le
      · rw [hμ_supp y hy]
    have hq_not_τ : q ∉ τ := not_mem_faces_of_mem_intrinsicInterior K hτ hcard hq hτ
    obtain ⟨α, hα0, hα_supp, hα_sum, hα_comb⟩ := mem_convexHull_finset_iff.mp hx₁
    obtain ⟨β, hβ0, hβ_supp, hβ_sum, hβ_comb⟩ := mem_convexHull_finset_iff.mp hx₂
    let liftFace : Finset (Fin n → ℝ) → Finset (Fin n → ℝ) := fun s ↦
      if q ∈ s then (s.erase q) ∪ τ else s
    have hF_mem : ∀ {s}, s ∈ stellarFaces K τ q → liftFace s ∈ K.faces := by
      intro s hs
      dsimp only [liftFace]
      rcases hs.2 with ⟨hqs, hsK, _⟩ | ⟨hqs, _, huK⟩
      · simp only [hqs, ↓reduceIte]; exact hsK
      · simp only [hqs, ↓reduceIte]; exact huK
    let α' : (Fin n → ℝ) → ℝ := fun y ↦ (if y = q then 0 else α y) + α q * μ y
    let β' : (Fin n → ℝ) → ℝ := fun y ↦ (if y = q then 0 else β y) + β q * μ y
    obtain ⟨hα'_nn, hα'_supp, hα'_sum, hα'_comb⟩ := stellar_lift_weight hq_not_τ hμ_nn hμ_supp
      hμ_sum hμ_comb hα0 hα_supp hα_sum hα_comb
    obtain ⟨hβ'_nn, hβ'_supp, hβ'_sum, hβ'_comb⟩ := stellar_lift_weight hq_not_τ hμ_nn hμ_supp
      hμ_sum hμ_comb hβ0 hβ_supp hβ_sum hβ_comb
    have hxF₁ : x ∈ convexHull ℝ (liftFace s₁ : Set (Fin n → ℝ)) :=
      mem_convexHull_finset_iff.mpr ⟨α', hα'_nn, hα'_supp, hα'_sum, hα'_comb⟩
    have hxF₂ : x ∈ convexHull ℝ (liftFace s₂ : Set (Fin n → ℝ)) :=
      mem_convexHull_finset_iff.mpr ⟨β', hβ'_nn, hβ'_supp, hβ'_sum, hβ'_comb⟩
    have hinter := K.inter_subset_convexHull (hF_mem hs₁) (hF_mem hs₂) ⟨hxF₁, hxF₂⟩
    rw [← Finset.coe_inter] at hinter
    obtain ⟨γ, _, hγ_supp, hγ_sum, hγ_comb⟩ := mem_convexHull_finset_iff.mp hinter
    have hαγ : α' = γ := affineIndependent_weights_eq (K.indep (hF_mem hs₁)) hα'_supp
      (fun y hy ↦ hγ_supp y fun hmem ↦ hy (Finset.mem_inter.mp hmem).1)
      hα'_sum (by
        rw [← hγ_sum]
        exact (Finset.sum_subset (Finset.inter_subset_left (s₁ := liftFace s₁))
          fun y _ hy ↦ hγ_supp y hy).symm)
      (by
        rw [hα'_comb, ← hγ_comb]
        exact Finset.sum_subset (Finset.inter_subset_left (s₁ := liftFace s₁))
          fun y _ hy ↦ by rw [hγ_supp y hy, zero_smul])
    have hβγ : β' = γ := affineIndependent_weights_eq (K.indep (hF_mem hs₂)) hβ'_supp
      (fun y hy ↦ hγ_supp y fun hmem ↦ hy (Finset.mem_inter.mp hmem).2)
      hβ'_sum (by
        rw [← hγ_sum]
        exact (Finset.sum_subset (Finset.inter_subset_right (s₁ := liftFace s₁))
          fun y _ hy ↦ hγ_supp y hy).symm)
      (by
        rw [hβ'_comb, ← hγ_comb]
        exact Finset.sum_subset (Finset.inter_subset_right (s₁ := liftFace s₁))
          fun y _ hy ↦ by rw [hγ_supp y hy, zero_smul])
    have hαβ' : α' = β' := hαγ.trans hβγ.symm
    have hq_eq : α q = β q := by
      by_cases hq₁ : q ∈ s₁ <;> by_cases hq₂ : q ∈ s₂
      · obtain ⟨_, hnt₁, _⟩ := hs₁.2.resolve_left (fun h ↦ h.1 hq₁)
        obtain ⟨_, hnt₂, _⟩ := hs₂.2.resolve_left (fun h ↦ h.1 hq₂)
        obtain ⟨u, huτ, hu_not⟩ : ∃ u ∈ τ, u ∉ s₁.erase q := by
          by_contra hall; push Not at hall; exact hnt₁ hall
        obtain ⟨v, hvτ, hv_not⟩ : ∃ v ∈ τ, v ∉ s₂.erase q := by
          by_contra hall; push Not at hall; exact hnt₂ hall
        have huq : u ≠ q := fun heq ↦ hq_not_τ (heq ▸ huτ)
        have hvq : v ≠ q := fun heq ↦ hq_not_τ (heq ▸ hvτ)
        have hαu : α u = 0 := hα_supp u fun hmem ↦ hu_not (Finset.mem_erase.mpr ⟨huq, hmem⟩)
        have hβv : β v = 0 := hβ_supp v fun hmem ↦ hv_not (Finset.mem_erase.mpr ⟨hvq, hmem⟩)
        have heu := congrFun hαβ' u
        have hev := congrFun hαβ' v
        dsimp only [α', β'] at heu hev
        simp only [huq, ↓reduceIte, hαu, zero_add] at heu
        simp only [hvq, ↓reduceIte, hβv, zero_add] at hev
        have hle1 : β q * μ u ≤ α q * μ u := by linarith [hβ0 u]
        have hle2 : α q * μ v ≤ β q * μ v := by linarith [hα0 v]
        exact le_antisymm ((mul_le_mul_iff_left₀ (hμ_pos v hvτ)).mp hle2)
          ((mul_le_mul_iff_left₀ (hμ_pos u huτ)).mp hle1)
      · obtain ⟨_, _, hnt₂⟩ := hs₂.2.resolve_right (fun h ↦ hq₂ h.1)
        obtain ⟨v, hvτ, hv_not⟩ : ∃ v ∈ τ, v ∉ s₂ := by
          by_contra hall; push Not at hall; exact hnt₂ hall
        have hvq : v ≠ q := fun heq ↦ hq_not_τ (heq ▸ hvτ)
        have hev := congrFun hαβ' v
        dsimp only [α', β'] at hev
        simp only [hvq, ↓reduceIte, hβ_supp v hv_not, hβ_supp q hq₂, zero_mul, add_zero] at hev
        have hmul0 : α q * μ v = 0 := by
          have hnn : 0 ≤ α q * μ v := mul_nonneg (hα0 q) (hμ_pos v hvτ).le
          linarith [hα0 v]
        have hαq0 : α q = 0 := (mul_eq_zero.mp hmul0).resolve_right (hμ_pos v hvτ).ne'
        rw [hαq0, hβ_supp q hq₂]
      · obtain ⟨_, _, hnt₁⟩ := hs₁.2.resolve_right (fun h ↦ hq₁ h.1)
        obtain ⟨u, huτ, hu_not⟩ : ∃ u ∈ τ, u ∉ s₁ := by
          by_contra hall; push Not at hall; exact hnt₁ hall
        have huq : u ≠ q := fun heq ↦ hq_not_τ (heq ▸ huτ)
        have heu := congrFun hαβ' u
        dsimp only [α', β'] at heu
        simp only [huq, ↓reduceIte, hα_supp u hu_not, hα_supp q hq₁, zero_mul, add_zero] at heu
        have hmul0 : β q * μ u = 0 := by
          have hnn : 0 ≤ β q * μ u := mul_nonneg (hβ0 q) (hμ_pos u huτ).le
          linarith [hβ0 u]
        have hβq0 : β q = 0 := (mul_eq_zero.mp hmul0).resolve_right (hμ_pos u huτ).ne'
        rw [hα_supp q hq₁, hβq0]
      · rw [hα_supp q hq₁, hβ_supp q hq₂]
    have hαβ : α = β := by
      ext y
      by_cases hyq : y = q
      · exact hyq ▸ hq_eq
      · have hey := congrFun hαβ' y
        dsimp only [α', β'] at hey
        simp only [hyq, ↓reduceIte, hq_eq] at hey
        linarith
    have hsupp_inter : ∀ y, y ∉ s₁ ∩ s₂ → α y = 0 := fun y hy ↦ by
      rw [Finset.mem_inter, not_and] at hy
      by_cases hy₁ : y ∈ s₁
      · rw [hαβ]; exact hβ_supp y (hy hy₁)
      · exact hα_supp y hy₁
    rw [← Finset.coe_inter]
    refine mem_convexHull_finset_iff.mpr ⟨α, hα0, hsupp_inter, ?_, ?_⟩
    · rw [← hα_sum]
      exact Finset.sum_subset Finset.inter_subset_left fun y _ hy ↦ hsupp_inter y hy
    · rw [← hα_comb]
      exact Finset.sum_subset Finset.inter_subset_left fun y _ hy ↦ by
        rw [hsupp_inter y hy, zero_smul]

/-- Membership characterization for faces of `stellarComplex K hτ hcard hq`. -/
@[simp] theorem mem_stellarComplex_faces {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))))
    {s : Finset (Fin n → ℝ)} :
    s ∈ (stellarComplex K hτ hcard hq).faces ↔ s ∈ stellarFaces K τ q := Iff.rfl

/-- Every simplex of `stellarComplex K hτ hcard hq` is contained in the convex hull of a face
of `K` (specifically `if q ∈ s then (s.erase q) ∪ τ else s`). -/
theorem stellarComplex_convexHull_subset {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))))
    {s : Finset (Fin n → ℝ)} (hs : s ∈ (stellarComplex K hτ hcard hq).faces) :
    ∃ F ∈ K.faces, convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ convexHull ℝ (F : Set (Fin n → ℝ)) := by
  classical
  rcases hs.2 with ⟨_, hsK, _⟩ | ⟨_, _, huK⟩
  · exact ⟨s, hsK, Set.Subset.rfl⟩
  · refine ⟨(s.erase q) ∪ τ, huK, convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)⟩
    by_cases hyq : y = q
    · rw [hyq]; exact convexHull_mono Finset.subset_union_right (intrinsicInterior_subset hq)
    · exact subset_convexHull ℝ _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyq, hy⟩))

/-- The vertices of `stellarComplex K hτ hcard hq` lie in `insert q K.vertices`. -/
theorem vertices_stellarComplex_subset {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    (stellarComplex K hτ hcard hq).vertices ⊆ insert q K.vertices := by
  intro v hv
  rcases hv.2 with ⟨_, hvK, _⟩ | ⟨hqv, _, huK⟩
  · exact Set.mem_insert_of_mem q hvK
  · have hvq : v = q := (Finset.mem_singleton.mp hqv).symm
    rw [hvq]; exact Set.mem_insert q _

/-- If `K.faces` is finite, then `(stellarComplex K hτ hcard hq).faces` is finite. -/
theorem finite_faces_stellarComplex {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hK_fin : K.faces.Finite) {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces)
    (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    (stellarComplex K hτ hcard hq).faces.Finite := by
  have hK_vert_fin : K.vertices.Finite :=
    hK_fin.preimage fun a _ b _ h ↦ Finset.singleton_injective h
  have hvert_fin : (insert q K.vertices).Finite := hK_vert_fin.insert q
  refine (hvert_fin.finite_subsets.preimage Finset.coe_injective.injOn).subset fun s hs v hv ↦ ?_
  exact vertices_stellarComplex_subset K hτ hcard hq
    ((stellarComplex K hτ hcard hq).down_closed hs (Finset.singleton_subset_iff.mpr hv)
      (Finset.singleton_nonempty v))

/-- Geometric stellar subdivision preserves the underlying space `|K|`. -/
theorem space_stellarComplex {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    (stellarComplex K hτ hcard hq).space = K.space := by
  classical
  ext x
  rw [SimplicialComplex.mem_space_iff, SimplicialComplex.mem_space_iff]
  constructor
  · rintro ⟨s, hs, hxs⟩
    obtain ⟨F, hF, hsub⟩ := stellarComplex_convexHull_subset K hτ hcard hq hs
    exact ⟨F, hF, hsub hxs⟩
  · rintro ⟨F, hF, hxF⟩
    have hq_not_F : q ∉ F := not_mem_faces_of_mem_intrinsicInterior K hτ hcard hq hF
    by_cases hτF : τ ⊆ F
    · obtain ⟨μ, hμ_pos, hμ_supp, hμ_sum, hμ_comb⟩ :=
        convexHull_witness_of_mem_intrinsicInterior (K.indep hτ) hq
      obtain ⟨w, hw0, hw_supp, hw_sum, hw_comb⟩ := mem_convexHull_finset_iff.mp hxF
      have hτ_ne : τ.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨v₀, hv₀τ, hv₀_min⟩ := Finset.exists_min_image τ (fun v ↦ w v / μ v) hτ_ne
      let t : ℝ := w v₀ / μ v₀
      have ht0 : 0 ≤ t := div_nonneg (hw0 v₀) (hμ_pos v₀ hv₀τ).le
      have h_le_w (y : Fin n → ℝ) (hy : y ∈ τ) : t * μ y ≤ w y :=
        (le_div_iff₀ (hμ_pos y hy)).mp (hv₀_min y hy)
      have hw_v₀ : w v₀ - t * μ v₀ = 0 := by
        simp [t, div_mul_cancel₀ _ (hμ_pos v₀ hv₀τ).ne']
      let w' : (Fin n → ℝ) → ℝ := fun y ↦ if y = q then t else w y - t * μ y
      let s : Finset (Fin n → ℝ) := insert q (F.erase v₀)
      have hs_mem : s ∈ (stellarComplex K hτ hcard hq).faces := by
        refine ⟨⟨q, Finset.mem_insert_self _ _⟩, Or.inr ⟨Finset.mem_insert_self _ _, ?_, ?_⟩⟩
        · have hq_er : q ∉ F.erase v₀ := fun hmem ↦ hq_not_F (Finset.mem_of_mem_erase hmem)
          rw [Finset.erase_insert hq_er]
          exact fun hsub ↦ Finset.notMem_erase v₀ F (hsub hv₀τ)
        · have hq_er : q ∉ F.erase v₀ := fun hmem ↦ hq_not_F (Finset.mem_of_mem_erase hmem)
          rw [Finset.erase_insert hq_er]
          have hFu : (F.erase v₀) ∪ τ = F := by
            ext y; simp only [Finset.mem_union, Finset.mem_erase]
            exact ⟨fun h ↦ h.elim (fun h' ↦ h'.2) (fun hy ↦ hτF hy), fun hy ↦
              if heq : y = v₀ then Or.inr (heq ▸ hv₀τ) else Or.inl ⟨heq, hy⟩⟩
          rwa [hFu]
      refine ⟨s, hs_mem, mem_convexHull_finset_iff.mpr ⟨w', fun y ↦ ?_, fun y hy ↦ ?_, ?_, ?_⟩⟩
      · by_cases hyq : y = q
        · simp [w', hyq, ht0]
        · simp only [w', hyq, ↓reduceIte]
          by_cases hyτ : y ∈ τ
          · exact sub_nonneg.mpr (h_le_w y hyτ)
          · rw [hμ_supp y hyτ, mul_zero, sub_zero]; exact hw0 y
      · have hyq : y ≠ q := fun heq ↦ hy (heq ▸ Finset.mem_insert_self _ _)
        simp only [w', hyq, ↓reduceIte]
        have hy_er : y ∉ F.erase v₀ := fun hmem ↦ hy (Finset.mem_insert_of_mem hmem)
        by_cases hy₀ : y = v₀
        · subst hy₀; exact hw_v₀
        · have hyF : y ∉ F := fun hmem ↦ hy_er (Finset.mem_erase.mpr ⟨hy₀, hmem⟩)
          have hyτ : y ∉ τ := fun hmem ↦ hyF (hτF hmem)
          rw [hw_supp y hyF, hμ_supp y hyτ, mul_zero, sub_zero]
      · have hq_er : q ∉ F.erase v₀ := fun hmem ↦ hq_not_F (Finset.mem_of_mem_erase hmem)
        rw [Finset.sum_insert hq_er]
        have hsum_er : ∑ y ∈ F.erase v₀, w' y = ∑ y ∈ F, (w y - t * μ y) := by
          have h1 : ∑ y ∈ F.erase v₀, w' y = ∑ y ∈ F.erase v₀, (w y - t * μ y) :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hyq : y ≠ q := fun heq ↦ hq_not_F (heq ▸ Finset.mem_of_mem_erase hy)
              simp [w', hyq]
          rw [h1, ← zero_add (∑ y ∈ F.erase v₀, (w y - t * μ y)), ← hw_v₀,
            Finset.add_sum_erase F (fun y ↦ w y - t * μ y) (hτF hv₀τ)]
        have hμ_F : ∑ y ∈ F, μ y = 1 := by
          rw [← hμ_sum]
          exact (Finset.sum_subset hτF fun y _ hy ↦ hμ_supp y hy).symm
        have hwt_q : w' q = t := by simp [w']
        rw [hwt_q, hsum_er, Finset.sum_sub_distrib, hw_sum, ← Finset.mul_sum, hμ_F, mul_one]
        ring
      · have hq_er : q ∉ F.erase v₀ := fun hmem ↦ hq_not_F (Finset.mem_of_mem_erase hmem)
        rw [Finset.sum_insert hq_er]
        have hsum_er : ∑ y ∈ F.erase v₀, w' y • y = ∑ y ∈ F, (w y - t * μ y) • y := by
          have h1 : ∑ y ∈ F.erase v₀, w' y • y = ∑ y ∈ F.erase v₀, (w y - t * μ y) • y :=
            Finset.sum_congr rfl fun y hy ↦ by
              have hyq : y ≠ q := fun heq ↦ hq_not_F (heq ▸ Finset.mem_of_mem_erase hy)
              simp [w', hyq]
          have hv0_smul : (w v₀ - t * μ v₀) • v₀ = 0 := by rw [hw_v₀, zero_smul]
          rw [h1, ← zero_add (∑ y ∈ F.erase v₀, (w y - t * μ y) • y), ← hv0_smul,
            Finset.add_sum_erase F (fun y ↦ (w y - t * μ y) • y) (hτF hv₀τ)]
        have hμ_F : ∑ y ∈ F, μ y • y = q := by
          rw [← hμ_comb]
          exact (Finset.sum_subset hτF fun y _ hy ↦ by simp [hμ_supp y hy]).symm
        have hwt_q : w' q = t := by simp [w']
        rw [hwt_q, hsum_er]
        simp_rw [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum, hμ_F, hw_comb]
        abel
    · exact ⟨F, ⟨K.nonempty_of_mem_faces hF, Or.inl ⟨hq_not_F, hF, hτF⟩⟩, hxF⟩

/-- For any face `s` of `stellarComplex K hτ hcard hq` containing `q`, the open simplex of `s` lies
inside the open simplex of `(s.erase q) ∪ τ` in `K`. -/
theorem stellarComplex_intrinsicInterior_subset {n : ℕ} (K : SimplicialComplex ℝ (Fin n → ℝ))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ))))
    {s : Finset (Fin n → ℝ)} (hs : s ∈ (stellarComplex K hτ hcard hq).faces) (hqs : q ∈ s) :
    intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ⊆
      intrinsicInterior ℝ (convexHull ℝ (((s.erase q) ∪ τ : Finset (Fin n → ℝ)) :
        Set (Fin n → ℝ))) := by
  classical
  have huK : (s.erase q) ∪ τ ∈ K.faces := (hs.2.resolve_left (fun h ↦ h.1 hqs)).2.2
  have hq_not_τ : q ∉ τ := not_mem_faces_of_mem_intrinsicInterior K hτ hcard hq hτ
  obtain ⟨μ, hμ_pos, hμ_supp, hμ_sum, hμ_comb⟩ :=
    convexHull_witness_of_mem_intrinsicInterior (K.indep hτ) hq
  intro x hxs
  obtain ⟨w, hw_pos, hw_supp, hw_sum, hw_comb⟩ :=
    convexHull_witness_of_mem_intrinsicInterior ((stellarComplex K hτ hcard hq).indep hs) hxs
  have hw_nn : ∀ y, 0 ≤ w y := fun y ↦ by
    by_cases hy : y ∈ s
    · exact (hw_pos y hy).le
    · rw [hw_supp y hy]
  have hμ_nn : ∀ y, 0 ≤ μ y := fun y ↦ by
    by_cases hy : y ∈ τ
    · exact (hμ_pos y hy).le
    · rw [hμ_supp y hy]
  let F := (s.erase q) ∪ τ
  let w' : (Fin n → ℝ) → ℝ := fun y ↦ (if y = q then 0 else w y) + w q * μ y
  obtain ⟨_, _, hw'_sum, hw'_comb⟩ := stellar_lift_weight hq_not_τ hμ_nn hμ_supp hμ_sum hμ_comb
    hw_nn hw_supp hw_sum hw_comb
  have hF_eq : (if q ∈ s then (s.erase q) ∪ τ else s) = F := by simp [F, hqs]
  rw [hF_eq] at hw'_sum hw'_comb
  have hw'_pos : ∀ y ∈ F, 0 < w' y := fun y hy ↦ by
    rcases Finset.mem_union.mp hy with hy_er | hy_τ
    · have hyq : y ≠ q := Finset.ne_of_mem_erase hy_er
      have hys : y ∈ s := Finset.mem_of_mem_erase hy_er
      have h1 : 0 < if y = q then 0 else w y := by
        simp only [hyq, ↓reduceIte]; exact hw_pos y hys
      have h2 : 0 ≤ w q * μ y := mul_nonneg (hw_pos q hqs).le (hμ_nn y)
      dsimp only [w']
      linarith
    · have hyq : y ≠ q := fun heq ↦ hq_not_τ (heq ▸ hy_τ)
      have h1 : 0 ≤ if y = q then 0 else w y := by
        simp only [hyq, ↓reduceIte]; exact hw_nn y
      have h2 : 0 < w q * μ y := mul_pos (hw_pos q hqs) (hμ_pos y hy_τ)
      dsimp only [w']
      linarith
  have hrange : Set.range ((↑) : F → Fin n → ℝ) = (F : Set (Fin n → ℝ)) := Subtype.range_coe
  rw [← hrange, (K.indep huK).mem_intrinsicInterior_convexHull_iff]
  have hw'_sum_coe : ∑ y : F, w' y.1 = 1 := by
    rw [Finset.sum_coe_sort F w']
    exact hw'_sum
  have hw'_comb_coe : ∑ y : F, w' y.1 • y.1 = x := by
    rw [Finset.sum_coe_sort F (fun y ↦ w' y • y)]
    exact hw'_comb
  refine ⟨fun y ↦ w' y.1, fun y ↦ hw'_pos y.1 y.2, hw'_sum_coe, ?_⟩
  rw [Finset.affineCombination_eq_linear_combination _ _ _ hw'_sum_coe]
  exact hw'_comb_coe

/-- Compatibility with any finite family of polyhedra `PolyhedronOfForms (S j)` is preserved by
geometric stellar subdivision. -/
theorem stellarComplex_compat {n : ℕ} {ι : Type*} (S : ι → Finset (McNaughton.IntAffineForm n))
    (K : SimplicialComplex ℝ (Fin n → ℝ))
    (hcompat : ∀ s ∈ K.faces, ∀ j : ι,
      (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩
        McNaughton.PolyhedronOfForms (S j)).Nonempty →
      convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ McNaughton.PolyhedronOfForms (S j))
    {τ : Finset (Fin n → ℝ)} (hτ : τ ∈ K.faces) (hcard : 2 ≤ τ.card) {q : Fin n → ℝ}
    (hq : q ∈ intrinsicInterior ℝ (convexHull ℝ (τ : Set (Fin n → ℝ)))) :
    ∀ s ∈ (stellarComplex K hτ hcard hq).faces, ∀ j : ι,
      (intrinsicInterior ℝ (convexHull ℝ (s : Set (Fin n → ℝ))) ∩
        McNaughton.PolyhedronOfForms (S j)).Nonempty →
      convexHull ℝ (s : Set (Fin n → ℝ)) ⊆ McNaughton.PolyhedronOfForms (S j) := by
  intro s hs j ⟨x, hxs, hxP⟩
  by_cases hqs : q ∈ s
  · have hsub := stellarComplex_convexHull_subset K hτ hcard hq hs
    obtain ⟨F, hF, hFsub⟩ := hsub
    have huK : (s.erase q) ∪ τ ∈ K.faces := (hs.2.resolve_left (fun h ↦ h.1 hqs)).2.2
    have hxi : x ∈ intrinsicInterior ℝ (convexHull ℝ (((s.erase q) ∪ τ : Finset (Fin n → ℝ)) :
        Set (Fin n → ℝ))) :=
      stellarComplex_intrinsicInterior_subset K hτ hcard hq hs hqs hxs
    have hFP := hcompat ((s.erase q) ∪ τ) huK j ⟨x, hxi, hxP⟩
    have hsub' : convexHull ℝ (s : Set (Fin n → ℝ)) ⊆
        convexHull ℝ (((s.erase q) ∪ τ : Finset (Fin n → ℝ)) : Set (Fin n → ℝ)) := by
      classical
      refine convexHull_min (fun y hy ↦ ?_) (convex_convexHull ℝ _)
      by_cases hyq : y = q
      · rw [hyq]; exact convexHull_mono Finset.subset_union_right (intrinsicInterior_subset hq)
      · exact subset_convexHull ℝ _ (Finset.mem_union_left _ (Finset.mem_erase.mpr ⟨hyq, hy⟩))
    exact hsub'.trans hFP
  · have hsK : s ∈ K.faces := (hs.2.resolve_right (fun h ↦ hqs h.1)).2.1
    exact hcompat s hsK j ⟨x, hxs, hxP⟩

end GeometricStellarSubdivision

end Papers.arxiv_2303_06963
