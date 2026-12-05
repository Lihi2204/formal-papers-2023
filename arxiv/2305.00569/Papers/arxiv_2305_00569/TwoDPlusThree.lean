module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antal Joós,
"Covering the Crosspolytope with Crosspolytopes", arXiv:2305.00569 (v1),
https://arxiv.org/abs/2305.00569v1. Original paper copyright (c) 2023 Antal Joós,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_00569/README.md.
-/

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets

/-!
# Covering the Crosspolytope with $2d + 3$ Crosspolytopes

Formalization of the parallel-facet and vertex-adjacent-facet non-co-containment lemmas,
hypercube Hamming-diameter cardinality bounds in dimensions $d = 4$ and $d = 5$, the exact
covering functional $\gamma_{2d + 3}(K^d) = (d - 1) / d$ for $d \in \{4, 5\}$, the monotonicity
upper bounds for $d \ge 6$, and the conditional unification with Joós's $(2d + 3)$-covering
conjecture from Antal Joós, *Covering the Crosspolytope with Crosspolytopes* (`arXiv:2305.00569v1`).

## Main declarations

- **Facet-centre non-co-containment**:
  `Papers.arxiv_2305_00569.not_mem_homotheticCrossPolytope_of_areParallelCrossFacets`,
  `Papers.arxiv_2305_00569.not_mem_homotheticTranslate_of_areParallelCrossFacets`,
  `Papers.arxiv_2305_00569.not_mem_homotheticCrossPolytope_of_crossFacet_inter_singleton`,
  `Papers.arxiv_2305_00569.not_mem_homotheticTranslate_of_crossFacet_inter_singleton`.
- **Boolean hypercube Hamming diameter bounds**:
  `Papers.arxiv_2305_00569.signHammingDist`,
  `Papers.arxiv_2305_00569.signHammingDist_def`,
  `Papers.arxiv_2305_00569.signHammingDist_self`,
  `Papers.arxiv_2305_00569.signHammingDist_comm`,
  `Papers.arxiv_2305_00569.signHammingDist_xor`,
  `Papers.arxiv_2305_00569.card_le_five_of_signHammingDist_le_two`,
  `Papers.arxiv_2305_00569.card_le_ten_of_signHammingDist_le_three`.
- **Covering functional for $m = 2d + 3$ and conjecture unification**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_eleven_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_thirteen_five`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_four_or_five`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_le_of_six_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_two_le_of_six_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_of_conjecture`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.00569v1`, lines 280–471):

- `\label{lem:diagonal}` (lines 280–288):
  `Papers.arxiv_2305_00569.not_mem_homotheticTranslate_of_areParallelCrossFacets`,
  `Papers.arxiv_2305_00569.not_mem_homotheticCrossPolytope_of_areParallelCrossFacets`.
- `\label{lem:face diagonal}` (lines 289–302):
  `Papers.arxiv_2305_00569.not_mem_homotheticTranslate_of_crossFacet_inter_singleton`,
  `Papers.arxiv_2305_00569.not_mem_homotheticCrossPolytope_of_crossFacet_inter_singleton`.
- Unlabelled $(2d + 3)$-covering theorem for $d \in \{4, 5\}$ (lines 306–464):
  `Papers.arxiv_2305_00569.signHammingDist`,
  `Papers.arxiv_2305_00569.card_le_five_of_signHammingDist_le_two`,
  `Papers.arxiv_2305_00569.card_le_ten_of_signHammingDist_le_three`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_eleven_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_thirteen_five`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_four_or_five`.
- Post-proof monotonicity remark for $d \ge 6$ (line 466):
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_le_of_six_le`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_two_le_of_six_le`.
- Unlabelled $(2d + 3)$-covering conjecture for $d \ge 6$ (lines 468–470):
  `Convex.CrossPolytopeCoveringConjectureTwoMulAddThree` (from
  `PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets`) and
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_three_of_conjecture`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00569

open Convex Set

/-! ### 1. Non-co-containment of parallel and vertex-adjacent facet centres -/

section FacetCentreSeparation

/-- For `1 ≤ d` and `lam < 1`, no closed `ℓ₁`-ball `homotheticCrossPolytope lam u` can contain the
barycentres of two parallel facets `crossFacet σ₁` and `crossFacet σ₂`. -/
theorem not_mem_homotheticCrossPolytope_of_areParallelCrossFacets {d : ℕ} (hd : 1 ≤ d)
    {σ₁ σ₂ : Fin d → Bool} (hpar : AreParallelCrossFacets (crossFacet σ₁) (crossFacet σ₂))
    {lam : ℝ} (hlam : lam < 1) (u : EuclideanSpace ℝ (Fin d)) :
    ¬ (crossFacetCenter σ₁ ∈ homotheticCrossPolytope lam u ∧
        crossFacetCenter σ₂ ∈ homotheticCrossPolytope lam u) := by
  rintro ⟨h₁, h₂⟩
  rw [mem_homotheticCrossPolytope_iff] at h₁ h₂
  have hall : ∀ i : Fin d, σ₁ i ≠ σ₂ i := (areParallelCrossFacets_crossFacet_iff hd).mp hpar
  have hfilter : Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i) = Finset.univ :=
    Finset.filter_eq_self.mpr fun i _ ↦ hall i
  have hd_ne : (d : ℝ) ≠ 0 := (Nat.cast_pos.mpr hd).ne'
  have hdist : l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) = 2 := by
    rw [l1Norm_crossFacetCenter_sub_eq hd, hfilter, Finset.card_univ, Fintype.card_fin]
    field_simp [hd_ne]
  have htri : l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) ≤ 2 * lam := calc
    l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂)
        ≤ l1Norm (crossFacetCenter σ₁ - u) + l1Norm (u - crossFacetCenter σ₂) :=
      l1Norm_triangle _ _ _
    _ = l1Norm (crossFacetCenter σ₁ - u) + l1Norm (crossFacetCenter σ₂ - u) := by
      rw [l1Norm_sub_comm u]
    _ ≤ lam + lam := add_le_add h₁ h₂
    _ = 2 * lam := by ring
  linarith

/-- For `1 ≤ d` and `0 < lam < 1`, no homothetic translate of `unitCrossPolytope d` with ratio
`lam` can contain the barycentres of two parallel facets `crossFacet σ₁` and `crossFacet σ₂`. -/
theorem not_mem_homotheticTranslate_of_areParallelCrossFacets {d : ℕ} (hd : 1 ≤ d)
    {σ₁ σ₂ : Fin d → Bool} (hpar : AreParallelCrossFacets (crossFacet σ₁) (crossFacet σ₂))
    {lam : ℝ} (hlam₀ : 0 < lam) (hlam₁ : lam < 1) (u : EuclideanSpace ℝ (Fin d)) :
    ¬ (crossFacetCenter σ₁ ∈ homotheticTranslate (unitCrossPolytope d) lam u ∧
        crossFacetCenter σ₂ ∈ homotheticTranslate (unitCrossPolytope d) lam u) := by
  rw [homotheticTranslate_unitCrossPolytope_eq hlam₀ u]
  exact not_mem_homotheticCrossPolytope_of_areParallelCrossFacets hd hpar hlam₁ u

private lemma card_filter_eq_add_card_filter_ne {d : ℕ} (σ₁ σ₂ : Fin d → Bool) :
    (Finset.univ.filter (fun i : Fin d ↦ σ₁ i = σ₂ i)).card +
      (Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i)).card = d := by
  have hdisj : Disjoint (Finset.univ.filter fun i : Fin d ↦ σ₁ i = σ₂ i)
      (Finset.univ.filter fun i : Fin d ↦ σ₁ i ≠ σ₂ i) :=
    Finset.disjoint_left.mpr fun i h1 h2 ↦ (Finset.mem_filter.mp h2).2 (Finset.mem_filter.mp h1).2
  have hunion : (Finset.univ.filter fun i : Fin d ↦ σ₁ i = σ₂ i) ∪
      (Finset.univ.filter fun i : Fin d ↦ σ₁ i ≠ σ₂ i) = Finset.univ := by
    ext i; simp [em]
  rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]

/-- For `1 ≤ d` and `lam < (d - 1) / d`, no closed `ℓ₁`-ball `homotheticCrossPolytope lam u` can
contain the barycentres of two facets `crossFacet σ₁` and `crossFacet σ₂` whose intersection is a
single point `{v}`. -/
theorem not_mem_homotheticCrossPolytope_of_crossFacet_inter_singleton {d : ℕ} (hd : 1 ≤ d)
    {σ₁ σ₂ : Fin d → Bool} {v : EuclideanSpace ℝ (Fin d)}
    (hinter : crossFacet σ₁ ∩ crossFacet σ₂ = {v}) {lam : ℝ}
    (hlam : lam < ((d : ℝ) - 1) / d) (u : EuclideanSpace ℝ (Fin d)) :
    ¬ (crossFacetCenter σ₁ ∈ homotheticCrossPolytope lam u ∧
        crossFacetCenter σ₂ ∈ homotheticCrossPolytope lam u) := by
  rintro ⟨h₁, h₂⟩
  rw [mem_homotheticCrossPolytope_iff] at h₁ h₂
  have heq_card : (Finset.univ.filter (fun i : Fin d ↦ σ₁ i = σ₂ i)).card = 1 :=
    crossFacet_inter_eq_singleton_iff.mp ⟨v, hinter⟩
  have hsum_card := card_filter_eq_add_card_filter_ne σ₁ σ₂
  have hne_card : (Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i)).card = d - 1 := by omega
  have hdist : l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) = 2 * (((d : ℝ) - 1) / d) := by
    rw [l1Norm_crossFacetCenter_sub_eq hd, hne_card, Nat.cast_sub hd, Nat.cast_one]
    ring
  have htri : l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂) ≤ 2 * lam := calc
    l1Norm (crossFacetCenter σ₁ - crossFacetCenter σ₂)
        ≤ l1Norm (crossFacetCenter σ₁ - u) + l1Norm (u - crossFacetCenter σ₂) :=
      l1Norm_triangle _ _ _
    _ = l1Norm (crossFacetCenter σ₁ - u) + l1Norm (crossFacetCenter σ₂ - u) := by
      rw [l1Norm_sub_comm u]
    _ ≤ lam + lam := add_le_add h₁ h₂
    _ = 2 * lam := by ring
  linarith

/-- For `1 ≤ d` and `0 < lam < (d - 1) / d`, no homothetic translate of `unitCrossPolytope d` with
ratio `lam` can contain the barycentres of two facets `crossFacet σ₁` and `crossFacet σ₂` whose
intersection is a single point `{v}`. -/
theorem not_mem_homotheticTranslate_of_crossFacet_inter_singleton {d : ℕ} (hd : 1 ≤ d)
    {σ₁ σ₂ : Fin d → Bool} {v : EuclideanSpace ℝ (Fin d)}
    (hinter : crossFacet σ₁ ∩ crossFacet σ₂ = {v}) {lam : ℝ}
    (hlam₀ : 0 < lam) (hlam₁ : lam < ((d : ℝ) - 1) / d) (u : EuclideanSpace ℝ (Fin d)) :
    ¬ (crossFacetCenter σ₁ ∈ homotheticTranslate (unitCrossPolytope d) lam u ∧
        crossFacetCenter σ₂ ∈ homotheticTranslate (unitCrossPolytope d) lam u) := by
  rw [homotheticTranslate_unitCrossPolytope_eq hlam₀ u]
  exact not_mem_homotheticCrossPolytope_of_crossFacet_inter_singleton hd hinter hlam₁ u

end FacetCentreSeparation

/-! ### 2. Boolean hypercube Hamming distance and diameter bounds for $d = 4, 5$ -/

section HypercubeDiameter

/-- Hamming distance between two boolean sign vectors `σ₁, σ₂ : Fin d → Bool`: the number of
coordinates `i : Fin d` where `σ₁ i ≠ σ₂ i`. -/
def signHammingDist {d : ℕ} (σ₁ σ₂ : Fin d → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i)).card

theorem signHammingDist_def {d : ℕ} (σ₁ σ₂ : Fin d → Bool) :
    signHammingDist σ₁ σ₂ = (Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i)).card := rfl

@[simp, grind =] theorem signHammingDist_self {d : ℕ} (σ : Fin d → Bool) :
    signHammingDist σ σ = 0 := by
  simp [signHammingDist]

/-- Symmetry of `Papers.arxiv_2305_00569.signHammingDist`. -/
theorem signHammingDist_comm {d : ℕ} (σ₁ σ₂ : Fin d → Bool) :
    signHammingDist σ₁ σ₂ = signHammingDist σ₂ σ₁ := by
  simp only [signHammingDist, ne_comm]

/-- Coordinatewise boolean XOR preserves `Papers.arxiv_2305_00569.signHammingDist`. -/
theorem signHammingDist_xor {d : ℕ} (τ σ₁ σ₂ : Fin d → Bool) :
    signHammingDist (fun i ↦ xor (τ i) (σ₁ i)) (fun i ↦ xor (τ i) (σ₂ i)) =
      signHammingDist σ₁ σ₂ := by
  simp only [signHammingDist]
  congr 1; ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  cases τ i <;> cases σ₁ i <;> cases σ₂ i <;> simp

private def trueSupp {d : ℕ} (σ : Fin d → Bool) : Finset (Fin d) :=
  Finset.univ.filter fun i ↦ σ i = true

private lemma trueSupp_injective {d : ℕ} : Function.Injective (trueSupp (d := d)) := by
  intro σ₁ σ₂ h; funext i
  have hi : σ₁ i = true ↔ σ₂ i = true := by
    simpa [trueSupp] using Finset.ext_iff.mp h i
  cases h1 : σ₁ i <;> cases h2 : σ₂ i <;> simp_all

private lemma signHammingDist_false_left {d : ℕ} (σ : Fin d → Bool) :
    signHammingDist (fun _ ↦ false) σ = (trueSupp σ).card := by
  rw [signHammingDist_def]; congr 1; ext i
  simp only [trueSupp, Finset.mem_filter, Finset.mem_univ, true_and]
  cases σ i <;> simp

private lemma signHammingDist_add_two_mul_inter {d : ℕ} (σ₁ σ₂ : Fin d → Bool) :
    signHammingDist σ₁ σ₂ + 2 * (trueSupp σ₁ ∩ trueSupp σ₂).card =
      (trueSupp σ₁).card + (trueSupp σ₂).card := by
  have hunion : Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i) =
      (trueSupp σ₁ \ trueSupp σ₂) ∪ (trueSupp σ₂ \ trueSupp σ₁) := by
    ext i
    simp only [trueSupp, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_sdiff]
    cases σ₁ i <;> cases σ₂ i <;> simp
  have hdisj : Disjoint (trueSupp σ₁ \ trueSupp σ₂) (trueSupp σ₂ \ trueSupp σ₁) :=
    Finset.disjoint_left.mpr fun _ h₁ h₂ ↦ (Finset.mem_sdiff.mp h₁).2 (Finset.mem_sdiff.mp h₂).1
  have hcard : signHammingDist σ₁ σ₂ =
      (trueSupp σ₁ \ trueSupp σ₂).card + (trueSupp σ₂ \ trueSupp σ₁).card := by
    rw [signHammingDist_def, hunion, Finset.card_union_of_disjoint hdisj]
  have h1 := Finset.card_sdiff_add_card_inter (trueSupp σ₁) (trueSupp σ₂)
  have h2 := Finset.card_sdiff_add_card_inter (trueSupp σ₂) (trueSupp σ₁)
  rw [Finset.inter_comm (trueSupp σ₂) (trueSupp σ₁)] at h2
  omega

private lemma exists_setFamily_of_signHammingDist_le {d r : ℕ} {A : Finset (Fin d → Bool)}
    (hne : A.Nonempty) (hdist : ∀ σ₁ ∈ A, ∀ σ₂ ∈ A, signHammingDist σ₁ σ₂ ≤ r) :
    ∃ F : Finset (Finset (Fin d)), F.card = A.card ∧ (∀ S ∈ F, S.card ≤ r) ∧
      (∀ S ∈ F, ∀ T ∈ F, S.card + T.card ≤ r + 2 * (S ∩ T).card) := by
  obtain ⟨σ₀, hσ₀⟩ := hne
  let φ : (Fin d → Bool) → (Fin d → Bool) := fun σ i ↦ xor (σ₀ i) (σ i)
  have hφ_inj : Function.Injective φ := fun a b hab ↦ by
    funext i
    have hi := congr_fun hab i
    dsimp only [φ] at hi
    cases h0 : σ₀ i <;> cases ha : a i <;> cases hb : b i <;> simp_all
  let B : Finset (Fin d → Bool) := A.image φ
  have h0B : (fun _ : Fin d ↦ false) ∈ B := by
    refine Finset.mem_image.mpr ⟨σ₀, hσ₀, ?_⟩
    funext i; dsimp only [φ]; cases σ₀ i <;> rfl
  have hB_dist : ∀ x ∈ B, ∀ y ∈ B, signHammingDist x y ≤ r := by
    intro x hx y hy
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hy
    simpa [φ, signHammingDist_xor] using hdist a ha b hb
  refine ⟨B.image trueSupp, ?_, ?_, ?_⟩
  · rw [Finset.card_image_of_injective _ trueSupp_injective,
      Finset.card_image_of_injective _ hφ_inj]
  · intro S hS
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hS
    rw [← signHammingDist_false_left]
    exact hB_dist _ h0B _ hxB
  · intro S hS T hT
    obtain ⟨x, hxB, rfl⟩ := Finset.mem_image.mp hS
    obtain ⟨y, hyB, rfl⟩ := Finset.mem_image.mp hT
    have hxy := hB_dist x hxB y hyB
    have hid := signHammingDist_add_two_mul_inter x y
    omega

private lemma card_le_choose_of_subset_all {d k : ℕ} {I : Finset (Fin d)}
    {G : Finset (Finset (Fin d))} (hG : ∀ T ∈ G, I ⊆ T ∧ T.card = k) :
    G.card ≤ Nat.choose (d - I.card) (k - I.card) := by
  have hinj : Set.InjOn (fun T : Finset (Fin d) ↦ T \ I) (G : Set (Finset (Fin d))) := by
    intro T₁ hT₁ T₂ hT₂ hEq
    dsimp only at hEq
    rw [← Finset.sdiff_union_of_subset (hG T₁ hT₁).1,
      ← Finset.sdiff_union_of_subset (hG T₂ hT₂).1, hEq]
  have hsub : G.image (fun T ↦ T \ I) ⊆ (Finset.univ \ I).powersetCard (k - I.card) := by
    intro U hU
    obtain ⟨T, hTG, rfl⟩ := Finset.mem_image.mp hU
    refine Finset.mem_powersetCard.mpr ⟨Finset.sdiff_subset_sdiff (Finset.subset_univ T) subset_rfl,
      ?_⟩
    rw [Finset.card_sdiff_of_subset (hG T hTG).1, (hG T hTG).2]
  calc G.card = (G.image (fun T ↦ T \ I)).card := (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.univ \ I).powersetCard (k - I.card)).card := Finset.card_le_card hsub
    _ = Nat.choose (Finset.univ \ I).card (k - I.card) := Finset.card_powersetCard _ _
    _ = Nat.choose (d - I.card) (k - I.card) := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]

private lemma card_filter_eq_one_eq {d : ℕ} (F : Finset (Finset (Fin d))) :
    (F.filter fun S ↦ S.card = 1).card = (Finset.univ.filter fun i : Fin d ↦ {i} ∈ F).card := by
  set F₁ := F.filter fun S ↦ S.card = 1
  set I := Finset.univ.filter fun i : Fin d ↦ {i} ∈ F
  have hImg : I.image (fun i : Fin d ↦ ({i} : Finset (Fin d))) = F₁ := by
    ext S
    simp only [Finset.mem_image, I, F₁, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hiF, rfl⟩; exact ⟨hiF, Finset.card_singleton i⟩
    · rintro ⟨hSF, hcard⟩
      obtain ⟨i, rfl⟩ := Finset.card_eq_one.mp hcard
      exact ⟨i, hSF, rfl⟩
  rw [← hImg, Finset.card_image_of_injective _ Finset.singleton_injective]

private lemma card_filter_eq_zero_le_one {d : ℕ} (F : Finset (Finset (Fin d))) :
    (F.filter fun S ↦ S.card = 0).card ≤ 1 := by
  have hsub : (F.filter fun S ↦ S.card = 0) ⊆ {∅} := by
    intro S hS
    rw [Finset.mem_singleton]
    exact Finset.card_eq_zero.mp (Finset.mem_filter.mp hS).2
  exact (Finset.card_le_card hsub).trans_eq (Finset.card_singleton _)

private lemma subset_of_singleton_mem_of_bound {d k : ℕ} {F : Finset (Finset (Fin d))}
    (hinter : ∀ S ∈ F, ∀ T ∈ F, S.card + T.card ≤ k + 2 * (S ∩ T).card)
    {T : Finset (Fin d)} (hTF : T ∈ F) (hTk : T.card = k) :
    (Finset.univ.filter fun i : Fin d ↦ {i} ∈ F) ⊆ T := by
  intro i hi
  have hiF : ({i} : Finset (Fin d)) ∈ F := (Finset.mem_filter.mp hi).2
  have hbd := hinter {i} hiF T hTF
  rw [Finset.card_singleton, hTk] at hbd
  have hpos : 0 < ({i} ∩ T).card := by omega
  obtain ⟨j, hj⟩ := Finset.card_pos.mp hpos
  obtain ⟨hji, hjT⟩ := Finset.mem_inter.mp hj
  rwa [Finset.mem_singleton.mp hji] at hjT

/-- Any subset `A` of the 4-dimensional boolean hypercube `Fin 4 → Bool` with pairwise Hamming
distance at most `2` has cardinality at most `5`. -/
theorem card_le_five_of_signHammingDist_le_two (A : Finset (Fin 4 → Bool))
    (hdist : ∀ σ₁ ∈ A, ∀ σ₂ ∈ A, signHammingDist σ₁ σ₂ ≤ 2) : A.card ≤ 5 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨F, hFcard, hFsize, hFinter⟩ := exists_setFamily_of_signHammingDist_le hne hdist
  rw [← hFcard]
  set F₀ := F.filter fun S ↦ S.card = 0
  set F₁ := F.filter fun S ↦ S.card = 1
  set F₂ := F.filter fun S ↦ S.card = 2
  set I := Finset.univ.filter fun i : Fin 4 ↦ {i} ∈ F
  have hpart : F.card = F₀.card + F₁.card + F₂.card := by
    have h12 : F = F₀ ∪ (F₁ ∪ F₂) := by
      ext S; simp only [F₀, F₁, F₂, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hSF ↦ ?_, by rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨h, _⟩) <;> exact h⟩
      have hle := hFsize S hSF
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 by omega) with h | h | h <;>
        simp [hSF, h]
    have hd1 : Disjoint F₀ (F₁ ∪ F₂) := Finset.disjoint_left.mpr fun S h0 h12' ↦ by
      have hc0 := (Finset.mem_filter.mp h0).2
      rcases Finset.mem_union.mp h12' with h1 | h2
      · exact absurd ((Finset.mem_filter.mp h1).2 ▸ hc0) (by decide)
      · exact absurd ((Finset.mem_filter.mp h2).2 ▸ hc0) (by decide)
    have hd2 : Disjoint F₁ F₂ := Finset.disjoint_left.mpr fun S h1 h2 ↦ by
      have hc1 := (Finset.mem_filter.mp h1).2
      have hc2 := (Finset.mem_filter.mp h2).2
      omega
    rw [h12, Finset.card_union_of_disjoint hd1, Finset.card_union_of_disjoint hd2, add_assoc]
  have hF₀ : F₀.card ≤ 1 := card_filter_eq_zero_le_one F
  have hF₁ : F₁.card = I.card := card_filter_eq_one_eq F
  have hI_le : I.card ≤ 4 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 4)
  have hI_sub : ∀ T ∈ F₂, I ⊆ T ∧ T.card = 2 := fun T hT ↦ by
    have ⟨hTF, hT2⟩ := Finset.mem_filter.mp hT
    exact ⟨subset_of_singleton_mem_of_bound hFinter hTF hT2, hT2⟩
  by_cases hI0 : I.card = 0
  · have hdisj : Disjoint F₂ (F₂.image compl) := Finset.disjoint_left.mpr fun T hT hTc ↦ by
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hTc
      have hbd := hFinter U (Finset.mem_filter.mp hU).1 Uᶜ (Finset.mem_filter.mp hT).1
      have hinter : U ∩ Uᶜ = ∅ := by ext x; simp
      rw [(Finset.mem_filter.mp hU).2, (Finset.mem_filter.mp hT).2, hinter,
        Finset.card_empty] at hbd
      omega
    have hsub : F₂ ∪ F₂.image compl ⊆ (Finset.univ : Finset (Fin 4)).powersetCard 2 := by
      intro T hT
      rcases Finset.mem_union.mp hT with hT2 | hTc
      · exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ T, (Finset.mem_filter.mp hT2).2⟩
      · obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hTc
        refine Finset.mem_powersetCard.mpr ⟨Finset.subset_univ Uᶜ, ?_⟩
        rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hU).2]
    have h2F₂ : 2 * F₂.card ≤ 6 := by
      have hpow : ((Finset.univ : Finset (Fin 4)).powersetCard 2).card = 6 := by
        rw [Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]; decide
      have hle := (Finset.card_le_card hsub).trans_eq hpow
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ compl_injective] at hle
      omega
    omega
  · by_cases hI1 : I.card = 1
    · have hF₂ : F₂.card ≤ 3 := by
        simpa [hI1] using card_le_choose_of_subset_all hI_sub
      omega
    · by_cases hI2 : I.card = 2
      · have hF₂ : F₂.card ≤ 1 := by
          simpa [hI2] using card_le_choose_of_subset_all hI_sub
        omega
      · have hF₂ : F₂.card = 0 := Finset.card_eq_zero.mpr <| Finset.eq_empty_iff_forall_notMem.mpr
          fun T hT ↦ by
            have hle := Finset.card_le_card (hI_sub T hT).1
            have hT2 := (hI_sub T hT).2
            omega
        omega

private lemma card_le_four_of_pairwise_inter_card_two (G : Finset (Finset (Fin 5)))
    (hcard : ∀ S ∈ G, S.card = 2) (hinter : ∀ S ∈ G, ∀ T ∈ G, (S ∩ T).Nonempty) :
    G.card ≤ 4 := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨S₀, hS₀⟩
  · simp
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.mp (hcard S₀ hS₀)
  have hstar : ∀ x : Fin 5, (∀ S ∈ G, x ∈ S) → G.card ≤ 4 := fun x hx ↦ by
    have hsub : ∀ T ∈ G, ({x} : Finset (Fin 5)) ⊆ T ∧ T.card = 2 := fun T hT ↦
      ⟨Finset.singleton_subset_iff.mpr (hx T hT), hcard T hT⟩
    simpa [Finset.card_singleton] using card_le_choose_of_subset_all hsub
  by_cases ha : ∀ S ∈ G, a ∈ S
  · exact hstar a ha
  by_cases hb : ∀ S ∈ G, b ∈ S
  · exact hstar b hb
  push Not at ha hb
  obtain ⟨S₁, hS₁, haS₁⟩ := ha
  obtain ⟨S₂, hS₂, hbS₂⟩ := hb
  have hbS₁ : b ∈ S₁ := by
    obtain ⟨z, hz⟩ := hinter S₁ hS₁ {a, b} hS₀
    obtain ⟨hz₁, hz₀⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_insert.mp hz₀ with rfl | hzb
    · exact absurd hz₁ haS₁
    · rwa [Finset.mem_singleton.mp hzb] at hz₁
  have haS₂ : a ∈ S₂ := by
    obtain ⟨z, hz⟩ := hinter S₂ hS₂ {a, b} hS₀
    obtain ⟨hz₂, hz₀⟩ := Finset.mem_inter.mp hz
    rcases Finset.mem_insert.mp hz₀ with rfl | hzb
    · exact hz₂
    · exact absurd (Finset.mem_singleton.mp hzb ▸ hz₂) hbS₂
  obtain ⟨c, hc⟩ := Finset.card_eq_one.mp (show (S₁.erase b).card = 1 by
    rw [Finset.card_erase_of_mem hbS₁, hcard S₁ hS₁])
  have hS₁_eq : S₁ = {b, c} := by rw [← Finset.insert_erase hbS₁, hc]
  obtain ⟨d, hd⟩ := Finset.card_eq_one.mp (show (S₂.erase a).card = 1 by
    rw [Finset.card_erase_of_mem haS₂, hcard S₂ hS₂])
  have hS₂_eq : S₂ = {a, d} := by rw [← Finset.insert_erase haS₂, hd]
  have hcd : c = d := by
    obtain ⟨z, hz⟩ := hinter S₁ hS₁ S₂ hS₂
    obtain ⟨hz₁, hz₂⟩ := Finset.mem_inter.mp hz
    rw [hS₁_eq] at hz₁; rw [hS₂_eq] at hz₂
    rcases Finset.mem_insert.mp hz₁ with rfl | hzc
    · exact absurd (hS₂_eq ▸ hz₂) hbS₂
    · rcases Finset.mem_insert.mp hz₂ with hza | hzd
      · exact absurd (hS₁_eq ▸ (hza ▸ hz₁)) haS₁
      · exact (Finset.mem_singleton.mp hzc).symm.trans (Finset.mem_singleton.mp hzd)
  subst hcd
  have hG_sub : G ⊆ ({a, b, c} : Finset (Fin 5)).powersetCard 2 := by
    intro T hT
    refine Finset.mem_powersetCard.mpr ⟨fun x hxT ↦ ?_, hcard T hT⟩
    by_contra hx_not
    obtain ⟨y, hy⟩ := hinter T hT {a, b} hS₀
    obtain ⟨hyT, hy0⟩ := Finset.mem_inter.mp hy
    have hxy : x ≠ y := fun hxy ↦ hx_not (by
      rw [hxy]
      rcases Finset.mem_insert.mp hy0 with rfl | hyb
      · simp
      · simp [Finset.mem_singleton.mp hyb])
    have hT_eq : T = {x, y} := by
      refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
      · intro w hw
        rcases Finset.mem_insert.mp hw with rfl | hwy
        · exact hxT
        · rwa [Finset.mem_singleton.mp hwy]
      · rw [hcard T hT, Finset.card_pair hxy]
    rcases Finset.mem_insert.mp hy0 with rfl | hyb
    · obtain ⟨w, hw⟩ := hinter T hT S₁ hS₁
      obtain ⟨hwT, hw₁⟩ := Finset.mem_inter.mp hw
      rw [hT_eq] at hwT; rw [hS₁_eq] at hw₁
      rcases Finset.mem_insert.mp hwT with rfl | hwa
      · exact hx_not (by
          rcases Finset.mem_insert.mp hw₁ with rfl | hwc
          · simp
          · simp [Finset.mem_singleton.mp hwc])
      · rw [Finset.mem_singleton.mp hwa] at hw₁
        exact haS₁ (hS₁_eq ▸ hw₁)
    · rw [Finset.mem_singleton.mp hyb] at hT_eq
      obtain ⟨w, hw⟩ := hinter T hT S₂ hS₂
      obtain ⟨hwT, hw₂⟩ := Finset.mem_inter.mp hw
      rw [hT_eq] at hwT; rw [hS₂_eq] at hw₂
      rcases Finset.mem_insert.mp hwT with rfl | hwb
      · exact hx_not (by
          rcases Finset.mem_insert.mp hw₂ with rfl | hwc
          · simp
          · simp [Finset.mem_singleton.mp hwc])
      · rw [Finset.mem_singleton.mp hwb] at hw₂
        exact hbS₂ (hS₂_eq ▸ hw₂)
  have htriple : ({a, b, c} : Finset (Fin 5)).card ≤ 3 :=
    (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
      ((Finset.card_insert_le _ _).trans (by simp)) 1)
  calc G.card ≤ (({a, b, c} : Finset (Fin 5)).powersetCard 2).card := Finset.card_le_card hG_sub
    _ = Nat.choose ({a, b, c} : Finset (Fin 5)).card 2 := Finset.card_powersetCard _ _
    _ ≤ Nat.choose 3 2 := Nat.choose_le_choose 2 htriple
    _ ≤ 4 := by decide

/-- Any subset `A` of the 5-dimensional boolean hypercube `Fin 5 → Bool` with pairwise Hamming
distance at most `3` has cardinality at most `10`. -/
theorem card_le_ten_of_signHammingDist_le_three (A : Finset (Fin 5 → Bool))
    (hdist : ∀ σ₁ ∈ A, ∀ σ₂ ∈ A, signHammingDist σ₁ σ₂ ≤ 3) : A.card ≤ 10 := by
  rcases A.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨F, hFcard, hFsize, hFinter⟩ := exists_setFamily_of_signHammingDist_le hne hdist
  rw [← hFcard]
  set F₀ := F.filter fun S ↦ S.card = 0
  set F₁ := F.filter fun S ↦ S.card = 1
  set F₂ := F.filter fun S ↦ S.card = 2
  set F₃ := F.filter fun S ↦ S.card = 3
  set I := Finset.univ.filter fun i : Fin 5 ↦ {i} ∈ F
  have hpart : F.card = F₀.card + F₁.card + F₂.card + F₃.card := by
    have hunion : F = (F₀ ∪ F₁) ∪ (F₂ ∪ F₃) := by
      ext S; simp only [F₀, F₁, F₂, F₃, Finset.mem_union, Finset.mem_filter]
      refine ⟨fun hSF ↦ ?_, by rintro ((⟨h, _⟩ | ⟨h, _⟩) | (⟨h, _⟩ | ⟨h, _⟩)) <;> exact h⟩
      have hle := hFsize S hSF
      rcases (show S.card = 0 ∨ S.card = 1 ∨ S.card = 2 ∨ S.card = 3 by omega) with
          h | h | h | h <;> simp [hSF, h]
    have hd01 : Disjoint F₀ F₁ := Finset.disjoint_left.mpr fun S h0 h1 ↦ by
      have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h1).2; omega
    have hd23 : Disjoint F₂ F₃ := Finset.disjoint_left.mpr fun S h2 h3 ↦ by
      have := (Finset.mem_filter.mp h2).2; have := (Finset.mem_filter.mp h3).2; omega
    have hd0123 : Disjoint (F₀ ∪ F₁) (F₂ ∪ F₃) := Finset.disjoint_left.mpr fun S hL hR ↦ by
      rcases Finset.mem_union.mp hL with h0 | h1 <;> rcases Finset.mem_union.mp hR with h2 | h3
      · have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h0).2; have := (Finset.mem_filter.mp h3).2; omega
      · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h2).2; omega
      · have := (Finset.mem_filter.mp h1).2; have := (Finset.mem_filter.mp h3).2; omega
    rw [hunion, Finset.card_union_of_disjoint hd0123, Finset.card_union_of_disjoint hd01,
      Finset.card_union_of_disjoint hd23]; omega
  have hF₀ : F₀.card ≤ 1 := card_filter_eq_zero_le_one F
  have hF₁ : F₁.card = I.card := card_filter_eq_one_eq F
  have hI_le : I.card ≤ 5 := (Finset.card_le_univ I).trans_eq (Fintype.card_fin 5)
  have hF₂ : F₂.card ≤ 4 := card_le_four_of_pairwise_inter_card_two F₂
    (fun S hS ↦ (Finset.mem_filter.mp hS).2) fun S hS T hT ↦ by
      have hbd := hFinter S (Finset.mem_filter.mp hS).1 T (Finset.mem_filter.mp hT).1
      rw [(Finset.mem_filter.mp hS).2, (Finset.mem_filter.mp hT).2] at hbd
      exact Finset.card_pos.mp (by omega)
  have hF₃ : F₃.card ≤ 4 := by
    rw [← Finset.card_image_of_injective F₃ compl_injective]
    refine card_le_four_of_pairwise_inter_card_two (F₃.image compl) ?_ ?_
    · intro S hS
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
      rw [Finset.card_compl, Fintype.card_fin, (Finset.mem_filter.mp hU).2]
    · intro S hS T hT
      obtain ⟨U, hU, rfl⟩ := Finset.mem_image.mp hS
      obtain ⟨V, hV, rfl⟩ := Finset.mem_image.mp hT
      have hbd := hFinter U (Finset.mem_filter.mp hU).1 V (Finset.mem_filter.mp hV).1
      have hU3 := (Finset.mem_filter.mp hU).2
      have hV3 := (Finset.mem_filter.mp hV).2
      have hunion := Finset.card_union_add_card_inter U V
      have hcompl : (Uᶜ ∩ Vᶜ).card = 5 - (U ∪ V).card := by
        rw [← Finset.compl_union, Finset.card_compl, Fintype.card_fin]
      exact Finset.card_pos.mp (by omega)
  have hI_sub : ∀ T ∈ F₃, I ⊆ T ∧ T.card = 3 := fun T hT ↦ by
    have ⟨hTF, hT3⟩ := Finset.mem_filter.mp hT
    exact ⟨subset_of_singleton_mem_of_bound hFinter hTF hT3, hT3⟩
  have h13 : F₁.card + F₃.card ≤ 5 := by
    by_cases hI1 : I.card ≤ 1
    · omega
    · by_cases hI2 : I.card = 2
      · have hF₃_le : F₃.card ≤ 3 := by
          simpa [hI2] using card_le_choose_of_subset_all hI_sub
        omega
      · by_cases hI3 : I.card = 3
        · have hF₃_le : F₃.card ≤ 1 := by
            simpa [hI3] using card_le_choose_of_subset_all hI_sub
          omega
        · have hF₃_eq : F₃.card = 0 := Finset.card_eq_zero.mpr <|
            Finset.eq_empty_iff_forall_notMem.mpr fun T hT ↦ by
              have hle := Finset.card_le_card (hI_sub T hT).1
              have hT3 := (hI_sub T hT).2
              omega
          omega
  omega

end HypercubeDiameter

/-! ### 3. Covering functional $\gamma_{2d + 3}(K^d)$ and Conjecture unification -/

section CoveringTwoDPlusThree

private lemma signHammingDist_le_sub_two_of_mem_homotheticCrossPolytope {d : ℕ} (hd : 2 ≤ d)
    {lam : ℝ} (hlam : lam < ((d : ℝ) - 1) / d) {u : EuclideanSpace ℝ (Fin d)}
    {σ₁ σ₂ : Fin d → Bool} (h₁ : crossFacetCenter σ₁ ∈ homotheticCrossPolytope lam u)
    (h₂ : crossFacetCenter σ₂ ∈ homotheticCrossPolytope lam u) :
    signHammingDist σ₁ σ₂ ≤ d - 2 := by
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hlam1 : lam < 1 := hlam.trans ((div_lt_one hd_pos).mpr (by linarith))
  have hle_d : signHammingDist σ₁ σ₂ ≤ d := by
    rw [signHammingDist_def]
    exact (Finset.card_filter_le _ _).trans_eq (by simp)
  have hne_d : signHammingDist σ₁ σ₂ ≠ d := fun heq ↦ by
    have hfilter : Finset.univ.filter (fun i : Fin d ↦ σ₁ i ≠ σ₂ i) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _)
        (by rw [Finset.card_univ, Fintype.card_fin]; exact heq.ge)
    have hpar : AreParallelCrossFacets (crossFacet σ₁) (crossFacet σ₂) :=
      (areParallelCrossFacets_crossFacet_iff hd1).mpr fun i ↦ by
        have hi : i ∈ Finset.univ.filter (fun j : Fin d ↦ σ₁ j ≠ σ₂ j) :=
          hfilter.symm ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
    exact not_mem_homotheticCrossPolytope_of_areParallelCrossFacets hd1 hpar hlam1 u ⟨h₁, h₂⟩
  have hne_d1 : signHammingDist σ₁ σ₂ ≠ d - 1 := fun heq ↦ by
    have hsum : (Finset.univ.filter (fun i : Fin d ↦ σ₁ i = σ₂ i)).card +
        signHammingDist σ₁ σ₂ = d := by
      rw [signHammingDist_def]; exact card_filter_eq_add_card_filter_ne σ₁ σ₂
    obtain ⟨v, hv⟩ := crossFacet_inter_eq_singleton_iff.mpr (by omega :
      (Finset.univ.filter (fun i : Fin d ↦ σ₁ i = σ₂ i)).card = 1)
    exact not_mem_homotheticCrossPolytope_of_crossFacet_inter_singleton hd1 hv hlam u ⟨h₁, h₂⟩
  omega

private lemma coveringFunctional_unitCrossPolytope_two_mul_add_three_eq_of_cap {d M : ℕ}
    (hd : 2 ≤ d) (h3M : 3 * M < 2 ^ d)
    (hcap : ∀ A : Finset (Fin d → Bool),
      (∀ σ₁ ∈ A, ∀ σ₂ ∈ A, signHammingDist σ₁ σ₂ ≤ d - 2) → A.card ≤ M) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 3) = ((d : ℝ) - 1) / d := by
  classical
  refine le_antisymm (coveringFunctional_unitCrossPolytope_two_mul_add_three_le hd) ?_
  refine le_coveringFunctional_of_forall_isHomotheticCover (by omega : 1 ≤ 2 * d + 3)
    fun lam X hcov ↦ ?_
  by_contra hlt; push Not at hlt
  have hd1 : 1 ≤ d := by omega
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd1
  have hlam1 : lam < 1 := hlt.trans ((div_lt_one hd_pos).mpr (by linarith))
  obtain ⟨hcard, hsub⟩ := (isHomotheticCover_unitCrossPolytope_iff hcov.lam_pos).mp hcov
  choose f hfX hfv using fun p : Fin d × Bool ↦
    mem_iUnion₂.mp (hsub (crossVertex_mem_unitCrossPolytope p.1 p.2))
  have hf_inj : Function.Injective f := fun p q hpq ↦ by
    by_contra hne
    have h1 : 1 ≤ lam :=
      one_le_of_two_crossVertices_mem hne (hfv p) (hpq.symm ▸ hfv q)
    linarith
  let Xv : Finset (EuclideanSpace ℝ (Fin d)) := Finset.univ.image f
  have hXv_sub : Xv ⊆ X := fun u hu ↦ by
    obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp hu
    exact hfX p
  have hXv_card : Xv.card = 2 * d := by
    rw [Finset.card_image_of_injective _ hf_inj, Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, Fintype.card_bool, mul_comm]
  let Xc : Finset (EuclideanSpace ℝ (Fin d)) := X \ Xv
  have hXc_card : Xc.card ≤ 3 := by
    rw [Finset.card_sdiff_of_subset hXv_sub, hXv_card]; omega
  let A : EuclideanSpace ℝ (Fin d) → Finset (Fin d → Bool) := fun u ↦
    Finset.univ.filter fun σ : Fin d → Bool ↦ crossFacetCenter σ ∈ homotheticCrossPolytope lam u
  have hA_card : ∀ u ∈ Xc, (A u).card ≤ M := fun u _ ↦
    hcap (A u) fun σ₁ hσ₁ σ₂ hσ₂ ↦
      signHammingDist_le_sub_two_of_mem_homotheticCrossPolytope hd hlt
        (Finset.mem_filter.mp hσ₁).2 (Finset.mem_filter.mp hσ₂).2
  have huniv_sub : (Finset.univ : Finset (Fin d → Bool)) ⊆ Xc.biUnion A := fun σ _ ↦ by
    obtain ⟨u, huX, huσ⟩ := mem_iUnion₂.mp <| hsub <|
      crossFacet_subset_unitCrossPolytope σ (crossFacetCenter_mem_crossFacet hd1 σ)
    have hu_not_Xv : u ∉ Xv := fun huXv ↦ by
      obtain ⟨p, -, rfl⟩ := Finset.mem_image.mp huXv
      exact crossFacetCenter_not_mem_of_crossVertex_mem hd1 hlt (hfv p) huσ
    exact Finset.mem_biUnion.mpr ⟨u, Finset.mem_sdiff.mpr ⟨huX, hu_not_Xv⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ σ, huσ⟩⟩
  have hpow : 2 ^ d ≤ 3 * M := calc
    2 ^ d = (Finset.univ : Finset (Fin d → Bool)).card := by simp
    _ ≤ (Xc.biUnion A).card := Finset.card_le_card huniv_sub
    _ ≤ ∑ u ∈ Xc, (A u).card := Finset.card_biUnion_le
    _ ≤ ∑ _u ∈ Xc, M := Finset.sum_le_sum hA_card
    _ = Xc.card * M := by simp
    _ ≤ 3 * M := Nat.mul_le_mul_right M hXc_card
  omega

/-- Exact covering functional in dimension `4` with `11 = 2 * 4 + 3` copies:
`coveringFunctional (unitCrossPolytope 4) 11 = 3 / 4`. -/
theorem coveringFunctional_unitCrossPolytope_eleven_four :
    coveringFunctional (unitCrossPolytope 4) 11 = 3 / 4 := by
  have h := coveringFunctional_unitCrossPolytope_two_mul_add_three_eq_of_cap
    (d := 4) (M := 5) (by decide) (by decide) card_le_five_of_signHammingDist_le_two
  norm_num at h
  exact h

/-- Exact covering functional in dimension `5` with `13 = 2 * 5 + 3` copies:
`coveringFunctional (unitCrossPolytope 5) 13 = 4 / 5`. -/
theorem coveringFunctional_unitCrossPolytope_thirteen_five :
    coveringFunctional (unitCrossPolytope 5) 13 = 4 / 5 := by
  have h := coveringFunctional_unitCrossPolytope_two_mul_add_three_eq_of_cap
    (d := 5) (M := 10) (by decide) (by decide) card_le_ten_of_signHammingDist_le_three
  norm_num at h
  exact h

/-- For `d ∈ {4, 5}` and `m = 2 * d + 3`, `coveringFunctional (unitCrossPolytope d) m =
(d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_three_four_or_five {d m : ℕ}
    (hm : m = 2 * d + 3) (hd : d = 4 ∨ d = 5) :
    coveringFunctional (unitCrossPolytope d) m = ((d : ℝ) - 1) / d := by
  rcases hd with rfl | rfl <;> subst hm
  · simpa [show ((4 : ℝ) - 1) / 4 = 3 / 4 by norm_num] using
      coveringFunctional_unitCrossPolytope_eleven_four
  · simpa [show ((5 : ℝ) - 1) / 5 = 4 / 5 by norm_num] using
      coveringFunctional_unitCrossPolytope_thirteen_five

/-- For `6 ≤ d`, `coveringFunctional (unitCrossPolytope d) (2 * d + 3) ≤ (d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_three_le_of_six_le {d : ℕ}
    (hd : 6 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 3) ≤ ((d : ℝ) - 1) / d :=
  coveringFunctional_unitCrossPolytope_two_mul_add_three_le (by omega)

/-- For `6 ≤ d`, `coveringFunctional (unitCrossPolytope d) (2 * d + 2) ≤ (d - 1) / d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_two_le_of_six_le {d : ℕ}
    (hd : 6 ≤ d) :
    coveringFunctional (unitCrossPolytope d) (2 * d + 2) ≤ ((d : ℝ) - 1) / d :=
  (coveringFunctional_anti (unitCrossPolytope d) (by omega : 1 ≤ 2 * d) (by omega)).trans
    (coveringFunctional_le_of_isHomotheticCover
      (isHomotheticCover_unitCrossPolytope_two_mul (by omega)))

/-- Conditional unification with `Convex.CrossPolytopeCoveringConjectureTwoMulAddThree`: under
the conjecture for `6 ≤ d`, `coveringFunctional (unitCrossPolytope d) m = (d - 1) / d` holds
for all `4 ≤ d` and `m = 2 * d + 3`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_three_of_conjecture
    (hconj : CrossPolytopeCoveringConjectureTwoMulAddThree) {d m : ℕ} (hd : 4 ≤ d)
    (hm : m = 2 * d + 3) :
    coveringFunctional (unitCrossPolytope d) m = ((d : ℝ) - 1) / d := by
  rcases (show d = 4 ∨ d = 5 ∨ 6 ≤ d by omega) with rfl | rfl | hd6
  · exact coveringFunctional_unitCrossPolytope_two_mul_add_three_four_or_five hm (Or.inl rfl)
  · exact coveringFunctional_unitCrossPolytope_two_mul_add_three_four_or_five hm (Or.inr rfl)
  · subst hm
    exact crossPolytopeCoveringConjectureTwoMulAddThree_iff.mp hconj d hd6

end CoveringTwoDPlusThree

end Papers.arxiv_2305_00569
