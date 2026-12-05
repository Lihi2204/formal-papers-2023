module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Li-Hong Xie, Hai-Hua Lin, Piyu Li, "The
   quotient spaces of topological groups with a $q$-point", arXiv:2311.08814 (v1),
   https://arxiv.org/abs/2311.08814. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08814.DoubleCosetUniformity

/-!
# Double Coset Factorizations and Quotient Metrization

Formalization of the quotient factorizations and metrization theorems in Section 3 (Propositions
`\label{Pro1}` and `\label{pro3}` and the first-countable corollary) and Section 5 (Theorem
`\label{TT}` and its right-coset corollary) of arXiv:2311.08814 (v1) under standard Lean axioms,
without assuming `T2Space` on the ambient topological group $G$.

## Main declarations

* `quotientToDoubleCoset`: canonical quotient projection $q_K : G / H \to K \backslash G / H$.
* `preimage_quotientToDoubleCoset_singleton`: explicit fiber formula $q_K^{-1}(KxH) = \pi_H(Kx)$.
* `isOpenMap_quotientToDoubleCoset`, `IsStronglyNeutralSubgroup.isClosedMap_quotientToDoubleCoset`:
  openness and closedness of $q_K$ when $K$ is strongly neutral.
* `pseudoMetrizableSpace_doubleCosetSpace_of_neutral`,
  `metrizableSpace_doubleCosetSpace_of_stronglyNeutral`: pseudometrizability and metrizability of
  $K \backslash G / H$ when $K \backslash G$ is first-countable.
* `metrizableSpace_quotientGroup_of_firstCountable`: metrizability of $G / H$ for a closed subgroup
  $H$ of a first-countable topological group $G$.
* `metrizableSpace_quotientGroup_of_isNeutralSubgroup`,
  `metrizableSpace_rightCosetSpace_of_isNeutralSubgroup`: metrizability of $G / H$ and
  $H \backslash G$ when $H$ is closed and neutral and $G / K$ (respectively $H \backslash G$) is
  first-countable for some $K \le H$.

## Source correspondence

* `main.tex`, Section 3:
  - Proposition `\label{Pro1}` (lines 306–321): `quotientToDoubleCoset`,
    `preimage_quotientToDoubleCoset_singleton`, `continuous_quotientToDoubleCoset`,
    `isOpenMap_quotientToDoubleCoset`,
    `IsStronglyNeutralSubgroup.isClosedMap_quotientToDoubleCoset`.
  - Proposition `\label{pro3}` (lines 323–344):
    `pseudoMetrizableSpace_doubleCosetSpace_of_neutral`,
    `metrizableSpace_doubleCosetSpace_of_stronglyNeutral`.
  - Corollary (lines 347–349): `metrizableSpace_quotientGroup_of_firstCountable`.
* `main.tex`, Section 5:
  - Theorem `\label{TT}` (lines 578–587): `metrizableSpace_quotientGroup_of_isNeutralSubgroup`.
  - Corollary (lines 590–593): `metrizableSpace_rightCosetSpace_of_isNeutralSubgroup`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Set Topology
open scoped Pointwise Uniformity

namespace Papers.arxiv_2311_08814

/-! ### Quotient factorizations and metrization theorems -/

section FactorizationsAndMetrization

section AbstractFactorization

variable {G : Type*} [Group G]

/-- The canonical projection $q_K : G / H \to K \backslash G / H$ sending $xH \mapsto KxH$. -/
def quotientToDoubleCoset (K H : Subgroup G) : G ⧸ H → DoubleCosetSpace K H :=
  Quotient.lift (doubleCosetMk K H) fun x y hxy ↦ by
    change QuotientGroup.leftRel H x y at hxy; rw [QuotientGroup.leftRel_apply] at hxy
    exact doubleCosetMk_eq_iff.mpr ⟨1 * x, ⟨1, K.one_mem, x, rfl, rfl⟩, x⁻¹ * y, hxy, by simp⟩

lemma quotientToDoubleCoset_def (K H : Subgroup G) (x : G) :
    quotientToDoubleCoset K H (QuotientGroup.mk x) = doubleCosetMk K H x := rfl

@[simp, grind =] lemma quotientToDoubleCoset_mk (K H : Subgroup G) (x : G) :
    quotientToDoubleCoset K H (QuotientGroup.mk x) = doubleCosetMk K H x := rfl

lemma quotientToDoubleCoset_comp_mk (K H : Subgroup G) :
    quotientToDoubleCoset K H ∘ QuotientGroup.mk = doubleCosetMk K H := rfl

theorem quotientToDoubleCoset_surjective (K H : Subgroup G) :
    Function.Surjective (quotientToDoubleCoset K H) := fun z ↦
  let ⟨x, hx⟩ := doubleCosetMk_surjective K H z; ⟨QuotientGroup.mk x, hx⟩

private lemma quotientToDoubleCoset_image (K H : Subgroup G) (S : Set (G ⧸ H)) :
    quotientToDoubleCoset K H '' S = doubleCosetMk K H '' (QuotientGroup.mk ⁻¹' S) := by
  nth_rw 1 [← Set.image_preimage_eq S QuotientGroup.mk_surjective]
  rw [← Set.image_comp, quotientToDoubleCoset_comp_mk]

/-- Explicit fiber formula $q_K^{-1}(KxH) = \pi_H(Kx)$. -/
theorem preimage_quotientToDoubleCoset_singleton (K H : Subgroup G) (x : G) :
    quotientToDoubleCoset K H ⁻¹' {doubleCosetMk K H x} =
      QuotientGroup.mk '' ((K : Set G) * {x}) := by
  ext q; obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective q
  rw [Set.mem_preimage, Set.mem_singleton_iff, quotientToDoubleCoset_mk, eq_comm,
    doubleCosetMk_eq_iff]
  simp only [Set.mem_image]; constructor
  · rintro ⟨_, ⟨k, hk, u, hu, rfl⟩, h, hh, rfl⟩; rw [Set.mem_singleton_iff.mp hu]
    exact ⟨k * x, ⟨k, hk, x, rfl, rfl⟩,
      Quotient.sound' (by simpa [QuotientGroup.leftRel_apply, mul_assoc] using H.inv_mem hh)⟩
  · rintro ⟨_, ⟨k, hk, u, hu, rfl⟩, hmk⟩; rw [Set.mem_singleton_iff.mp hu] at hmk
    exact ⟨k * x, ⟨k, hk, x, rfl, rfl⟩, (k * x)⁻¹ * y,
      QuotientGroup.leftRel_apply.mp (Quotient.exact' hmk), by simp [mul_assoc]⟩

end AbstractFactorization

section TopologicalGroupMetrization

variable {G : Type*} [Group G] [TopologicalSpace G]

@[continuity, fun_prop] theorem continuous_quotientToDoubleCoset (K H : Subgroup G) :
    Continuous (quotientToDoubleCoset K H) := (continuous_doubleCosetMk K H).quotient_lift _

variable [IsTopologicalGroup G]

/-- For arbitrary subgroups $K, H \le G$, the canonical map $q_K : G / H \to K \backslash G / H$
is an open map. -/
theorem isOpenMap_quotientToDoubleCoset (K H : Subgroup G) :
    IsOpenMap (quotientToDoubleCoset K H) := fun U hU ↦
  (quotientToDoubleCoset_image K H U).symm ▸
    isOpenMap_doubleCosetMk K H _ (hU.preimage QuotientGroup.continuous_mk)

/-- If $K$ is strongly neutral, then the canonical map $q_K : G / H \to K \backslash G / H$ is
a closed map. -/
theorem IsStronglyNeutralSubgroup.isClosedMap_quotientToDoubleCoset {K : Subgroup G}
    (hK : IsStronglyNeutralSubgroup K) (H : Subgroup G) :
    IsClosedMap (quotientToDoubleCoset K H) := fun S hS ↦ by
  rw [quotientToDoubleCoset_image, ← (isQuotientMap_doubleCosetMk K H).isClosed_preimage,
    preimage_doubleCosetMk_image]
  have hHinv : (QuotientGroup.mk ⁻¹' S) * (H : Set G) = QuotientGroup.mk ⁻¹' S := by
    ext y; refine ⟨fun ⟨a, ha, h, hh, hy⟩ ↦ ?_, fun hy ↦ ⟨y, hy, 1, H.one_mem, mul_one y⟩⟩
    have heq : (QuotientGroup.mk y : G ⧸ H) = QuotientGroup.mk a :=
      Quotient.sound' (by simpa [QuotientGroup.leftRel_apply, ← hy] using H.inv_mem hh)
    simpa [Set.mem_preimage, heq] using ha
  rw [mul_assoc, hHinv]; exact hK.isClosed_mul_right (hS.preimage QuotientGroup.continuous_mk)

private lemma exists_countable_openSymmNhdsOne_preimage {Q : Type*} [TopologicalSpace Q]
    [FirstCountableTopology Q] (π : G → Q) (hπc : Continuous π) (hπo : IsOpenMap π) :
    ∃ O : ℕ → Set G, (∀ n, O n ∈ openSymmNhdsOne G) ∧
      ∀ W ∈ openSymmNhdsOne G, ∃ n, O n ⊆ π ⁻¹' (π '' W) := by
  obtain ⟨U, hUbasis⟩ := (𝓝 (π (1 : G))).exists_antitone_basis
  let V : ℕ → Set G := fun n ↦ π ⁻¹' interior (U n)
  let O : ℕ → Set G := fun n ↦ V n ∩ (V n)⁻¹
  refine ⟨O, fun n ↦ ?_, fun W hW ↦ ?_⟩
  · have hVo : IsOpen (V n) := isOpen_interior.preimage hπc
    have h1V : (1 : G) ∈ V n := mem_interior_iff_mem_nhds.mpr (hUbasis.mem n)
    exact ⟨hVo.inter hVo.inv, ⟨h1V, Set.mem_inv.mpr (by simpa using h1V)⟩,
      by simp [O, Set.inter_inv, Set.inter_comm]⟩
  · obtain ⟨n, hn⟩ := hUbasis.mem_iff.mp ((hπo W hW.1).mem_nhds ⟨1, hW.2.1, rfl⟩)
    exact ⟨n, fun x hx ↦ hn (interior_subset hx.1)⟩

private lemma exists_countable_base_rightDoubleCosetUniformity {K H : Subgroup G}
    (hK : IsNeutralSubgroup K) [FirstCountableTopology (RightCosetSpace K)] :
    ∃ ℬ : Set (Set (DoubleCosetSpace K H × DoubleCosetSpace K H)),
      IsDiagUniformityBase ℬ (rightDoubleCosetUniformity K H) ∧ ℬ.Countable := by
  obtain ⟨O, hOmem, hOcov⟩ := exists_countable_openSymmNhdsOne_preimage
    (rightCosetMk K) (continuous_rightCosetMk K) (isOpenMap_rightCosetMk K)
  have hB := isDiagUniformityBase_rightDoubleCosetBase (H := H) hK
  refine ⟨Set.range fun n ↦ rightDoubleCosetEntourage K H (O n),
    ⟨by rintro _ ⟨n, rfl⟩; exact hB.1 ⟨O n, hOmem n, rfl⟩, fun E hE ↦ ?_⟩, Set.countable_range _⟩
  obtain ⟨_, ⟨W, hW, rfl⟩, hWE⟩ := hB.2 E hE; obtain ⟨n, hn⟩ := hOcov W hW
  refine ⟨rightDoubleCosetEntourage K H (O n), ⟨n, rfl⟩, fun ⟨p₁, p₂⟩ hp ↦ hWE ?_⟩
  obtain ⟨x, rfl⟩ := doubleCosetMk_surjective K H p₁
  obtain ⟨y, rfl⟩ := doubleCosetMk_surjective K H p₂
  rw [mem_rightDoubleCosetEntourage_mk_iff] at hp ⊢
  obtain ⟨_, ⟨_, ⟨_, ⟨k₁, hk₁, o, ho, rfl⟩, k₂, hk₂, rfl⟩, u, hu, rfl⟩, h, hh, hyeq⟩ := hp
  rw [Set.mem_singleton_iff.mp hu] at hyeq
  obtain ⟨k₃, hk₃, w, hw, how⟩ := (preimage_rightCosetMk_image K W) ▸ hn ho
  refine ⟨(k₁ * k₃) * w * k₂ * x, ⟨(k₁ * k₃) * w * k₂, ⟨(k₁ * k₃) * w,
    ⟨k₁ * k₃, K.mul_mem hk₁ hk₃, w, hw, rfl⟩, k₂, hk₂, rfl⟩, x, rfl, rfl⟩, h, hh, ?_⟩
  rw [← hyeq, ← how]; simp [mul_assoc]

/-- Suppose $H$ and $K$ are subgroups of a topological group $G$ such that $H$ is closed, $K$ is
neutral, and $K \backslash G$ is first-countable. Then $K \backslash G / H$ is
pseudometrizable. -/
theorem pseudoMetrizableSpace_doubleCosetSpace_of_neutral {K H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsNeutralSubgroup K)
    [FirstCountableTopology (RightCosetSpace K)] :
    TopologicalSpace.PseudoMetrizableSpace (DoubleCosetSpace K H) :=
  let _ := hH
  let ⟨ℬ, hB, hℬcount⟩ := exists_countable_base_rightDoubleCosetUniformity (H := H) hK
  pseudoMetrizableSpace_iff_exists_countable_diagUniformityBase.mpr
    ⟨rightDoubleCosetUniformity K H, ℬ, isDiagUniformity_rightDoubleCosetUniformity hK,
      hB, hℬcount, inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq hK⟩

/-- If in addition $K$ is strongly neutral, $H$ is closed, and $K \backslash G$ is
first-countable, then $K \backslash G / H$ is metrizable. -/
theorem metrizableSpace_doubleCosetSpace_of_stronglyNeutral {K H : Subgroup G}
    (hH : IsClosed (H : Set G)) (hK : IsStronglyNeutralSubgroup K)
    [FirstCountableTopology (RightCosetSpace K)] :
    TopologicalSpace.MetrizableSpace (DoubleCosetSpace K H) :=
  let ⟨ℬ, hB, hℬcount⟩ := exists_countable_base_rightDoubleCosetUniformity (H := H)
    hK.isNeutralSubgroup
  metrizableSpace_iff_exists_countable_separatedDiagUniformityBase.mpr
    ⟨rightDoubleCosetUniformity K H, ℬ, isSeparatedDiagUniformity_rightDoubleCosetUniformity hK hH,
      hB, hℬcount, inducedTopOfDiagUniformity_rightDoubleCosetUniformity_eq hK.isNeutralSubgroup⟩

/-- Let $H$ be a closed subgroup of a first-countable topological group $G$ (without assuming any
separation axiom on $G$). Then the quotient space $G / H$ is metrizable. -/
theorem metrizableSpace_quotientGroup_of_firstCountable {H : Subgroup G}
    (hH : IsClosed (H : Set G)) [FirstCountableTopology G] :
    TopologicalSpace.MetrizableSpace (G ⧸ H) :=
  let _ : FirstCountableTopology (RightCosetSpace (⊥ : Subgroup G)) :=
    (rightCosetHomeomorphQuotientGroup (⊥ : Subgroup G)).isEmbedding.isInducing
      |>.firstCountableTopology
  let _ : TopologicalSpace.MetrizableSpace (DoubleCosetSpace (⊥ : Subgroup G) H) :=
    metrizableSpace_doubleCosetSpace_of_stronglyNeutral hH isStronglyNeutralSubgroup_bot
  (doubleCosetBotLeftHomeomorph H).symm.isEmbedding.metrizableSpace

/-- Let $H$ be a closed neutral subgroup of a topological group $G$, and suppose $K \le H$ is a
subgroup such that $G / K$ is first-countable. Then $G / H$ is metrizable. -/
theorem metrizableSpace_quotientGroup_of_isNeutralSubgroup {H K : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H) (hKH : K ≤ H)
    [FirstCountableTopology (G ⧸ K)] :
    TopologicalSpace.MetrizableSpace (G ⧸ H) := by
  obtain ⟨O, hOmem, hOcov⟩ := exists_countable_openSymmNhdsOne_preimage
    (QuotientGroup.mk : G → G ⧸ K) QuotientGroup.continuous_mk QuotientGroup.isOpenMap_coe
  let ℬ := Set.range fun n ↦ leftDoubleCosetEntourage (⊥ : Subgroup G) H (O n)
  have hB : IsDiagUniformityBase ℬ (leftDoubleCosetUniformity (⊥ : Subgroup G) H) := by
    have hB0 := isDiagUniformityBase_leftDoubleCosetBase (K := ⊥) hHneut
    refine ⟨by rintro _ ⟨n, rfl⟩; exact hB0.1 ⟨O n, hOmem n, rfl⟩, fun E hE ↦ ?_⟩
    obtain ⟨_, ⟨W, hW, rfl⟩, hWE⟩ := hB0.2 E hE; obtain ⟨n, hn⟩ := hOcov W hW
    refine ⟨leftDoubleCosetEntourage ⊥ H (O n), ⟨n, rfl⟩, fun ⟨p₁, p₂⟩ hp ↦ hWE ?_⟩
    obtain ⟨x, rfl⟩ := doubleCosetMk_surjective ⊥ H p₁
    obtain ⟨y, rfl⟩ := doubleCosetMk_surjective ⊥ H p₂
    rw [mem_leftDoubleCosetEntourage_mk_iff] at hp ⊢
    obtain ⟨_, ⟨_, ⟨_, ⟨k₀, hk₀, u, hu, rfl⟩, h₁, hh₁, rfl⟩, o, ho, rfl⟩, h₂, hh₂, hyeq⟩ := hp
    rw [Set.mem_singleton_iff.mp hu] at hyeq
    obtain ⟨w, hw, k, hk, hwk⟩ := (QuotientGroup.preimage_image_mk_eq_mul (N := K) W) ▸ hn ho
    refine ⟨k₀ * x * h₁ * w, ⟨k₀ * x * h₁, ⟨k₀ * x, ⟨k₀, hk₀, x, rfl, rfl⟩, h₁, hh₁, rfl⟩,
      w, hw, rfl⟩, k * h₂, H.mul_mem (hKH hk) hh₂, ?_⟩
    rw [← hyeq, ← hwk]; simp [mul_assoc]
  have _ : TopologicalSpace.MetrizableSpace (DoubleCosetSpace (⊥ : Subgroup G) H) :=
    metrizableSpace_iff_exists_countable_separatedDiagUniformityBase.mpr
      ⟨leftDoubleCosetUniformity ⊥ H, ℬ,
        isSeparatedDiagUniformity_leftDoubleCosetUniformity_bot_left hHcl hHneut,
        hB, Set.countable_range _, inducedTopOfDiagUniformity_leftDoubleCosetUniformity_eq hHneut⟩
  exact (doubleCosetBotLeftHomeomorph H).symm.isEmbedding.metrizableSpace

/-- Let $H$ be a closed neutral subgroup of a topological group $G$. If $H \backslash G$ is
first-countable, then $H \backslash G$ is metrizable. -/
theorem metrizableSpace_rightCosetSpace_of_isNeutralSubgroup {H : Subgroup G}
    (hHcl : IsClosed (H : Set G)) (hHneut : IsNeutralSubgroup H)
    [FirstCountableTopology (RightCosetSpace H)] :
    TopologicalSpace.MetrizableSpace (RightCosetSpace H) :=
  let _ : FirstCountableTopology (G ⧸ H) :=
    (rightCosetHomeomorphQuotientGroup H).symm.isEmbedding.isInducing.firstCountableTopology
  let _ : TopologicalSpace.MetrizableSpace (G ⧸ H) :=
    metrizableSpace_quotientGroup_of_isNeutralSubgroup hHcl hHneut le_rfl
  (rightCosetHomeomorphQuotientGroup H).isEmbedding.metrizableSpace

end TopologicalGroupMetrization

end FactorizationsAndMetrization

end Papers.arxiv_2311_08814
