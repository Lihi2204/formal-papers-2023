module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19370.Bridges

import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.SpectralProjection
import PaperLib.GroupTheory.FiniteAbelian.InvariantFactors

/-!
# Classification of Finite Abelian Groups with Integral Cubic Cayley Sum Graphs

This module classifies the finite commutative groups whose `3`-regular Cayley sum graphs
`cayleySumGraph S` (`Cay⁺(G, S)`, for `3`-element square-free subsets `S ⊆ G`) are connected and
integral, together with both counterexamples to the literal biconditional stated in the source.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:
* **Counterexamples**: `exists_not_connected_cayleySumGraph_card_three_zmod_two_cube`,
  `not_forall_connected_cayleySumGraph_card_three_zmod_two_cube`,
  `not_exists_isSquareFreeSet_card_three_zmod_four`,
  `exists_nonempty_isSquareFreeSet_and_vacuous_zmod_four`,
  `not_lemma_4_3_literal`.
* **Sharp classifications**: `forall_cayleySumGraph_card_three_connected_and_isIntegral_iff`,
  `forall_connected_cayleySumGraph_card_three_isIntegral_iff`,
  `forall_cayleySumGraph_card_three_set_connected_and_isIntegral_iff`,
  `forall_connected_cayleySumGraph_card_three_set_isIntegral_iff`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v2`, Section 4, Lemma 4.3 (`\label{lem4.3}`, citing Amooshahi and Taeri 2016).
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph
open scoped Polynomial

section Transport
private def simpleGraphIsoOfEq {V : Type*} {Γ₁ Γ₂ : SimpleGraph V} (h : Γ₁ = Γ₂) : Γ₁ ≃g Γ₂ :=
  h ▸ SimpleGraph.Iso.refl

private def cayleySumMulEquivIso {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (S : Set G) : cayleySumGraph S ≃g cayleySumGraph (e '' S) where
  toEquiv := e.toEquiv
  map_rel_iff' := by
    intro x y
    change (cayleySumGraph (e '' S)).Adj (e x) (e y) ↔ (cayleySumGraph S).Adj x y
    rw [cayleySumGraph_adj', cayleySumGraph_adj', ne_eq, e.injective.eq_iff, ← map_mul]
    exact and_congr_right fun _ ↦
      ⟨fun ⟨s, hs, hEq⟩ ↦ e.injective hEq ▸ hs, fun hs ↦ ⟨x * y, hs, rfl⟩⟩

private lemma isSquareFreeSet_image_mulEquiv {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) {S : Set G} (hS : IsSquareFreeSet S) : IsSquareFreeSet (e '' S) := by
  rintro _ ⟨s, hs, rfl⟩ ⟨y, hy⟩
  exact hS s hs ⟨e.symm y, e.injective (by simpa [map_mul] using hy)⟩

private lemma exists_card_three_isSquareFreeSet_of_mulEquiv {G H : Type*} [CommGroup G]
    [CommGroup H] (e : G ≃* H) (hex : ∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G)) :
    ∃ T : Finset H, T.card = 3 ∧ IsSquareFreeSet (T : Set H) := by
  obtain ⟨S, hcard, hS⟩ := hex
  refine ⟨S.map e.toEquiv.toEmbedding, by rw [Finset.card_map, hcard], ?_⟩
  rw [Finset.coe_map, Equiv.coe_toEmbedding]; exact isSquareFreeSet_image_mulEquiv e hS

private lemma image_symm_map_coe {G H : Type*} [CommGroup G] [CommGroup H]
    (e : G ≃* H) (T : Finset H) :
    e '' ((T.map e.symm.toEquiv.toEmbedding : Finset G) : Set G) = (T : Set H) := by
  ext y; simp only [Finset.coe_map, Equiv.coe_toEmbedding, Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨x, ⟨y', hy', hxy⟩, hxEq⟩ ↦ by subst hxy; simpa [← hxEq] using hy',
    fun hy ↦ ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩

private lemma forall_cayleySum_connected_isIntegral_of_mulEquiv {G H : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H] (e : G ≃* H)
    (hall : ∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected ∧ (cayleySumGraph (S : Set G)).IsIntegral) :
    ∀ T : Finset H, T.card = 3 → IsSquareFreeSet (T : Set H) →
      (cayleySumGraph (T : Set H)).Connected ∧ (cayleySumGraph (T : Set H)).IsIntegral := by
  intro T hcardT hT; let S : Finset G := T.map e.symm.toEquiv.toEmbedding
  have hS_sq : IsSquareFreeSet (S : Set G) := by
    dsimp only [S]; rw [Finset.coe_map, Equiv.coe_toEmbedding]
    exact isSquareFreeSet_image_mulEquiv e.symm hT
  obtain ⟨hConn, hInt⟩ := hall S (by rw [Finset.card_map, hcardT]) hS_sq
  have hiso := cayleySumMulEquivIso e (S : Set G); rw [image_symm_map_coe e T] at hiso
  exact ⟨hiso.connected_iff.mp hConn, hiso.isIntegral_iff.mp hInt⟩

private lemma forall_connected_cayleySum_isIntegral_of_mulEquiv {G H : Type*} [CommGroup G]
    [Fintype G] [DecidableEq G] [CommGroup H] [Fintype H] [DecidableEq H] (e : G ≃* H)
    (hall : ∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected → (cayleySumGraph (S : Set G)).IsIntegral) :
    ∀ T : Finset H, T.card = 3 → IsSquareFreeSet (T : Set H) →
      (cayleySumGraph (T : Set H)).Connected → (cayleySumGraph (T : Set H)).IsIntegral := by
  intro T hcardT hT hConnT; let S : Finset G := T.map e.symm.toEquiv.toEmbedding
  have hS_sq : IsSquareFreeSet (S : Set G) := by
    dsimp only [S]; rw [Finset.coe_map, Equiv.coe_toEmbedding]
    exact isSquareFreeSet_image_mulEquiv e.symm hT
  have hiso := cayleySumMulEquivIso e (S : Set G); rw [image_symm_map_coe e T] at hiso
  exact hiso.isIntegral_iff.mp
    (hall S (by rw [Finset.card_map, hcardT]) hS_sq (hiso.connected_iff.mpr hConnT))
end Transport

section Counterexamples
private abbrev Z2Sq := Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
private abbrev Z2Cube :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)
private lemma zmod2_mul_self (x : Multiplicative (ZMod 2)) : x * x = 1 := by decide +revert
private lemma z2Sq_mul_self (z : Z2Sq) : z * z = 1 := by decide +revert
private lemma z2Cube_mul_self (x : Z2Cube) : x * x = 1 := by decide +revert
private def z2CubeDisconnSet : Finset Z2Cube :=
  let a : Multiplicative (ZMod 2) := Multiplicative.ofAdd 1; {(1, 1, a), (1, a, 1), (1, a, a)}

/-- On `Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)`
($\mathbb{Z}_2^3$), there exists a `3`-element square-free subset whose Cayley sum graph is not
connected. -/
theorem exists_not_connected_cayleySumGraph_card_three_zmod_two_cube :
    ∃ S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      S.card = 3 ∧
        IsSquareFreeSet (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2))) ∧
        ¬ (cayleySumGraph (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)))).Connected := by
  refine ⟨z2CubeDisconnSet, by decide, ?_, ?_⟩
  · intro x hx ⟨y, hy⟩; rw [z2Cube_mul_self y] at hy; subst hy
    exact absurd (Finset.mem_coe.mp hx) (by decide)
  · intro hConn
    have hstep : ∀ {u v : Z2Cube},
        (cayleySumGraph (z2CubeDisconnSet : Set Z2Cube)).Adj u v → u.1 = v.1 := fun {u v} hadj ↦ by
      have hmem := Finset.mem_coe.mp ((cayleySumGraph_adj' _ u v).mp hadj).2
      have hf1 : (u * v).1 = 1 := by
        simp only [z2CubeDisconnSet, Finset.mem_insert, Finset.mem_singleton] at hmem
        rcases hmem with h | h | h <;> exact congrArg Prod.fst h
      calc u.1 = u.1 * 1 := (mul_one u.1).symm
        _ = u.1 * (u.1 * v.1) := by rw [← hf1]; rfl
        _ = v.1 := by rw [← mul_assoc, zmod2_mul_self, one_mul]
    have hwalk : ∀ {u v : Z2Cube},
        (cayleySumGraph (z2CubeDisconnSet : Set Z2Cube)).Walk u v → u.1 = v.1 := by
      intro u v w; induction w with | nil => rfl | cons hadj _ ih => exact (hstep hadj).trans ih
    obtain ⟨w⟩ := hConn (1, 1, 1) (Multiplicative.ofAdd 1, 1, 1)
    exact absurd (hwalk w) (by decide)

/-- Not every `3`-element square-free subset of
`Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)` ($\mathbb{Z}_2^3$)
yields a connected and integral Cayley sum graph. -/
theorem not_forall_connected_cayleySumGraph_card_three_zmod_two_cube :
    ¬ ∀ S : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)),
      S.card = 3 →
        IsSquareFreeSet (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2))) →
        (cayleySumGraph (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)))).Connected ∧
        (cayleySumGraph (S : Set (Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)))).IsIntegral := fun hall ↦ by
  obtain ⟨S, hc, hsq, hn⟩ := exists_not_connected_cayleySumGraph_card_three_zmod_two_cube
  exact hn (hall S hc hsq).1

private lemma zmod4_cases (x : Multiplicative (ZMod 4)) :
    x = Multiplicative.ofAdd 0 ∨ x = Multiplicative.ofAdd 1 ∨
      x = Multiplicative.ofAdd 2 ∨ x = Multiplicative.ofAdd 3 := by decide +revert

/-- `Multiplicative (ZMod 4)` ($\mathbb{Z}_4$) has no square-free subset of cardinality `3`. -/
theorem not_exists_isSquareFreeSet_card_three_zmod_four :
    ¬ ∃ S : Finset (Multiplicative (ZMod 4)),
      S.card = 3 ∧ IsSquareFreeSet (S : Set (Multiplicative (ZMod 4))) := by
  rintro ⟨S, hcard, hsq⟩
  have hsub : S ⊆ {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3} := fun x hx ↦ by
    rcases zmod4_cases x with rfl | rfl | rfl | rfl
    · exact absurd hx (fun hm ↦ hsq _ hm ⟨Multiplicative.ofAdd 0, by decide⟩)
    · simp
    · exact absurd hx (fun hm ↦ hsq _ hm ⟨Multiplicative.ofAdd 1, by decide⟩)
    · simp
  have hle := Finset.card_le_card hsub
  have hc2 : ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 3} :
      Finset (Multiplicative (ZMod 4))).card = 2 := by decide
  omega

/-- `Multiplicative (ZMod 4)` admits a nonempty square-free subset, satisfies the universal
quantification over `3`-element square-free subsets vacuously, and is not isomorphic to any of
$\mathbb{Z}_2^2$, $\mathbb{Z}_2^3$, $\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem exists_nonempty_isSquareFreeSet_and_vacuous_zmod_four :
    (∃ T : Finset (Multiplicative (ZMod 4)),
      T.Nonempty ∧ IsSquareFreeSet (T : Set (Multiplicative (ZMod 4)))) ∧
    (∀ S : Finset (Multiplicative (ZMod 4)),
      S.card = 3 → IsSquareFreeSet (S : Set (Multiplicative (ZMod 4))) →
        (cayleySumGraph (S : Set (Multiplicative (ZMod 4)))).Connected ∧
          (cayleySumGraph (S : Set (Multiplicative (ZMod 4)))).IsIntegral) ∧
    ¬ (Nonempty (Multiplicative (ZMod 4) ≃*
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (Multiplicative (ZMod 4) ≃*
          Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (Multiplicative (ZMod 4) ≃* Multiplicative (ZMod 8))) := by
  refine ⟨⟨{Multiplicative.ofAdd 1, Multiplicative.ofAdd 3}, by simp, ?_⟩,
    fun S hcard hsq ↦ absurd ⟨S, hcard, hsq⟩ not_exists_isSquareFreeSet_card_three_zmod_four, ?_⟩
  · intro x hx ⟨y, hy⟩
    have hx' : x ∈ ({Multiplicative.ofAdd 1, Multiplicative.ofAdd 3} :
        Finset (Multiplicative (ZMod 4))) := Finset.mem_coe.mp hx
    revert x y hx' hy; decide +revert
  · intro hor; rcases hor with h | h | h | h <;> obtain ⟨e⟩ := h
    · have hsq1 := z2Sq_mul_self (e (Multiplicative.ofAdd 1)); rw [← map_mul] at hsq1
      exact absurd (e.injective (hsq1.trans (map_one e).symm)) (by decide)
    · exact absurd (Fintype.card_congr e.toEquiv) (by decide)
    · exact absurd (Fintype.card_congr e.toEquiv) (by decide)
    · exact absurd (Fintype.card_congr e.toEquiv) (by decide)

/-- Direct refutation of the literal universally quantified biconditional of Lemma 4.3
(`\label{lem4.3}`): `Multiplicative (ZMod 4)` admits a nonempty square-free subset and satisfies
the size-`3` quantification vacuously, yet is not isomorphic to $\mathbb{Z}_2^2$, $\mathbb{Z}_2^3$,
$\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem not_lemma_4_3_literal :
    ¬ ∀ (G : Type) [CommGroup G] [Fintype G] [DecidableEq G],
      (∃ T : Set G, T.Nonempty ∧ IsSquareFreeSet T) →
      ((∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
        (cayleySumGraph (S : Set G)).Connected ∧
          (cayleySumGraph (S : Set G)).IsIntegral) ↔
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
          Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
            Multiplicative (ZMod 2)) ∨
          Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
          Nonempty (G ≃* Multiplicative (ZMod 8))) := by
  intro hall
  obtain ⟨⟨T, hTne, hTsq⟩, hvac, hnotIso⟩ :=
    exists_nonempty_isSquareFreeSet_and_vacuous_zmod_four
  exact hnotIso ((hall (Multiplicative (ZMod 4))
    ⟨(T : Set (Multiplicative (ZMod 4))), Finset.coe_nonempty.mpr hTne, hTsq⟩).mp hvac)
end Counterexamples

section PositiveCases
private lemma connected_and_isIntegral_cayleySum_zmod_two_sq {S : Finset Z2Sq}
    (hcard : S.card = 3) (hsq : IsSquareFreeSet (S : Set Z2Sq)) :
    (cayleySumGraph (S : Set Z2Sq)).Connected ∧ (cayleySumGraph (S : Set Z2Sq)).IsIntegral := by
  have h1 : (1 : Z2Sq) ∉ S := fun hm ↦ hsq 1 hm ⟨1, by simp⟩
  have hsub : S ⊆ Finset.univ.erase 1 :=
    fun x hx ↦ Finset.mem_erase.mpr ⟨fun h ↦ h1 (h ▸ hx), Finset.mem_univ x⟩
  have hS_eq : S = Finset.univ.erase 1 :=
    Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have htop : cayleySumGraph (S : Set Z2Sq) = ⊤ := by
    subst hS_eq; ext x y; rw [cayleySumGraph_adj', top_adj]
    refine ⟨fun h ↦ h.1, fun hne ↦ ⟨hne, Finset.mem_coe.mpr ?_⟩⟩; revert x y hne; decide +revert
  have hiso := simpleGraphIsoOfEq htop
  have : Nontrivial Z2Sq := ⟨(1, 1), (Multiplicative.ofAdd 1, 1), by decide⟩
  exact ⟨hiso.connected_iff.mpr connected_top, hiso.isIntegral_iff.mpr isIntegral_top⟩

private lemma z2Cube_cancel_left (x y : Z2Cube) : x * (x * y) = y := by
  rw [← mul_assoc, z2Cube_mul_self, one_mul]
private lemma z2Cube_mul_eq_one {x y : Z2Cube} : x * y = 1 ↔ x = y :=
  ⟨fun h ↦ by simpa [h] using z2Cube_cancel_left x y, fun h ↦ h ▸ z2Cube_mul_self x⟩
private def z2CubeBasisMap (s₁ s₂ s₃ : Z2Cube) (b : Fin 3 → Bool) : Z2Cube :=
  (if b 0 then s₁ else 1) * (if b 1 then s₂ else 1) * (if b 2 then s₃ else 1)

private lemma z2Cube_mem_four_or (s₁ s₂ u v : Z2Cube)
    (hu : u = 1 ∨ u = s₁ ∨ u = s₂ ∨ u = s₁ * s₂)
    (hm : u * v = s₁ ∨ u * v = s₂ ∨ u * v = s₁ * s₂) :
    v = 1 ∨ v = s₁ ∨ v = s₂ ∨ v = s₁ * s₂ := by
  rw [← z2Cube_cancel_left u v]
  rcases hu with rfl | rfl | rfl | rfl <;> rcases hm with h | h | h <;> rw [h] <;>
    simp [mul_comm, mul_left_comm, z2Cube_mul_self, z2Cube_cancel_left]

private lemma z2CubeBasisMap_mul (s₁ s₂ s₃ : Z2Cube) (x y : Fin 3 → Bool) :
    z2CubeBasisMap s₁ s₂ s₃ x * z2CubeBasisMap s₁ s₂ s₃ y =
      z2CubeBasisMap s₁ s₂ s₃ (fun i ↦ bne (x i) (y i)) := by
  have hbit (c : Z2Cube) (bx by_ : Bool) :
      (if bx then c else 1) * (if by_ then c else 1) = (if bne bx by_ then c else 1) := by
    cases bx <;> cases by_ <;> simp [z2Cube_mul_self]
  calc z2CubeBasisMap s₁ s₂ s₃ x * z2CubeBasisMap s₁ s₂ s₃ y
      = ((if x 0 then s₁ else 1) * (if y 0 then s₁ else 1)) *
          ((if x 1 then s₂ else 1) * (if y 1 then s₂ else 1)) *
          ((if x 2 then s₃ else 1) * (if y 2 then s₃ else 1)) := by
        simp only [z2CubeBasisMap]; ac_rfl
    _ = z2CubeBasisMap s₁ s₂ s₃ (fun i ↦ bne (x i) (y i)) := by
        rw [hbit s₁, hbit s₂, hbit s₃]; rfl

private lemma z2CubeBasisMap_spec {s₁ s₂ s₃ : Z2Cube} (hs1 : s₁ ≠ 1) (hs2 : s₂ ≠ 1) (hs3 : s₃ ≠ 1)
    (h12 : s₁ ≠ s₂) (h13 : s₁ ≠ s₃) (h23 : s₂ ≠ s₃) (hp : s₁ * s₂ ≠ s₃) (d : Fin 3 → Bool) :
    (z2CubeBasisMap s₁ s₂ s₃ d = 1 → d 0 = false ∧ d 1 = false ∧ d 2 = false) ∧
    ((z2CubeBasisMap s₁ s₂ s₃ d = s₁ ∨ z2CubeBasisMap s₁ s₂ s₃ d = s₂ ∨
        z2CubeBasisMap s₁ s₂ s₃ d = s₃) ↔
      (d 0 = true ∧ d 1 = false ∧ d 2 = false) ∨ (d 0 = false ∧ d 1 = true ∧ d 2 = false) ∨
        (d 0 = false ∧ d 1 = false ∧ d 2 = true)) := by
  have hp23 : s₂ * s₃ ≠ s₁ := fun h ↦ hp (by rw [← h, mul_right_comm, z2Cube_mul_self, one_mul])
  have hp13 : s₁ * s₃ ≠ s₂ := fun h ↦ hp (by rw [← h, ← mul_assoc, z2Cube_mul_self, one_mul])
  have ht0 : s₁ * s₂ * s₃ ≠ 1 := fun h ↦ hp (z2Cube_mul_eq_one.mp h)
  have ht1 : s₁ * s₂ * s₃ ≠ s₁ := fun h ↦ h23 (z2Cube_mul_eq_one.mp
    (mul_left_cancel (by rw [mul_one, ← mul_assoc]; exact h)))
  have ht2 : s₁ * s₂ * s₃ ≠ s₂ := fun h ↦ h13 (z2Cube_mul_eq_one.mp
    (mul_left_cancel (by rw [mul_one, mul_left_comm, ← mul_assoc]; exact h)))
  have ht3 : s₁ * s₂ * s₃ ≠ s₃ := fun h ↦ h12 (z2Cube_mul_eq_one.mp
    (mul_right_cancel (h.trans (one_mul s₃).symm)))
  cases h0 : d 0 <;> cases h1 : d 1 <;> cases h2 : d 2 <;>
    simp [z2CubeBasisMap, h0, h1, h2, hs1, hs2, hs3, hs1.symm, hs2.symm, hs3.symm,
      z2Cube_mul_eq_one, h12, h13, h23, hp, hp23, hp13, ht0, ht1, ht2, ht3]

private lemma hypercube3_adj_bne_iff (x y : Fin 3 → Bool) :
    ((bne (x 0) (y 0) = true ∧ bne (x 1) (y 1) = false ∧ bne (x 2) (y 2) = false) ∨
      (bne (x 0) (y 0) = false ∧ bne (x 1) (y 1) = true ∧ bne (x 2) (y 2) = false) ∨
      (bne (x 0) (y 0) = false ∧ bne (x 1) (y 1) = false ∧ bne (x 2) (y 2) = true)) ↔
      (hypercubeGraph 3).Adj x y := by decide +revert

private lemma isIntegral_of_connected_cayleySum_zmod_two_cube {S : Finset Z2Cube}
    (hcard : S.card = 3) (hsq : IsSquareFreeSet (S : Set Z2Cube))
    (hConn : (cayleySumGraph (S : Set Z2Cube)).Connected) :
    (cayleySumGraph (S : Set Z2Cube)).IsIntegral := by
  have h1 : (1 : Z2Cube) ∉ S := fun hm ↦ hsq 1 hm ⟨1, by simp⟩
  obtain ⟨s₁, s₂, s₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp hcard
  have hs1 : s₁ ≠ 1 := fun h ↦ h1 (by simp [h])
  have hs2 : s₂ ≠ 1 := fun h ↦ h1 (by simp [h])
  have hs3 : s₃ ≠ 1 := fun h ↦ h1 (by simp [h])
  have hprod_ne : s₁ * s₂ ≠ s₃ := by
    intro hprod; subst hprod; let H : Finset Z2Cube := {1, s₁, s₂, s₁ * s₂}
    have hH_card : H.card ≤ 4 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans
        (Nat.succ_le_succ ((Finset.card_insert_le _ _).trans (by simp)))))
    have hwalk : ∀ {u v : Z2Cube},
        (cayleySumGraph (({s₁, s₂, s₁ * s₂} : Finset Z2Cube) : Set Z2Cube)).Walk u v →
          u ∈ H → v ∈ H := by
      intro u v w; induction w with
      | nil => exact id
      | @cons a b _ hadj _ ih =>
        intro ha; have ha' : a = 1 ∨ a = s₁ ∨ a = s₂ ∨ a = s₁ * s₂ := by simpa [H] using ha
        have hm' : a * b = s₁ ∨ a * b = s₂ ∨ a * b = s₁ * s₂ := by
          simpa using Finset.mem_coe.mp ((cayleySumGraph_adj' _ a b).mp hadj).2
        exact ih (by simpa [H] using z2Cube_mem_four_or s₁ s₂ a b ha' hm')
    have h8 : Fintype.card Z2Cube ≤ H.card := by
      rw [← Finset.card_univ]
      exact Finset.card_le_card fun x _ ↦ by obtain ⟨w⟩ := hConn 1 x; exact hwalk w (by simp [H])
    have hc8 : Fintype.card Z2Cube = 8 := by decide
    omega
  have hinj : Function.Injective (z2CubeBasisMap s₁ s₂ s₃) := fun x y hxy ↦ by
    have h0 := (z2CubeBasisMap_spec hs1 hs2 hs3 h12 h13 h23 hprod_ne
      (fun i ↦ bne (x i) (y i))).1 (by rw [← z2CubeBasisMap_mul, hxy, z2Cube_mul_self])
    ext i; fin_cases i
    · exact bne_eq_false_iff_eq.mp h0.1
    · exact bne_eq_false_iff_eq.mp h0.2.1
    · exact bne_eq_false_iff_eq.mp h0.2.2
  have hbij : Function.Bijective (z2CubeBasisMap s₁ s₂ s₃) :=
    (Fintype.bijective_iff_injective_and_card _).mpr ⟨hinj, by decide⟩
  let eIso : hypercubeGraph 3 ≃g cayleySumGraph (({s₁, s₂, s₃} : Finset Z2Cube) : Set Z2Cube) :=
    { toEquiv := Equiv.ofBijective _ hbij
      map_rel_iff' := by
        intro x y
        change (cayleySumGraph (({s₁, s₂, s₃} : Finset Z2Cube) : Set Z2Cube)).Adj
          (z2CubeBasisMap s₁ s₂ s₃ x) (z2CubeBasisMap s₁ s₂ s₃ y) ↔ (hypercubeGraph 3).Adj x y
        rw [hsq.cayleySumGraph_adj, z2CubeBasisMap_mul, Finset.mem_coe, Finset.mem_insert,
          Finset.mem_insert, Finset.mem_singleton,
          (z2CubeBasisMap_spec hs1 hs2 hs3 h12 h13 h23 hprod_ne _).2]
        exact hypercube3_adj_bne_iff x y }
  exact eIso.isIntegral_iff.mp (isIntegral_hypercubeGraph 3)

private def z6OddFinset : Finset (Multiplicative (ZMod 6)) :=
  {Multiplicative.ofAdd 1, Multiplicative.ofAdd 3, Multiplicative.ofAdd 5}
private def z6BipartiteFun : Fin 3 ⊕ Fin 3 → Multiplicative (ZMod 6)
  | .inl i => Multiplicative.ofAdd (2 * (i.val : ZMod 6))
  | .inr j => Multiplicative.ofAdd (2 * (j.val : ZMod 6) + 1)
private lemma z6_notMem_odd_isSquare (x : Multiplicative (ZMod 6)) (h : x ∉ z6OddFinset) :
    ∃ y : Multiplicative (ZMod 6), x = y * y := by decide +revert
private lemma z6BipartiteFun_bijective : Function.Bijective z6BipartiteFun :=
  (Fintype.bijective_iff_injective_and_card _).mpr ⟨by decide +revert, by decide⟩
private lemma z6BipartiteFun_adj_iff (u v : Fin 3 ⊕ Fin 3) :
    (z6BipartiteFun u ≠ z6BipartiteFun v ∧ z6BipartiteFun u * z6BipartiteFun v ∈ z6OddFinset) ↔
      (u.isLeft = true ∧ v.isRight = true ∨ u.isRight = true ∧ v.isLeft = true) := by
  decide +revert

private lemma connected_and_isIntegral_cayleySum_zmod_six {S : Finset (Multiplicative (ZMod 6))}
    (hcard : S.card = 3) (hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 6)))) :
    (cayleySumGraph (S : Set (Multiplicative (ZMod 6)))).Connected ∧
      (cayleySumGraph (S : Set (Multiplicative (ZMod 6)))).IsIntegral := by
  classical
  have hsub : S ⊆ z6OddFinset :=
    fun x hx ↦ by by_contra hnot; exact hsq x hx (z6_notMem_odd_isSquare x hnot)
  have hS_eq : S = z6OddFinset := Finset.eq_of_subset_of_card_le hsub (by rw [hcard]; decide)
  have hisoEq := simpleGraphIsoOfEq (congrArg
    (fun T : Finset (Multiplicative (ZMod 6)) ↦ cayleySumGraph (T : Set (Multiplicative (ZMod 6))))
    hS_eq)
  let eIso : completeBipartiteGraph (Fin 3) (Fin 3) ≃g
      cayleySumGraph (z6OddFinset : Set (Multiplicative (ZMod 6))) :=
    { toEquiv := Equiv.ofBijective z6BipartiteFun z6BipartiteFun_bijective
      map_rel_iff' := by
        intro u v
        change (cayleySumGraph (z6OddFinset : Set (Multiplicative (ZMod 6)))).Adj
          (z6BipartiteFun u) (z6BipartiteFun v) ↔
          (u.isLeft = true ∧ v.isRight = true ∨ u.isRight = true ∧ v.isLeft = true)
        rw [cayleySumGraph_adj', Finset.mem_coe]; exact z6BipartiteFun_adj_iff u v }
  exact ⟨hisoEq.connected_iff.mpr
      (eIso.connected_iff.mp (connected_completeBipartiteGraph_same_succ 2)),
    hisoEq.isIntegral_iff.mpr
      (eIso.isIntegral_iff.mp (isIntegral_completeBipartiteGraph_same 3))⟩

private def z8EvenFinset : Finset (Multiplicative (ZMod 8)) :=
  {Multiplicative.ofAdd 0, Multiplicative.ofAdd 2, Multiplicative.ofAdd 4, Multiplicative.ofAdd 6}
private lemma z8_mem_even_isSquare (s : Multiplicative (ZMod 8)) (h : s ∈ z8EvenFinset) :
    ∃ y : Multiplicative (ZMod 8), s = y * y := by decide +revert
private lemma z8_even_mul_same (x y : Multiplicative (ZMod 8))
    (h : (x ∈ z8EvenFinset ∧ y ∈ z8EvenFinset) ∨ (x ∉ z8EvenFinset ∧ y ∉ z8EvenFinset)) :
    x * y ∈ z8EvenFinset := by decide +revert

private lemma connected_and_isIntegral_cayleySum_zmod_eight {S : Finset (Multiplicative (ZMod 8))}
    (hcard : S.card = 3) (hsq : IsSquareFreeSet (S : Set (Multiplicative (ZMod 8)))) :
    (cayleySumGraph (S : Set (Multiplicative (ZMod 8)))).Connected ∧
      (cayleySumGraph (S : Set (Multiplicative (ZMod 8)))).IsIntegral := by
  have hdisj : ∀ s ∈ S, s ∉ z8EvenFinset :=
    fun s hs hev ↦ hsq s hs (z8_mem_even_isSquare s hev)
  have hNoA : ∀ x ∈ z8EvenFinset, ∀ y ∈ z8EvenFinset,
      ¬ (cayleySumGraph (S : Set (Multiplicative (ZMod 8)))).Adj x y :=
    fun x hx y hy hadj ↦ hdisj _ (Finset.mem_coe.mp (hsq.cayleySumGraph_adj.mp hadj))
      (z8_even_mul_same x y (Or.inl ⟨hx, hy⟩))
  have hNoCompl : ∀ x ∉ z8EvenFinset, ∀ y ∉ z8EvenFinset,
      ¬ (cayleySumGraph (S : Set (Multiplicative (ZMod 8)))).Adj x y :=
    fun x hx y hy hadj ↦ hdisj _ (Finset.mem_coe.mp (hsq.cayleySumGraph_adj.mp hadj))
      (z8_even_mul_same x y (Or.inr ⟨hx, hy⟩))
  obtain ⟨e⟩ := nonempty_iso_hypercube_three_of_bipartite_four (by decide)
    (hsq.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard) z8EvenFinset (by decide) hNoA hNoCompl
  exact ⟨e.connected_iff.mpr connected_cubic_isIntegral_hypercubeGraph_three.1,
    e.isIntegral_iff.mpr (isIntegral_hypercubeGraph 3)⟩
end PositiveCases

section NonIntegralWitnesses
private def cayleyStep {G : Type*} [CommGroup G] (S : Finset G) (v : G → ℤ) : G → ℤ :=
  fun u ↦ ∑ s ∈ S, v (u⁻¹ * s)
private def cayleyPoly7Val {G : Type*} [CommGroup G] [DecidableEq G] (S : Finset G) (x : G) : ℤ :=
  let v0 : G → ℤ := fun y ↦ if y = 1 then 1 else 0
  let v1 := cayleyStep S v0; let v2 := cayleyStep S v1; let v3 := cayleyStep S v2
  let v4 := cayleyStep S v3; let v5 := cayleyStep S v4; let v7 := cayleyStep S (cayleyStep S v5)
  v7 x - 14 * v5 x + 49 * v3 x - 36 * v1 x

private lemma adjMatrix_mulVec_eq_cayleyStep {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    {S : Finset G} (hsq : IsSquareFreeSet (S : Set G)) (v : G → ℤ) :
    ((cayleySumGraph (S : Set G)).adjMatrix ℤ).mulVec v = cayleyStep S v := by
  ext u; rw [Matrix.mulVec, dotProduct, cayleyStep]
  simp_rw [adjMatrix_apply, hsq.cayleySumGraph_adj, Finset.mem_coe, ite_mul, one_mul, zero_mul,
    ← Finset.sum_filter]
  refine Finset.sum_bij (fun w _ ↦ u * w) (fun w hw ↦ (Finset.mem_filter.mp hw).2)
    (fun _ _ _ _ h ↦ mul_left_cancel h)
    (fun s hs ↦ ⟨u⁻¹ * s, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using hs⟩, by group⟩)
    (fun _ _ ↦ by simp)

private lemma adjMatrix_pow_mulVec_eq_iterate_cayleyStep {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hsq : IsSquareFreeSet (S : Set G)) (k : ℕ) (v : G → ℤ) :
    ((cayleySumGraph (S : Set G)).adjMatrix ℤ ^ k).mulVec v = (cayleyStep S)^[k] v := by
  induction k with
  | zero => simp [Matrix.one_mulVec]
  | succ k ih => rw [pow_succ', ← Matrix.mulVec_mulVec, ih, adjMatrix_mulVec_eq_cayleyStep hsq,
      Function.iterate_succ_apply']

private lemma aeval_poly7_adjMatrix_real_eq_zero {V : Type*} [Fintype V] [DecidableEq V]
    {Γ : SimpleGraph V} [DecidableRel Γ.Adj] (hConn : Γ.Connected)
    (hReg : Γ.IsRegularOfDegree 3) (hInt : Γ.IsIntegral) :
    Γ.adjMatrix ℝ ^ 7 - (14 : ℝ) • Γ.adjMatrix ℝ ^ 5 +
      (49 : ℝ) • Γ.adjMatrix ℝ ^ 3 - (36 : ℝ) • Γ.adjMatrix ℝ = 0 := by
  obtain ⟨u₀⟩ := hConn.nonempty; let w : V → ℝ := Function.const V 1
  have hw_ne : w ≠ 0 := Function.ne_iff.mpr ⟨u₀, by simp [w]⟩
  have heig : (Γ.adjMatrix ℝ).mulVec w = (3 : ℝ) • w := by
    ext v; simpa [w] using Γ.adjMatrix_mulVec_const_apply_of_regular hReg (a := (1 : ℝ)) (v := v)
  have hρ : Γ.adjSpectralRadius = 3 :=
    (hConn.eq_adjSpectralRadius_of_nonneg_mulVec_eq_smul (fun _ ↦ zero_le_one) hw_ne heig).symm
  let p : ℝ[X] := Polynomial.X ^ 7 - Polynomial.C 14 * Polynomial.X ^ 5 +
    Polynomial.C 49 * Polynomial.X ^ 3 - Polynomial.C 36 * Polynomial.X
  have haeval : Polynomial.aeval (Γ.adjMatrix ℝ) p = 0 := by
    rw [Γ.aeval_eq_sum_eval_smul_spectralProj p]; refine Finset.sum_eq_zero fun θ hθS ↦ ?_
    have hθ_roots : θ ∈ (Γ.adjMatrix ℝ).charpoly.roots := Multiset.mem_toFinset.mp hθS
    obtain ⟨z, rfl⟩ := (Γ.isIntegral_iff.mp hInt) θ hθ_roots
    rw [Γ.roots_charpoly_adjMatrix_real, Multiset.mem_map] at hθ_roots
    obtain ⟨i, -, hi⟩ := hθ_roots
    have habs := Γ.abs_adjEigenvalues_le_adjSpectralRadius i; rw [hi, hρ, abs_le] at habs
    have hlo : -3 ≤ z := by exact_mod_cast habs.1
    have hhi : z ≤ 3 := by exact_mod_cast habs.2
    have hz_eval : p.eval (z : ℝ) = 0 := by
      simp only [p, Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul,
        Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]; interval_cases z <;> norm_num
    rw [hz_eval, zero_smul]
  simpa [p, sub_eq_add_neg, Algebra.smul_def] using haeval

private lemma not_isIntegral_of_cayleyPoly7Val_ne_zero {G : Type*} [CommGroup G] [Fintype G]
    [DecidableEq G] {S : Finset G} (hcard : S.card = 3) (hsq : IsSquareFreeSet (S : Set G))
    (hConn : (cayleySumGraph (S : Set G)).Connected) {x : G} (hne : cayleyPoly7Val S x ≠ 0) :
    ¬ (cayleySumGraph (S : Set G)).IsIntegral := fun hInt ↦ hne <| by
  let Γ := cayleySumGraph (S : Set G); let A : Matrix G G ℤ := Γ.adjMatrix ℤ
  have hR := aeval_poly7_adjMatrix_real_eq_zero hConn
    (hsq.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard) hInt
  have hpow (k : ℕ) (u v : G) : (((A ^ k) u v : ℤ) : ℝ) = (Γ.adjMatrix ℝ ^ k) u v := by
    have hmap : RingHom.mapMatrix (Int.castRingHom ℝ) A = Γ.adjMatrix ℝ := by
      ext a b; simp only [A, RingHom.mapMatrix_apply, Matrix.map_apply, adjMatrix_apply]
      split_ifs <;> simp
    have hk : RingHom.mapMatrix (Int.castRingHom ℝ) (A ^ k) = Γ.adjMatrix ℝ ^ k := by
      rw [map_pow, hmap]
    simpa only [RingHom.mapMatrix_apply, Matrix.map_apply, Int.coe_castRingHom] using
      congrArg (fun M : Matrix G G ℝ ↦ M u v) hk
  have hZ : A ^ 7 - (14 : ℤ) • A ^ 5 + (49 : ℤ) • A ^ 3 - (36 : ℤ) • A = 0 := by
    ext u v; apply Int.cast_injective (α := ℝ)
    have hentry := congrArg (fun M : Matrix G G ℝ ↦ M u v) hR
    have h1 := hpow 1 u v; rw [pow_one, pow_one] at h1
    simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, Matrix.zero_apply,
      smul_eq_mul, Int.cast_sub, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_zero,
      hpow 7 u v, hpow 5 u v, hpow 3 u v, h1] at hentry ⊢; exact hentry
  have hv := congrArg (fun M : Matrix G G ℤ ↦ (M.mulVec (fun y ↦ if y = 1 then 1 else 0)) x) hZ
  simp only [Matrix.sub_mulVec, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.zero_mulVec,
    Pi.sub_apply, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, A, Γ,
    adjMatrix_pow_mulVec_eq_iterate_cayleyStep hsq, adjMatrix_mulVec_eq_cayleyStep hsq] at hv
  exact hv

private def cyclicOddThreeSet (n : ℕ) : Finset (Multiplicative (ZMod n)) :=
  {Multiplicative.ofAdd ((1 : ℕ) : ZMod n), Multiplicative.ofAdd ((3 : ℕ) : ZMod n),
    Multiplicative.ofAdd ((7 : ℕ) : ZMod n)}

private lemma isSquareFreeSet_cyclicOddThreeSet {m : ℕ} (hm : 5 ≤ m) :
    IsSquareFreeSet (cyclicOddThreeSet (2 * m) : Set (Multiplicative (ZMod (2 * m)))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  intro x hx ⟨y, hy⟩
  have hmod2 : (Multiplicative.toAdd (y * y)).val % 2 = 0 := by
    change (Multiplicative.toAdd y + Multiplicative.toAdd y).val % 2 = 0
    rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]; omega
  rw [hy] at hx
  rcases (by simpa [cyclicOddThreeSet] using Finset.mem_coe.mp hx :
      y * y = Multiplicative.ofAdd ((1 : ℕ) : ZMod (2 * m)) ∨
        y * y = Multiplicative.ofAdd ((3 : ℕ) : ZMod (2 * m)) ∨
        y * y = Multiplicative.ofAdd ((7 : ℕ) : ZMod (2 * m))) with h | h | h <;>
    (rw [h, toAdd_ofAdd, ZMod.val_natCast_of_lt (by omega)] at hmod2; omega)

private lemma card_cyclicOddThreeSet {m : ℕ} (hm : 5 ≤ m) :
    (cyclicOddThreeSet (2 * m)).card = 3 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hne (a b : ℕ) (ha : a < 2 * m) (hb : b < 2 * m) (hab : a ≠ b) :
      Multiplicative.ofAdd (a : ZMod (2 * m)) ≠ Multiplicative.ofAdd (b : ZMod (2 * m)) :=
    fun h ↦ by
      have hv := congrArg (fun z ↦ (Multiplicative.toAdd z).val) h
      simp only [toAdd_ofAdd, ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv
      exact hab hv
  rw [cyclicOddThreeSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · rw [Finset.mem_singleton]; exact hne 3 7 (by omega) (by omega) (by decide)
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hne 1 3 (by omega) (by omega) (by decide), hne 1 7 (by omega) (by omega) (by decide)⟩

private lemma connected_cayleySum_cyclicOddThreeSet {m : ℕ} (hm : 5 ≤ m) :
    (cayleySumGraph (cyclicOddThreeSet (2 * m) :
      Set (Multiplicative (ZMod (2 * m))))).Connected := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hsq := isSquareFreeSet_cyclicOddThreeSet hm
  let Γ := cayleySumGraph (cyclicOddThreeSet (2 * m) : Set (Multiplicative (ZMod (2 * m))))
  have hadj1 (x : ZMod (2 * m)) :
      Γ.Adj (Multiplicative.ofAdd x) (Multiplicative.ofAdd (1 - x)) := by
    rw [hsq.cayleySumGraph_adj]
    change Multiplicative.ofAdd (x + (1 - x)) ∈ (cyclicOddThreeSet (2 * m) : Set _)
    rw [show x + (1 - x) = ((1 : ℕ) : ZMod (2 * m)) by push_cast; ring]; simp [cyclicOddThreeSet]
  have hadj3 (x : ZMod (2 * m)) :
      Γ.Adj (Multiplicative.ofAdd (1 - x)) (Multiplicative.ofAdd (x + 2)) := by
    rw [hsq.cayleySumGraph_adj]
    change Multiplicative.ofAdd ((1 - x) + (x + 2)) ∈ (cyclicOddThreeSet (2 * m) : Set _)
    rw [show (1 - x) + (x + 2) = ((3 : ℕ) : ZMod (2 * m)) by push_cast; ring]
    simp [cyclicOddThreeSet]
  have hstep2 (x : ZMod (2 * m)) := (hadj1 x).reachable.trans (hadj3 x).reachable
  have heven (k : ℕ) :
      Γ.Reachable (Multiplicative.ofAdd 0) (Multiplicative.ofAdd (2 * k : ZMod (2 * m))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa [Nat.cast_add, show 2 * ((k : ZMod (2 * m)) + 1) = 2 * k + 2 by ring] using
        ih.trans (hstep2 (2 * k))
  have hodd (k : ℕ) :
      Γ.Reachable (Multiplicative.ofAdd 0) (Multiplicative.ofAdd (2 * (k : ZMod (2 * m)) + 1)) := by
    induction k with
    | zero => simpa using (hadj1 0).reachable
    | succ k ih =>
      simpa [Nat.cast_add, show 2 * ((k : ZMod (2 * m)) + 1) + 1 = (2 * k + 1) + 2 by ring] using
        ih.trans (hstep2 (2 * k + 1))
  refine Γ.connected_iff_exists_forall_reachable.mpr ⟨Multiplicative.ofAdd 0, fun g ↦ ?_⟩
  let r : ℕ := (Multiplicative.toAdd g).val
  rw [show g = Multiplicative.ofAdd (r : ZMod (2 * m)) by simp [r]]
  rcases Nat.even_or_odd r with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [hk, Nat.cast_add, ← two_mul]; exact heven k
  · rw [hk]; push_cast; exact hodd k

private def zmodTwoProdSet (n : ℕ) : Finset (Multiplicative (ZMod 2) × Multiplicative (ZMod n)) :=
  {(1, Multiplicative.ofAdd ((1 : ℕ) : ZMod n)), (Multiplicative.ofAdd 1, 1),
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd ((1 : ℕ) : ZMod n))}

private lemma zmod2_cases (a : ZMod 2) : a = 0 ∨ a = 1 := by decide +revert
private lemma zmod2_one_ne_ofAdd_one :
    (Multiplicative.ofAdd 1 : Multiplicative (ZMod 2)) ≠ 1 := by decide

private lemma isSquareFreeSet_zmodTwoProdSet {m : ℕ} (hm : 2 ≤ m) :
    IsSquareFreeSet (zmodTwoProdSet (2 * m) :
      Set (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * m)))) := by
  have : NeZero (2 * m) := ⟨by omega⟩
  rintro ⟨a, b⟩ hab ⟨⟨x, y⟩, hxy⟩
  have ha : a = 1 := (congrArg Prod.fst hxy).trans (zmod2_mul_self x)
  have hb : b = y * y := congrArg Prod.snd hxy
  rcases (by simpa [zmodTwoProdSet] using Finset.mem_coe.mp hab :
      (a, b) = (1, Multiplicative.ofAdd ((1 : ℕ) : ZMod (2 * m))) ∨
        (a, b) = (Multiplicative.ofAdd 1, 1) ∨
        (a, b) = (Multiplicative.ofAdd 1, Multiplicative.ofAdd ((1 : ℕ) : ZMod (2 * m)))) with
    h | h | h
  · have hb1 : y * y = Multiplicative.ofAdd ((1 : ℕ) : ZMod (2 * m)) :=
      hb.symm.trans (congrArg Prod.snd h)
    have hmod2 : (Multiplicative.toAdd (y * y)).val % 2 = 0 := by
      change (Multiplicative.toAdd y + Multiplicative.toAdd y).val % 2 = 0
      rw [ZMod.val_add, Nat.mod_mod_of_dvd _ ⟨m, rfl⟩]; omega
    rw [hb1, toAdd_ofAdd, ZMod.val_natCast_of_lt (by omega)] at hmod2; omega
  · exact zmod2_one_ne_ofAdd_one ((congrArg Prod.fst h).symm.trans ha)
  · exact zmod2_one_ne_ofAdd_one ((congrArg Prod.fst h).symm.trans ha)

private lemma card_zmodTwoProdSet {m : ℕ} (hm : 2 ≤ m) :
    (zmodTwoProdSet (2 * m)).card = 3 := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have h01_n : (1 : Multiplicative (ZMod (2 * m))) ≠
      Multiplicative.ofAdd ((1 : ℕ) : ZMod (2 * m)) := fun h ↦ by
    have hv := congrArg (fun z ↦ (Multiplicative.toAdd z).val) h
    rw [toAdd_one, ZMod.val_zero, toAdd_ofAdd, ZMod.val_natCast_of_lt (by omega)] at hv; omega
  rw [zmodTwoProdSet, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_singleton]
  · rw [Finset.mem_singleton]; exact fun h ↦ h01_n (congrArg Prod.snd h)
  · rw [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨fun h ↦ zmod2_one_ne_ofAdd_one (congrArg Prod.fst h).symm,
      fun h ↦ zmod2_one_ne_ofAdd_one (congrArg Prod.fst h).symm⟩

private lemma connected_cayleySum_zmodTwoProdSet {m : ℕ} (hm : 2 ≤ m) :
    (cayleySumGraph (zmodTwoProdSet (2 * m) :
      Set (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * m))))).Connected := by
  have : NeZero (2 * m) := ⟨by omega⟩
  have hsq := isSquareFreeSet_zmodTwoProdSet hm
  let Γ := cayleySumGraph (zmodTwoProdSet (2 * m) :
    Set (Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * m))))
  have hadjA (a : ZMod 2) (b : ZMod (2 * m)) :
      Γ.Adj (Multiplicative.ofAdd a, Multiplicative.ofAdd b)
        (Multiplicative.ofAdd (1 - a), Multiplicative.ofAdd (-b)) := by
    rw [hsq.cayleySumGraph_adj]
    change (Multiplicative.ofAdd (a + (1 - a)), Multiplicative.ofAdd (b + -b)) ∈
      (zmodTwoProdSet (2 * m) : Set _)
    rw [show a + (1 - a) = 1 by ring, show b + -b = 0 by ring]; simp [zmodTwoProdSet]
  have hadjB (a : ZMod 2) (b : ZMod (2 * m)) :
      Γ.Adj (Multiplicative.ofAdd (1 - a), Multiplicative.ofAdd (-b))
        (Multiplicative.ofAdd a, Multiplicative.ofAdd (b + 1)) := by
    rw [hsq.cayleySumGraph_adj]
    change (Multiplicative.ofAdd ((1 - a) + a), Multiplicative.ofAdd (-b + (b + 1))) ∈
      (zmodTwoProdSet (2 * m) : Set _)
    rw [show (1 - a) + a = 1 by ring,
      show -b + (b + 1) = ((1 : ℕ) : ZMod (2 * m)) by push_cast; ring]; simp [zmodTwoProdSet]
  have hiter (a : ZMod 2) (k : ℕ) :
      Γ.Reachable (Multiplicative.ofAdd a, Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd a, Multiplicative.ofAdd (k : ZMod (2 * m))) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa [Nat.cast_add] using ih.trans ((hadjA a k).reachable.trans (hadjB a k).reachable)
  refine Γ.connected_iff_exists_forall_reachable.mpr
    ⟨(Multiplicative.ofAdd 0, Multiplicative.ofAdd 0), fun ⟨ga, gb⟩ ↦ ?_⟩
  let a := Multiplicative.toAdd ga; let k := (Multiplicative.toAdd gb).val
  change Γ.Reachable _ (Multiplicative.ofAdd a, gb)
  rw [show gb = Multiplicative.ofAdd (k : ZMod (2 * m)) by simp [k]]
  rcases zmod2_cases a with rfl | rfl
  · exact hiter 0 k
  · exact ((by simpa using (hadjA 0 0).reachable :
      Γ.Reachable (Multiplicative.ofAdd 0, Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd 1, Multiplicative.ofAdd 0))).trans (hiter 1 k)

private abbrev Z2Z2Z6 :=
  Multiplicative (ZMod 2) × Multiplicative (ZMod 2) × Multiplicative (ZMod 6)
private def z2z2z6Set : Finset Z2Z2Z6 :=
  {(Multiplicative.ofAdd 1, 1, 1), (1, Multiplicative.ofAdd 1, 1),
    (Multiplicative.ofAdd 1, Multiplicative.ofAdd 1, Multiplicative.ofAdd 1)}

private lemma isSquareFreeSet_z2z2z6Set : IsSquareFreeSet (z2z2z6Set : Set Z2Z2Z6) := by
  rintro x hx ⟨⟨y1, y2, _⟩, hy⟩; have hx' : x ∈ z2z2z6Set := Finset.mem_coe.mp hx
  have hf : (x.1, x.2.1) = (1, 1) := by
    calc (x.1, x.2.1) = (y1 * y1, y2 * y2) := by rw [hy]; rfl
      _ = (1, 1) := by rw [zmod2_mul_self, zmod2_mul_self]
  simp only [z2z2z6Set, Finset.mem_insert, Finset.mem_singleton] at hx'
  rcases hx' with rfl | rfl | rfl <;> exact absurd hf (by decide)

private lemma connected_cayleySum_z2z2z6Set :
    (cayleySumGraph (z2z2z6Set : Set Z2Z2Z6)).Connected := by
  let Γ := cayleySumGraph (z2z2z6Set : Set Z2Z2Z6)
  have hadj100 (a b : ZMod 2) (c : ZMod 6) :
      Γ.Adj (Multiplicative.ofAdd a, Multiplicative.ofAdd b, Multiplicative.ofAdd c)
        (Multiplicative.ofAdd (1 - a), Multiplicative.ofAdd (-b), Multiplicative.ofAdd (-c)) := by
    rw [isSquareFreeSet_z2z2z6Set.cayleySumGraph_adj]
    change (Multiplicative.ofAdd (a + (1 - a)), Multiplicative.ofAdd (b + -b),
      Multiplicative.ofAdd (c + -c)) ∈ (z2z2z6Set : Set Z2Z2Z6)
    rw [show a + (1 - a) = 1 by ring, show b + -b = 0 by ring, show c + -c = 0 by ring]
    simp [z2z2z6Set]
  have hadj111 (a b : ZMod 2) (c : ZMod 6) :
      Γ.Adj (Multiplicative.ofAdd (1 - a), Multiplicative.ofAdd (-b), Multiplicative.ofAdd (-c))
        (Multiplicative.ofAdd a, Multiplicative.ofAdd (b + 1), Multiplicative.ofAdd (c + 1)) := by
    rw [isSquareFreeSet_z2z2z6Set.cayleySumGraph_adj]
    change (Multiplicative.ofAdd ((1 - a) + a), Multiplicative.ofAdd (-b + (b + 1)),
      Multiplicative.ofAdd (-c + (c + 1))) ∈ (z2z2z6Set : Set Z2Z2Z6)
    rw [show (1 - a) + a = 1 by ring, show -b + (b + 1) = 1 by ring, show -c + (c + 1) = 1 by ring]
    simp [z2z2z6Set]
  have hiter (a b : ZMod 2) (k : ℕ) :
      Γ.Reachable (Multiplicative.ofAdd a, Multiplicative.ofAdd b, Multiplicative.ofAdd 0)
        (Multiplicative.ofAdd a, Multiplicative.ofAdd (b + (k : ZMod 2)),
          Multiplicative.ofAdd (k : ZMod 6)) := by
    induction k with
    | zero => simp
    | succ k ih =>
      simpa [Nat.cast_add, add_assoc] using
        ih.trans ((hadj100 a (b + k) k).reachable.trans (hadj111 a (b + k) k).reachable)
  have hbase (a b : ZMod 2) :
      Γ.Reachable (1, 1, 1)
        (Multiplicative.ofAdd a, Multiplicative.ofAdd b, Multiplicative.ofAdd 0) := by
    rcases zmod2_cases a with rfl | rfl <;> rcases zmod2_cases b with rfl | rfl
    · exact Reachable.refl _
    · exact Adj.reachable (by decide)
    · exact Adj.reachable (by decide)
    · exact (Adj.reachable (by decide : Γ.Adj (1, 1, 1) (Multiplicative.ofAdd 1, 1, 1))).trans
        (Adj.reachable (by decide))
  refine Γ.connected_iff_exists_forall_reachable.mpr ⟨(1, 1, 1), fun ⟨ga, gb, gc⟩ ↦ ?_⟩
  let a := Multiplicative.toAdd ga; let b := Multiplicative.toAdd gb
  let k := (Multiplicative.toAdd gc).val
  change Γ.Reachable _ (Multiplicative.ofAdd a, gb, gc)
  rw [show gc = Multiplicative.ofAdd (k : ZMod 6) by simp [k],
    show gb = Multiplicative.ofAdd ((b - (k : ZMod 2)) + (k : ZMod 2)) by simp [b]]
  exact (hbase a (b - (k : ZMod 2))).trans (hiter a (b - (k : ZMod 2)) k)

private lemma refuteCyc {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (hm : 5 ≤ m) (e : G ≃* Multiplicative (ZMod (2 * m)))
    (hall : ∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected → (cayleySumGraph (S : Set G)).IsIntegral)
    (hp : cayleyPoly7Val (cyclicOddThreeSet (2 * m)) (Multiplicative.ofAdd 1) ≠ 0) : False := by
  have : NeZero (2 * m) := ⟨by omega⟩
  exact not_isIntegral_of_cayleyPoly7Val_ne_zero (card_cyclicOddThreeSet hm)
    (isSquareFreeSet_cyclicOddThreeSet hm) (connected_cayleySum_cyclicOddThreeSet hm) hp
    (forall_connected_cayleySum_isIntegral_of_mulEquiv e hall _ (card_cyclicOddThreeSet hm)
      (isSquareFreeSet_cyclicOddThreeSet hm) (connected_cayleySum_cyclicOddThreeSet hm))

private lemma refuteTwo {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] {m : ℕ}
    (hm : 2 ≤ m) (e : G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod (2 * m)))
    (hall : ∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected → (cayleySumGraph (S : Set G)).IsIntegral)
    (hp : cayleyPoly7Val (zmodTwoProdSet (2 * m)) (Multiplicative.ofAdd 1, 1) ≠ 0) : False := by
  have : NeZero (2 * m) := ⟨by omega⟩
  exact not_isIntegral_of_cayleyPoly7Val_ne_zero (card_zmodTwoProdSet hm)
    (isSquareFreeSet_zmodTwoProdSet hm) (connected_cayleySum_zmodTwoProdSet hm) hp
    (forall_connected_cayleySum_isIntegral_of_mulEquiv e hall _ (card_zmodTwoProdSet hm)
      (isSquareFreeSet_zmodTwoProdSet hm) (connected_cayleySum_zmodTwoProdSet hm))
end NonIntegralWitnesses

section Classification
private def pi1 (a : ℕ) :
    (∀ i : Fin [a].length, Multiplicative (ZMod [a][i])) ≃* Multiplicative (ZMod a) where
  toFun f := f ⟨0, by simp⟩; invFun x i := match i with | ⟨0, _⟩ => x
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl
private def pi2 (a b : ℕ) :
    (∀ i : Fin [a, b].length, Multiplicative (ZMod [a, b][i])) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) where
  toFun f := (f ⟨0, by simp⟩, f ⟨1, by simp⟩)
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl
private def pi3 (a b c : ℕ) :
    (∀ i : Fin [a, b, c].length, Multiplicative (ZMod [a, b, c][i])) ≃*
      Multiplicative (ZMod a) × Multiplicative (ZMod b) × Multiplicative (ZMod c) where
  toFun f := (f ⟨0, by simp⟩, (f ⟨1, by simp⟩, f ⟨2, by simp⟩))
  invFun p i := match i with | ⟨0, _⟩ => p.1 | ⟨1, _⟩ => p.2.1 | ⟨2, _⟩ => p.2.2
  left_inv f := by ext ⟨i, _⟩; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  right_inv _ := rfl; map_mul' _ _ := rfl

private lemma invariantFactorChain_bussemakerCvetkovic {d : List ℕ}
    (hd : AddCommGroup.IsInvariantFactorChain d)
    (hord : d.prod ∈ SimpleGraph.bussemakerCvetkovicOrders) :
    d = [4] ∨ d = [6] ∨ d = [8] ∨ d = [10] ∨ d = [12] ∨ d = [20] ∨ d = [24] ∨ d = [30] ∨
      d = [2, 2] ∨ d = [2, 4] ∨ d = [2, 6] ∨ d = [2, 10] ∨ d = [2, 12] ∨
      d = [2, 2, 2] ∨ d = [2, 2, 6] := by
  obtain ⟨h4, h30, -, hdvd120⟩ :=
    SimpleGraph.mem_bussemakerCvetkovicOrders_iff_bounds_even_dvd.mp hord
  rw [SimpleGraph.mem_bussemakerCvetkovicOrders] at hord
  match d with
  | [] => simp at h4
  | [a] =>
    simp only [List.prod_singleton] at hord
    rcases hord with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp
  | [a, b] =>
    obtain ⟨ha1, hab, hb_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hd
    have hb1 : 1 < b := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hb_chain
    simp only [List.prod_cons, List.prod_nil, mul_one] at h30 hord
    have ha_sq : a * a ≤ 30 := (Nat.mul_le_mul_left a (Nat.le_of_dvd (by omega) hab)).trans h30
    have ha_le : a ≤ 5 := by nlinarith
    have hb_le : b ≤ 15 := by nlinarith
    interval_cases a <;> interval_cases b <;> revert hab hord <;> decide +revert
  | [a, b, c] =>
    obtain ⟨ha1, hab, hbc_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hd
    obtain ⟨hb1, hbc, hc_chain⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hbc_chain
    have hc1 : 1 < c := AddCommGroup.isInvariantFactorChain_singleton_iff.mp hc_chain
    simp only [List.prod_cons, List.prod_nil, mul_one] at h30 hord
    have hbc_ge : b * b ≤ b * c := Nat.mul_le_mul_left b (Nat.le_of_dvd (by omega) hbc)
    have ha_le : a ≤ 7 := by nlinarith
    have hb_le : b ≤ 3 := by nlinarith
    have hc_le : c ≤ 7 := by nlinarith
    interval_cases a <;> interval_cases b <;> interval_cases c <;>
      revert hab hbc hord <;> decide +revert
  | a :: b :: c :: e :: rest =>
    obtain ⟨_, hab, h1⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp hd
    obtain ⟨_, hbc, h2⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp h1
    obtain ⟨_, hce, _⟩ := AddCommGroup.isInvariantFactorChain_cons_cons_iff.mp h2
    have hac : a ∣ c := dvd_trans hab hbc; have hae : a ∣ e := dvd_trans hac hce
    have ha4_prod : a ^ 4 ∣ (a :: b :: c :: e :: rest).prod := by
      simp only [List.prod_cons]; rw [show a ^ 4 = a * (a * (a * a)) by ring]
      exact dvd_trans (mul_dvd_mul_left a (mul_dvd_mul hab (mul_dvd_mul hac hae)))
        ⟨rest.prod, by ring⟩
    have ha4_120 : a ^ 4 ∣ 120 := dvd_trans ha4_prod hdvd120
    have ha4_le : a ^ 4 ≤ 120 := Nat.le_of_dvd (by decide) ha4_120
    have ha_le : a ≤ 3 := by
      by_contra! hge4
      have h256 : 256 ≤ a ^ 4 := le_trans (by norm_num : 256 ≤ 4 ^ 4) (Nat.pow_le_pow_left hge4 4)
      omega
    interval_cases a <;> norm_num at ha4_120

/-- **Classification of finite commutative groups whose connected cubic Cayley sum graphs are
integral**: assuming `G` admits a connected `3`-regular Cayley sum graph, every connected
`3`-regular Cayley sum graph of `G` is integral if and only if `G` is isomorphic to
$\mathbb{Z}_2^2$, $\mathbb{Z}_2^3$, $\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem forall_connected_cayleySumGraph_card_three_isIntegral_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G) ∧
      (cayleySumGraph (S : Set G)).Connected) :
    (∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected → (cayleySumGraph (S : Set G)).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  constructor
  · intro hall; obtain ⟨S₀, hcard₀, hsq₀, hConn₀⟩ := hex
    have hord : (CommGroup.invariantFactors G).prod ∈ SimpleGraph.bussemakerCvetkovicOrders := by
      rw [CommGroup.prod_invariantFactors, Nat.card_eq_fintype_card]
      exact card_mem_bussemakerCvetkovicOrders_of_connected_cubic_isIntegral hConn₀
        (hsq₀.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard₀) (hall S₀ hcard₀ hsq₀ hConn₀)
    rcases invariantFactorChain_bussemakerCvetkovic
        (CommGroup.isInvariantFactorChain_invariantFactors G) hord with
      hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd | hd <;>
      obtain ⟨eInv⟩ := (CommGroup.invariantFactors_eq_iff.mp hd).2
    · exact absurd (exists_card_three_isSquareFreeSet_of_mulEquiv (eInv.trans (pi1 4))
        ⟨S₀, hcard₀, hsq₀⟩) not_exists_isSquareFreeSet_card_three_zmod_four
    · exact Or.inr (Or.inr (Or.inl ⟨eInv.trans (pi1 6)⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨eInv.trans (pi1 8)⟩))
    · exact (refuteCyc (m := 5) (by decide) (eInv.trans (pi1 10)) hall (by decide)).elim
    · exact (refuteCyc (m := 6) (by decide) (eInv.trans (pi1 12)) hall (by decide)).elim
    · exact (refuteCyc (m := 10) (by decide) (eInv.trans (pi1 20)) hall (by decide)).elim
    · exact (refuteCyc (m := 12) (by decide) (eInv.trans (pi1 24)) hall (by decide)).elim
    · exact (refuteCyc (m := 15) (by decide) (eInv.trans (pi1 30)) hall (by decide)).elim
    · exact Or.inl ⟨eInv.trans (pi2 2 2)⟩
    · exact (refuteTwo (m := 2) (by decide) (eInv.trans (pi2 2 4)) hall (by decide)).elim
    · exact (refuteTwo (m := 3) (by decide) (eInv.trans (pi2 2 6)) hall (by decide)).elim
    · exact (refuteTwo (m := 5) (by decide) (eInv.trans (pi2 2 10)) hall (by decide)).elim
    · exact (refuteTwo (m := 6) (by decide) (eInv.trans (pi2 2 12)) hall (by decide)).elim
    · exact Or.inr (Or.inl ⟨eInv.trans (pi3 2 2 2)⟩)
    · exact (not_isIntegral_of_cayleyPoly7Val_ne_zero (by decide) isSquareFreeSet_z2z2z6Set
        connected_cayleySum_z2z2z6Set (x := (Multiplicative.ofAdd 1, 1, 1)) (by decide)
        (forall_connected_cayleySum_isIntegral_of_mulEquiv (eInv.trans (pi3 2 2 6)) hall _
          (by decide) isSquareFreeSet_z2z2z6Set connected_cayleySum_z2z2z6Set)).elim
  · intro hor; rcases hor with h | h | h | h <;> obtain ⟨e⟩ := h
    · exact forall_connected_cayleySum_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq _ ↦ (connected_and_isIntegral_cayleySum_zmod_two_sq hc hsq).2
    · exact forall_connected_cayleySum_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq hConn ↦ isIntegral_of_connected_cayleySum_zmod_two_cube hc hsq hConn
    · exact forall_connected_cayleySum_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq _ ↦ (connected_and_isIntegral_cayleySum_zmod_six hc hsq).2
    · exact forall_connected_cayleySum_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq _ ↦ (connected_and_isIntegral_cayleySum_zmod_eight hc hsq).2

/-- **Unconditional classification of finite commutative groups whose cubic Cayley sum graphs are
connected and integral**: assuming `G` admits a `3`-element square-free subset, every `3`-element
square-free subset of `G` yields a connected and integral Cayley sum graph if and only if `G` is
isomorphic to $\mathbb{Z}_2^2$, $\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem forall_cayleySumGraph_card_three_connected_and_isIntegral_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G)) :
    (∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
      (cayleySumGraph (S : Set G)).Connected ∧ (cayleySumGraph (S : Set G)).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  constructor
  · intro hall; obtain ⟨S₀, hcard₀, hsq₀⟩ := hex
    have h4 := (forall_connected_cayleySumGraph_card_three_isIntegral_iff
      ⟨S₀, hcard₀, hsq₀, (hall S₀ hcard₀ hsq₀).1⟩).mp fun S hc hsq _ ↦ (hall S hc hsq).2
    rcases h4 with h | h | h | h
    · exact Or.inl h
    · obtain ⟨e⟩ := h
      exact absurd (forall_cayleySum_connected_isIntegral_of_mulEquiv e hall)
        not_forall_connected_cayleySumGraph_card_three_zmod_two_cube
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
  · intro hor; rcases hor with h | h | h <;> obtain ⟨e⟩ := h
    · exact forall_cayleySum_connected_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq ↦ connected_and_isIntegral_cayleySum_zmod_two_sq hc hsq
    · exact forall_cayleySum_connected_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq ↦ connected_and_isIntegral_cayleySum_zmod_six hc hsq
    · exact forall_cayleySum_connected_isIntegral_of_mulEquiv e.symm
        fun _ hc hsq ↦ connected_and_isIntegral_cayleySum_zmod_eight hc hsq

private lemma exists_connected_cayleySumGraph_card_three_set_iff_finset
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    (∃ (S : Set G) (_ : DecidablePred (· ∈ S)),
        IsSquareFreeSet S ∧ (cayleySumGraph S).IsRegularOfDegree 3 ∧
          (cayleySumGraph S).Connected) ↔
      (∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G) ∧
        (cayleySumGraph (S : Set G)).Connected) := by
  constructor
  · rintro ⟨S, _, hS, hReg, hConn⟩
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hTsq : IsSquareFreeSet (T : Set G) := hTcoe.symm ▸ hS
    have hTcard : T.card = 3 := by
      rw [← Set.ncard_coe_finset T, hTcoe]
      exact hS.isRegularOfDegree_cayleySumGraph_iff.mp hReg
    exact ⟨T, hTcard, hTsq, hTcoe ▸ hConn⟩
  · rintro ⟨S, hcard, hS, hConn⟩
    exact ⟨(S : Set G), inferInstance, hS,
      hS.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard, hConn⟩

private lemma forall_connected_cayleySumGraph_card_three_set_iff_finset
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    (∀ (S : Set G) [DecidablePred (· ∈ S)], IsSquareFreeSet S →
      (cayleySumGraph S).IsRegularOfDegree 3 → (cayleySumGraph S).Connected →
      (cayleySumGraph S).IsIntegral) ↔
      (∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
        (cayleySumGraph (S : Set G)).Connected → (cayleySumGraph (S : Set G)).IsIntegral) := by
  constructor
  · intro hall S hcard hsq hConn
    exact hall (S : Set G) hsq (hsq.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard) hConn
  · intro hall S _ hsq hReg hConn
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hTsq : IsSquareFreeSet (T : Set G) := hTcoe.symm ▸ hsq
    have hTcard : T.card = 3 := by
      rw [← Set.ncard_coe_finset T, hTcoe]
      exact hsq.isRegularOfDegree_cayleySumGraph_iff.mp hReg
    have hIntT := hall T hTcard hTsq (hTcoe ▸ hConn)
    exact (simpleGraphIsoOfEq (congrArg cayleySumGraph hTcoe)).isIntegral_iff.mp hIntT

/-- **Classification of finite commutative groups whose connected cubic Cayley sum graphs are
integral (`Set` form)**: assuming `G` admits a connected `3`-regular Cayley sum graph, every
connected `3`-regular Cayley sum graph of `G` is integral if and only if `G` is isomorphic to
$\mathbb{Z}_2^2$, $\mathbb{Z}_2^3$, $\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem forall_connected_cayleySumGraph_card_three_set_isIntegral_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ (S : Set G) (_ : DecidablePred (· ∈ S)), IsSquareFreeSet S ∧
      (cayleySumGraph S).IsRegularOfDegree 3 ∧ (cayleySumGraph S).Connected) :
    (∀ (S : Set G) [DecidablePred (· ∈ S)], IsSquareFreeSet S →
      (cayleySumGraph S).IsRegularOfDegree 3 → (cayleySumGraph S).Connected →
      (cayleySumGraph S).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2) ×
          Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  rw [forall_connected_cayleySumGraph_card_three_set_iff_finset]
  exact forall_connected_cayleySumGraph_card_three_isIntegral_iff
    (exists_connected_cayleySumGraph_card_three_set_iff_finset.mp hex)

private lemma exists_cayleySumGraph_card_three_set_iff_finset
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    (∃ (S : Set G) (_ : DecidablePred (· ∈ S)),
        IsSquareFreeSet S ∧ (cayleySumGraph S).IsRegularOfDegree 3) ↔
      (∃ S : Finset G, S.card = 3 ∧ IsSquareFreeSet (S : Set G)) := by
  constructor
  · rintro ⟨S, _, hS, hReg⟩
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hTsq : IsSquareFreeSet (T : Set G) := hTcoe.symm ▸ hS
    have hTcard : T.card = 3 := by
      rw [← Set.ncard_coe_finset T, hTcoe]
      exact hS.isRegularOfDegree_cayleySumGraph_iff.mp hReg
    exact ⟨T, hTcard, hTsq⟩
  · rintro ⟨S, hcard, hS⟩
    exact ⟨(S : Set G), inferInstance, hS,
      hS.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard⟩

private lemma forall_cayleySumGraph_card_three_set_iff_finset
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G] :
    (∀ (S : Set G) [DecidablePred (· ∈ S)], IsSquareFreeSet S →
      (cayleySumGraph S).IsRegularOfDegree 3 →
      (cayleySumGraph S).Connected ∧ (cayleySumGraph S).IsIntegral) ↔
      (∀ S : Finset G, S.card = 3 → IsSquareFreeSet (S : Set G) →
        (cayleySumGraph (S : Set G)).Connected ∧ (cayleySumGraph (S : Set G)).IsIntegral) := by
  constructor
  · intro hall S hcard hsq
    exact hall (S : Set G) hsq (hsq.isRegularOfDegree_cayleySumGraph_coe_iff.mpr hcard)
  · intro hall S _ hsq hReg
    let T : Finset G := S.toFinset
    have hTcoe : (T : Set G) = S := Set.coe_toFinset S
    have hTsq : IsSquareFreeSet (T : Set G) := hTcoe.symm ▸ hsq
    have hTcard : T.card = 3 := by
      rw [← Set.ncard_coe_finset T, hTcoe]
      exact hsq.isRegularOfDegree_cayleySumGraph_iff.mp hReg
    obtain ⟨hConnT, hIntT⟩ := hall T hTcard hTsq
    exact ⟨hTcoe ▸ hConnT,
      (simpleGraphIsoOfEq (congrArg cayleySumGraph hTcoe)).isIntegral_iff.mp hIntT⟩

/-- **Unconditional classification of finite commutative groups whose cubic Cayley sum graphs are
connected and integral (`Set` form)**: assuming `G` admits a `3`-regular Cayley sum graph, every
`3`-regular Cayley sum graph of `G` is connected and integral if and only if `G` is isomorphic to
$\mathbb{Z}_2^2$, $\mathbb{Z}_6$, or $\mathbb{Z}_8$. -/
theorem forall_cayleySumGraph_card_three_set_connected_and_isIntegral_iff
    {G : Type*} [CommGroup G] [Fintype G] [DecidableEq G]
    (hex : ∃ (S : Set G) (_ : DecidablePred (· ∈ S)), IsSquareFreeSet S ∧
      (cayleySumGraph S).IsRegularOfDegree 3) :
    (∀ (S : Set G) [DecidablePred (· ∈ S)], IsSquareFreeSet S →
      (cayleySumGraph S).IsRegularOfDegree 3 →
      (cayleySumGraph S).Connected ∧ (cayleySumGraph S).IsIntegral) ↔
      Nonempty (G ≃* Multiplicative (ZMod 2) × Multiplicative (ZMod 2)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 6)) ∨
        Nonempty (G ≃* Multiplicative (ZMod 8)) := by
  rw [forall_cayleySumGraph_card_three_set_iff_finset]
  exact forall_cayleySumGraph_card_three_connected_and_isIntegral_iff
    (exists_cayleySumGraph_card_three_set_iff_finset.mp hex)

end Classification

end Papers.arxiv_2310_19370
