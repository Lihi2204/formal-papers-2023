module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anupam Mondal, Pritam Chandra Pramanik, "A
   note on an application of discrete Morse theoretic techniques on the complex of disconnected
   graphs", arXiv:2305.08086, https://arxiv.org/abs/2305.08086, DOI:
   https://doi.org/10.1016/j.exco.2025.100174. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicTopology.DiscreteMorse.Basic
public import PaperLib.AlgebraicTopology.SimplicialComplex.SphericalNeighborhood.Basic
public import PaperLib.AlgebraicTopology.Sphere.BouquetCohomology
public import Mathlib.AlgebraicTopology.SimplicialComplex.Basic
public import Mathlib.Topology.Homotopy.Equiv

import PaperLib.AlgebraicTopology.DiscreteMorse.FundamentalTheorem
import Mathlib.Data.Fintype.Card

/-!
# Sphere-Wedge Theorem, Closed-Path Rotation, and First-Exit / First-Return Observation

Formalizes the discrete Morse theory tools from Section 2.1 (`Theorem wedge`) and Section 6
(`Observation obs`) of Mondal and Pramanik (`arXiv:2305.08086`), together with cyclic rotation of
closed `V`-paths used in Section 5, strictly under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2305_08086.homotopyEquiv_sphereBouquet_of_isGradient_precomplex`,
  `Papers.arxiv_2305_08086.homotopyEquiv_sphereBouquet_of_isGradient`:
  the sphere-wedge corollary of the fundamental theorem of discrete Morse theory
  (`Theorem wedge` in Section 2.1) for finite precomplexes and finite abstract simplicial
  complexes.
- `Papers.arxiv_2305_08086.homotopyEquiv_sphereBouquet_of_critical_decomp_precomplex`,
  `Papers.arxiv_2305_08086.homotopyEquiv_sphereBouquet_of_critical_decomp`:
  explicit-decomposition variants when the critical simplices split disjointly into one
  `0`-simplex `σ₀` and a `k`-element set `S` of `d`-simplices.
- `Papers.arxiv_2305_08086.rotateClosedVPath`,
  `Papers.arxiv_2305_08086.exists_rotated_closed_vpath`:
  cyclic rotation of a closed `V`-path `γ : V.VPath r` to start at any given step
  `i₀ : Fin (r + 1)` while preserving its closedness and set of paired steps.
- `Papers.arxiv_2305_08086.observation`,
  `Papers.arxiv_2305_08086.observation_first_exit`,
  `Papers.arxiv_2305_08086.observation_first_return`,
  `Papers.arxiv_2305_08086.isGradient_of_observation_first_exit`,
  `Papers.arxiv_2305_08086.isGradient_of_observation_first_return`:
  both parts of `Observation obs` in Section 6 and the resulting first-exit and first-return
  acyclicity criteria.

## Source correspondence

- `main.tex`, Section 2.1 (L106--135, Theorem `\label{wedge}`):
  `homotopyEquiv_sphereBouquet_of_isGradient_precomplex`,
  `homotopyEquiv_sphereBouquet_of_isGradient`,
  `homotopyEquiv_sphereBouquet_of_critical_decomp_precomplex`,
  `homotopyEquiv_sphereBouquet_of_critical_decomp`.
- `main.tex`, Section 6 (L396--403, Observation `\label{obs}`):
  `observation`, `observation_first_exit`, `observation_first_return`,
  `isGradient_of_observation_first_exit`, `isGradient_of_observation_first_return`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_08086

open PreAbstractSimplicialComplex
open scoped ContinuousMap

/-! ### 1. Sphere-wedge theorem (Section 2.1, Theorem `wedge`) -/

section SphereWedge

/-- **Sphere-wedge theorem (precomplex form)**: if `V` is a gradient discrete vector field on a
finite simplicial precomplex `K` whose critical simplices consist of one `0`-simplex and `k`
simplices of dimension `d`, then `K.Realization` is homotopy equivalent to
`TopCat.sphereBouquet k d`. -/
theorem homotopyEquiv_sphereBouquet_of_isGradient_precomplex {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    {V : K.DiscreteVectorField} (hgrad : V.IsGradient) (k d : ℕ)
    (hcard : ∀ p : ℕ, Nat.card {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet k d) :=
  DiscreteVectorField.exists_homotopyEquiv_sphereBouquet hfin hgrad k d hcard

/-- **Sphere-wedge theorem (abstract simplicial complex form)**: if `V` is a gradient discrete
vector field on a finite abstract simplicial complex `A` whose critical simplices consist of one
`0`-simplex and `k` simplices of dimension `d`, then `AbstractSimplicialComplex.Realization A` is
homotopy equivalent to `TopCat.sphereBouquet k d`. -/
theorem homotopyEquiv_sphereBouquet_of_isGradient {ι : Type*}
    (A : AbstractSimplicialComplex ι) (hfin : A.faces.Finite)
    {V : A.toPreAbstractSimplicialComplex.DiscreteVectorField}
    (hgrad : V.IsGradient) (k d : ℕ)
    (hcard : ∀ p : ℕ, Nat.card {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0) :
    Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ TopCat.sphereBouquet k d) :=
  DiscreteVectorField.exists_homotopyEquiv_sphereBouquet_abstract A hfin hgrad k d hcard

private theorem card_critical_of_decomp {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    (hfin : K.faces.Finite) {V : K.DiscreteVectorField}
    (σ₀ : Finset ι) (S : Set (Finset ι)) (k d : ℕ)
    (hσ₀_card : σ₀.card = 1) (hS_card : ∀ σ ∈ S, σ.card = d + 1)
    (hnotmem : σ₀ ∉ S) (hS_num : Nat.card S = k)
    (hcrit : ∀ σ : Finset ι, V.IsCritical σ ↔ σ = σ₀ ∨ σ ∈ S) :
    ∀ p : ℕ, Nat.card {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} =
      (if p = 0 then 1 else 0) + if p = d then k else 0 := by
  classical
  have hS_sub : S ⊆ K.faces := fun σ hσ ↦ V.mem_of_isCritical ((hcrit σ).mpr (Or.inr hσ))
  have : _root_.Finite S := (hfin.subset hS_sub).to_subtype
  intro p
  by_cases hp0 : p = 0 <;> by_cases hpd : p = d
  · subst hp0
    subst hpd
    let e : Option S ≃ {σ : Finset ι // V.IsCritical σ ∧ σ.card = 0 + 1} :=
      { toFun := fun o ↦ match o with
          | none => ⟨σ₀, (hcrit σ₀).mpr (Or.inl rfl), hσ₀_card⟩
          | some ⟨σ, hσ⟩ => ⟨σ, (hcrit σ).mpr (Or.inr hσ), hS_card σ hσ⟩
        invFun := fun ⟨σ, hc, _⟩ ↦
          if h : σ = σ₀ then none
          else some ⟨σ, ((hcrit σ).mp hc).resolve_left h⟩
        left_inv := fun o ↦ by
          rcases o with _ | ⟨σ, hσ⟩
          · simp
          · have hne : σ ≠ σ₀ := fun heq ↦ hnotmem (heq ▸ hσ)
            simp [hne]
        right_inv := fun ⟨σ, hc, _⟩ ↦ by
          by_cases h : σ = σ₀
          · subst h; simp
          · simp [h] }
    rw [← Nat.card_congr e]
    let _ : Fintype S := Fintype.ofFinite S
    rw [Nat.card_eq_fintype_card, Fintype.card_option, ← Nat.card_eq_fintype_card, hS_num]
    simp [Nat.add_comm]
  · subst hp0
    let e : Unit ≃ {σ : Finset ι // V.IsCritical σ ∧ σ.card = 0 + 1} :=
      { toFun := fun _ ↦ ⟨σ₀, (hcrit σ₀).mpr (Or.inl rfl), hσ₀_card⟩
        invFun := fun _ ↦ ()
        left_inv := fun ⟨⟩ ↦ rfl
        right_inv := fun ⟨σ, hc, hcard⟩ ↦ by
          apply Subtype.ext
          rcases (hcrit σ).mp hc with rfl | hσ
          · rfl
          · exfalso
            have := hS_card σ hσ
            omega }
    rw [← Nat.card_congr e, Nat.card_unique]
    simp [hpd]
  · subst hpd
    let e : S ≃ {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} :=
      { toFun := fun ⟨σ, hσ⟩ ↦ ⟨σ, (hcrit σ).mpr (Or.inr hσ), hS_card σ hσ⟩
        invFun := fun ⟨σ, hc, hcard⟩ ↦ ⟨σ, by
          rcases (hcrit σ).mp hc with rfl | hσ
          · exfalso; omega
          · exact hσ⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    rw [← Nat.card_congr e, hS_num]
    simp [hp0]
  · have hemp : IsEmpty {σ : Finset ι // V.IsCritical σ ∧ σ.card = p + 1} :=
      ⟨fun ⟨σ, hc, hcard⟩ ↦ by
        rcases (hcrit σ).mp hc with rfl | hσ
        · omega
        · have := hS_card σ hσ
          omega⟩
    rw [Nat.card_of_isEmpty]
    simp [hp0, hpd]

/-- **Sphere-wedge theorem via explicit critical decomposition (precomplex form)**: if the
critical simplices of a gradient discrete vector field `V` on a finite precomplex `K` decompose
disjointly into a single `0`-simplex `σ₀` and a `k`-element set `S` of `d`-simplices, then
`K.Realization` is homotopy equivalent to `TopCat.sphereBouquet k d`. -/
theorem homotopyEquiv_sphereBouquet_of_critical_decomp_precomplex {ι : Type*}
    {K : PreAbstractSimplicialComplex ι} (hfin : K.faces.Finite)
    {V : K.DiscreteVectorField} (hgrad : V.IsGradient)
    (σ₀ : Finset ι) (S : Set (Finset ι)) (k d : ℕ)
    (hσ₀_card : σ₀.card = 1) (hS_card : ∀ σ ∈ S, σ.card = d + 1)
    (hnotmem : σ₀ ∉ S) (hS_num : Nat.card S = k)
    (hcrit : ∀ σ : Finset ι, V.IsCritical σ ↔ σ = σ₀ ∨ σ ∈ S) :
    Nonempty (K.Realization ≃ₕ TopCat.sphereBouquet k d) :=
  homotopyEquiv_sphereBouquet_of_isGradient_precomplex hfin hgrad k d
    (card_critical_of_decomp hfin σ₀ S k d hσ₀_card hS_card hnotmem hS_num hcrit)

/-- **Sphere-wedge theorem via explicit critical decomposition (abstract simplicial complex
form)**: if the critical simplices of a gradient discrete vector field `V` on a finite abstract
simplicial complex `A` decompose disjointly into a single `0`-simplex `σ₀` and a `k`-element set
`S` of `d`-simplices, then `AbstractSimplicialComplex.Realization A` is homotopy equivalent to
`TopCat.sphereBouquet k d`. -/
theorem homotopyEquiv_sphereBouquet_of_critical_decomp {ι : Type*}
    (A : AbstractSimplicialComplex ι) (hfin : A.faces.Finite)
    {V : A.toPreAbstractSimplicialComplex.DiscreteVectorField} (hgrad : V.IsGradient)
    (σ₀ : Finset ι) (S : Set (Finset ι)) (k d : ℕ)
    (hσ₀_card : σ₀.card = 1) (hS_card : ∀ σ ∈ S, σ.card = d + 1)
    (hnotmem : σ₀ ∉ S) (hS_num : Nat.card S = k)
    (hcrit : ∀ σ : Finset ι, V.IsCritical σ ↔ σ = σ₀ ∨ σ ∈ S) :
    Nonempty (AbstractSimplicialComplex.Realization A ≃ₕ TopCat.sphereBouquet k d) :=
  homotopyEquiv_sphereBouquet_of_isGradient A hfin hgrad k d
    (card_critical_of_decomp hfin σ₀ S k d hσ₀_card hS_card hnotmem hS_num hcrit)

end SphereWedge

/-! ### 2. Cyclic rotation of closed `V`-paths -/

section ClosedVPathRotation

private def rotAlphaIdx (r : ℕ) (i₀ : Fin (r + 1)) (j : Fin (r + 2)) : Fin (r + 1) :=
  ⟨(i₀.val + j.val) % (r + 1), Nat.mod_lt _ (Nat.succ_pos r)⟩

private lemma rotAlphaIdx_zero (r : ℕ) (i₀ : Fin (r + 1)) :
    rotAlphaIdx r i₀ 0 = i₀ := by
  ext
  simp [rotAlphaIdx, Nat.mod_eq_of_lt i₀.isLt]

private lemma rotAlphaIdx_last (r : ℕ) (i₀ : Fin (r + 1)) :
    rotAlphaIdx r i₀ (Fin.last (r + 1)) = i₀ := by
  ext
  simp [rotAlphaIdx, Nat.mod_eq_of_lt i₀.isLt]

private lemma rotAlphaIdx_castSucc (r : ℕ) (i₀ k : Fin (r + 1)) :
    rotAlphaIdx r i₀ k.castSucc = i₀ + k := by
  ext
  simp [rotAlphaIdx, Fin.val_add]

private lemma alpha_rotAlphaIdx_succ {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ k : Fin (r + 1)) :
    γ.alpha (rotAlphaIdx r i₀ k.succ).castSucc = γ.alpha (i₀ + k).succ := by
  have hmod : (rotAlphaIdx r i₀ k.succ).val = ((i₀ + k).val + 1) % (r + 1) := by
    simp only [rotAlphaIdx, Fin.val_succ, Fin.val_add, ← Nat.add_assoc]
    exact (Nat.mod_add_mod (i₀.val + k.val) (r + 1) 1).symm
  by_cases hlt : (i₀ + k).val < r
  · have hval : (rotAlphaIdx r i₀ k.succ).val = (i₀ + k).val + 1 := by
      rw [hmod, Nat.mod_eq_of_lt (by omega)]
    have heq : (rotAlphaIdx r i₀ k.succ).castSucc = (i₀ + k).succ := by
      ext
      simp [hval]
    rw [heq]
  · have hlast : (i₀ + k).val = r := by
      have := (i₀ + k).isLt
      omega
    have hval : (rotAlphaIdx r i₀ k.succ).val = 0 := by
      rw [hmod, hlast, Nat.mod_self]
    have h0 : (rotAlphaIdx r i₀ k.succ).castSucc = 0 := by
      ext
      simp [hval]
    have hlast_fin : (i₀ + k).succ = Fin.last (r + 1) := by
      ext
      simp [hlast]
    rw [h0, hlast_fin, (DiscreteVectorField.VPath.isClosed_iff γ).mp hclosed]

/-- Cyclically rotate a closed `V`-path `γ : V.VPath r` so that step `0` of the rotated path is
step `i₀` of `γ` (i.e., `α'_0 = α_{i₀}` and `β'_0 = β_{i₀}`). -/
def rotateClosedVPath {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) : V.VPath r where
  alpha j := γ.alpha (rotAlphaIdx r i₀ j).castSucc
  beta j := γ.beta (i₀ + j)
  paired j := by
    rw [rotAlphaIdx_castSucc]
    exact γ.paired (i₀ + j)
  next_ssubset j := by
    rw [alpha_rotAlphaIdx_succ γ hclosed i₀ j]
    exact γ.next_ssubset (i₀ + j)
  next_card j := by
    rw [alpha_rotAlphaIdx_succ γ hclosed i₀ j, rotAlphaIdx_castSucc]
    exact γ.next_card (i₀ + j)
  next_ne j := by
    rw [alpha_rotAlphaIdx_succ γ hclosed i₀ j, rotAlphaIdx_castSucc]
    exact γ.next_ne (i₀ + j)

/-- Any cyclic rotation of a closed `V`-path is closed. -/
theorem isClosed_rotateClosedVPath {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) : (rotateClosedVPath γ hclosed i₀).IsClosed := by
  rw [DiscreteVectorField.VPath.isClosed_iff]
  change γ.alpha (rotAlphaIdx r i₀ (Fin.last (r + 1))).castSucc =
    γ.alpha (rotAlphaIdx r i₀ 0).castSucc
  rw [rotAlphaIdx_last, rotAlphaIdx_zero]

/-- Initial `α`-simplex of `rotateClosedVPath γ hclosed i₀` is `γ.alpha i₀.castSucc`. -/
@[simp]
theorem rotateClosedVPath_alpha_zero {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).alpha 0 = γ.alpha i₀.castSucc := by
  change γ.alpha (rotAlphaIdx r i₀ 0).castSucc = γ.alpha i₀.castSucc
  rw [rotAlphaIdx_zero]

/-- Terminal `α`-simplex of `rotateClosedVPath γ hclosed i₀` is `γ.alpha i₀.castSucc`. -/
@[simp]
theorem rotateClosedVPath_alpha_last {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).alpha (Fin.last (r + 1)) = γ.alpha i₀.castSucc := by
  change γ.alpha (rotAlphaIdx r i₀ (Fin.last (r + 1))).castSucc = γ.alpha i₀.castSucc
  rw [rotAlphaIdx_last]

/-- Non-terminal `α`-simplices of `rotateClosedVPath γ hclosed i₀` are shifted by `i₀` modulo
`r + 1`. -/
@[simp]
theorem rotateClosedVPath_alpha_castSucc {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ j : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).alpha j.castSucc = γ.alpha (i₀ + j).castSucc := by
  change γ.alpha (rotAlphaIdx r i₀ j.castSucc).castSucc = γ.alpha (i₀ + j).castSucc
  rw [rotAlphaIdx_castSucc]

/-- Successor `α`-simplices of `rotateClosedVPath γ hclosed i₀` are shifted by `i₀` modulo
`r + 1`. -/
@[simp]
theorem rotateClosedVPath_alpha_succ {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ j : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).alpha j.succ = γ.alpha (i₀ + j).succ := by
  exact alpha_rotAlphaIdx_succ γ hclosed i₀ j

/-- `β`-simplices of `rotateClosedVPath γ hclosed i₀` are shifted by `i₀` modulo `r + 1`. -/
@[simp]
theorem rotateClosedVPath_beta {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ j : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).beta j = γ.beta (i₀ + j) := by
  rfl

/-- Initial `β`-simplex of `rotateClosedVPath γ hclosed i₀` is `γ.beta i₀`. -/
theorem rotateClosedVPath_beta_zero {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    (rotateClosedVPath γ hclosed i₀).beta 0 = γ.beta i₀ := by
  simp

/-- Each paired step `j` of `rotateClosedVPath γ hclosed i₀` equals step `i₀ + j` of `γ`. -/
theorem rotateClosedVPath_step {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ j : Fin (r + 1)) :
    ((rotateClosedVPath γ hclosed i₀).alpha j.castSucc,
      (rotateClosedVPath γ hclosed i₀).beta j) =
      (γ.alpha (i₀ + j).castSucc, γ.beta (i₀ + j)) := by
  simp

/-- Cyclic rotation preserves the set of paired steps of a closed `V`-path. -/
theorem range_steps_rotateClosedVPath {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    Set.range (fun j : Fin (r + 1) ↦
      ((rotateClosedVPath γ hclosed i₀).alpha j.castSucc,
        (rotateClosedVPath γ hclosed i₀).beta j)) =
      Set.range (fun j : Fin (r + 1) ↦ (γ.alpha j.castSucc, γ.beta j)) := by
  ext p
  simp only [Set.mem_range, rotateClosedVPath_alpha_castSucc, rotateClosedVPath_beta]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨i₀ + j, rfl⟩
  · rintro ⟨m, rfl⟩
    refine ⟨m - i₀, ?_⟩
    rw [add_sub_cancel]

/-- Cyclic rotation preserves the set of `α`-simplices along a closed `V`-path. -/
theorem range_alpha_rotateClosedVPath {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    Set.range (rotateClosedVPath γ hclosed i₀).alpha = Set.range γ.alpha := by
  ext σ
  simp only [Set.mem_range]
  constructor
  · rintro ⟨j, rfl⟩
    exact ⟨(rotAlphaIdx r i₀ j).castSucc, rfl⟩
  · rintro ⟨m, rfl⟩
    refine m.lastCases ?_ fun k ↦ ⟨(k - i₀).castSucc, ?_⟩
    · refine ⟨(0 - i₀).castSucc, ?_⟩
      rw [rotateClosedVPath_alpha_castSucc, add_sub_cancel, Fin.castSucc_zero,
        (DiscreteVectorField.VPath.isClosed_iff γ).mp hclosed]
    · rw [rotateClosedVPath_alpha_castSucc, add_sub_cancel]

/-- Existential form of cyclic rotation for closed `V`-paths: for any closed `V`-path
`γ : V.VPath r` and step `i₀ : Fin (r + 1)`, there exists a closed `V`-path `γ' : V.VPath r`
starting at `(γ.alpha i₀.castSucc, γ.beta i₀)` with the exact same set of paired steps. -/
theorem exists_rotated_closed_vpath {ι : Type*} {K : PreAbstractSimplicialComplex ι}
    {V : K.DiscreteVectorField} {r : ℕ} (γ : V.VPath r) (hclosed : γ.IsClosed)
    (i₀ : Fin (r + 1)) :
    ∃ γ' : V.VPath r, γ'.IsClosed ∧
      γ'.alpha 0 = γ.alpha i₀.castSucc ∧
      γ'.beta 0 = γ.beta i₀ ∧
      (∀ j : Fin (r + 1),
        (γ'.alpha j.castSucc, γ'.beta j) = (γ.alpha (i₀ + j).castSucc, γ.beta (i₀ + j))) ∧
      Set.range (fun j : Fin (r + 1) ↦ (γ'.alpha j.castSucc, γ'.beta j)) =
        Set.range (fun j : Fin (r + 1) ↦ (γ.alpha j.castSucc, γ.beta j)) :=
  ⟨rotateClosedVPath γ hclosed i₀,
    isClosed_rotateClosedVPath γ hclosed i₀,
    rotateClosedVPath_alpha_zero γ hclosed i₀,
    rotateClosedVPath_beta_zero γ hclosed i₀,
    rotateClosedVPath_step γ hclosed i₀,
    range_steps_rotateClosedVPath γ hclosed i₀⟩

end ClosedVPathRotation

/-! ### 3. First-exit and first-return observation (Section 6, Observation `obs`) -/

section Observation

/-- **First-exit and first-return observation for closed `V`-paths**: if `γ : V.VPath k` is closed
with `β_0 = insert x α_0` (`x ∉ α_0`) and `α_1 = (β_0).erase y` (`y ∈ α_0`), then simultaneously:
1. there is a least index `i ∈ {2, ..., k}` with `x ∉ α_i` (and `α_i = (β_{i-1}).erase x`), and
2. there is a least index `j ∈ {3, ..., k + 1}` with `y ∈ α_j` (and `β_{j-1} = insert y α_{j-1}`).
-/
theorem observation {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField} {k : ℕ}
    (γ : V.VPath k) (hclosed : γ.IsClosed) {x y : ι}
    (hx : x ∉ γ.alpha 0) (hβ₀ : γ.beta 0 = insert x (γ.alpha 0))
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    (∃ i : Fin (k + 2), 2 ≤ i.val ∧ i.val ≤ k ∧ x ∉ γ.alpha i ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m) ∧
      ∀ hi : 1 ≤ i.val, γ.alpha i = (γ.beta ⟨i.val - 1, by omega⟩).erase x) ∧
    (∃ j : Fin (k + 2), 3 ≤ j.val ∧ j.val ≤ k + 1 ∧ y ∈ γ.alpha j ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m) ∧
      ∀ hj : 1 ≤ j.val,
        γ.beta ⟨j.val - 1, by omega⟩ = insert y (γ.alpha ⟨j.val - 1, by omega⟩)) :=
  ⟨γ.exists_least_notMem_of_isClosed hclosed hx hβ₀ hy hα₁,
    γ.exists_least_mem_of_isClosed hclosed hy hα₁⟩

/-- **First-exit observation**: if `γ : V.VPath k` is closed with `β_0 = insert x α_0`
(`x ∉ α_0`) and `α_1 = (β_0).erase y` (`y ∈ α_0`), then there exists a least index
`i ∈ {2, ..., k}` such that `x ∉ α_i`, and at this index `α_i = (β_{i-1}).erase x`. -/
theorem observation_first_exit {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField} {k : ℕ}
    (γ : V.VPath k) (hclosed : γ.IsClosed) {x y : ι}
    (hx : x ∉ γ.alpha 0) (hβ₀ : γ.beta 0 = insert x (γ.alpha 0))
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    ∃ i : Fin (k + 2), 2 ≤ i.val ∧ i.val ≤ k ∧ x ∉ γ.alpha i ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m) ∧
      ∀ hi : 1 ≤ i.val, γ.alpha i = (γ.beta ⟨i.val - 1, by omega⟩).erase x :=
  (observation γ hclosed hx hβ₀ hy hα₁).1

/-- **First-return observation**: under the same hypotheses as `observation_first_exit`, there
exists a least index `j ∈ {3, ..., k + 1}` such that `y ∈ α_j`, and at this index
`β_{j-1} = insert y α_{j-1}`. -/
theorem observation_first_return {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField} {k : ℕ}
    (γ : V.VPath k) (hclosed : γ.IsClosed) {x y : ι}
    (hx : x ∉ γ.alpha 0) (hβ₀ : γ.beta 0 = insert x (γ.alpha 0))
    (hy : y ∈ γ.alpha 0) (hα₁ : γ.alpha 1 = (γ.beta 0).erase y) :
    ∃ j : Fin (k + 2), 3 ≤ j.val ∧ j.val ≤ k + 1 ∧ y ∈ γ.alpha j ∧
      (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m) ∧
      ∀ hj : 1 ≤ j.val,
        γ.beta ⟨j.val - 1, by omega⟩ = insert y (γ.alpha ⟨j.val - 1, by omega⟩) :=
  (observation γ hclosed hx hβ₀ hy hα₁).2

/-- **First-exit acyclicity criterion**: `V` is a gradient discrete vector field if every closed
`V`-path `γ : V.VPath k` with `β_0 = insert x α_0` (`x ∉ α_0`), `α_1 = (β_0).erase y`
(`y ∈ α_0`), and least `i ∈ {2, ..., k}` with `x ∉ α_i` leads to a contradiction. -/
theorem isGradient_of_observation_first_exit {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField}
    (h : ∀ (k : ℕ) (γ : V.VPath k), γ.IsClosed →
      ∀ (x y : ι), x ∉ γ.alpha 0 → γ.beta 0 = insert x (γ.alpha 0) →
        y ∈ γ.alpha 0 → γ.alpha 1 = (γ.beta 0).erase y →
        ∀ (i : Fin (k + 2)), 2 ≤ i.val → i.val ≤ k → x ∉ γ.alpha i →
          (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < i.val → x ∈ γ.alpha m) →
          (∀ hi : 1 ≤ i.val, γ.alpha i = (γ.beta ⟨i.val - 1, by omega⟩).erase x) → False) :
    V.IsGradient :=
  DiscreteVectorField.isGradient_of_first_exit h

/-- **First-return acyclicity criterion**: `V` is a gradient discrete vector field if every closed
`V`-path `γ : V.VPath k` with `β_0 = insert x α_0` (`x ∉ α_0`), `α_1 = (β_0).erase y`
(`y ∈ α_0`), and least `j ∈ {3, ..., k + 1}` with `y ∈ α_j` leads to a contradiction. -/
theorem isGradient_of_observation_first_return {ι : Type*} [DecidableEq ι]
    {K : PreAbstractSimplicialComplex ι} {V : K.DiscreteVectorField}
    (h : ∀ (k : ℕ) (γ : V.VPath k), γ.IsClosed →
      ∀ (x y : ι), x ∉ γ.alpha 0 → γ.beta 0 = insert x (γ.alpha 0) →
        y ∈ γ.alpha 0 → γ.alpha 1 = (γ.beta 0).erase y →
        ∀ (j : Fin (k + 2)), 3 ≤ j.val → j.val ≤ k + 1 → y ∈ γ.alpha j →
          (∀ m : Fin (k + 2), 1 ≤ m.val → m.val < j.val → y ∉ γ.alpha m) →
          (∀ hj : 1 ≤ j.val,
            γ.beta ⟨j.val - 1, by omega⟩ = insert y (γ.alpha ⟨j.val - 1, by omega⟩)) → False) :
    V.IsGradient :=
  DiscreteVectorField.isGradient_of_first_return h

end Observation

end Papers.arxiv_2305_08086
