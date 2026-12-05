module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.GCDMonoid.Finset
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Data.Set.Card
public import TauCeti.LinearAlgebra.Matrix.MaximalMinor
public import Papers.arxiv_2307_07900.Defs

import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.RingTheory.PrincipalIdealDomain
import Papers.arxiv_2307_07900.AverageWeight

/-!
# Lower-Dimensional Slices and Slice Periodicity

This module formalizes in Lean under standard Lean axioms Section 7 of Joseph Doolittle and Alex
McDonough, *Fragmenting any Parallelepiped into a Signed Tiling* (`arXiv:2307.07900`):

1. **Lower-dimensional slices**: embedding `sliceEmbed` ($\mathbb{R}^r \hookrightarrow
   \mathbb{R}^{r+k}$), slice preimage `sliceFirst` ($\mathrm{slice}_r(S)$), hyperplane
   intersection `sliceHyperplane`, tile slice dichotomy `sliceFirst_tile_eq`, and the signed tile
   count slice indicator bridge `tsum_supportInd_sliceFirst_eq_signedTileCount`.
2. **Integer lattice points inside an integer parallelepiped**: finiteness and exact lattice-point
   count `ncard_intVec_mem_halfOpenParallelepiped` showing
   $|\mathbb{Z}^k \cap \Pi(N)| = |\det(N)|$ via fundamental-domain folding.
3. **Maximal-minor GCD and unimodular splitting**: Bézout right-inverse existence
   `exists_right_inv_of_minorGcd_eq_one` and unimodular column splitting
   `exists_unimodular_split_of_minorGcd_eq_one` using `Matrix.minorGcd` from `TauCeti`.
4. **Slice periodicity decomposition**: periodic decomposition of $\mathrm{slice}_r(\mathcal{T}
   (\mathbf{z}, \sigma))$ into $|\det(\overline{C}_{\widehat{\sigma}}(M))|$ lattice families of
   translates of $\Pi(C_\sigma(M))$ for invertible $M$ with integer bottom block
   $\overline{C}_{[r+k]}(M)$ of maximal-minor GCD `1`, in both real-shift
   (`exists_slice_periodic_decomposition`) and integer-shift
   (`exists_slice_periodic_decomposition_int`) forms.

## Main declarations

* `Papers.arxiv_2307_07900.sliceEmbed`, `sliceFirst`, `sliceHyperplane`,
  `image_sliceEmbed_sliceFirst`, `sliceFirst_tile_eq`,
  `tsum_supportInd_sliceFirst_eq_signedTileCount`
* `Papers.arxiv_2307_07900.finite_intVec_mem_halfOpenParallelepiped`,
  `ncard_intVec_mem_halfOpenParallelepiped`
* `Papers.arxiv_2307_07900.exists_right_inv_of_minorGcd_eq_one`,
  `exists_unimodular_split_of_minorGcd_eq_one`
* `Papers.arxiv_2307_07900.exists_slice_periodic_decomposition`,
  `exists_slice_periodic_decomposition_int`

## Source correspondence

* Section 7 -> `sliceEmbed`, `sliceFirst`, `sliceHyperplane`,
  `image_sliceEmbed_sliceFirst`, `sliceFirst_tile_eq`,
  `tsum_supportInd_sliceFirst_eq_signedTileCount`, `finite_intVec_mem_halfOpenParallelepiped`,
  `ncard_intVec_mem_halfOpenParallelepiped`, `exists_right_inv_of_minorGcd_eq_one`,
  `exists_unimodular_split_of_minorGcd_eq_one`, `exists_slice_periodic_decomposition`,
  `exists_slice_periodic_decomposition_int`

## Formalization Notes

* In Proposition 7.3 (unlabeled, Section 7), the number of coset families is the absolute value
  $|\det(\overline{C}_{\widehat{\sigma}}(M))|$ (as written in the proof sketch) rather than the
  signed determinant $\det(\overline{C}_{\widehat{\sigma}}(M))$, which can be negative, and
  parameters $\mathbf{z}$ with $\overline{C}_{[r+k]}(M)\mathbf{z} \notin
  \Pi(\overline{C}_{\widehat{\sigma}}(M))$ yield empty slices. Moreover, under integrality of
  $\overline{C}_{[r+k]}(M)$ alone, the coset shifts $\mathbf{x}_i$ lie in $\mathbb{R}^r$
  (`exists_slice_periodic_decomposition`); integer shifts $\mathbf{x}_i \in \mathbb{Z}^r$ hold when
  $C_{[r+k]}(M)$ is also integer-valued (`exists_slice_periodic_decomposition_int`), matching the
  proof sketch's assumption that $A$ and $B$ are integer matrices.
-/

@[expose] public section

open Function Matrix MeasureTheory

namespace Papers.arxiv_2307_07900

/-! ### 1. Lower-Dimensional Slices and Indicator-Sum Bridge -/

section SliceDefs
variable {r k : ℕ}

/-- Canonical embedding $\mathbb{R}^r \hookrightarrow \mathbb{R}^{r+k}$ padding the last `k`
coordinates with `0`. -/
def sliceEmbed (u : Fin r → ℝ) : Fin (r + k) → ℝ := Fin.addCases u 0

theorem sliceEmbed_def (u : Fin r → ℝ) : sliceEmbed (k := k) u = Fin.addCases u 0 := rfl

@[simp, grind =] theorem sliceEmbed_apply_castAdd (u : Fin r → ℝ) (i : Fin r) :
    sliceEmbed (k := k) u (Fin.castAdd k i) = u i := Fin.addCases_left i

@[simp, grind =] theorem sliceEmbed_apply_natAdd (u : Fin r → ℝ) (j : Fin k) :
    sliceEmbed (k := k) u (Fin.natAdd r j) = 0 := Fin.addCases_right j

@[simp] theorem projFirst_sliceEmbed (u : Fin r → ℝ) :
    projFirst (sliceEmbed (k := k) u) = u := projFirst_addCases u 0

@[simp] theorem projLast_sliceEmbed (u : Fin r → ℝ) :
    projLast (sliceEmbed (k := k) u) = 0 := projLast_addCases u 0

theorem sliceEmbed_injective : Function.Injective (@sliceEmbed r k) := fun u₁ u₂ h ↦ by
  have := congrArg projFirst h
  simpa using this

@[simp] theorem sliceEmbed_inj (u₁ u₂ : Fin r → ℝ) :
    sliceEmbed (k := k) u₁ = sliceEmbed (k := k) u₂ ↔ u₁ = u₂ :=
  sliceEmbed_injective.eq_iff

@[simp] theorem sliceEmbed_zero : sliceEmbed (k := k) (0 : Fin r → ℝ) = 0 :=
  ext_projFirst_projLast (by simp) (by simp)

@[simp] theorem sliceEmbed_add (u₁ u₂ : Fin r → ℝ) :
    sliceEmbed (k := k) (u₁ + u₂) = sliceEmbed (k := k) u₁ + sliceEmbed (k := k) u₂ :=
  ext_projFirst_projLast (by simp) (by simp)

@[simp] theorem sliceEmbed_neg (u : Fin r → ℝ) :
    sliceEmbed (k := k) (-u) = -sliceEmbed (k := k) u :=
  ext_projFirst_projLast (by simp) (by simp)

@[simp] theorem sliceEmbed_sub (u₁ u₂ : Fin r → ℝ) :
    sliceEmbed (k := k) (u₁ - u₂) = sliceEmbed (k := k) u₁ - sliceEmbed (k := k) u₂ :=
  ext_projFirst_projLast (by simp) (by simp)

@[simp] theorem sliceEmbed_smul (c : ℝ) (u : Fin r → ℝ) :
    sliceEmbed (k := k) (c • u) = c • sliceEmbed (k := k) u :=
  ext_projFirst_projLast (by simp) (by simp)

/-- Lower-dimensional slice $\mathrm{slice}_r(S) \subseteq \mathbb{R}^r$ consisting of all points
`u` whose zero-padded lift `sliceEmbed u` lies in `S`. -/
def sliceFirst (S : Set (Fin (r + k) → ℝ)) : Set (Fin r → ℝ) := sliceEmbed ⁻¹' S

theorem sliceFirst_def (S : Set (Fin (r + k) → ℝ)) :
    sliceFirst S = sliceEmbed ⁻¹' S := rfl

@[simp] theorem mem_sliceFirst_iff (S : Set (Fin (r + k) → ℝ)) (u : Fin r → ℝ) :
    u ∈ sliceFirst S ↔ sliceEmbed u ∈ S := Iff.rfl

@[simp] theorem sliceFirst_empty : sliceFirst (∅ : Set (Fin (r + k) → ℝ)) = ∅ := rfl
@[simp] theorem sliceFirst_univ : sliceFirst (Set.univ : Set (Fin (r + k) → ℝ)) = Set.univ := rfl

@[simp] theorem sliceFirst_inter (S T : Set (Fin (r + k) → ℝ)) :
    sliceFirst (S ∩ T) = sliceFirst S ∩ sliceFirst T := rfl

@[simp] theorem sliceFirst_union (S T : Set (Fin (r + k) → ℝ)) :
    sliceFirst (S ∪ T) = sliceFirst S ∪ sliceFirst T := rfl

@[simp] theorem supportInd_sliceFirst (S : Set (Fin (r + k) → ℝ)) (u : Fin r → ℝ) :
    supportInd (sliceFirst S) u = supportInd S (sliceEmbed u) := by
  by_cases hu : sliceEmbed u ∈ S <;> simp [hu]

/-- Hyperplane slice $S \cap \{\mathbf{p} \in \mathbb{R}^{r+k} : \widehat{p}_k(\mathbf{p}) = 0\}$
inside $\mathbb{R}^{r+k}$. -/
def sliceHyperplane (S : Set (Fin (r + k) → ℝ)) : Set (Fin (r + k) → ℝ) :=
  S ∩ {p | projLast p = 0}

theorem sliceHyperplane_def (S : Set (Fin (r + k) → ℝ)) :
    sliceHyperplane S = S ∩ {p | projLast p = 0} := rfl

@[simp] theorem mem_sliceHyperplane_iff (S : Set (Fin (r + k) → ℝ)) (p : Fin (r + k) → ℝ) :
    p ∈ sliceHyperplane S ↔ p ∈ S ∧ projLast p = 0 := Iff.rfl

theorem image_sliceEmbed_sliceFirst (S : Set (Fin (r + k) → ℝ)) :
    sliceEmbed '' sliceFirst S = sliceHyperplane S := by
  ext p
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨hu, projLast_sliceEmbed u⟩
  · rintro ⟨hpS, hp0⟩
    refine ⟨projFirst p, ?_, ?_⟩
    · change sliceEmbed (projFirst p) ∈ S
      have hpeq : sliceEmbed (projFirst p) = p := by
        calc sliceEmbed (projFirst p) = Fin.addCases (projFirst p) 0 := rfl
          _ = Fin.addCases (projFirst p) (projLast p) := by rw [hp0]
          _ = p := addCases_projFirst_projLast p
      rwa [hpeq]
    · calc sliceEmbed (projFirst p) = Fin.addCases (projFirst p) 0 := rfl
        _ = Fin.addCases (projFirst p) (projLast p) := by rw [hp0]
        _ = p := addCases_projFirst_projLast p

end SliceDefs

private theorem mulVec_nonsing_inv_self {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N *ᵥ (N⁻¹ *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv N hN, Matrix.one_mulVec]

private theorem nonsing_inv_mulVec_self {d : ℕ} (N : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ)
    (hN : IsUnit N.det) : N⁻¹ *ᵥ (N *ᵥ v) = v := by
  rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul N hN, Matrix.one_mulVec]

private theorem mem_halfOpenParallelepiped_iff_inv_mulVec {d : ℕ} {N : Matrix (Fin d) (Fin d) ℝ}
    {w : Fin d → ℝ} (hN : IsUnit N.det) (hw : IsColGeneric N w) (p : Fin d → ℝ) :
    p ∈ halfOpenParallelepiped N w ↔ N⁻¹ *ᵥ p ∈ halfOpenCoordBox (N⁻¹ *ᵥ w) := by
  rw [halfOpenParallelepiped_eq_of_isUnit_det hw hN, Set.mem_image]
  constructor
  · rintro ⟨x, hx, rfl⟩
    rwa [nonsing_inv_mulVec_self N x hN]
  · intro hp
    exact ⟨N⁻¹ *ᵥ p, hp, mulVec_nonsing_inv_self N p hN⟩

private theorem projFirst_mulVec_eq_topSubmatrix {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (v : Fin (r + k) → ℝ) :
    projFirst (M *ᵥ v) = topSubmatrix M (univCard (r + k)) *ᵥ v := by
  ext row
  simp [Matrix.mulVec, dotProduct, orderEmbOfFin_univ_apply]

private theorem projLast_mulVec_eq_neg_botSubmatrix {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (v : Fin (r + k) → ℝ) :
    projLast (M *ᵥ v) = -(botSubmatrix M (univCard (r + k)) *ᵥ v) := by
  ext row
  simp [Matrix.mulVec, dotProduct, Finset.sum_neg_distrib, orderEmbOfFin_univ_apply]

private theorem mem_halfOpenParallelepiped_fragmentMatrix_iff {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (σ : Set.powersetCard (Fin (r + k)) r) (p : Fin (r + k) → ℝ) :
    p ∈ halfOpenParallelepiped (fragmentMatrix M σ) w ↔
      projFirst p ∈ halfOpenParallelepiped (topSubmatrix M σ) (wFirst w) ∧
        projLast p ∈ halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w) := by
  by_cases hS : IsUnit (fragmentMatrix M σ).det
  · obtain ⟨htop, hbot⟩ := (isUnit_det_fragmentMatrix_iff M σ).mp hS
    rw [mem_halfOpenParallelepiped_iff_inv_mulVec hS (hw.fragmentMatrix σ) p,
      mem_halfOpenParallelepiped_iff_inv_mulVec htop (hw.topSubmatrix σ) (projFirst p),
      mem_halfOpenParallelepiped_iff_inv_mulVec hbot
        (hw.botSubmatrix (complFragment σ)) (projLast p)]
    simp only [mem_halfOpenCoordBox_iff]
    constructor
    · intro h
      refine ⟨fun a ↦ ?_, fun b ↦ ?_⟩
      · have ha := h (σ.val.orderEmbOfFin σ.prop a)
        rwa [fragmentMatrix_inv_mulVec_orderEmbOfFin_top hS w a,
          fragmentMatrix_inv_mulVec_orderEmbOfFin_top hS p a, wFirst_def] at ha
      · have hb := h ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b)
        rwa [fragmentMatrix_inv_mulVec_orderEmbOfFin_bot hS w b,
          fragmentMatrix_inv_mulVec_orderEmbOfFin_bot hS p b, wLast_def] at hb
    · rintro ⟨h1, h2⟩ i
      have hsurj : Function.Surjective (twoPartPerm (h := (rfl : r + k = r + k)) σ) :=
        Equiv.surjective _
      obtain ⟨j, rfl⟩ := hsurj i
      refine Fin.addCases (fun a ↦ ?_) (fun b ↦ ?_) j
      · have ha : twoPartPerm (h := (rfl : r + k = r + k)) σ (Fin.castAdd k a) =
            σ.val.orderEmbOfFin σ.prop a := by
          simpa using twoPartPerm_cast_castAdd (h := (rfl : r + k = r + k)) σ a
        rw [ha, fragmentMatrix_inv_mulVec_orderEmbOfFin_top hS w a,
          fragmentMatrix_inv_mulVec_orderEmbOfFin_top hS p a, wFirst_def]
        exact h1 a
      · have hb : twoPartPerm (h := (rfl : r + k = r + k)) σ (Fin.natAdd r b) =
            (complFragment σ).val.orderEmbOfFin (complFragment σ).prop b := by
          simpa using twoPartPerm_cast_natAdd (h := (rfl : r + k = r + k)) σ b
        rw [hb, fragmentMatrix_inv_mulVec_orderEmbOfFin_bot hS w b,
          fragmentMatrix_inv_mulVec_orderEmbOfFin_bot hS p b, wLast_def]
        exact h2 b
  · rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det (by omega) (hw.fragmentMatrix σ) hS]
    have hnot := (isUnit_det_fragmentMatrix_iff M σ).not.mp hS
    rcases not_and_or.mp hnot with htop | hbot
    · rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hr (hw.topSubmatrix σ) htop]
      simp
    · rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hk
        (hw.botSubmatrix (complFragment σ)) hbot]
      simp

/-- Explicit characterization of the `r`-dimensional slice of a fragment tile
$\mathcal{T}(\mathbf{z}, \sigma)$: it is nonempty precisely when
$\overline{C}_{[r+k]}(M)\mathbf{z} \in \Pi(\overline{C}_{\widehat{\sigma}}(M))$, in which case
it equals $\Pi(C_\sigma(M)) + C_{[r+k]}(M)\mathbf{z}$. -/
theorem sliceFirst_tile_eq {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    sliceFirst (tile M w z σ) =
      @ite _ (botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
          halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w))
        (Classical.propDecidable _)
        ((· + topSubmatrix M (univCard (r + k)) *ᵥ intVec z) ''
          halfOpenParallelepiped (topSubmatrix M σ) (wFirst w))
        ∅ := by
  ext u
  rw [mem_sliceFirst_iff, tile_def, Set.mem_image]
  have hmem_tile :
      (∃ q ∈ halfOpenParallelepiped (fragmentMatrix M σ) w, q + M *ᵥ intVec z = sliceEmbed u) ↔
        sliceEmbed u - M *ᵥ intVec z ∈ halfOpenParallelepiped (fragmentMatrix M σ) w :=
    ⟨fun ⟨q, hq, heq⟩ ↦ eq_sub_of_add_eq heq ▸ hq,
      fun h ↦ ⟨sliceEmbed u - M *ᵥ intVec z, h, sub_add_cancel _ _⟩⟩
  rw [hmem_tile, mem_halfOpenParallelepiped_fragmentMatrix_iff hr hk hw σ]
  have hfirst :
      projFirst (sliceEmbed u - M *ᵥ intVec z) =
        u - topSubmatrix M (univCard (r + k)) *ᵥ intVec z := by
    rw [map_sub, projFirst_sliceEmbed, projFirst_mulVec_eq_topSubmatrix]
  have hlast :
      projLast (sliceEmbed u - M *ᵥ intVec z) =
        botSubmatrix M (univCard (r + k)) *ᵥ intVec z := by
    rw [map_sub, projLast_sliceEmbed, projLast_mulVec_eq_neg_botSubmatrix, zero_sub, neg_neg]
  rw [hfirst, hlast]
  split_ifs with hz
  · simp only [Set.mem_image]
    constructor
    · intro ⟨hu, _⟩
      exact ⟨u - topSubmatrix M (univCard (r + k)) *ᵥ intVec z, hu, sub_add_cancel _ _⟩
    · rintro ⟨q, hq, heq⟩
      exact ⟨eq_sub_of_add_eq heq ▸ hq, hz⟩
  · simp [hz]

theorem sliceFirst_tile_eq_of_mem {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {z : Fin (r + k) → ℤ}
    {σ : Set.powersetCard (Fin (r + k)) r}
    (hz : botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
      halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)) :
    sliceFirst (tile M w z σ) =
      (· + topSubmatrix M (univCard (r + k)) *ᵥ intVec z) ''
        halfOpenParallelepiped (topSubmatrix M σ) (wFirst w) := by
  rw [sliceFirst_tile_eq hr hk hw z σ, ite_eq_left hz]

theorem sliceFirst_tile_eq_of_notMem {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {z : Fin (r + k) → ℤ}
    {σ : Set.powersetCard (Fin (r + k)) r}
    (hz : botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∉
      halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)) :
    sliceFirst (tile M w z σ) = ∅ := by
  rw [sliceFirst_tile_eq hr hk hw z σ, ite_eq_right hz]

/-- Evaluating the slice indicator difference on $\mathbb{R}^r$ recovers the ambient signed tile
count at the zero-padded lift `sliceEmbed p`. -/
theorem tsum_supportInd_sliceFirst_eq_signedTileCount {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ) (p : Fin r → ℝ) :
    (∑' idx : PosTileIndex M, supportInd (sliceFirst (posTile M w idx)) p) -
      (∑' idx : NegTileIndex M, supportInd (sliceFirst (negTile M w idx)) p) =
      signedTileCount M w (sliceEmbed p) := by
  simp_rw [supportInd_sliceFirst]
  rfl

/-! ### 2. Integer Lattice Points inside an Integer Half-Open Parallelepiped -/

private theorem int_map_mulVec_intVec {d m : ℕ} (A : Matrix (Fin d) (Fin m) ℤ) (v : Fin m → ℤ) :
    A.map (Int.cast : ℤ → ℝ) *ᵥ intVec v = intVec (A *ᵥ v) := by
  ext row
  simp [Matrix.mulVec, dotProduct]

private theorem int_map_mul {a b c : ℕ}
    (X : Matrix (Fin a) (Fin b) ℤ) (Y : Matrix (Fin b) (Fin c) ℤ) :
    (X * Y).map (Int.cast : ℤ → ℝ) = X.map (Int.cast : ℤ → ℝ) * Y.map (Int.cast : ℤ → ℝ) := by
  ext i j
  simp [Matrix.mul_apply]

private theorem int_map_one {d : ℕ} :
    (1 : Matrix (Fin d) (Fin d) ℤ).map (Int.cast : ℤ → ℝ) = 1 := by
  ext i j
  by_cases h : i = j <;> simp [Matrix.one_apply, h]

private theorem int_map_zero {a b : ℕ} :
    (0 : Matrix (Fin a) (Fin b) ℤ).map (Int.cast : ℤ → ℝ) = 0 := by
  ext i j
  simp

/-- Only finitely many integer vectors `y : Fin k → ℤ` lie in the half-open parallelepiped
generated by an integer `k × k` matrix `N`. -/
theorem finite_intVec_mem_halfOpenParallelepiped {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ)
    (w'' : Fin k → ℝ) :
    {y : Fin k → ℤ | intVec y ∈ halfOpenParallelepiped (N.map (Int.cast : ℤ → ℝ)) w''}.Finite := by
  have h1 : IsUnit (1 : Matrix (Fin k) (Fin k) ℝ).det := by simp
  have hfin := finite_intVec_translates_inter_of_isBounded (d := k)
    (M := (1 : Matrix (Fin k) (Fin k) ℝ)) (B := {(0 : Fin k → ℝ)})
    (K := halfOpenParallelepiped (N.map (Int.cast : ℤ → ℝ)) w'')
    h1 Bornology.isBounded_singleton (isBounded_halfOpenParallelepiped _ _)
  refine hfin.subset fun y hy ↦ ?_
  refine ⟨intVec y, ⟨⟨0, Set.mem_singleton 0, ?_⟩, hy⟩⟩
  simp

private theorem isColGeneric_one_ones {k : ℕ} :
    IsColGeneric (1 : Matrix (Fin k) (Fin k) ℝ) (fun _ : Fin k ↦ (1 : ℝ)) := by
  have h1 : IsUnit (1 : Matrix (Fin k) (Fin k) ℝ).det := by simp
  rw [isColGeneric_iff_inv_mulVec_ne_zero _ h1]
  intro i
  simp

private theorem isBounded_image_add_right {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : Bornology.IsBounded S) (v : Fin d → ℝ) : Bornology.IsBounded ((· + v) '' S) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hS ⊢
  obtain ⟨R, hR⟩ := hS
  refine ⟨R + ‖v‖, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact le_trans (norm_add_le x v) (add_le_add (mem_closedBall_zero_iff.mp (hR hx)) le_rfl)

private theorem volume_image_add_right {d : ℕ} (S : Set (Fin d → ℝ)) (v : Fin d → ℝ) :
    (volume : Measure (Fin d → ℝ)) ((· + v) '' S) = (volume : Measure (Fin d → ℝ)) S := by
  have hpre : (· + v) '' S = (fun x : Fin d → ℝ ↦ x + (-v)) ⁻¹' S := by
    ext x
    refine ⟨fun ⟨a, ha, hax⟩ ↦ ?_, fun hx ↦ ⟨x + (-v), hx, by abel_nf⟩⟩
    dsimp only at hax
    have ha' : a = x + (-v) := eq_add_neg_of_add_eq hax
    rw [Set.mem_preimage, ← ha']
    exact ha
  rw [hpre, measure_preimage_add_right volume (-v) S]

private theorem measurableSet_image_add_right' {d : ℕ} {S : Set (Fin d → ℝ)}
    (hS : MeasurableSet S) (v : Fin d → ℝ) : MeasurableSet ((· + v) '' S) := by
  have hpre : (· + v) '' S = (fun x : Fin d → ℝ ↦ x - v) ⁻¹' S := by
    ext x
    simp [sub_eq_add_neg]
  rw [hpre]
  exact hS.preimage (continuous_id.sub continuous_const).measurable

/-- The number of integer lattice points `y : Fin k → ℤ` lying in the half-open parallelepiped
$\Pi(N)$ of an integer `k × k` matrix `N` with column-generic direction `w''` equals $|\det(N)|$.
-/
theorem ncard_intVec_mem_halfOpenParallelepiped {k : ℕ} (N : Matrix (Fin k) (Fin k) ℤ)
    (w'' : Fin k → ℝ) (hw : IsColGeneric (N.map (Int.cast : ℤ → ℝ)) w'') :
    {y : Fin k → ℤ | intVec y ∈ halfOpenParallelepiped (N.map (Int.cast : ℤ → ℝ)) w''}.ncard =
      N.det.natAbs := by
  classical
  let N_R : Matrix (Fin k) (Fin k) ℝ := N.map (Int.cast : ℤ → ℝ)
  change {y : Fin k → ℤ | intVec y ∈ halfOpenParallelepiped N_R w''}.ncard = N.det.natAbs
  by_cases hk0 : k = 0
  · subst hk0
    have hP : halfOpenParallelepiped N_R w'' = Set.univ := by
      ext x
      refine ⟨fun _ ↦ trivial, fun _ ↦ ⟨1, one_pos, fun _ _ _ ↦
        ⟨0, fun i ↦ Fin.elim0 i, Subsingleton.elim _ _⟩⟩⟩
    have hset : {y : Fin 0 → ℤ | intVec y ∈ halfOpenParallelepiped N_R w''} = Set.univ := by
      ext y; simp [hP]
    rw [hset, Set.ncard_univ, Nat.card_unique]
    simp
  · have hk : 0 < k := Nat.pos_of_ne_zero hk0
    by_cases hdet0 : N.det = 0
    · have hnot : ¬ IsUnit N_R.det := by
        have hcast : N_R.det = 0 := by simp [N_R, ← Int.cast_det, hdet0]
        simp [hcast]
      rw [halfOpenParallelepiped_eq_empty_of_not_isUnit_det hk hw hnot]
      simp [hdet0]
    · have hN_R : IsUnit N_R.det := by
        refine Ne.isUnit ?_
        have hcast : N_R.det = (N.det : ℝ) := by simp [N_R, ← Int.cast_det]
        rw [hcast]
        exact Int.cast_ne_zero.mpr hdet0
      let S : Set (Fin k → ℤ) := {y : Fin k → ℤ | intVec y ∈ halfOpenParallelepiped N_R w''}
      have hfin : S.Finite := finite_intVec_mem_halfOpenParallelepiped N w''
      let R : Finset (Fin k → ℤ) := hfin.toFinset
      have hcard : S.ncard = R.card := by
        rw [← Set.ncard_coe_finset R, hfin.coe_toFinset]
      let w1 : Fin k → ℝ := fun _ ↦ 1
      let Q : Set (Fin k → ℝ) := halfOpenParallelepiped (1 : Matrix (Fin k) (Fin k) ℝ) w1
      have h1_unit : IsUnit (1 : Matrix (Fin k) (Fin k) ℝ).det := by simp
      have hw1 : IsColGeneric (1 : Matrix (Fin k) (Fin k) ℝ) w1 := isColGeneric_one_ones
      have hQm : MeasurableSet Q := measurableSet_halfOpenParallelepiped hw1
      have hQb : Bornology.IsBounded Q := isBounded_halfOpenParallelepiped _ _
      have hQvol : (volume : Measure (Fin k → ℝ)) Q = 1 := by
        rw [volume_halfOpenParallelepiped hw1]
        simp
      let B : Set (Fin k → ℝ) := ⋃ y ∈ R, (· + intVec y) '' Q
      have hBm : MeasurableSet B :=
        Finset.measurableSet_biUnion R fun y _ ↦ measurableSet_image_add_right' hQm _
      have hBb : Bornology.IsBounded B := by
        by_cases hR : R.Nonempty
        · rw [Metric.isBounded_iff_subset_closedBall 0]
          have hsub : ∀ y : Fin k → ℤ,
              ∃ r_y : ℝ, (· + intVec y) '' Q ⊆ Metric.closedBall 0 r_y := fun y ↦
            (Metric.isBounded_iff_subset_closedBall 0).mp (isBounded_image_add_right hQb (intVec y))
          choose r_fn hr_fn using hsub
          refine ⟨R.sup' hR r_fn, Set.iUnion₂_subset fun y hy ↦ ?_⟩
          exact (hr_fn y).trans (Metric.closedBall_subset_closedBall (Finset.le_sup' r_fn hy))
        · rw [Finset.not_nonempty_iff_eq_empty] at hR
          have hB_empty : B = ∅ := by simp [B, hR]
          rw [hB_empty]
          exact Bornology.isBounded_empty
      have hdisj_Q : (R : Set (Fin k → ℤ)).PairwiseDisjoint fun y ↦ (· + intVec y) '' Q := by
        intro y₁ _ y₂ _ hne
        simpa using pairwise_disjoint_halfOpenParallelepiped_add h1_unit hw1 hne
      have hvol_B : ((volume : Measure (Fin k → ℝ)) B).toReal = (R.card : ℝ) := by
        dsimp only [B]
        rw [measure_biUnion_finset hdisj_Q fun y _ ↦ measurableSet_image_add_right' hQm _]
        simp_rw [volume_image_add_right, hQvol]
        simp
      have huniq_m : ∀ x : Fin k → ℝ,
          ∃! m : Fin k → ℤ, x ∈ (· + N_R *ᵥ intVec m) '' B := by
        intro x
        obtain ⟨v, hv_mem, hv_uniq⟩ :=
          existsUnique_mem_halfOpenParallelepiped_add h1_unit hw1 x
        simp only [Matrix.one_mulVec] at hv_mem hv_uniq
        obtain ⟨m, hm_mem, hm_uniq⟩ :=
          existsUnique_mem_halfOpenParallelepiped_add hN_R hw (intVec v)
        let y : Fin k → ℤ := v - N *ᵥ m
        have hy_mem : y ∈ R := by
          rw [hfin.mem_toFinset]
          obtain ⟨p, hp, hp_eq⟩ := hm_mem
          have hpeq : p = intVec y := by
            have hsub := eq_sub_of_add_eq hp_eq
            rw [hsub, intVec_sub, int_map_mulVec_intVec]
          change intVec y ∈ halfOpenParallelepiped N_R w''
          rwa [← hpeq]
        refine ⟨m, ?_, fun m' hm' ↦ ?_⟩
        · obtain ⟨q, hqQ, hqx⟩ := hv_mem
          dsimp only at hqx
          refine ⟨q + intVec y, Set.mem_biUnion hy_mem ⟨q, hqQ, rfl⟩, ?_⟩
          dsimp only
          rw [add_assoc, int_map_mulVec_intVec, ← intVec_add, sub_add_cancel, hqx]
        · obtain ⟨b, hbB, hbx⟩ := hm'
          dsimp only at hbx
          rw [Set.mem_iUnion₂] at hbB
          obtain ⟨y', hy', q', hq'Q, rfl⟩ := hbB
          dsimp only at hbx
          have hv' : x ∈ (· + intVec (y' + N *ᵥ m')) '' Q := by
            refine ⟨q', hq'Q, ?_⟩
            dsimp only
            rw [intVec_add, ← int_map_mulVec_intVec, ← add_assoc, hbx]
          have hv_eq : y' + N *ᵥ m' = v :=
            hv_uniq (y' + N *ᵥ m') (by simpa [Matrix.one_mulVec] using hv')
          have hm'_mem : intVec v ∈ (· + N_R *ᵥ intVec m') '' halfOpenParallelepiped N_R w'' := by
            refine ⟨intVec y', hfin.mem_toFinset.mp hy', ?_⟩
            dsimp only
            rw [int_map_mulVec_intVec, ← intVec_add, hv_eq]
          exact hm_uniq m' hm'_mem
      have hfin_m : {m : Fin k → ℤ |
          (((· + N_R *ᵥ intVec m) '' B) ∩ halfOpenParallelepiped N_R w'').Nonempty}.Finite :=
        finite_intVec_translates_inter_of_isBounded hN_R hBb
          (isBounded_halfOpenParallelepiped N_R w'')
      let Mfin : Finset (Fin k → ℤ) := hfin_m.toFinset
      have hfold := tsum_setIntegral_supportInd_add_mulVec_intVec hN_R hw hBm hBb
      rw [hvol_B] at hfold
      have hzero_out : ∀ m ∉ Mfin,
          (∫ x in halfOpenParallelepiped N_R w'',
            (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ)) = 0 := fun m hm ↦ by
        have hempty : ((· + N_R *ᵥ intVec m) '' B) ∩ halfOpenParallelepiped N_R w'' = ∅ := by
          rw [Set.eq_empty_iff_forall_notMem]
          intro x hx
          exact hm (hfin_m.mem_toFinset.mpr ⟨x, hx⟩)
        have hcongr : Set.EqOn
            (fun x ↦ (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ)) (fun _ ↦ 0)
            (halfOpenParallelepiped N_R w'') := fun x hxP ↦ by
          have hxB : x ∉ (· + N_R *ᵥ intVec m) '' B := fun hxB ↦
            Set.eq_empty_iff_forall_notMem.mp hempty x ⟨hxB, hxP⟩
          dsimp only
          rw [supportInd_of_notMem hxB, Int.cast_zero]
        rw [setIntegral_congr_fun (measurableSet_halfOpenParallelepiped hw) hcongr, integral_zero]
      have hint_m : ∀ m ∈ Mfin,
          IntegrableOn (fun x ↦ (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ))
            (halfOpenParallelepiped N_R w'') volume := fun m _ ↦ by
        have hfin_vol : (volume : Measure (Fin k → ℝ)) (halfOpenParallelepiped N_R w'') ≠ ⊤ :=
          ne_of_lt (isBounded_halfOpenParallelepiped N_R w'').measure_lt_top
        have heq : (fun x ↦ (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ)) =
            ((· + N_R *ᵥ intVec m) '' B).indicator (fun _ ↦ (1 : ℝ)) := by
          ext x
          by_cases hx : x ∈ (· + N_R *ᵥ intVec m) '' B
          · rw [supportInd_of_mem hx, Set.indicator_of_mem hx, Int.cast_one]
          · rw [supportInd_of_notMem hx, Set.indicator_of_notMem hx, Int.cast_zero]
        rw [heq]
        exact (integrableOn_const (hs := hfin_vol) (C := (1 : ℝ))).indicator
          (measurableSet_image_add_right' hBm _)
      have hsum_one : Set.EqOn
          (fun x ↦ ∑ m ∈ Mfin, (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ))
          (fun _ ↦ (1 : ℝ)) (halfOpenParallelepiped N_R w'') := fun x hxP ↦ by
        obtain ⟨m₀, hm₀, hm₀_uniq⟩ := huniq_m x
        have hm₀_fin : m₀ ∈ Mfin := hfin_m.mem_toFinset.mpr ⟨x, hm₀, hxP⟩
        dsimp only
        rw [Finset.sum_eq_single_of_mem m₀ hm₀_fin]
        · rw [supportInd_of_mem hm₀, Int.cast_one]
        · intro m _ hne
          have hnot : x ∉ (· + N_R *ᵥ intVec m) '' B := fun hm ↦ hne (hm₀_uniq m hm)
          rw [supportInd_of_notMem hnot, Int.cast_zero]
      have hcard_real : (R.card : ℝ) = (N.det.natAbs : ℝ) := by
        calc (R.card : ℝ)
            = ∑' m : Fin k → ℤ, ∫ x in halfOpenParallelepiped N_R w'',
                (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ) := hfold.symm
          _ = ∑ m ∈ Mfin, ∫ x in halfOpenParallelepiped N_R w'',
                (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ) := tsum_eq_sum hzero_out
          _ = ∫ x in halfOpenParallelepiped N_R w'',
                ∑ m ∈ Mfin, (supportInd ((· + N_R *ᵥ intVec m) '' B) x : ℝ) :=
              (integral_finsetSum Mfin hint_m).symm
          _ = ∫ x in halfOpenParallelepiped N_R w'', (1 : ℝ) :=
              setIntegral_congr_fun (measurableSet_halfOpenParallelepiped hw) hsum_one
          _ = |N_R.det| := by
              rw [setIntegral_const, Measure.real_def, smul_eq_mul, mul_one,
                volume_halfOpenParallelepiped hw, ENNReal.toReal_ofReal (abs_nonneg _)]
          _ = (N.det.natAbs : ℝ) := by
              rw [← Int.cast_det N, ← Int.cast_abs, Int.abs_eq_natAbs, Int.cast_natCast]
      rw [hcard]
      exact Nat.cast_injective hcard_real

/-! ### 3. Maximal-Minor GCD = 1 and Unimodular Splitting -/

/-- If the maximal minors of an integer `k × (r + k)` matrix `L` have GCD `1`, then `L` admits an
integer right inverse `W`. -/
theorem exists_right_inv_of_minorGcd_eq_one {r k : ℕ}
    {L : Matrix (Fin k) (Fin (r + k)) ℤ} (hgcd : L.minorGcd = 1) :
    ∃ W : Matrix (Fin (r + k)) (Fin k) ℤ, L * W = 1 := by
  classical
  let detFn : (Fin k ↪ Fin (r + k)) → ℤ := fun e ↦ (L.submatrix id e).det
  obtain ⟨c, hc⟩ := Finset.gcd_eq_sum_mul Finset.univ detFn
  have hc1 : (1 : ℤ) = ∑ e : Fin k ↪ Fin (r + k), detFn e * c e :=
    (hgcd.symm.trans (Matrix.minorGcd_def L)).trans hc
  let E : (Fin k ↪ Fin (r + k)) → Matrix (Fin (r + k)) (Fin k) ℤ := fun e ↦
    Matrix.of fun row j ↦ if row = e j then 1 else 0
  let W_e : (Fin k ↪ Fin (r + k)) → Matrix (Fin (r + k)) (Fin k) ℤ := fun e ↦
    E e * (L.submatrix id e).adjugate
  have hLE : ∀ e : Fin k ↪ Fin (r + k), L * E e = L.submatrix id e := fun e ↦ by
    ext row j
    simp [E, Matrix.mul_apply]
  have hLW_e : ∀ e : Fin k ↪ Fin (r + k), L * W_e e = detFn e • (1 : Matrix _ _ ℤ) := fun e ↦ by
    dsimp only [W_e, detFn]
    rw [← Matrix.mul_assoc, hLE e, Matrix.mul_adjugate]
  refine ⟨∑ e : Fin k ↪ Fin (r + k), c e • W_e e, ?_⟩
  rw [Matrix.mul_sum]
  simp_rw [Matrix.mul_smul, hLW_e, smul_smul, mul_comm (c _)]
  rw [← Finset.sum_smul, ← hc1, one_smul]

/-- **Unimodular splitting**: if the maximal minors of an integer `k × (r + k)` matrix `L` have
GCD `1`, then there exist `U_left`, `U_right`, and a $\mathbb{Z}$-linear isomorphism
$\mathbb{Z}^k \times \mathbb{Z}^r \simeq_{\mathbb{Z}} \mathbb{Z}^{r+k}$ given by
$(\mathbf{y}, \mathbf{u}) \mapsto U_{\mathrm{left}}\mathbf{y} + U_{\mathrm{right}}\mathbf{u}$
with $L U_{\mathrm{left}} = I_k$, $L U_{\mathrm{right}} = 0$, and `[U_left | U_right]` unimodular.
-/
theorem exists_unimodular_split_of_minorGcd_eq_one {r k : ℕ}
    {L : Matrix (Fin k) (Fin (r + k)) ℤ} (hgcd : L.minorGcd = 1) :
    ∃ (U_left : Matrix (Fin (r + k)) (Fin k) ℤ)
      (U_right : Matrix (Fin (r + k)) (Fin r) ℤ)
      (e : ((Fin k → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + k) → ℤ)),
      L * U_left = 1 ∧
        L * U_right = 0 ∧
        (∀ y u, e (y, u) = U_left *ᵥ y + U_right *ᵥ u) ∧
        IsUnit (Matrix.of (fun row col ↦
          Fin.addCases (U_left row) (U_right row) (Fin.cast (add_comm r k) col) :
            Fin (r + k) → Fin (r + k) → ℤ)).det := by
  classical
  obtain ⟨U_left, hLU_left⟩ := exists_right_inv_of_minorGcd_eq_one hgcd
  let K : Submodule ℤ (Fin (r + k) → ℤ) := LinearMap.ker L.mulVecLin
  obtain ⟨m, b⟩ := Submodule.basisOfPid (Pi.basisFun ℤ (Fin (r + k))) K
  have hker_mem : ∀ x : Fin (r + k) → ℤ, x - U_left *ᵥ (L *ᵥ x) ∈ K := fun x ↦ by
    rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, Matrix.mulVec_sub, Matrix.mulVec_mulVec,
      hLU_left, Matrix.one_mulVec, sub_self]
  let ψ_ker : (Fin (r + k) → ℤ) ≃ₗ[ℤ] ((Fin k → ℤ) × K) :=
    { toFun := fun x ↦ (L *ᵥ x, ⟨x - U_left *ᵥ (L *ᵥ x), hker_mem x⟩)
      map_add' := fun x₁ x₂ ↦ by
        rw [Prod.ext_iff]
        refine ⟨?_, Subtype.ext ?_⟩
        · exact Matrix.mulVec_add L x₁ x₂
        · change x₁ + x₂ - U_left *ᵥ (L *ᵥ (x₁ + x₂)) =
              (x₁ - U_left *ᵥ (L *ᵥ x₁)) + (x₂ - U_left *ᵥ (L *ᵥ x₂))
          rw [Matrix.mulVec_add, Matrix.mulVec_add]
          abel
      map_smul' := fun c x ↦ by
        rw [Prod.ext_iff]
        refine ⟨?_, Subtype.ext ?_⟩
        · exact Matrix.mulVec_smul L c x
        · change c • x - U_left *ᵥ (L *ᵥ (c • x)) = c • (x - U_left *ᵥ (L *ᵥ x))
          rw [Matrix.mulVec_smul, Matrix.mulVec_smul, smul_sub]
      invFun := fun yz ↦ U_left *ᵥ yz.1 + yz.2.val
      left_inv := fun x ↦ by
        dsimp only
        abel
      right_inv := fun ⟨y, z⟩ ↦ by
        have hz : L *ᵥ z.val = 0 := LinearMap.mem_ker.mp z.prop
        have hL_eq : L *ᵥ (U_left *ᵥ y + z.val) = y := by
          rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, hLU_left, Matrix.one_mulVec, hz, add_zero]
        ext i
        · exact congrFun hL_eq i
        · simp [hL_eq] }
  let ψ_m : (Fin (r + k) → ℤ) ≃ₗ[ℤ] ((Fin k → ℤ) × (Fin m → ℤ)) :=
    ψ_ker.trans ((LinearEquiv.refl ℤ (Fin k → ℤ)).prodCongr b.equivFun)
  have hrank : r + k = k + m := by
    have h1 := ψ_m.finrank_eq
    rw [Module.finrank_fin_fun, Module.finrank_prod, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at h1
    exact h1
  have hm : r = m := by omega
  let b' : Module.Basis (Fin r) ℤ K := b.reindex (finCongr hm).symm
  let U_right : Matrix (Fin (r + k)) (Fin r) ℤ := Matrix.of fun row j ↦ (b' j).val row
  have hLU_right : L * U_right = 0 := by
    ext row j
    have hj : L *ᵥ (b' j).val = 0 := LinearMap.mem_ker.mp (b' j).prop
    simpa [U_right, Matrix.mul_apply, Matrix.mulVec, dotProduct] using congrFun hj row
  have hU_right_mulVec : ∀ u : Fin r → ℤ, U_right *ᵥ u = (b'.equivFun.symm u).val := fun u ↦ by
    ext row
    have hsum : b'.equivFun.symm u = ∑ j : Fin r, u j • b' j := b'.equivFun_symm_apply u
    have hval : (b'.equivFun.symm u).val row = ∑ j : Fin r, u j * (b' j).val row := by
      rw [hsum]
      simp [Finset.sum_apply]
    rw [hval]
    simp [U_right, Matrix.mulVec, dotProduct, mul_comm]
  let e : ((Fin k → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + k) → ℤ) :=
    ((LinearEquiv.refl ℤ (Fin k → ℤ)).prodCongr b'.equivFun.symm).trans ψ_ker.symm
  have he_apply : ∀ y u, e (y, u) = U_left *ᵥ y + U_right *ᵥ u := fun y u ↦ by
    simp [e, ψ_ker, hU_right_mulVec]
  let U : Matrix (Fin (r + k)) (Fin (r + k)) ℤ := Matrix.of (fun row col ↦
    Fin.addCases (U_left row) (U_right row) (Fin.cast (add_comm r k) col) :
      Fin (r + k) → Fin (r + k) → ℤ)
  let φ : (Fin (r + k) → ℤ) ≃ₗ[ℤ] ((Fin k → ℤ) × (Fin r → ℤ)) :=
    { toFun := fun v ↦
        (fun j ↦ v (Fin.cast (add_comm k r) (Fin.castAdd r j)),
          fun j ↦ v (Fin.cast (add_comm k r) (Fin.natAdd k j)))
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      invFun := fun yu col ↦ Fin.addCases yu.1 yu.2 (Fin.cast (add_comm r k) col)
      left_inv := fun v ↦ by
        ext col
        have hadd : ∀ idx : Fin (k + r),
            Fin.addCases (fun j : Fin k ↦ v (Fin.cast (add_comm k r) (Fin.castAdd r j)))
              (fun j : Fin r ↦ v (Fin.cast (add_comm k r) (Fin.natAdd k j))) idx =
              v (Fin.cast (add_comm k r) idx) :=
          Fin.addCases (fun _ ↦ by simp) (fun _ ↦ by simp)
        simpa using hadd (Fin.cast (add_comm r k) col)
      right_inv := fun ⟨y, u⟩ ↦ by
        ext j <;> simp }
  let ψ : (Fin (r + k) → ℤ) ≃ₗ[ℤ] (Fin (r + k) → ℤ) := φ.trans e
  have hU_mulVec : ∀ v : Fin (r + k) → ℤ, U *ᵥ v = ψ v := fun v ↦ by
    have heq : ψ v = U_left *ᵥ (φ v).1 + U_right *ᵥ (φ v).2 := he_apply (φ v).1 (φ v).2
    rw [heq]
    ext row
    simp only [Matrix.mulVec, dotProduct, Pi.add_apply]
    have hsum := Equiv.sum_comp (finCongr (add_comm k r))
      (fun col ↦ U row col * v col)
    rw [← hsum, ← finSumFinEquiv.sum_comp]
    simp only [Fintype.sum_sum_type, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [U, φ]
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [U, φ]
  let U_inv : Matrix (Fin (r + k)) (Fin (r + k)) ℤ :=
    Matrix.of fun row col ↦ ψ.symm (Pi.single col 1) row
  have hU_inv : U * U_inv = 1 := by
    ext row col
    have hcol : (fun i ↦ U_inv i col) = ψ.symm (Pi.single col 1) := rfl
    have hmul : (U * U_inv) row col = (U *ᵥ (fun i ↦ U_inv i col)) row := rfl
    rw [hmul, hcol, hU_mulVec, ψ.apply_symm_apply]
    by_cases hrc : row = col
    · subst hrc; simp
    · simp [hrc]
  have hdet_mul : U.det * U_inv.det = 1 := by
    rw [← Matrix.det_mul, hU_inv, Matrix.det_one]
  exact ⟨U_left, U_right, e, hLU_left, hLU_right, he_apply,
    IsUnit.of_mul_eq_one U_inv.det hdet_mul⟩

/-! ### 4. Section 7 Slice Periodicity Proposition -/

private theorem botSubmatrix_eq_map_submatrix {r k m : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {L : Matrix (Fin k) (Fin (r + k)) ℤ}
    (hL : botSubmatrix M (univCard (r + k)) = L.map (Int.cast : ℤ → ℝ))
    (s : Set.powersetCard (Fin (r + k)) m) :
    botSubmatrix M s = (L.submatrix id (s.val.orderEmbOfFin s.prop)).map (Int.cast : ℤ → ℝ) := by
  ext row col
  have h0 := congrFun (congrFun hL row) (s.val.orderEmbOfFin s.prop col)
  simpa [botSubmatrix_apply, orderEmbOfFin_univ_apply] using h0

private theorem isUnit_det_mul_right_split {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} (hM : IsUnit M.det)
    {L : Matrix (Fin k) (Fin (r + k)) ℤ}
    (hL : botSubmatrix M (univCard (r + k)) = L.map (Int.cast : ℤ → ℝ))
    {U_left : Matrix (Fin (r + k)) (Fin k) ℤ} {U_right : Matrix (Fin (r + k)) (Fin r) ℤ}
    (hLU_left : L * U_left = 1) (hLU_right : L * U_right = 0)
    (hU : IsUnit (Matrix.of (fun row col ↦
      Fin.addCases (U_left row) (U_right row) (Fin.cast (add_comm r k) col) :
        Fin (r + k) → Fin (r + k) → ℤ)).det) :
    IsUnit (topSubmatrix M (univCard (r + k)) * U_right.map (Int.cast : ℤ → ℝ)).det := by
  let dVec : Fin (r + k) → ℝ := Fin.addCases (fun _ : Fin r ↦ (1 : ℝ)) (fun _ : Fin k ↦ (-1 : ℝ))
  let M_neg : Matrix (Fin (r + k)) (Fin (r + k)) ℝ := Matrix.diagonal dVec * M
  have hM_neg_det : M_neg.det = (-1 : ℝ) ^ k * M.det := by
    rw [Matrix.det_mul, Matrix.det_diagonal, ← finSumFinEquiv.prod_comp]
    simp [dVec, Fintype.prod_sum_type]
  have hM_neg_unit : IsUnit M_neg.det := by
    rw [hM_neg_det]
    exact (IsUnit.pow k (isUnit_one.neg)).mul hM
  let U : Matrix (Fin (r + k)) (Fin (r + k)) ℤ := Matrix.of (fun row col ↦
    Fin.addCases (U_left row) (U_right row) (Fin.cast (add_comm r k) col) :
      Fin (r + k) → Fin (r + k) → ℤ)
  have hUR_unit : IsUnit (U.map (Int.cast : ℤ → ℝ)).det := by
    rw [← Int.cast_det]
    exact hU.map (Int.castRingHom ℝ)
  let P : Matrix (Fin (r + k)) (Fin (r + k)) ℝ := M_neg * U.map (Int.cast : ℤ → ℝ)
  have hP_unit : IsUnit P.det := by
    rw [Matrix.det_mul]
    exact hM_neg_unit.mul hUR_unit
  let C : Matrix (Fin r) (Fin (r + k)) ℝ := topSubmatrix M (univCard (r + k))
  let A : Matrix (Fin r) (Fin k) ℝ := C * U_left.map (Int.cast : ℤ → ℝ)
  let B : Matrix (Fin r) (Fin r) ℝ := C * U_right.map (Int.cast : ℤ → ℝ)
  let eRow : Fin k ⊕ Fin r ≃ Fin (r + k) := (Equiv.sumComm (Fin k) (Fin r)).trans finSumFinEquiv
  let eCol : Fin k ⊕ Fin r ≃ Fin (r + k) := finSumFinEquiv.trans (finCongr (add_comm k r))
  have hM_neg_top : ∀ (row : Fin r) (col : Fin (r + k)),
      M_neg (Fin.castAdd k row) col = C row col := fun row col ↦ by
    simp [M_neg, dVec, C, Matrix.diagonal_mul, orderEmbOfFin_univ_apply]
  have hM_neg_bot : ∀ (row : Fin k) (col : Fin (r + k)),
      M_neg (Fin.natAdd r row) col = (L row col : ℝ) := fun row col ↦ by
    have h0 := congrFun (congrFun hL row) col
    have h0' : -M (Fin.natAdd r row) col = (L row col : ℝ) := by
      simpa [orderEmbOfFin_univ_apply] using h0
    simp [M_neg, dVec, Matrix.diagonal_mul, h0']
  have hP_blocks : P.submatrix eRow eCol = Matrix.fromBlocks 1 0 A B := by
    ext row col
    rcases row with row | row <;> rcases col with col | col
    · have h1 := congrFun (congrFun hLU_left row) col
      have hcast : Fin.cast (add_comm r k) (eCol (Sum.inl col)) = Fin.castAdd r col := by
        ext; simp [eCol]
      have hlhs : P.submatrix eRow eCol (Sum.inl row) (Sum.inl col) =
          (((L * U_left) row col : ℤ) : ℝ) := by
        simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, eRow,
          Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
          hM_neg_bot, U, Matrix.of_apply, hcast, Fin.addCases_left, ← Int.cast_mul, ← Int.cast_sum]
      rw [hlhs, h1, Matrix.fromBlocks_apply₁₁]
      by_cases h : row = col <;> simp [Matrix.one_apply, h]
    · have h0 := congrFun (congrFun hLU_right row) col
      have hcast : Fin.cast (add_comm r k) (eCol (Sum.inr col)) = Fin.natAdd k col := by
        ext; simp [eCol]
      have hlhs : P.submatrix eRow eCol (Sum.inl row) (Sum.inr col) =
          (((L * U_right) row col : ℤ) : ℝ) := by
        simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, eRow,
          Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inl, finSumFinEquiv_apply_right,
          hM_neg_bot, U, Matrix.of_apply, hcast, Fin.addCases_right, ← Int.cast_mul,
          ← Int.cast_sum]
      change P.submatrix eRow eCol (Sum.inl row) (Sum.inr col) =
        Matrix.fromBlocks 1 0 A B (Sum.inl row) (Sum.inr col)
      rw [hlhs, h0]
      simp
    · have hcast : Fin.cast (add_comm r k) (eCol (Sum.inl col)) = Fin.castAdd r col := by
        ext; simp [eCol]
      simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, eRow,
        Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
        hM_neg_top, Matrix.fromBlocks_apply₂₁, A, U, Matrix.of_apply, hcast, Fin.addCases_left]
    · have hcast : Fin.cast (add_comm r k) (eCol (Sum.inr col)) = Fin.natAdd k col := by
        ext; simp [eCol]
      simp only [P, Matrix.submatrix_apply, Matrix.mul_apply, Matrix.map_apply, eRow,
        Equiv.trans_apply, Equiv.sumComm_apply, Sum.swap_inr, finSumFinEquiv_apply_left,
        hM_neg_top, Matrix.fromBlocks_apply₂₂, B, U, Matrix.of_apply, hcast, Fin.addCases_right]
  have hB_det : (P.submatrix eRow eCol).det = B.det := by
    rw [hP_blocks, Matrix.det_fromBlocks_zero₁₂, Matrix.det_one, one_mul]
  let π : Equiv.Perm (Fin k ⊕ Fin r) := eCol.trans eRow.symm
  have hP_sub_det : (P.submatrix eRow eCol).det = (Equiv.Perm.sign π : ℝ) * P.det := by
    have heq : P.submatrix eRow eCol = ((P.submatrix eRow eRow).submatrix id π) := by
      ext row col
      simp [π]
    rw [heq, Matrix.det_permute', Matrix.det_submatrix_equiv_self]
  rw [hB_det] at hP_sub_det
  rw [hP_sub_det]
  exact ((Equiv.Perm.sign π).isUnit.map (Int.castRingHom ℝ)).mul hP_unit

private def SlicePeriodicCore {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (L : Matrix (Fin k) (Fin (r + k)) ℤ)
    (A : Matrix (Fin r) (Fin k) ℝ) (B : Matrix (Fin r) (Fin r) ℝ) : Prop :=
  IsUnit B.det ∧
    ∀ σ : Set.powersetCard (Fin (r + k)) r,
      let m :=
        ((L.submatrix id
          ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det).natAbs
      ∃ (y_vec : Fin m → Fin k → ℤ)
        (e : {z : Fin (r + k) → ℤ //
          botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
            halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)} ≃
          Fin m × (Fin r → ℤ)),
        (∀ z, sliceFirst (tile M w z.val σ) =
          (· + (A *ᵥ intVec (y_vec (e z).1) + B *ᵥ intVec (e z).2)) ''
            halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) ∧
        (∀ z : Fin (r + k) → ℤ,
          botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∉
            halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w) →
          sliceFirst (tile M w z σ) = ∅) ∧
        (∀ p : Fin r → ℝ,
          (∑' z : Fin (r + k) → ℤ, supportInd (sliceFirst (tile M w z σ)) p) =
            ∑ i : Fin m, ∑' u : Fin r → ℤ,
              supportInd ((· + (A *ᵥ intVec (y_vec i) + B *ᵥ intVec u)) ''
                halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) p)

private theorem slice_periodic_decomposition_core {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    {L : Matrix (Fin k) (Fin (r + k)) ℤ}
    (hL : botSubmatrix M (univCard (r + k)) = L.map (Int.cast : ℤ → ℝ))
    {U_left : Matrix (Fin (r + k)) (Fin k) ℤ} {U_right : Matrix (Fin (r + k)) (Fin r) ℤ}
    (e_split : ((Fin k → ℤ) × (Fin r → ℤ)) ≃ₗ[ℤ] (Fin (r + k) → ℤ))
    (hLU_left : L * U_left = 1) (hLU_right : L * U_right = 0)
    (he_apply : ∀ y u, e_split (y, u) = U_left *ᵥ y + U_right *ᵥ u)
    (hU : IsUnit (Matrix.of (fun row col ↦
      Fin.addCases (U_left row) (U_right row) (Fin.cast (add_comm r k) col) :
        Fin (r + k) → Fin (r + k) → ℤ)).det) :
    SlicePeriodicCore M w L
      (topSubmatrix M (univCard (r + k)) * U_left.map (Int.cast : ℤ → ℝ))
      (topSubmatrix M (univCard (r + k)) * U_right.map (Int.cast : ℤ → ℝ)) := by
  classical
  let A : Matrix (Fin r) (Fin k) ℝ :=
    topSubmatrix M (univCard (r + k)) * U_left.map (Int.cast : ℤ → ℝ)
  let B : Matrix (Fin r) (Fin r) ℝ :=
    topSubmatrix M (univCard (r + k)) * U_right.map (Int.cast : ℤ → ℝ)
  have hB : IsUnit B.det := isUnit_det_mul_right_split hM hL hLU_left hLU_right hU
  refine ⟨hB, fun σ ↦ ?_⟩
  let L_compl : Matrix (Fin k) (Fin k) ℤ :=
    L.submatrix id ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)
  have hbot_eq : botSubmatrix M (complFragment σ) = L_compl.map (Int.cast : ℤ → ℝ) :=
    botSubmatrix_eq_map_submatrix hL (complFragment σ)
  let S_y : Set (Fin k → ℤ) :=
    {y : Fin k → ℤ | intVec y ∈ halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)}
  have hfin_y : S_y.Finite := by
    rw [show S_y = {y : Fin k → ℤ |
        intVec y ∈ halfOpenParallelepiped (L_compl.map (Int.cast : ℤ → ℝ)) (wLast w)} by
      simp [S_y, hbot_eq]]
    exact finite_intVec_mem_halfOpenParallelepiped L_compl (wLast w)
  have hncard_y : S_y.ncard = L_compl.det.natAbs := by
    rw [show S_y = {y : Fin k → ℤ |
        intVec y ∈ halfOpenParallelepiped (L_compl.map (Int.cast : ℤ → ℝ)) (wLast w)} by
      simp [S_y, hbot_eq]]
    exact ncard_intVec_mem_halfOpenParallelepiped L_compl (wLast w)
      (hbot_eq ▸ hw.botSubmatrix (complFragment σ))
  have hcard_y : hfin_y.toFinset.card = L_compl.det.natAbs := by
    have h1 : S_y.ncard = hfin_y.toFinset.card := by
      rw [← Set.ncard_coe_finset hfin_y.toFinset, hfin_y.coe_toFinset]
    exact h1.symm.trans hncard_y
  let e_y : hfin_y.toFinset ≃ Fin L_compl.det.natAbs := Finset.equivFinOfCardEq hcard_y
  let e_Sy : S_y ≃ Fin L_compl.det.natAbs :=
    (Equiv.subtypeEquivRight fun y ↦ hfin_y.mem_toFinset.symm).trans e_y
  have hbot_split : ∀ y u,
      botSubmatrix M (univCard (r + k)) *ᵥ intVec (e_split (y, u)) = intVec y := fun y u ↦ by
    rw [he_apply, intVec_add, ← int_map_mulVec_intVec, ← int_map_mulVec_intVec, hL,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← int_map_mul, ← int_map_mul,
      hLU_left, hLU_right, int_map_one, int_map_zero, Matrix.one_mulVec, Matrix.zero_mulVec,
      add_zero]
  have htop_split : ∀ y u,
      topSubmatrix M (univCard (r + k)) *ᵥ intVec (e_split (y, u)) =
        A *ᵥ intVec y + B *ᵥ intVec u := fun y u ↦ by
    rw [he_apply, intVec_add, ← int_map_mulVec_intVec, ← int_map_mulVec_intVec,
      Matrix.mulVec_add, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  let P_z (z : Fin (r + k) → ℤ) : Prop :=
    botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
      halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)
  have hP_iff : ∀ z : Fin (r + k) → ℤ, P_z z ↔ (e_split.symm z).1 ∈ S_y := fun z ↦ by
    have hz : z = e_split ((e_split.symm z).1, (e_split.symm z).2) :=
      (e_split.apply_symm_apply z).symm
    conv_lhs => rw [hz]
    dsimp only [P_z, S_y]
    rw [hbot_split]
    rfl
  let e_sub : {z : Fin (r + k) → ℤ // P_z z} ≃ S_y × (Fin r → ℤ) :=
    { toFun := fun z ↦ (⟨(e_split.symm z.val).1, (hP_iff z.val).mp z.prop⟩, (e_split.symm z.val).2)
      invFun := fun yu ↦
        ⟨e_split (yu.1.val, yu.2), by
          rw [hP_iff, e_split.symm_apply_apply]
          exact yu.1.prop⟩
      left_inv := fun z ↦ Subtype.ext (e_split.apply_symm_apply z.val)
      right_inv := fun ⟨⟨y, hy⟩, u⟩ ↦ by simp }
  let e : {z : Fin (r + k) → ℤ // P_z z} ≃ Fin L_compl.det.natAbs × (Fin r → ℤ) :=
    e_sub.trans (e_Sy.prodCongr (Equiv.refl (Fin r → ℤ)))
  let y_vec : Fin L_compl.det.natAbs → Fin k → ℤ := fun i ↦ (e_Sy.symm i).val
  have he_spec : ∀ z : {z : Fin (r + k) → ℤ // P_z z},
      z.val = e_split (y_vec (e z).1, (e z).2) := fun z ↦ by
    change z.val = e_split ((e_Sy.symm (e_Sy (e_sub z).1)).val, (e_sub z).2)
    rw [e_Sy.symm_apply_apply]
    exact (e_split.apply_symm_apply z.val).symm
  have h1 : ∀ z : {z : Fin (r + k) → ℤ // P_z z},
      sliceFirst (tile M w z.val σ) =
        (· + (A *ᵥ intVec (y_vec (e z).1) + B *ᵥ intVec (e z).2)) ''
          halfOpenParallelepiped (topSubmatrix M σ) (wFirst w) := fun z ↦ by
    rw [sliceFirst_tile_eq_of_mem hr hk hw z.prop]
    conv_lhs => rw [he_spec z, htop_split]
  have h2 : ∀ z : Fin (r + k) → ℤ, ¬ P_z z → sliceFirst (tile M w z σ) = ∅ := fun z hz ↦
    sliceFirst_tile_eq_of_notMem hr hk hw hz
  refine ⟨y_vec, e, h1, h2, fun p ↦ ?_⟩
  let g : Fin L_compl.det.natAbs → (Fin r → ℤ) → ℤ := fun i u ↦
    supportInd ((· + (A *ᵥ intVec (y_vec i) + B *ᵥ intVec u)) ''
      halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) p
  have hfin_u : ∀ i : Fin L_compl.det.natAbs, {u : Fin r → ℤ | g i u ≠ 0}.Finite := fun i ↦ by
    have hfin_B := finite_intVec_translates_inter_of_isBounded hB
      (isBounded_halfOpenParallelepiped (topSubmatrix M σ) (wFirst w))
      (Bornology.isBounded_singleton (x := p - A *ᵥ intVec (y_vec i)))
    refine hfin_B.subset fun u hu ↦ ?_
    have hp_mem : p ∈ (· + (A *ᵥ intVec (y_vec i) + B *ᵥ intVec u)) ''
        halfOpenParallelepiped (topSubmatrix M σ) (wFirst w) := by
      by_contra hnot
      exact hu (supportInd_of_notMem hnot)
    obtain ⟨q, hq, hqp⟩ := hp_mem
    refine ⟨p - A *ᵥ intVec (y_vec i), ⟨⟨q, hq, ?_⟩, Set.mem_singleton _⟩⟩
    dsimp only at hqp ⊢
    calc q + B *ᵥ intVec u
        = (q + (A *ᵥ intVec (y_vec i) + B *ᵥ intVec u)) - A *ᵥ intVec (y_vec i) := by abel
      _ = p - A *ᵥ intVec (y_vec i) := by rw [hqp]
  have hfin_iu : {iu : Fin L_compl.det.natAbs × (Fin r → ℤ) | g iu.1 iu.2 ≠ 0}.Finite := by
    have hsub : {iu : Fin L_compl.det.natAbs × (Fin r → ℤ) | g iu.1 iu.2 ≠ 0} =
        ⋃ i : Fin L_compl.det.natAbs, (fun u ↦ (i, u)) '' {u : Fin r → ℤ | g i u ≠ 0} := by
      ext ⟨i, u⟩
      simp
    rw [hsub]
    exact Set.finite_iUnion fun i ↦ (hfin_u i).image _
  have hsumm : Summable (Function.uncurry g) :=
    summable_of_ne_finset_zero (s := hfin_iu.toFinset) fun iu hnot ↦ by
      by_contra hne0
      exact hnot (hfin_iu.mem_toFinset.mpr hne0)
  have hsub_tsum :
      (∑' z : Fin (r + k) → ℤ, supportInd (sliceFirst (tile M w z σ)) p) =
        ∑' z : {z : Fin (r + k) → ℤ // P_z z}, supportInd (sliceFirst (tile M w z.val σ)) p := by
    refine (tsum_subtype_eq_of_support_subset (s := {z : Fin (r + k) → ℤ | P_z z}) ?_).symm
    intro z hz
    by_contra hnot
    apply hz
    dsimp only
    rw [h2 z hnot]
    simp
  rw [hsub_tsum]
  have hcongr : (∑' z : {z : Fin (r + k) → ℤ // P_z z},
        supportInd (sliceFirst (tile M w z.val σ)) p) =
      ∑' z : {z : Fin (r + k) → ℤ // P_z z}, Function.uncurry g (e z) := by
    refine tsum_congr fun z ↦ ?_
    dsimp only [Function.uncurry, g]
    rw [h1 z]
  have hsumm_row : ∀ i : Fin L_compl.det.natAbs, Summable fun u : Fin r → ℤ ↦
      Function.uncurry g (i, u) := fun i ↦
    summable_of_ne_finset_zero (s := (hfin_u i).toFinset) fun u hnot ↦ by
      by_contra hne0
      exact hnot ((hfin_u i).mem_toFinset.mpr hne0)
  rw [hcongr, Equiv.tsum_eq e (Function.uncurry g), hsumm.tsum_prod' hsumm_row, tsum_fintype]
  rfl

/-- **Slice periodicity decomposition (real-shift form)**: for an invertible `(r + k) × (r + k)`
real matrix `M` whose negated bottom `k` rows equal an integer matrix `L` of maximal-minor GCD
`1`, there exists an invertible `r × r` period matrix `B` such that for each $\sigma \in
\binom{[r+k]}{r}$, the nonempty $r$-dimensional slices of $\mathcal{T}(\mathbf{z}, \sigma)$
partition into $|\det(\overline{C}_{\widehat{\sigma}}(M))|$ periodic lattice families of
translates of $\Pi(C_\sigma(M))$. -/
theorem exists_slice_periodic_decomposition {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (L : Matrix (Fin k) (Fin (r + k)) ℤ)
    (hL : botSubmatrix M (univCard (r + k)) = L.map (Int.cast : ℤ → ℝ))
    (hgcd : L.minorGcd = 1) :
    ∃ B : Matrix (Fin r) (Fin r) ℝ,
      IsUnit B.det ∧
      ∀ σ : Set.powersetCard (Fin (r + k)) r,
        let m :=
          ((L.submatrix id
            ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det).natAbs
        ∃ (x : Fin m → Fin r → ℝ)
          (e : {z : Fin (r + k) → ℤ //
            botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
              halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)} ≃
            Fin m × (Fin r → ℤ)),
          (∀ z, sliceFirst (tile M w z.val σ) =
            (· + (x (e z).1 + B *ᵥ intVec (e z).2)) ''
              halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) ∧
          (∀ z : Fin (r + k) → ℤ,
            botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∉
              halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w) →
            sliceFirst (tile M w z σ) = ∅) ∧
          (∀ p : Fin r → ℝ,
            (∑' z : Fin (r + k) → ℤ, supportInd (sliceFirst (tile M w z σ)) p) =
              ∑ i : Fin m, ∑' u : Fin r → ℤ,
                supportInd ((· + (x i + B *ᵥ intVec u)) ''
                  halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) p) := by
  obtain ⟨U_left, U_right, e_split, hLU_left, hLU_right, he_apply, hU⟩ :=
    exists_unimodular_split_of_minorGcd_eq_one hgcd
  obtain ⟨hB, hcore⟩ := slice_periodic_decomposition_core hr hk hM hw hL e_split
    hLU_left hLU_right he_apply hU
  refine ⟨topSubmatrix M (univCard (r + k)) * U_right.map (Int.cast : ℤ → ℝ), hB, fun σ ↦ ?_⟩
  obtain ⟨y_vec, e, h1, h2, h3⟩ := hcore σ
  exact ⟨fun i ↦ (topSubmatrix M (univCard (r + k)) * U_left.map (Int.cast : ℤ → ℝ)) *ᵥ
    intVec (y_vec i), e, h1, h2, h3⟩

/-- **Slice periodicity decomposition (integer-shift form)**: when in addition the top `r` rows
$C_{[r+k]}(M)$ equal an integer matrix `C_int`, both the invertible period matrix `B` and the
coset shift vectors `x i` are integer-valued. -/
theorem exists_slice_periodic_decomposition_int {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (C_int : Matrix (Fin r) (Fin (r + k)) ℤ)
    (hC : topSubmatrix M (univCard (r + k)) = C_int.map (Int.cast : ℤ → ℝ))
    (L : Matrix (Fin k) (Fin (r + k)) ℤ)
    (hL : botSubmatrix M (univCard (r + k)) = L.map (Int.cast : ℤ → ℝ))
    (hgcd : L.minorGcd = 1) :
    ∃ B : Matrix (Fin r) (Fin r) ℤ,
      IsUnit (B.map (Int.cast : ℤ → ℝ)).det ∧
      ∀ σ : Set.powersetCard (Fin (r + k)) r,
        let m :=
          ((L.submatrix id
            ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop)).det).natAbs
        ∃ (x : Fin m → Fin r → ℤ)
          (e : {z : Fin (r + k) → ℤ //
            botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∈
              halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w)} ≃
            Fin m × (Fin r → ℤ)),
          (∀ z, sliceFirst (tile M w z.val σ) =
            (· + (intVec (x (e z).1) + (B.map (Int.cast : ℤ → ℝ)) *ᵥ intVec (e z).2)) ''
              halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) ∧
          (∀ z : Fin (r + k) → ℤ,
            botSubmatrix M (univCard (r + k)) *ᵥ intVec z ∉
              halfOpenParallelepiped (botSubmatrix M (complFragment σ)) (wLast w) →
            sliceFirst (tile M w z σ) = ∅) ∧
          (∀ p : Fin r → ℝ,
            (∑' z : Fin (r + k) → ℤ, supportInd (sliceFirst (tile M w z σ)) p) =
              ∑ i : Fin m, ∑' u : Fin r → ℤ,
                supportInd ((· + (intVec (x i) +
                  (B.map (Int.cast : ℤ → ℝ)) *ᵥ intVec u)) ''
                  halfOpenParallelepiped (topSubmatrix M σ) (wFirst w)) p) := by
  obtain ⟨U_left, U_right, e_split, hLU_left, hLU_right, he_apply, hU⟩ :=
    exists_unimodular_split_of_minorGcd_eq_one hgcd
  obtain ⟨hB, hcore⟩ := slice_periodic_decomposition_core hr hk hM hw hL e_split
    hLU_left hLU_right he_apply hU
  let A_int : Matrix (Fin r) (Fin k) ℤ := C_int * U_left
  let B_int : Matrix (Fin r) (Fin r) ℤ := C_int * U_right
  have hA_cast : A_int.map (Int.cast : ℤ → ℝ) =
      topSubmatrix M (univCard (r + k)) * U_left.map (Int.cast : ℤ → ℝ) := by
    rw [hC, ← int_map_mul]
  have hB_cast : B_int.map (Int.cast : ℤ → ℝ) =
      topSubmatrix M (univCard (r + k)) * U_right.map (Int.cast : ℤ → ℝ) := by
    rw [hC, ← int_map_mul]
  refine ⟨B_int, hB_cast ▸ hB, fun σ ↦ ?_⟩
  obtain ⟨y_vec, e, h1, h2, h3⟩ := hcore σ
  let x_int : Fin _ → Fin r → ℤ := fun i ↦ A_int *ᵥ y_vec i
  have hx_cast : ∀ i, intVec (x_int i) =
      (topSubmatrix M (univCard (r + k)) * U_left.map (Int.cast : ℤ → ℝ)) *ᵥ
        intVec (y_vec i) := fun i ↦ by
    rw [← hA_cast, int_map_mulVec_intVec]
  refine ⟨x_int, e, fun z ↦ ?_, h2, fun p ↦ ?_⟩
  · rw [hx_cast, hB_cast]
    exact h1 z
  · simp_rw [hx_cast, hB_cast]
    exact h3 p

end Papers.arxiv_2307_07900
