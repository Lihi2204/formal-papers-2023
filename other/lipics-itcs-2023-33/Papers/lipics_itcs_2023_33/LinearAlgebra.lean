module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arkadev Chattopadhyay, Nikhil S. Mande,
   Swagato Sanyal, and Suhail Sherif, "Lifting to Parity Decision Trees via Stifling",
   lipics-itcs-2023-33, DOI: https://doi.org/10.4230/LIPIcs.ITCS.2023.33. Original paper copyright
   (c) the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import CslibFrontier.Foundations.Data.BitString.ZModSpace
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
import CslibFrontier.Foundations.Data.BitString.ZModTwo
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.LinearIndependent.Lemmas

/-!
# Linear-Algebraic Subroutines for Stifling Simulation

This module supplies the `𝔽₂` linear-algebraic subroutines used in "Lifting to Parity Decision
Trees via Stifling" (`lipics-itcs-2023-33`, DOI: `10.4230/LIPIcs.ITCS.2023.33`):

* `Papers.lipics_itcs_2023_33.findVars`: selecting `ℓ` coordinates from `κ` that preserve
  linear independence of `ℓ` vectors (`Definition 13`).
* `Papers.lipics_itcs_2023_33.solveLinearSystem`: solving an `r × r` full-rank linear system
  over `Bool` (`Claim 17`).
* `Papers.lipics_itcs_2023_33.affineSubspace_eq_parity_constraints`: representing any affine
  subspace of `ι → Bool` as a finite list of parity constraints (`Section 2.6`).
-/

public section

namespace Papers.lipics_itcs_2023_33

open Cslib.BitString Finset Module

/-! ### Span and Linear Independence Transfer -/

/-- A vector `w : S → Bool` lies in the `ZMod 2`-span of `v : Fin r → (S → Bool)` if and only
if it is a `Bool`-linear combination of the `v i`. -/
theorem mem_span_zmod_iff_exists_bool {S : Type*} {r : ℕ}
    (v : Fin r → (S → Bool)) (w : S → Bool) :
    toZModSpace S w ∈
        Submodule.span (ZMod 2) (Set.range fun i => toZModSpace S (v i)) ↔
      ∃ c : Fin r → Bool, w = ∑ i, c i • v i := by
  rw [Submodule.mem_span_range_iff_exists_fun]
  constructor
  · rintro ⟨cZ, hcZ⟩
    refine ⟨fun i => bitEquiv (cZ i), (toZModSpace S).injective ?_⟩
    rw [map_sum]
    conv_rhs =>
      arg 2
      ext i
      rw [(toZModSpace S).map_smulₛₗ]
      simp only [RingEquiv.toRingHom_eq_coe, RingHom.coe_coe, bitEquiv.symm_apply_apply]
    exact hcZ.symm
  · rintro ⟨c, rfl⟩
    refine ⟨fun i => bitEquiv.symm (c i), ?_⟩
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [(toZModSpace S).map_smulₛₗ]
    rfl

/-- Appending a vector outside the span preserves `ZMod 2`-linear independence. -/
theorem linearIndependent_snoc_of_notMem_span {S : Type*} {r : ℕ}
    {v : Fin r → (S → ZMod 2)} (hv : LinearIndependent (ZMod 2) v)
    {w : S → ZMod 2} (hw : w ∉ Submodule.span (ZMod 2) (Set.range v)) :
    LinearIndependent (ZMod 2) (Fin.snoc v w) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_castSucc] at hc
  simp only [Fin.snoc_castSucc, Fin.snoc_last] at hc
  have hc_last : c (Fin.last r) = 0 := by
    by_contra hne
    have hmem : w ∈ Submodule.span (ZMod 2) (Set.range v) := by
      have hsol : w = ∑ j : Fin r, (-(c (Fin.last r))⁻¹ * c j.castSucc) • v j := by
        have h1 : c (Fin.last r) • w = -(∑ j : Fin r, c j.castSucc • v j) :=
          eq_neg_of_add_eq_zero_right hc
        calc w = (c (Fin.last r))⁻¹ • (c (Fin.last r) • w) := by
                rw [smul_smul, inv_mul_cancel₀ hne, one_smul]
          _ = (c (Fin.last r))⁻¹ • (-(∑ j : Fin r, c j.castSucc • v j)) := by rw [h1]
          _ = ∑ j : Fin r, (-(c (Fin.last r))⁻¹ * c j.castSucc) • v j := by
                rw [smul_neg, Finset.smul_sum, ← Finset.sum_neg_distrib]
                refine Finset.sum_congr rfl fun j _ => ?_
                rw [smul_smul, neg_mul, neg_smul]
      rw [hsol]
      exact Submodule.sum_smul_mem _ _ fun j _ => Submodule.subset_span ⟨j, rfl⟩
    exact hw hmem
  rw [hc_last, zero_smul, add_zero] at hc
  have hcast : ∀ j : Fin r, c j.castSucc = 0 := Fintype.linearIndependent_iff.mp hv _ hc
  refine Fin.lastCases ?_ hcast i
  exact hc_last

/-! ### `FINDVARS` (`Definition 13`) -/

/-- Existence of a subset `S` of `r` coordinates on which `r` linearly independent vectors remain
linearly independent (`Definition 13`). -/
theorem exists_findVars {κ : Type*} [Finite κ] {r : ℕ}
    {v : Fin r → (κ → Bool)}
    (hv : LinearIndependent (ZMod 2) (fun i => toZModSpace κ (v i))) :
    ∃ S : Finset κ, S.card = r ∧
      LinearIndependent (ZMod 2) (fun i (j : S) => toZModSpace κ (v i) j.1) := by
  have := Fintype.ofFinite κ
  classical
  let cols : κ → (Fin r → ZMod 2) := fun j i => toZModSpace κ (v i) j
  let W : Submodule (ZMod 2) (Fin r → ZMod 2) := Submodule.span (ZMod 2) (Set.range cols)
  have hW_top : W = ⊤ := by
    by_contra hne
    have hlt : finrank (ZMod 2) W < r := by
      have := Submodule.finrank_lt hne
      rwa [Module.finrank_fin_fun] at this
    have hsum := finrank_orthogonal_add_finrank W
    rw [Fintype.card_fin] at hsum
    have hpos : 0 < finrank (ZMod 2) (orthogonal W) := by omega
    have : Nontrivial (orthogonal W) := Module.nontrivial_of_finrank_pos hpos
    obtain ⟨c, hc⟩ := exists_ne (0 : orthogonal W)
    have hlin : ∑ i : Fin r, c.1 i • toZModSpace κ (v i) = 0 := by
      ext j
      rw [Finset.sum_apply]
      have hj : cols j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have hdot : c.1 ⬝ᵥ cols j = 0 := by
        rw [dotProduct_comm]
        exact (mem_orthogonal.mp c.2) (cols j) hj
      simpa [cols, dotProduct, smul_eq_mul] using hdot
    have hc0 : c.1 = 0 := funext (Fintype.linearIndependent_iff.mp hv c.1 hlin)
    exact hc (Subtype.ext hc0)
  obtain ⟨t, ht_sub, ht_span, ht_li⟩ := exists_linearIndependent (ZMod 2) (Set.range cols)
  rw [show Submodule.span (ZMod 2) (Set.range cols) = W from rfl, hW_top] at ht_span
  have ht_fin : Set.Finite t := (Set.finite_range cols).subset ht_sub
  let tFin : Finset (Fin r → ZMod 2) := ht_fin.toFinset
  have pick : ∀ u : tFin, ∃ j : κ, cols j = u.1 := fun u =>
    ht_sub (ht_fin.mem_toFinset.mp u.2)
  let f : tFin → κ := fun u => (pick u).choose
  have hf : ∀ u : tFin, cols (f u) = u.1 := fun u => (pick u).choose_spec
  let S : Finset κ := Finset.univ.image f
  have hS_span : Submodule.span (ZMod 2) (Set.range (cols ∘ Subtype.val : S → Fin r → ZMod 2)) =
      ⊤ := by
    rw [← ht_span]
    refine le_antisymm ?_ ?_
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      obtain ⟨u, _, hu⟩ := Finset.mem_image.mp j.2
      exact Submodule.subset_span (by
        change cols j.1 ∈ t
        rw [← hu, hf u]
        exact ht_fin.mem_toFinset.mp u.2)
    · rw [Submodule.span_le]
      intro u hu
      have hu' : u ∈ tFin := ht_fin.mem_toFinset.mpr hu
      have hmemS : f ⟨u, hu'⟩ ∈ S := Finset.mem_image_of_mem f (Finset.mem_univ _)
      exact Submodule.subset_span ⟨⟨f ⟨u, hu'⟩, hmemS⟩, hf ⟨u, hu'⟩⟩
  have hS_li : LinearIndependent (ZMod 2) (cols ∘ Subtype.val : S → Fin r → ZMod 2) := by
    let g : S → t := fun j =>
      ⟨cols j.1, by
        obtain ⟨u, _, hu⟩ := Finset.mem_image.mp j.2
        rw [← hu, hf u]
        exact ht_fin.mem_toFinset.mp u.2⟩
    have hg_inj : Function.Injective g := fun j₁ j₂ h => by
      obtain ⟨u₁, _, hu₁⟩ := Finset.mem_image.mp j₁.2
      obtain ⟨u₂, _, hu₂⟩ := Finset.mem_image.mp j₂.2
      have hcol : cols j₁.1 = cols j₂.1 := congrArg Subtype.val h
      rw [← hu₁, ← hu₂, hf u₁, hf u₂] at hcol
      exact Subtype.ext (by rw [← hu₁, ← hu₂, Subtype.ext hcol])
    exact ht_li.comp g hg_inj
  let b := Basis.mk hS_li (le_of_eq hS_span.symm)
  have hcard : S.card = r := by
    rw [← Fintype.card_coe S, ← Module.finrank_eq_card_basis b,
      Module.finrank_fin_fun]
  refine ⟨S, hcard, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  have hcol : ∀ j : S, c ⬝ᵥ cols j.1 = 0 := fun j => by
    have hj := congrFun hc j
    rw [Finset.sum_apply] at hj
    simpa [cols, dotProduct, smul_eq_mul] using hj
  have hmem : Pi.single i (1 : ZMod 2) ∈
      Submodule.span (ZMod 2) (Set.range (cols ∘ Subtype.val : S → Fin r → ZMod 2)) := by
    rw [hS_span]
    trivial
  rw [Submodule.mem_span_range_iff_exists_fun] at hmem
  obtain ⟨d, hd⟩ := hmem
  have hdot : c ⬝ᵥ Pi.single i (1 : ZMod 2) = 0 := by
    rw [← hd, dotProduct_sum]
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [dotProduct_smul]
    change d j • (c ⬝ᵥ cols j.1) = 0
    rw [hcol j, smul_zero]
  simpa using hdot

/-- Canonical `FINDVARS` function (`Definition 13`) selecting `r` coordinates that preserve
linear independence. -/
noncomputable def findVars {κ : Type*} [Finite κ] {r : ℕ}
    {v : Fin r → (κ → Bool)}
    (hv : LinearIndependent (ZMod 2) (fun i => toZModSpace κ (v i))) : Finset κ :=
  Classical.choose (exists_findVars hv)

/-- The set returned by `findVars` has cardinality `r`. -/
theorem card_findVars {κ : Type*} [Finite κ] {r : ℕ}
    {v : Fin r → (κ → Bool)}
    (hv : LinearIndependent (ZMod 2) (fun i => toZModSpace κ (v i))) :
    (findVars hv).card = r :=
  (Classical.choose_spec (exists_findVars hv)).1

/-- Restricting to `findVars hv` preserves linear independence. -/
theorem linearIndependent_findVars {κ : Type*} [Finite κ] {r : ℕ}
    {v : Fin r → (κ → Bool)}
    (hv : LinearIndependent (ZMod 2) (fun i => toZModSpace κ (v i))) :
    LinearIndependent (ZMod 2)
      (fun i (j : findVars hv) => toZModSpace κ (v i) j.1) :=
  (Classical.choose_spec (exists_findVars hv)).2

/-! ### Solving Full-Rank Linear Systems (`Claim 17`) -/

/-- An `r × r` system over `𝔽₂` with linearly independent rows has a solution for every right-hand
side. -/
theorem solveLinearSystem {κ : Type*} {S : Finset κ} {r : ℕ}
    (v : Fin r → (κ → Bool))
    (hv : LinearIndependent (ZMod 2) (fun i (j : S) => toZModSpace κ (v i) j.1))
    (target : Fin r → Bool) :
    ∃ u : S → Bool, ∀ i : Fin r, (∑ j : S, v i j.1 * u j) = target i := by
  classical
  let M : Matrix (Fin r) S (ZMod 2) := Matrix.of fun i j => toZModSpace κ (v i) j.1
  have horth : orthogonal (LinearMap.range M.mulVecLin) = ⊥ := by
    rw [eq_bot_iff]
    intro c hc
    rw [Submodule.mem_bot]
    have hc_rows : ∀ j : S, ∑ i : Fin r, c i * M i j = 0 := fun j => by
      have hj := (mem_orthogonal.mp hc) (M.mulVec (Pi.single j 1)) ⟨Pi.single j 1, rfl⟩
      have hmv : M.mulVec (Pi.single j 1) = fun i => M i j := by
        ext i
        rw [Matrix.mulVec, dotProduct, Finset.sum_eq_single j]
        · simp
        · intro k _ hk
          simp [hk]
        · simp
      rw [hmv] at hj
      simpa [dotProduct, mul_comm] using hj
    have hsum : ∑ i : Fin r, c i • (fun j : S => toZModSpace κ (v i) j.1) = 0 := by
      ext j
      rw [Finset.sum_apply]
      simpa [M, smul_eq_mul] using hc_rows j
    exact funext (Fintype.linearIndependent_iff.mp hv c hsum)
  have hrank : finrank (ZMod 2) (LinearMap.range M.mulVecLin) = r := by
    have hsum := finrank_orthogonal_add_finrank (LinearMap.range M.mulVecLin)
    rw [horth, finrank_bot, zero_add, Fintype.card_fin] at hsum
    exact hsum
  have htop : LinearMap.range M.mulVecLin = ⊤ :=
    Submodule.eq_top_of_finrank_eq (by rw [hrank, Module.finrank_fin_fun])
  have hmem : toZModSpace (Fin r) target ∈ LinearMap.range M.mulVecLin := by
    rw [htop]
    trivial
  obtain ⟨uZ, huZ⟩ := hmem
  refine ⟨fun j => bitEquiv (uZ j), fun i => ?_⟩
  apply bitEquiv.symm.injective
  have hi := congrFun huZ i
  simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, M, Matrix.of_apply,
    toZModSpace_apply] at hi
  rw [map_sum]
  simpa [map_mul] using hi

/-! ### Affine Subspaces as Parity Constraints (`Section 2.6`) -/

/-- Every affine subspace `A` of `ι → Bool` is the solution set of a list of at most
`Fintype.card ι + 1` parity constraints `⟨P, x⟩ = b`. -/
theorem affineSubspace_eq_parity_constraints {ι : Type*} [Fintype ι]
    (A : AffineSubspace Bool (ι → Bool)) :
    ∃ L : List ((ι → Bool) × Bool), L.length ≤ Fintype.card ι + 1 ∧
      ∀ x : ι → Bool, x ∈ A ↔ ∀ p ∈ L, p.1 ⬝ᵥ x = p.2 := by
  classical
  by_cases hne : (A : Set (ι → Bool)).Nonempty
  · obtain ⟨p₀, hp₀⟩ := hne
    let W := submoduleZModIso ι (orthogonal A.direction)
    let b := Module.finBasis (ZMod 2) W
    let L : List ((ι → Bool) × Bool) := List.ofFn fun i : Fin (finrank (ZMod 2) W) =>
      let w : ι → Bool := (toZModSpace ι).symm (b i).1
      (w, w ⬝ᵥ p₀)
    have hlen : L.length ≤ Fintype.card ι + 1 := by
      have hle : finrank (ZMod 2) W ≤ finrank (ZMod 2) (ι → ZMod 2) := Submodule.finrank_le W
      rw [Module.finrank_fintype_fun_eq_card] at hle
      simpa [L] using hle.trans (Nat.le_succ _)
    refine ⟨L, hlen, fun x => ?_⟩
    have hdir : x ∈ A ↔ x - p₀ ∈ A.direction := by
      refine ⟨fun hx => ?_, fun hx => ?_⟩
      · simpa only [vsub_eq_sub] using AffineSubspace.vsub_mem_direction hx hp₀
      · simpa only [vadd_eq_add, sub_add_cancel] using
          AffineSubspace.vadd_mem_of_mem_direction hx hp₀
    have horth : x - p₀ ∈ A.direction ↔
        ∀ w ∈ orthogonal A.direction, w ⬝ᵥ (x - p₀) = false := by
      conv_lhs => rw [← orthogonal_orthogonal_bool A.direction]
      rw [mem_orthogonal]
      refine ⟨fun h w hw => ?_, fun h w hw => ?_⟩
      · simpa only [Bool.zero_eq_false] using h w hw
      · simpa only [Bool.zero_eq_false] using h w hw
    rw [hdir, horth]
    constructor
    · intro hx p hp
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hp
      have hw : (toZModSpace ι).symm (b i).1 ∈ orthogonal A.direction :=
        mem_submoduleZModIso.mp (b i).2
      have h0 := hx _ hw
      rw [dotProduct_sub] at h0
      have hsub : ∀ a c : Bool, a - c = false → a = c := by decide
      exact hsub _ _ h0
    · intro hx w hw
      have hwZ : toZModSpace ι w ∈ W := toZModSpace_mem_submoduleZModIso.mpr hw
      have hrepr : toZModSpace ι w = ∑ i, b.repr ⟨toZModSpace ι w, hwZ⟩ i • (b i).1 := by
        simpa only [Submodule.coe_sum, Submodule.coe_smul_of_tower] using
          congrArg Subtype.val (b.sum_repr ⟨toZModSpace ι w, hwZ⟩).symm
      have hw_eq : w = ∑ i, bitEquiv (b.repr ⟨toZModSpace ι w, hwZ⟩ i) •
          (toZModSpace ι).symm (b i).1 := by
        apply (toZModSpace ι).injective
        conv_lhs => rw [hrepr]
        rw [map_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [(toZModSpace ι).map_smulₛₗ]
        exact congrArg₂ (· • ·) (bitEquiv.symm_apply_apply _).symm
          ((toZModSpace ι).apply_symm_apply (b i).1).symm
      rw [hw_eq, sum_dotProduct]
      refine Finset.sum_eq_zero fun i _ => ?_
      have hi := hx _ (List.mem_ofFn.mpr ⟨i, rfl⟩)
      dsimp only at hi
      rw [smul_dotProduct, dotProduct_sub, hi, sub_self, smul_zero]
  · refine ⟨[(0, true)], by simp, fun x => ?_⟩
    constructor
    · intro hx
      exact absurd ⟨x, hx⟩ hne
    · intro h
      have h0 := h (0, true) (by simp)
      simp [dotProduct] at h0

end Papers.lipics_itcs_2023_33
