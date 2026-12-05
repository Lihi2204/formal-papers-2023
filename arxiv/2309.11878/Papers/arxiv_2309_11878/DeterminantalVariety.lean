module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rahim Zaare-Nahandi, "The image of the
   Veronese mapping is a determinantal variety; an elementary proof", arXiv:2309.11878 (v2),
   https://arxiv.org/abs/2309.11878v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.RingTheory.MvPolynomial.DeterminantalIdeal
public import Papers.arxiv_2309_11878.CatalecticantMatrix
public import TauCeti.LinearAlgebra.Projectivization.AffineChart
public import TauCeti.LinearAlgebra.Projectivization.Basic

/-!
# Determinantal Ideal of $2$-Minors and Bijective Inverse on $W = \mathbb{V}(I_2(M))$

This module defines the $2$-minors of the catalecticant coordinate matrix $M$, the determinantal
ideal $I_2(M)$, and the projective determinantal locus
$W = \mathbb{V}(I_2(M)) \subset \mathbb{P}^N$,
and formalizes the three steps of the main theorem of `arXiv:2309.11878v2`:

1. **Step 1 (`iUnion_veroneseChartOpen_eq`)**: The standard open subsets
   $W_i = W \cap \{z_{d e_i} \ne 0\}$ for $i = 0, \dots, n$ cover $W$, established by lexicographic
   induction along the rows of $M$.
2. **Step 2 (`veroneseLocalInverseProj_eq_on_inter`, `veroneseInverseMap`)**: The column
   projections $\varphi_i : W_i \to \mathbb{P}^n$ given by the column of $M$ containing $z_{d e_i}$
   agree on overlaps $W_i \cap W_j$ and patch to a global map $\varphi : W \to \mathbb{P}^n$.
3. **Step 3 (`veroneseInverseMap_comp_veroneseMap`, `veroneseMap_comp_veroneseInverseMap`,
   `range_veroneseMap_eq_veroneseDeterminantalVariety`)**: The maps $\nu_d : \mathbb{P}^n \to W$
   and $\varphi : W \to \mathbb{P}^n$ are mutually inverse, hence $W = \mathrm{Im}(\nu_d)$.

## Main declarations

- `veroneseTwoMinor`, `veroneseDeterminantalIdeal`,
  `veroneseDeterminantalIdeal_eq_map_determinantalIdeal`: $2$-minors of $M$ and the ideal $I_2(M)$.
- `veroneseDeterminantalVariety`, `mk_mem_veroneseDeterminantalVariety_iff`,
  `mem_veroneseDeterminantalVariety_iff_forall_mem_ideal`,
  `range_veroneseMap_subset_veroneseDeterminantalVariety`: the projective variety
  $W = \mathbb{V}(I_2(M))$ and inclusion $\mathrm{Im}(\nu_d) \subseteq W$.
- `veroneseChartOpen`, `eq_zero_of_twoMinors_zero_of_purePower_eq_zero`,
  `iUnion_veroneseChartOpen_eq`: Step 1 open cover $W = \bigcup_{i=0}^n W_i$.
- `veroneseColLinearMap`, `veroneseLocalInverseProj`, `veroneseLocalInverseProj_eq_on_inter`,
  `veroneseInverseMap`, `veroneseInverseMap_eq_of_mem_veroneseChartOpen`: Step 2 local maps and
  patched inverse $\varphi$.
- `veroneseInverseMap_comp_veroneseMap`, `prod_col_pow_eq_purePower_mul`,
  `veroneseMap_comp_veroneseInverseMap`, `range_veroneseMap_eq_veroneseDeterminantalVariety`,
  `bijOn_veroneseMap`: Step 3 two-sided invertibility and equality $W = \mathrm{Im}(\nu_d)$.

## Source correspondence

- `main.tex` (`arXiv:2309.11878v2`), Section 2, Theorem
  (`W = Im(\nu_d)`) and Steps 1–3.
-/

public section

open Finset MvPolynomial
open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2309_11878

/-! ### The ideal $I_2(M)$ of $2$-minors and the determinantal locus $W = \mathbb{V}(I_2(M))$ -/

section Ideal

variable (R : Type*) [CommRing R] (n d : ℕ) [NeZero d]

/-- The $2$-minor of the coordinate matrix $M$ selected by `row : Fin 2 → Fin (n + 1)` and
`col : Fin 2 → Fin (veroneseCatalecticantCols n d)`. -/
noncomputable def veroneseTwoMinor (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    MvPolynomial (Fin (veroneseAmbientDim n d)) R :=
  Matrix.det ((veroneseCoordMatrix R n d).submatrix row col)

/-- Unfolding equation for `veroneseTwoMinor`. -/
theorem veroneseTwoMinor_def (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    veroneseTwoMinor R n d row col =
      Matrix.det ((veroneseCoordMatrix R n d).submatrix row col) := by
  rfl

/-- Explicit binomial expansion of a $2$-minor of $M$. -/
theorem veroneseTwoMinor_eq (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    veroneseTwoMinor R n d row col =
      X (veroneseMatrixIndex n d (row 0) (col 0)) *
        X (veroneseMatrixIndex n d (row 1) (col 1)) -
      X (veroneseMatrixIndex n d (row 0) (col 1)) *
        X (veroneseMatrixIndex n d (row 1) (col 0)) := by
  simp [veroneseTwoMinor, Matrix.det_fin_two]

/-- Every $2$-minor of $M$ is homogeneous of degree $2$. -/
theorem isHomogeneous_veroneseTwoMinor (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    (veroneseTwoMinor R n d row col).IsHomogeneous 2 := by
  rw [veroneseTwoMinor_eq]
  exact ((isHomogeneous_X R _).mul (isHomogeneous_X R _)).sub
    ((isHomogeneous_X R _).mul (isHomogeneous_X R _))

/-- Evaluation of a $2$-minor of $M$ at a coordinate vector $z$. -/
@[simp]
theorem eval_veroneseTwoMinor (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d))
    (z : Fin (veroneseAmbientDim n d) → R) :
    eval z (veroneseTwoMinor R n d row col) =
      z (veroneseMatrixIndex n d (row 0) (col 0)) * z (veroneseMatrixIndex n d (row 1) (col 1)) -
        z (veroneseMatrixIndex n d (row 0) (col 1)) *
          z (veroneseMatrixIndex n d (row 1) (col 0)) := by
  simp [veroneseTwoMinor_eq]

/-- Each $2$-minor of $M$ is the specialization of the generic matrix minor
`Matrix.mvPolynomialMinor` at `veroneseCoordMatrix R n d`. -/
theorem veroneseTwoMinor_eq_aeval_mvPolynomialMinor (row : Fin 2 → Fin (n + 1))
    (col : Fin 2 → Fin (veroneseCatalecticantCols n d)) :
    veroneseTwoMinor R n d row col =
      aeval (fun ij : Fin (n + 1) × Fin (veroneseCatalecticantCols n d) ↦
        veroneseCoordMatrix R n d ij.1 ij.2) (Matrix.mvPolynomialMinor R row col) := by
  rw [veroneseTwoMinor, Matrix.aeval_mvPolynomialMinor]

/-- The ideal $I_2(M)$ generated by all $2$-minors of the matrix $M$. -/
noncomputable def veroneseDeterminantalIdeal :
    Ideal (MvPolynomial (Fin (veroneseAmbientDim n d)) R) :=
  Ideal.span (Set.range fun p :
      (Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (veroneseCatalecticantCols n d)) ↦
    veroneseTwoMinor R n d p.1 p.2)

/-- Unfolding equation for `veroneseDeterminantalIdeal`. -/
theorem veroneseDeterminantalIdeal_def :
    veroneseDeterminantalIdeal R n d =
      Ideal.span (Set.range fun p :
          (Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (veroneseCatalecticantCols n d)) ↦
        veroneseTwoMinor R n d p.1 p.2) := by
  rfl

/-- `veroneseDeterminantalIdeal R n d` is the image of the generic $2$-minor determinantal ideal
`MvPolynomial.determinantalIdeal` under evaluation at `veroneseCoordMatrix R n d`. -/
theorem veroneseDeterminantalIdeal_eq_map_determinantalIdeal :
    veroneseDeterminantalIdeal R n d =
      Ideal.map (aeval (fun ij : Fin (n + 1) × Fin (veroneseCatalecticantCols n d) ↦
        veroneseCoordMatrix R n d ij.1 ij.2)).toRingHom
        (MvPolynomial.determinantalIdeal R (Fin (n + 1))
          (Fin (veroneseCatalecticantCols n d)) (Fin 2)) := by
  rw [veroneseDeterminantalIdeal, MvPolynomial.determinantalIdeal_eq_span_determinantalMinors,
    Ideal.map_span]
  congr 1
  ext f
  simp only [Set.mem_range, Prod.exists, Set.mem_image, MvPolynomial.mem_determinantalMinors,
    AlgHom.toRingHom_eq_coe, RingHom.coe_coe, veroneseTwoMinor_eq_aeval_mvPolynomialMinor]
  constructor
  · rintro ⟨row, col, rfl⟩
    exact ⟨Matrix.mvPolynomialMinor R row col, ⟨row, col, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨row, col, rfl⟩, rfl⟩
    exact ⟨row, col, rfl⟩

end Ideal

section Variety

variable (K : Type*) [Field K] (n d : ℕ) [NeZero d]

/-- The determinantal variety $W = \mathbb{V}(I_2(M)) \subset \mathbb{P}^N$ defined by the
vanishing of all $2$-minors of $M$. -/
noncomputable def veroneseDeterminantalVariety :
    Set (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
  Projectivization.zeroLocus (fun p :
      (Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (veroneseCatalecticantCols n d)) ↦
    veroneseTwoMinor K n d p.1 p.2)

/-- Unfolding equation for `veroneseDeterminantalVariety`. -/
theorem veroneseDeterminantalVariety_def :
    veroneseDeterminantalVariety K n d =
      Projectivization.zeroLocus (fun p :
          (Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (veroneseCatalecticantCols n d)) ↦
        veroneseTwoMinor K n d p.1 p.2) := by
  rfl

/-- Homogeneous coordinate criterion for membership in $W = \mathbb{V}(I_2(M))$. -/
theorem mk_mem_veroneseDeterminantalVariety_iff (z : Fin (veroneseAmbientDim n d) → K)
    (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ veroneseDeterminantalVariety K n d ↔
      ∀ (i₁ i₂ : Fin (n + 1)) (c₁ c₂ : Fin (veroneseCatalecticantCols n d)),
        z (veroneseMatrixIndex n d i₁ c₁) * z (veroneseMatrixIndex n d i₂ c₂) -
          z (veroneseMatrixIndex n d i₁ c₂) * z (veroneseMatrixIndex n d i₂ c₁) = 0 := by
  have hmem := Projectivization.mk_mem_zeroLocus_iff
    (p := fun p : (Fin 2 → Fin (n + 1)) × (Fin 2 → Fin (veroneseCatalecticantCols n d)) ↦
      veroneseTwoMinor K n d p.1 p.2)
    (d := fun _ ↦ 2) (fun p ↦ isHomogeneous_veroneseTwoMinor K n d p.1 p.2) z hz
  rw [veroneseDeterminantalVariety_def, hmem]
  constructor
  · intro h i₁ i₂ c₁ c₂
    have h' := h (![i₁, i₂], ![c₁, c₂])
    simpa only [eval_veroneseTwoMinor, Matrix.cons_val_zero, Matrix.cons_val_one] using h'
  · intro h p
    simpa only [eval_veroneseTwoMinor] using h (p.1 0) (p.1 1) (p.2 0) (p.2 1)

/-- Membership of a point $Q \in \mathbb{P}^N$ in $W = \mathbb{V}(I_2(M))$ holds if and only if
every polynomial in the ideal $I_2(M)$ vanishes along the line $Q$. -/
theorem mem_veroneseDeterminantalVariety_iff_forall_mem_ideal
    (Q : ℙ K (Fin (veroneseAmbientDim n d) → K)) :
    Q ∈ veroneseDeterminantalVariety K n d ↔
      ∀ f ∈ veroneseDeterminantalIdeal K n d, ∀ z ∈ Q.submodule, eval z f = 0 := by
  rw [veroneseDeterminantalVariety_def, Projectivization.mem_zeroLocus_iff]
  constructor
  · intro hQ f hf z hz
    have hker : veroneseDeterminantalIdeal K n d ≤ RingHom.ker (eval z) :=
      Ideal.span_le.mpr (Set.range_subset_iff.mpr fun p ↦ hQ p z hz)
    exact hker hf
  · intro h p z hz
    exact h _ (Ideal.subset_span ⟨p, rfl⟩) z hz

/-- Every point in the image of $\nu_d$ lies in $W = \mathbb{V}(I_2(M))$. -/
theorem range_veroneseMap_subset_veroneseDeterminantalVariety :
    Set.range (veroneseMap K n d) ⊆ veroneseDeterminantalVariety K n d := by
  rintro _ ⟨P, rfl⟩
  induction P using Projectivization.ind with | h x hx =>
  rw [veroneseMap_mk, mk_mem_veroneseDeterminantalVariety_iff]
  intro i₁ i₂ c₁ c₂
  simp only [veroneseDescMonomials_apply, veroneseDescExponent_veroneseMatrixIndex,
    veroneseEntryExponent_def, Pi.add_apply, pow_add, prod_mul_distrib,
    Fintype.prod_pow_pi_single, pow_one]
  ring

end Variety

/-! ### Step 1: Open cover $W = \bigcup_{i=0}^n W_i$ -/

section Step1

variable (K : Type*) [Field K] (n d : ℕ) [NeZero d]

/-- The open subset $W_i = W \cap \{z_{d e_i} \ne 0\} \subset W$, where the coordinate
corresponding to $x_i^d$ is nonzero. -/
noncomputable def veroneseChartOpen (i : Fin (n + 1)) :
    Set (ℙ K (Fin (veroneseAmbientDim n d) → K)) :=
  veroneseDeterminantalVariety K n d ∩ Projectivization.affineOpen (purePowerCoordIndex n d i)

/-- Unfolding equation for `veroneseChartOpen`. -/
theorem veroneseChartOpen_def (i : Fin (n + 1)) :
    veroneseChartOpen K n d i =
      veroneseDeterminantalVariety K n d ∩
        Projectivization.affineOpen (purePowerCoordIndex n d i) := by
  rfl

/-- Membership in $W_i$ in homogeneous coordinates. -/
theorem mk_mem_veroneseChartOpen_iff (i : Fin (n + 1)) (z : Fin (veroneseAmbientDim n d) → K)
    (hz : z ≠ 0) :
    Projectivization.mk K z hz ∈ veroneseChartOpen K n d i ↔
      Projectivization.mk K z hz ∈ veroneseDeterminantalVariety K n d ∧
        z (purePowerCoordIndex n d i) ≠ 0 := by
  simp [veroneseChartOpen]

variable {K n d}

private lemma toLex_lt_iff_exists {m : ℕ} (x y : Fin m → ℕ) :
    toLex x < toLex y ↔ ∃ k, (∀ j < k, x j = y j) ∧ x k < y k :=
  Iff.rfl

/-- **Step 1 core vanishing lemma**: if $z$ satisfies all $2$-minors of $M(z)$ and every
pure-power coordinate $z_{d e_i}$ ($i = 0, \dots, n$) vanishes, then all coordinates $z_\alpha$
vanish. -/
theorem eq_zero_of_twoMinors_zero_of_purePower_eq_zero
    {z : Fin (veroneseAmbientDim n d) → K}
    (hmin : ∀ (i₁ i₂ : Fin (n + 1)) (c₁ c₂ : Fin (veroneseCatalecticantCols n d)),
      z (veroneseMatrixIndex n d i₁ c₁) * z (veroneseMatrixIndex n d i₂ c₂) -
        z (veroneseMatrixIndex n d i₁ c₂) * z (veroneseMatrixIndex n d i₂ c₁) = 0)
    (hpure : ∀ i : Fin (n + 1), z (purePowerCoordIndex n d i) = 0) :
    z = 0 := by
  have hrow : ∀ (t : ℕ) (ht : t < n + 1) (c : ℕ)
      (hc : c < veroneseCatalecticantCols n d),
      z (veroneseMatrixIndex n d ⟨t, ht⟩ ⟨c, hc⟩) = 0 := by
    intro t
    induction t using Nat.strong_induction_on with
    | ind t iht =>
      intro ht
      let it : Fin (n + 1) := ⟨t, ht⟩
      let cp := purePowerCol n d it
      have hbefore : ∀ (c : ℕ) (hc : c < veroneseCatalecticantCols n d), c < cp.1 →
          z (veroneseMatrixIndex n d it ⟨c, hc⟩) = 0 := by
        intro c hc hlt
        let α := veroneseEntryExponent n d it ⟨c, hc⟩
        have hlex : toLex (Pi.single it d) < toLex α := by
          rw [← veroneseDescExponent_purePowerCoordIndex n d it,
            ← veroneseMatrixIndex_purePowerCol n d it,
            veroneseDescExponent_veroneseMatrixIndex]
          exact veroneseEntryExponent_strictAnti n d it (Fin.mk_lt_mk.mpr hlt)
        obtain ⟨s, heq_s, hlt_s⟩ := (toLex_lt_iff_exists _ _).mp hlex
        have hst : s < it := by
          by_contra! hge
          rcases eq_or_lt_of_le hge with hsi | hgt
          · rw [hsi, Pi.single_eq_same] at hlt_s
            have hsum : ∑ r, α r = d := sum_veroneseEntryExponent n d it ⟨c, hc⟩
            have hle_d : α s ≤ d := by
              rw [← hsum]
              exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ s)
            omega
          · have hit_eq : α it = d := by
              have h := heq_s it hgt
              simpa using h.symm
            have hsum : ∑ j, α j = d := sum_veroneseEntryExponent n d it ⟨c, hc⟩
            have hα_single : α = Pi.single it d := by
              ext r
              by_cases hri : r = it
              · subst hri; simp [hit_eq]
              · have hle : α it + α r ≤ d := by
                  rw [← hsum]
                  have hsub : ({it, r} : Finset (Fin (n + 1))) ⊆ univ := subset_univ _
                  have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub
                    (fun _ _ _ ↦ Nat.zero_le _)
                  rwa [Finset.sum_pair (Ne.symm hri)] at hsum2
                rw [Pi.single_eq_of_ne hri]
                omega
            rw [hα_single] at hlt_s
            exact lt_irrefl _ hlt_s
        have hαs_pos : 1 ≤ α s := by
          have hs_ne : s ≠ it := ne_of_lt hst
          rw [Pi.single_eq_of_ne hs_ne] at hlt_s
          omega
        obtain ⟨c', hc'⟩ :=
          (exists_veroneseEntryExponent_eq_iff n d s (sum_veroneseEntryExponent n d it ⟨c, hc⟩)).mpr
            hαs_pos
        have hidx_eq : veroneseMatrixIndex n d it ⟨c, hc⟩ = veroneseMatrixIndex n d s c' := by
          apply veroneseDescExponent_injective d
          rw [veroneseDescExponent_veroneseMatrixIndex,
            veroneseDescExponent_veroneseMatrixIndex, hc']
        rw [hidx_eq]
        exact iht s.1 (Fin.mk_lt_mk.mp hst) s.2 c'.1 c'.2
      have hafter : ∀ (c : ℕ) (hc : c < veroneseCatalecticantCols n d), cp.1 ≤ c →
          z (veroneseMatrixIndex n d it ⟨c, hc⟩) = 0 := by
        intro c
        induction c using Nat.strong_induction_on with
        | ind c ihc =>
          intro hc hge
          rcases eq_or_lt_of_le hge with rfl | hgt
          · have hcp : (⟨cp.1, hc⟩ : Fin (veroneseCatalecticantCols n d)) = cp := rfl
            rw [hcp, veroneseMatrixIndex_purePowerCol]
            exact hpure it
          · let α := veroneseEntryExponent n d it ⟨c, hc⟩
            have hlex_gt : toLex α < toLex (Pi.single it d) := by
              rw [← veroneseDescExponent_purePowerCoordIndex n d it,
                ← veroneseMatrixIndex_purePowerCol n d it,
                veroneseDescExponent_veroneseMatrixIndex]
              exact veroneseEntryExponent_strictAnti n d it (Fin.mk_lt_mk.mpr hgt)
            obtain ⟨r₀, heq_r₀, hlt_r₀⟩ := (toLex_lt_iff_exists _ _).mp hlex_gt
            have hr₀_eq : r₀ = it := by
              by_contra hne
              rw [Pi.single_eq_of_ne hne] at hlt_r₀
              omega
            subst hr₀_eq
            have hα_before : ∀ j < it, α j = 0 := fun j hj ↦ by
              have h := heq_r₀ j hj
              rwa [Pi.single_eq_of_ne (ne_of_lt hj)] at h
            have hα_it_lt : α it < d := by simpa using hlt_r₀
            have hα_it_pos : 1 ≤ α it := by
              simp [α, veroneseEntryExponent_def]
            have hex_k : ∃ k : Fin (n + 1), it < k ∧ 1 ≤ α k := by
              by_contra! hall
              have hall0 : ∀ j : Fin (n + 1), j ≠ it → α j = 0 := fun j hne ↦ by
                rcases lt_or_gt_of_ne hne with hltj | hgtj
                · exact hα_before j hltj
                · have hk := hall j hgtj
                  omega
              have hsum_eq : ∑ j, α j = α it :=
                Finset.sum_eq_single it (fun j _ hj ↦ hall0 j hj) (by simp)
              have hsum : ∑ j, α j = d := sum_veroneseEntryExponent n d it ⟨c, hc⟩
              omega
            obtain ⟨k, hit_k, hαk_pos⟩ := hex_k
            have hkt_ne : k ≠ it := ne_of_gt hit_k
            let α' : Fin (n + 1) → ℕ := fun r ↦
              if r = it then α r + 1 else if r = k then α r - 1 else α r
            have hα'_sum : ∑ r, α' r = d := by
              have hsum : ∑ r, α r = d := sum_veroneseEntryExponent n d it ⟨c, hc⟩
              have hpair : ∑ r, α r = α it + α k +
                  ∑ r ∈ (univ.erase it).erase k, α r := by
                rw [← add_sum_erase univ α (mem_univ it),
                  ← add_sum_erase (univ.erase it) α (mem_erase.mpr ⟨hkt_ne, mem_univ k⟩),
                  add_assoc]
              have hpair' : ∑ r, α' r = α' it + α' k +
                  ∑ r ∈ (univ.erase it).erase k, α' r := by
                rw [← add_sum_erase univ α' (mem_univ it),
                  ← add_sum_erase (univ.erase it) α' (mem_erase.mpr ⟨hkt_ne, mem_univ k⟩),
                  add_assoc]
              have herase : ∑ r ∈ (univ.erase it).erase k, α' r =
                  ∑ r ∈ (univ.erase it).erase k, α r :=
                sum_congr rfl fun r hr ↦ by
                  have hrk := (mem_erase.mp hr).1
                  have hrit := (mem_erase.mp (mem_of_mem_erase hr)).1
                  simp [α', hrit, hrk]
              rw [hpair', herase]
              simp only [α', ↓reduceIte, hkt_ne]
              omega
            have hα'_it : 1 ≤ α' it := by simp only [α', ↓reduceIte]; omega
            obtain ⟨c', hc'⟩ :=
              (exists_veroneseEntryExponent_eq_iff n d it hα'_sum).mpr hα'_it
            have hc'_lt : c'.1 < c := by
              by_contra! hle_c
              rcases eq_or_lt_of_le hle_c with heq_c | hlt_c
              · have h1 : α' = α := by
                  rw [← hc']
                  congr 1
                  exact Fin.ext heq_c.symm
                have h2 := congrFun h1 it
                simp [α'] at h2
              · have hlex' := veroneseEntryExponent_strictAnti n d it
                  (show (⟨c, hc⟩ : Fin (veroneseCatalecticantCols n d)) < c' from
                    Fin.mk_lt_mk.mpr hlt_c)
                dsimp only at hlex'
                rw [hc'] at hlex'
                have hex : toLex α < toLex α' := by
                  refine (toLex_lt_iff_exists _ _).mpr ⟨it, fun j hj ↦ ?_, ?_⟩
                  · simp [α', ne_of_lt hj, ne_of_lt (hj.trans hit_k)]
                  · simp [α']
                exact lt_asymm hlex' hex
            have hz_α' : z (veroneseMatrixIndex n d it c') = 0 := by
              by_cases hcp' : c'.1 < cp.1
              · exact hbefore c'.1 c'.2 hcp'
              · exact ihc c'.1 hc'_lt c'.2 (not_lt.mp hcp')
            let β₂ : Fin (n + 1) → ℕ := fun r ↦ if r = it then α r - 1 else α r
            have hβ₂_sum : ∑ r, β₂ r = d - 1 := by
              have hsum : ∑ r, α r = d := sum_veroneseEntryExponent n d it ⟨c, hc⟩
              have h1 : ∑ r, α r = α it + ∑ r ∈ univ.erase it, α r :=
                (add_sum_erase univ α (mem_univ it)).symm
              have h2 : ∑ r, β₂ r = β₂ it + ∑ r ∈ univ.erase it, β₂ r :=
                (add_sum_erase univ β₂ (mem_univ it)).symm
              have herase : ∑ r ∈ univ.erase it, β₂ r = ∑ r ∈ univ.erase it, α r :=
                sum_congr rfl fun r hr ↦ by simp [β₂, (mem_erase.mp hr).1]
              rw [h2, herase]
              simp only [β₂, ↓reduceIte]
              omega
            let col₂ : Fin (veroneseCatalecticantCols n d) :=
              (veroneseDescExponentEquiv n (d - 1)).symm ⟨β₂, hβ₂_sum⟩
            have hcol₂_exp : veroneseColExponent n d col₂ = β₂ := by
              rw [veroneseColExponent_def]
              exact veroneseDescExponent_veroneseDescExponentEquiv_symm _
            have hidx_it_col₂ :
                veroneseMatrixIndex n d it col₂ = veroneseMatrixIndex n d it ⟨c, hc⟩ := by
              apply veroneseDescExponent_injective d
              rw [veroneseDescExponent_veroneseMatrixIndex,
                veroneseDescExponent_veroneseMatrixIndex,
                veroneseEntryExponent_def, hcol₂_exp]
              change Pi.single it 1 + β₂ = α
              ext r
              by_cases hri : r = it
              · subst hri; simp only [Pi.add_apply, Pi.single_eq_same, β₂, ↓reduceIte]; omega
              · simp [β₂, hri]
            have hidx_k_c' :
                veroneseMatrixIndex n d k c' = veroneseMatrixIndex n d it ⟨c, hc⟩ := by
              apply veroneseDescExponent_injective d
              rw [veroneseDescExponent_veroneseMatrixIndex,
                veroneseDescExponent_veroneseMatrixIndex]
              have hβ_c' : veroneseColExponent n d c' =
                  fun r ↦ if r = k then α r - 1 else α r := by
                ext r
                have h := congrFun hc' r
                rw [veroneseEntryExponent_def] at h
                simp only [Pi.add_apply, α'] at h
                by_cases hri : r = it
                · subst hri; simp only [↓reduceIte, Pi.single_eq_same, hkt_ne.symm] at h ⊢; omega
                · by_cases hrk : r = k
                  · subst hrk; simp only [hri, ↓reduceIte, Pi.single_eq_of_ne hri] at h ⊢; omega
                  · simp [hri, hrk] at h ⊢; omega
              rw [veroneseEntryExponent_def, hβ_c']
              change Pi.single k 1 + (fun r ↦ if r = k then α r - 1 else α r) = α
              ext r
              by_cases hrk : r = k
              · subst hrk; simp only [Pi.add_apply, Pi.single_eq_same, ↓reduceIte]; omega
              · simp [hrk]
            have hm := hmin it k c' col₂
            rw [hidx_k_c', hidx_it_col₂, hz_α', zero_mul, zero_sub, neg_eq_zero,
              mul_self_eq_zero] at hm
            exact hm
      intro c hc
      by_cases hlt : c < cp.1
      · exact hbefore c hc hlt
      · exact hafter c hc (not_lt.mp hlt)
  ext m
  have hsum := sum_veroneseDescExponent d m
  have hex : ∃ i : Fin (n + 1), 1 ≤ veroneseDescExponent n d m i := by
    by_contra! hall
    have h0 : ∑ i, veroneseDescExponent n d m i = 0 :=
      Finset.sum_eq_zero fun i _ ↦ Nat.lt_one_iff.mp (hall i)
    have hd : d ≠ 0 := NeZero.ne d
    omega
  obtain ⟨i, hi⟩ := hex
  obtain ⟨c, hc⟩ := (exists_veroneseEntryExponent_eq_iff n d i hsum).mpr hi
  have hm_eq : m = veroneseMatrixIndex n d i c := by
    apply veroneseDescExponent_injective d
    rw [veroneseDescExponent_veroneseMatrixIndex, hc]
  rw [hm_eq, Pi.zero_apply]
  exact hrow i.1 i.2 c.1 c.2

variable (K n d)

/-- At every point $Q \in W$, at least one pure-power coordinate $z_{d e_i}$ is nonzero. -/
theorem exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety
    {Q : ℙ K (Fin (veroneseAmbientDim n d) → K)}
    (hQ : Q ∈ veroneseDeterminantalVariety K n d) :
    ∃ i : Fin (n + 1), Q ∈ Projectivization.affineOpen (purePowerCoordIndex n d i) := by
  induction Q using Projectivization.ind with | h z hz =>
  rw [mk_mem_veroneseDeterminantalVariety_iff] at hQ
  by_contra! hall
  simp only [Projectivization.mk_mem_affineOpen_iff, not_not] at hall
  exact hz (eq_zero_of_twoMinors_zero_of_purePower_eq_zero hQ hall)

/-- **Step 1**: The open subsets $W_0, \dots, W_n$ cover $W = \mathbb{V}(I_2(M))$. -/
theorem iUnion_veroneseChartOpen_eq :
    (⋃ i : Fin (n + 1), veroneseChartOpen K n d i) = veroneseDeterminantalVariety K n d := by
  ext Q
  simp only [Set.mem_iUnion, veroneseChartOpen, Set.mem_inter_iff]
  exact ⟨fun ⟨_, hQ, _⟩ ↦ hQ, fun hQ ↦
    let ⟨i, hi⟩ := exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ
    ⟨i, hQ, hi⟩⟩

end Step1

/-! ### Step 2: Local inverse maps $\varphi_i$ and patching to $\varphi : W \to \mathbb{P}^n$ -/

section Step2

variable (K : Type*) [Field K] (n d : ℕ) [NeZero d]

/-- The $K$-linear map extracting the `purePowerCol n d i`-th column of $M(z)$, whose $r$-th entry
is $z_{(d - 1)e_i + e_r}$. -/
noncomputable def veroneseColLinearMap (i : Fin (n + 1)) :
    (Fin (veroneseAmbientDim n d) → K) →ₗ[K] Fin (n + 1) → K :=
  LinearMap.funLeft K K fun r ↦ veroneseMatrixIndex n d r (purePowerCol n d i)

/-- Unfolding equation for `veroneseColLinearMap`. -/
theorem veroneseColLinearMap_def (i : Fin (n + 1)) :
    veroneseColLinearMap K n d i =
      LinearMap.funLeft K K fun r ↦ veroneseMatrixIndex n d r (purePowerCol n d i) := by
  rfl

/-- Evaluation of `veroneseColLinearMap K n d i`. -/
@[simp]
theorem veroneseColLinearMap_apply (i : Fin (n + 1)) (z : Fin (veroneseAmbientDim n d) → K)
    (r : Fin (n + 1)) :
    veroneseColLinearMap K n d i z r = z (veroneseMatrixIndex n d r (purePowerCol n d i)) := by
  rfl

/-- On $W_i$, the `purePowerCol n d i`-th column of $M(z)$ is nonzero (its $i$-th entry is
$z_{d e_i} \ne 0$). -/
theorem veroneseChartOpen_subset_linearProjectionDomain (i : Fin (n + 1)) :
    veroneseChartOpen K n d i ⊆
      Projectivization.linearProjectionDomain (veroneseColLinearMap K n d i) := by
  intro Q hQ
  induction Q using Projectivization.ind with | h z hz =>
  rw [Projectivization.mk_mem_linearProjectionDomain_iff]
  intro h0
  have hi := congrFun h0 i
  simp only [veroneseColLinearMap_apply, veroneseMatrixIndex_purePowerCol, Pi.zero_apply] at hi
  exact ((mk_mem_veroneseChartOpen_iff K n d i z hz).mp hQ).2 hi

/-- The local inverse map $\varphi_i : W_i \to \mathbb{P}^n$ sending $[z]$ to the column of $M(z)$
containing $z_{d e_i}$. -/
noncomputable def veroneseLocalInverseProj (i : Fin (n + 1)) :
    ℙ K (Fin (veroneseAmbientDim n d) → K) → ℙ K (Fin (n + 1) → K) :=
  Projectivization.linearProjection (veroneseColLinearMap K n d i)

/-- Unfolding equation for `veroneseLocalInverseProj`. -/
theorem veroneseLocalInverseProj_def (i : Fin (n + 1)) :
    veroneseLocalInverseProj K n d i =
      Projectivization.linearProjection (veroneseColLinearMap K n d i) := by
  rfl

/-- Evaluation of $\varphi_i$ on homogeneous coordinates $[z]$ with $z_{d e_i} \ne 0$. -/
theorem veroneseLocalInverseProj_mk_of_ne_zero (i : Fin (n + 1))
    (z : Fin (veroneseAmbientDim n d) → K) (hz : z ≠ 0)
    (hzi : z (purePowerCoordIndex n d i) ≠ 0) :
    veroneseLocalInverseProj K n d i (Projectivization.mk K z hz) =
      Projectivization.mk K (veroneseColLinearMap K n d i z) (fun h0 ↦ by
        have hi := congrFun h0 i
        simp only [veroneseColLinearMap_apply, veroneseMatrixIndex_purePowerCol,
          Pi.zero_apply] at hi
        exact hzi hi) :=
  Projectivization.linearProjection_mk _ hz _

/-- **Step 2 overlap compatibility**: for all $i, j \in \{0, \dots, n\}$, $\varphi_i$ and
$\varphi_j$ agree on $W_i \cap W_j$. -/
theorem veroneseLocalInverseProj_eq_on_inter (i j : Fin (n + 1))
    {Q : ℙ K (Fin (veroneseAmbientDim n d) → K)}
    (hQi : Q ∈ veroneseChartOpen K n d i) (hQj : Q ∈ veroneseChartOpen K n d j) :
    veroneseLocalInverseProj K n d i Q = veroneseLocalInverseProj K n d j Q := by
  induction Q using Projectivization.ind with | h z hz =>
  obtain ⟨hW, _⟩ := (mk_mem_veroneseChartOpen_iff K n d i z hz).mp hQi
  obtain ⟨_, hzj⟩ := (mk_mem_veroneseChartOpen_iff K n d j z hz).mp hQj
  have hzi : z (purePowerCoordIndex n d i) ≠ 0 :=
    ((mk_mem_veroneseChartOpen_iff K n d i z hz).mp hQi).2
  rw [mk_mem_veroneseDeterminantalVariety_iff] at hW
  rw [veroneseLocalInverseProj_mk_of_ne_zero K n d i z hz hzi,
    veroneseLocalInverseProj_mk_of_ne_zero K n d j z hz hzj,
    Projectivization.mk_eq_mk_iff']
  refine ⟨z (veroneseMatrixIndex n d j (purePowerCol n d i)) / z (purePowerCoordIndex n d j),
    funext fun r ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, veroneseColLinearMap_apply]
  have hm := hW r j (purePowerCol n d i) (purePowerCol n d j)
  rw [veroneseMatrixIndex_purePowerCol n d j, sub_eq_zero] at hm
  rw [div_mul_eq_mul_div, div_eq_iff hzj, mul_comm]
  exact hm.symm

/-- The patched global inverse map $\varphi : W \to \mathbb{P}^n$ (extended by default outside
$W$), defined on each $W_i$ by $\varphi_i$. -/
noncomputable def veroneseInverseMap
    (Q : ℙ K (Fin (veroneseAmbientDim n d) → K)) : ℙ K (Fin (n + 1) → K) := by
  classical
  exact if hQ : Q ∈ veroneseDeterminantalVariety K n d then
    veroneseLocalInverseProj K n d
      (Classical.choose
        (exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ)) Q
  else
    Classical.arbitrary _

/-- On every chart $W_i$, `veroneseInverseMap` agrees with `veroneseLocalInverseProj K n d i`. -/
theorem veroneseInverseMap_eq_of_mem_veroneseChartOpen (i : Fin (n + 1))
    {Q : ℙ K (Fin (veroneseAmbientDim n d) → K)}
    (hQi : Q ∈ veroneseChartOpen K n d i) :
    veroneseInverseMap K n d Q = veroneseLocalInverseProj K n d i Q := by
  classical
  have hQ : Q ∈ veroneseDeterminantalVariety K n d := hQi.1
  simp only [veroneseInverseMap, hQ, ↓reduceDIte]
  let j :=
    Classical.choose (exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ)
  have hj : Q ∈ veroneseChartOpen K n d j :=
    ⟨hQ, Classical.choose_spec
      (exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ)⟩
  exact veroneseLocalInverseProj_eq_on_inter K n d j i hj hQi

end Step2

/-! ### Step 3: Mutual inverses and $W = \mathrm{Im}(\nu_d)$ -/

section Step3

variable (K : Type*) [Field K] (n d : ℕ) [NeZero d]

/-- **Step 3 (first identity)**: $\varphi \circ \nu_d = \mathrm{id}_{\mathbb{P}^n}$. -/
theorem veroneseInverseMap_comp_veroneseMap (P : ℙ K (Fin (n + 1) → K)) :
    veroneseInverseMap K n d (veroneseMap K n d P) = P := by
  induction P using Projectivization.ind with | h x hx =>
  obtain ⟨i, hxi⟩ := Function.ne_iff.mp hx
  have hzi : veroneseDescMonomials d x (purePowerCoordIndex n d i) ≠ 0 := by
    rw [veroneseDescMonomials_apply, veroneseDescExponent_purePowerCoordIndex,
      Fintype.prod_pow_pi_single]
    exact pow_ne_zero d hxi
  have hmem : veroneseMap K n d (Projectivization.mk K x hx) ∈ veroneseChartOpen K n d i := by
    refine ⟨range_veroneseMap_subset_veroneseDeterminantalVariety K n d ⟨_, rfl⟩, ?_⟩
    rw [veroneseMap_mk, Projectivization.mk_mem_affineOpen_iff]
    exact hzi
  rw [veroneseInverseMap_eq_of_mem_veroneseChartOpen K n d i hmem, veroneseMap_mk,
    veroneseLocalInverseProj_mk_of_ne_zero K n d i _ (veroneseDescMonomials_ne_zero d hx) hzi,
    Projectivization.mk_eq_mk_iff']
  refine ⟨x i ^ (d - 1), funext fun r ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, veroneseColLinearMap_apply, veroneseDescMonomials_apply,
    veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol, Pi.add_apply,
    pow_add, prod_mul_distrib, Fintype.prod_pow_pi_single, pow_one]

variable {K n d}

/-- **Step 3 key monomial identity**: if $z$ satisfies all $2$-minors of $M(z)$, then for every
$i \in \{0, \dots, n\}$ and every degree-$d$ exponent vector $\alpha$,
$\prod_{r=0}^n z_{(d-1)e_i + e_r}^{\alpha_r} = z_{d e_i}^{d - 1} z_\alpha$. -/
theorem prod_col_pow_eq_purePower_mul
    {z : Fin (veroneseAmbientDim n d) → K}
    (hmin : ∀ (i₁ i₂ : Fin (n + 1)) (c₁ c₂ : Fin (veroneseCatalecticantCols n d)),
      z (veroneseMatrixIndex n d i₁ c₁) * z (veroneseMatrixIndex n d i₂ c₂) -
        z (veroneseMatrixIndex n d i₁ c₂) * z (veroneseMatrixIndex n d i₂ c₁) = 0)
    (i : Fin (n + 1)) {α : Fin (n + 1) → ℕ} (hα : ∑ r, α r = d) :
    ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ α r =
      z (purePowerCoordIndex n d i) ^ (d - 1) *
        z ((veroneseDescExponentEquiv n d).symm ⟨α, hα⟩) := by
  have hd1_add : d - 1 + 1 = d :=
    Nat.sub_add_cancel (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d))
  have hsingle : Pi.single i (d - 1) + Pi.single i 1 = Pi.single (M := fun _ ↦ ℕ) i d := by
    rw [← Pi.single_add, hd1_add]
  have hcol_i : veroneseColLinearMap K n d i z i = z (purePowerCoordIndex n d i) := by
    simp [veroneseColLinearMap_apply]
  have hdeg_add : ∀ (γ : Fin (n + 1) → ℕ) (_hγ : ∑ r, γ r = d - 1) (t : Fin (n + 1)),
      ∑ r, (γ + Pi.single (M := fun _ ↦ ℕ) t 1) r = d := fun γ hγ t ↦ by
    simp only [Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single', hγ, hd1_add]
  have hrel (β : Fin (n + 1) → ℕ) (hβ : ∑ r, β r = d - 1) (s : Fin (n + 1)) :
      z (purePowerCoordIndex n d i) *
          z ((veroneseDescExponentEquiv n d).symm ⟨β + Pi.single s 1, hdeg_add β hβ s⟩) =
        veroneseColLinearMap K n d i z s *
          z ((veroneseDescExponentEquiv n d).symm ⟨β + Pi.single i 1, hdeg_add β hβ i⟩) := by
    let colβ : Fin (veroneseCatalecticantCols n d) :=
      (veroneseDescExponentEquiv n (d - 1)).symm ⟨β, hβ⟩
    have hm := hmin i s (purePowerCol n d i) colβ
    have h1 : veroneseMatrixIndex n d i (purePowerCol n d i) = purePowerCoordIndex n d i :=
      veroneseMatrixIndex_purePowerCol n d i
    have h2 : veroneseMatrixIndex n d s (purePowerCol n d i) =
        (veroneseDescExponentEquiv n d).symm
          ⟨Pi.single i (d - 1) + Pi.single s 1,
            hdeg_add (Pi.single i (d - 1)) (Fintype.sum_pi_single' i (d - 1)) s⟩ := by
      apply veroneseDescExponent_injective d
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
        veroneseDescExponent_veroneseDescExponentEquiv_symm]
    have h3 : veroneseMatrixIndex n d i colβ =
        (veroneseDescExponentEquiv n d).symm ⟨β + Pi.single i 1, hdeg_add β hβ i⟩ := by
      apply veroneseDescExponent_injective d
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_def,
        veroneseColExponent_def, veroneseDescExponent_veroneseDescExponentEquiv_symm,
        veroneseDescExponent_veroneseDescExponentEquiv_symm]
      exact add_comm _ _
    have h4 : veroneseMatrixIndex n d s colβ =
        (veroneseDescExponentEquiv n d).symm ⟨β + Pi.single s 1, hdeg_add β hβ s⟩ := by
      apply veroneseDescExponent_injective d
      rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_def,
        veroneseColExponent_def, veroneseDescExponent_veroneseDescExponentEquiv_symm,
        veroneseDescExponent_veroneseDescExponentEquiv_symm]
      exact add_comm _ _
    rw [h1, h2, h3, h4, sub_eq_zero] at hm
    rw [veroneseColLinearMap_apply, h2]
    exact hm.trans (mul_comm _ _)
  rcases Nat.eq_or_lt_of_le (Nat.one_le_iff_ne_zero.mpr (NeZero.ne d)) with rfl | hd2
  · have hα_single : ∃ k : Fin (n + 1), α = Pi.single k 1 := by
      have hex : ∃ k : Fin (n + 1), 0 < α k := by
        by_contra! h0
        have hsum0 : ∑ r, α r = 0 := Finset.sum_eq_zero fun r _ ↦ Nat.le_zero.mp (h0 r)
        omega
      obtain ⟨k, hk⟩ := hex
      refine ⟨k, ?_⟩
      ext r
      by_cases hrk : r = k
      · subst hrk
        have hle : α r ≤ 1 := by
          rw [← hα]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ r)
        simp; omega
      · have hle : α k + α r ≤ ∑ j, α j := by
          have hsub : ({k, r} : Finset (Fin (n + 1))) ⊆ univ := subset_univ _
          have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub
            (fun _ _ _ ↦ Nat.zero_le _)
          rwa [Finset.sum_pair (Ne.symm hrk)] at hsum2
        rw [Pi.single_eq_of_ne hrk]
        omega
    obtain ⟨k, rfl⟩ := hα_single
    rw [Fintype.prod_pow_pi_single, pow_one, Nat.sub_self, pow_zero, one_mul,
      veroneseColLinearMap_apply]
    congr 1
    apply veroneseDescExponent_injective 1
    rw [veroneseDescExponent_veroneseMatrixIndex, veroneseEntryExponent_purePowerCol,
      veroneseDescExponent_veroneseDescExponentEquiv_symm]
    simp
  by_cases hzi : z (purePowerCoordIndex n d i) = 0
  · have hcol0 : ∀ s : Fin (n + 1), veroneseColLinearMap K n d i z s = 0 := by
      intro s
      by_cases hsi : s = i
      · subst hsi; rw [hcol_i, hzi]
      · let βs : Fin (n + 1) → ℕ := Pi.single i (d - 2) + Pi.single s 1
        have hβs_sum : ∑ r, βs r = d - 1 := by
          simp only [βs, Pi.add_apply, sum_add_distrib, Fintype.sum_pi_single']
          omega
        let col_s : Fin (veroneseCatalecticantCols n d) :=
          (veroneseDescExponentEquiv n (d - 1)).symm ⟨βs, hβs_sum⟩
        have hm := hmin i s (purePowerCol n d i) col_s
        have hi_col : veroneseMatrixIndex n d i col_s =
            veroneseMatrixIndex n d s (purePowerCol n d i) := by
          apply veroneseDescExponent_injective d
          rw [veroneseDescExponent_veroneseMatrixIndex, veroneseDescExponent_veroneseMatrixIndex,
            veroneseEntryExponent_def, veroneseColExponent_def,
            veroneseDescExponent_veroneseDescExponentEquiv_symm,
            veroneseEntryExponent_purePowerCol]
          ext r
          by_cases hri : r = i
          · subst hri; simp only [βs, Pi.add_apply, Pi.single_eq_same,
              Pi.single_eq_of_ne (Ne.symm hsi)]; omega
          · by_cases hrs : r = s
            · subst hrs; simp [βs, hri]
            · simp [βs, hri, hrs]
        rw [veroneseMatrixIndex_purePowerCol, hzi, zero_mul, hi_col, zero_sub, neg_eq_zero,
          mul_self_eq_zero] at hm
        simpa [veroneseColLinearMap_apply] using hm
    have hex_r : ∃ r : Fin (n + 1), α r ≠ 0 := by
      by_contra! hall
      have h0 : ∑ r, α r = 0 := Finset.sum_eq_zero fun r _ ↦ hall r
      omega
    obtain ⟨r₀, hr₀⟩ := hex_r
    have hzero_fac : (veroneseColLinearMap K n d i z r₀) ^ α r₀ = 0 := by
      rw [hcol0 r₀, zero_pow hr₀]
    rw [Finset.prod_eq_zero (mem_univ r₀) hzero_fac, hzi, zero_pow (by omega), zero_mul]
  have hind : ∀ (m : ℕ) (α : Fin (n + 1) → ℕ) (hα : ∑ r, α r = d),
      d - α i ≤ m →
      ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ α r =
        z (purePowerCoordIndex n d i) ^ (d - 1) *
          z ((veroneseDescExponentEquiv n d).symm ⟨α, hα⟩) := by
    intro m
    induction m with
    | zero =>
      intro α hα hm0
      have hαi : α i = d := by
        have hle : α i ≤ d := by
          rw [← hα]
          exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)
        omega
      have hα_eq : α = Pi.single i d := by
        ext r
        by_cases hri : r = i
        · subst hri; simp [hαi]
        · have hle : α i + α r ≤ ∑ j, α j := by
            have hsub : ({i, r} : Finset (Fin (n + 1))) ⊆ univ := subset_univ _
            have hsum2 := Finset.sum_le_sum_of_subset_of_nonneg (f := α) hsub
              (fun _ _ _ ↦ Nat.zero_le _)
            rwa [Finset.sum_pair (Ne.symm hri)] at hsum2
          rw [Pi.single_eq_of_ne hri]
          omega
      subst hα_eq
      have hpure_idx :
          (veroneseDescExponentEquiv n d).symm ⟨Pi.single i d, hα⟩ =
            purePowerCoordIndex n d i := by
        apply veroneseDescExponent_injective d
        simp
      rw [hpure_idx, Fintype.prod_pow_pi_single, hcol_i, ← pow_succ, hd1_add]
    | succ m ih =>
      intro α hα hm
      by_cases hle_m : d - α i ≤ m
      · exact ih α hα hle_m
      · have hαi_lt : α i < d := by omega
        obtain ⟨s, hsi, hαs_pos⟩ : ∃ s : Fin (n + 1), s ≠ i ∧ 1 ≤ α s := by
          by_contra! hall
          have hall0 : ∀ r : Fin (n + 1), r ≠ i → α r = 0 := fun r hr ↦ by
            have hlt1 := hall r hr
            omega
          have hsum_eq : ∑ r, α r = α i :=
            Finset.sum_eq_single i (fun r _ hr ↦ hall0 r hr) (by simp)
          omega
        let β : Fin (n + 1) → ℕ := fun r ↦ if r = s then α r - 1 else α r
        have hβ_sum : ∑ r, β r = d - 1 := by
          have h1 : ∑ r, α r = α s + ∑ r ∈ univ.erase s, α r :=
            (add_sum_erase univ α (mem_univ s)).symm
          have h2 : ∑ r, β r = β s + ∑ r ∈ univ.erase s, β r :=
            (add_sum_erase univ β (mem_univ s)).symm
          have herase : ∑ r ∈ univ.erase s, β r = ∑ r ∈ univ.erase s, α r :=
            sum_congr rfl fun r hr ↦ by simp [β, (mem_erase.mp hr).1]
          rw [h2, herase]
          simp only [β, ↓reduceIte]
          omega
        have hα_eq : α = β + Pi.single s 1 := by
          ext r
          by_cases hrs : r = s
          · subst hrs; simp [β]; omega
          · simp [β, hrs]
        let α₁ : Fin (n + 1) → ℕ := β + Pi.single i 1
        have hα₁_sum : ∑ r, α₁ r = d := hdeg_add β hβ_sum i
        have hα₁_i : α₁ i = α i + 1 := by
          simp [α₁, β, Ne.symm hsi]
        have hih := ih α₁ hα₁_sum (by omega)
        have hprod_split :
            ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ α r =
              veroneseColLinearMap K n d i z s *
                ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ β r := by
          rw [hα_eq]
          simp only [Pi.add_apply, pow_add, prod_mul_distrib, Fintype.prod_pow_pi_single, pow_one]
          ring
        have hprod₁_split :
            ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ α₁ r =
              z (purePowerCoordIndex n d i) *
                ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ β r := by
          simp only [α₁, Pi.add_apply, pow_add, prod_mul_distrib, Fintype.prod_pow_pi_single,
            pow_one, hcol_i]
          ring
        have hrel_s := hrel β hβ_sum s
        have hsub_α :
            (⟨α, hα⟩ : {γ : Fin (n + 1) → ℕ // ∑ r, γ r = d}) =
              ⟨β + Pi.single s 1, hdeg_add β hβ_sum s⟩ :=
          Subtype.ext hα_eq
        rw [hsub_α]
        refine mul_left_cancel₀ hzi ?_
        calc z (purePowerCoordIndex n d i) *
              ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ α r
            = veroneseColLinearMap K n d i z s *
                (z (purePowerCoordIndex n d i) *
                  ∏ r : Fin (n + 1), (veroneseColLinearMap K n d i z r) ^ β r) := by
              rw [hprod_split]; ring
          _ = veroneseColLinearMap K n d i z s *
                (z (purePowerCoordIndex n d i) ^ (d - 1) *
                  z ((veroneseDescExponentEquiv n d).symm ⟨α₁, hα₁_sum⟩)) := by
              rw [← hprod₁_split, hih]
          _ = z (purePowerCoordIndex n d i) ^ (d - 1) *
                (veroneseColLinearMap K n d i z s *
                  z ((veroneseDescExponentEquiv n d).symm ⟨β + Pi.single i 1,
                    hdeg_add β hβ_sum i⟩)) := by
              have hsub_α₁ :
                  (⟨α₁, hα₁_sum⟩ : {γ : Fin (n + 1) → ℕ // ∑ r, γ r = d}) =
                    ⟨β + Pi.single i 1, hdeg_add β hβ_sum i⟩ := rfl
              rw [hsub_α₁]; ring
          _ = z (purePowerCoordIndex n d i) *
                (z (purePowerCoordIndex n d i) ^ (d - 1) *
                  z ((veroneseDescExponentEquiv n d).symm ⟨β + Pi.single s 1,
                    hdeg_add β hβ_sum s⟩)) := by
              rw [← hrel_s]; ring
  exact hind (d - α i) α hα le_rfl

variable (K n d)

/-- **Step 3 (second identity)**: $\nu_d \circ \varphi = \mathrm{id}_W$. -/
theorem veroneseMap_comp_veroneseInverseMap
    {Q : ℙ K (Fin (veroneseAmbientDim n d) → K)}
    (hQ : Q ∈ veroneseDeterminantalVariety K n d) :
    veroneseMap K n d (veroneseInverseMap K n d Q) = Q := by
  obtain ⟨i, hi⟩ := exists_purePower_ne_zero_of_mem_veroneseDeterminantalVariety K n d hQ
  have hQi : Q ∈ veroneseChartOpen K n d i := ⟨hQ, hi⟩
  rw [veroneseInverseMap_eq_of_mem_veroneseChartOpen K n d i hQi]
  induction Q using Projectivization.ind with | h z hz =>
  obtain ⟨hW, hzi⟩ := (mk_mem_veroneseChartOpen_iff K n d i z hz).mp hQi
  rw [mk_mem_veroneseDeterminantalVariety_iff] at hW
  rw [veroneseLocalInverseProj_mk_of_ne_zero K n d i z hz hzi, veroneseMap_mk,
    Projectivization.mk_eq_mk_iff']
  refine ⟨z (purePowerCoordIndex n d i) ^ (d - 1), funext fun k ↦ ?_⟩
  simp only [Pi.smul_apply, smul_eq_mul, veroneseDescMonomials_apply]
  rw [prod_col_pow_eq_purePower_mul hW i (sum_veroneseDescExponent d k)]
  congr 2
  apply veroneseDescExponent_injective d
  simp

/-- **Main set-theoretic theorem**: the image of the degree-$d$ Veronese mapping $\nu_d$ is the
determinantal variety $W = \mathbb{V}(I_2(M))$. -/
theorem range_veroneseMap_eq_veroneseDeterminantalVariety :
    Set.range (veroneseMap K n d) = veroneseDeterminantalVariety K n d := by
  refine (range_veroneseMap_subset_veroneseDeterminantalVariety K n d).antisymm fun Q hQ ↦ ?_
  exact ⟨veroneseInverseMap K n d Q, veroneseMap_comp_veroneseInverseMap K n d hQ⟩

/-- The Veronese mapping restricts to a bijection $\mathbb{P}^n \to W$. -/
theorem bijOn_veroneseMap :
    Set.BijOn (veroneseMap K n d) Set.univ (veroneseDeterminantalVariety K n d) :=
  ⟨fun P _ ↦ range_veroneseMap_subset_veroneseDeterminantalVariety K n d ⟨P, rfl⟩,
   fun _ _ _ _ h ↦ veroneseMap_injective K n (NeZero.ne d) h,
   fun Q hQ ↦ ⟨veroneseInverseMap K n d Q, Set.mem_univ _,
     veroneseMap_comp_veroneseInverseMap K n d hQ⟩⟩

end Step3

end Papers.arxiv_2309_11878
