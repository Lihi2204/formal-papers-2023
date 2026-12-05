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

public import Papers.arxiv_2307_07900.CrossingSigns
public import Papers.arxiv_2307_07900.ZonotopeCover

import Papers.arxiv_2307_07900.AverageWeight

/-!
# Lambda Coordinates, Kernel Entries, and Up/Down Facet Projections

This module formalizes in Lean under standard Lean axioms the first half of Section 5.5 of Joseph
Doolittle and Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling*
(`arXiv:2307.07900`):

1. **Lambda vectors and block restrictions**: `lambdaVec` ($\bm{\lambda}^\sigma =
   S_\sigma(M)^{-1}\mathbf{w}$), `lambdaTop` ($\bm{\lambda}^\sigma_\sigma$), `lambdaBot`
   ($\bm{\lambda}^\sigma_{\widehat{\sigma}}$), block linear equations, and the `lambdaVec` formula
   for `wsgn` and `wsgn * tsgn` on `tildeFacet`.
2. **Kernel entries and up/down projection descriptions**: `tauKernelEntry`, `tauKernelVec`,
   `gammaKernelEntry`, `gammaKernelVec`, alternate characterizations of
   $\mathbf{F}^\uparrow(\mathbf{z}, \tau)$, $\mathbf{F}^\downarrow(\mathbf{z}, \tau)$,
   $\overline{\mathbf{F}}^\uparrow(\mathbf{z}, \gamma)$, and
   $\overline{\mathbf{F}}^\downarrow(\mathbf{z}, \gamma)$, and projections onto the complementary
   coordinates in terms of `doubleCoverPiece`.

## Main declarations

* `Papers.arxiv_2307_07900.lambdaVec`, `lambdaTop`, `lambdaBot`,
  `topSubmatrix_mulVec_lambdaTop`, `botSubmatrix_mulVec_lambdaBot`,
  `wsgn_tildeFacet_eq_neg_one_pow_mul_realSign`, `wsgn_mul_tsgn_tildeFacet_eq`
* `Papers.arxiv_2307_07900.tauKernelEntry`, `tauKernelVec`, `gammaKernelEntry`,
  `gammaKernelVec`, `tauKernelEntry_ne_zero`, `gammaKernelEntry_ne_zero`
* `Papers.arxiv_2307_07900.facetGroupTauUp_eq_image`, `facetGroupTauDown_eq_image`,
  `facetGroupGammaUp_eq_image`, `facetGroupGammaDown_eq_image`,
  `botSubmatrix_complTau_submatrix_succAbove`, `topSubmatrix_gamma_submatrix_succAbove`,
  `projLast_facetSet_tauUp`, `projLast_facetSet_tauDown`, `projFirst_facetSet_gammaUp`,
  `projFirst_facetSet_gammaDown`

## Source correspondence

* Section 5.5 ->
  `lambdaVec`, `lambdaTop`, `lambdaBot`, `topSubmatrix_mulVec_lambdaTop`,
  `botSubmatrix_mulVec_lambdaBot`, `wsgn_tildeFacet_eq_neg_one_pow_mul_realSign`,
  `wsgn_mul_tsgn_tildeFacet_eq`
* Section 5.5 -> `facetGroupTauUp_eq_image`,
  `facetGroupTauDown_eq_image`, `facetGroupGammaUp_eq_image`, `facetGroupGammaDown_eq_image`,
  `projLast_facetSet_tauUp`, `projLast_facetSet_tauDown`, `projFirst_facetSet_gammaUp`,
  `projFirst_facetSet_gammaDown`

## Formalization Notes

* Section 5.5 defines $\bm{\lambda}^\sigma = S_\sigma(M)^{-1}\mathbf{w}$ assuming $S_\sigma(M)$ is
  invertible, and `\label{lem:wsgn}`, and `\label{cor:updownproj}` require
  invertibility of the fragment matrices $S_{\tau \cup \{j\}}(M)$ in the facet group (when
  $\det(S_{\tau \cup \{j\}}(M)) = 0$, the product $\lambda^{\tau \cup j}_j \det(S_{\tau \cup j}(M))$
  vanishes and the associated facets are empty).
-/

@[expose] public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

/-! ### 1. Lambda Vector, Block Restrictions, and `wsgn` via `lambdaVec` -/

/-- Coordinate vector $\bm{\lambda}^\sigma = S_\sigma(M)^{-1} \mathbf{w}$ expressing $\mathbf{w}$
in the column basis of $S_\sigma(M)$. -/
noncomputable def lambdaVec {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) : Fin (r + k) → ℝ :=
  (fragmentMatrix M σ)⁻¹ *ᵥ w
theorem lambdaVec_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) : lambdaVec M w σ = (fragmentMatrix M σ)⁻¹ *ᵥ w := rfl
@[simp, grind =] theorem lambdaVec_apply {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) (j : Fin (r + k)) :
    lambdaVec M w σ j = ((fragmentMatrix M σ)⁻¹ *ᵥ w) j := rfl

/-- Restriction $\bm{\lambda}^\sigma_\sigma$ of `lambdaVec M w σ` to $\sigma$. -/
noncomputable def lambdaTop {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) : Fin r → ℝ :=
  fun a ↦ lambdaVec M w σ (σ.val.orderEmbOfFin σ.prop a)
theorem lambdaTop_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) :
    lambdaTop M w σ = fun a ↦ lambdaVec M w σ (σ.val.orderEmbOfFin σ.prop a) := rfl
@[simp, grind =] theorem lambdaTop_apply {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) (a : Fin r) :
    lambdaTop M w σ a = lambdaVec M w σ (σ.val.orderEmbOfFin σ.prop a) := rfl

/-- Restriction $\bm{\lambda}^\sigma_{\widehat{\sigma}}$ of `lambdaVec M w σ` to
$\widehat{\sigma}$. -/
noncomputable def lambdaBot {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) : Fin k → ℝ :=
  fun b ↦ lambdaVec M w σ ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b)
theorem lambdaBot_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (σ : Set.powersetCard (Fin (r + k)) r) : lambdaBot M w σ = fun b ↦
      lambdaVec M w σ ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) := rfl
@[simp, grind =] theorem lambdaBot_apply {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (σ : Set.powersetCard (Fin (r + k)) r) (b : Fin k) :
    lambdaBot M w σ b =
      lambdaVec M w σ ((complFragment σ).val.orderEmbOfFin (complFragment σ).prop b) := rfl

/-- Top block linear equation $C_\sigma(M)\bm{\lambda}^\sigma_\sigma = \mathbf{w}'$. -/
theorem topSubmatrix_mulVec_lambdaTop {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) {σ : Set.powersetCard (Fin (r + k)) r}
    (hσ : IsUnit (fragmentMatrix M σ).det) : topSubmatrix M σ *ᵥ lambdaTop M w σ = wFirst w :=
  topSubmatrix_mulVec_fragmentMatrix_inv_mulVec hσ w

/-- Bottom block linear equation
$\overline{C}_{\widehat{\sigma}}(M)\bm{\lambda}^\sigma_{\widehat{\sigma}} = \mathbf{w}''$. -/
theorem botSubmatrix_mulVec_lambdaBot {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    (w : Fin (r + k) → ℝ) {σ : Set.powersetCard (Fin (r + k)) r}
    (hσ : IsUnit (fragmentMatrix M σ).det) :
    botSubmatrix M (complFragment σ) *ᵥ lambdaBot M w σ = wLast w :=
  botSubmatrix_mulVec_fragmentMatrix_inv_mulVec hσ w

/-- Formula $\mathrm{wsgn}(\widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, s)) =
(-1)^s \mathrm{sgn}(\lambda^\sigma_j)$ for nondegenerate fragments. -/
theorem wsgn_tildeFacet_eq_neg_one_pow_mul_realSign {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    (j : Fin (r + k)) (s : Fin 2) :
    wsgn M w (tildeFacet z σ j s) = (-1 : ℤ) ^ s.val * realSign (lambdaVec M w σ j) := by
  have hc : lambdaVec M w σ j ≠ 0 :=
    (isColGeneric_iff_inv_mulVec_ne_zero (fragmentMatrix M σ) hσ w).mp (hw.fragmentMatrix σ) j
  have hiff := wsgn_tildeFacet_eq_one_iff_coord hw z j s hσ; rw [← lambdaVec_apply] at hiff
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s₀, rfl⟩
  · rcases lt_or_gt_of_ne hc with hn | hp
    · have hne : wsgn M w (tildeFacet z σ j 0) ≠ 1 := fun h1 ↦ by
        rcases hiff.mp h1 with ⟨_, h⟩ | ⟨hs, _⟩
        · exact not_lt_of_gt hn h
        · exact Fin.zero_ne_one hs
      rw [(wsgn_eq_one_or_neg_one M w _).resolve_left hne, realSign_of_neg hn]; norm_num
    · rw [hiff.mpr (Or.inl ⟨rfl, hp⟩), realSign_of_pos hp]; norm_num
  · have hs1 : Fin.succ s₀ = (1 : Fin 2) := by rw [Fin.eq_zero s₀]; rfl
    rw [hs1] at hiff ⊢; rcases lt_or_gt_of_ne hc with hn | hp
    · rw [hiff.mpr (Or.inr ⟨rfl, hn⟩), realSign_of_neg hn]; norm_num
    · have hne : wsgn M w (tildeFacet z σ j 1) ≠ 1 := fun h1 ↦ by
        rcases hiff.mp h1 with ⟨hs, _⟩ | ⟨_, h⟩
        · exact Fin.zero_ne_one hs.symm
        · exact not_lt_of_gt hp h
      rw [(wsgn_eq_one_or_neg_one M w _).resolve_left hne, realSign_of_pos hp]; norm_num

/-- Crossing-contribution formula
$\mathrm{wsgn}(F)\mathrm{tsgn}(F) = (-1)^s \mathrm{sgn}(\lambda^\sigma_j \det(S_\sigma(M)))$
for $F = \widetilde{\mathcal{F}}(\mathbf{z}, \sigma, j, s)$. -/
theorem wsgn_mul_tsgn_tildeFacet_eq {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    (j : Fin (r + k)) (s : Fin 2) :
    wsgn M w (tildeFacet z σ j s) * tsgn M (tildeFacet z σ j s) =
      (-1 : ℤ) ^ s.val * realSign (lambdaVec M w σ j * (fragmentMatrix M σ).det) := by
  have htsgn : tsgn M (tildeFacet z σ j s) = realSign (fragmentMatrix M σ).det := by
    rcases lt_or_gt_of_ne hσ.ne_zero with hn | hp
    · rw [(tsgn_eq_neg_one_iff_of_det_ne_zero (f := tildeFacet z σ j s) hσ.ne_zero).mpr hn,
        realSign_of_neg hn]
    · rw [(tsgn_eq_one_iff M (tildeFacet z σ j s)).mpr hp, realSign_of_pos hp]
  rw [wsgn_tildeFacet_eq_neg_one_pow_mul_realSign hw z hσ j s, htsgn, realSign_mul, mul_assoc]

/-! ### 2. Kernel Vectors, Up/Down Characterizations, and Projections -/

/-- The `j`-th kernel entry $h_j = \lambda^{\tau \cup j}_j \det(S_{\tau \cup j}(M))$ for
$j \in \widehat{\tau}$. -/
noncomputable def tauKernelEntry {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k))
    (hj : j ∈ complTau hr τ) : ℝ :=
  lambdaVec M w (insertTau hr τ j hj) j * (fragmentMatrix M (insertTau hr τ j hj)).det
theorem tauKernelEntry_def {r k : ℕ} (hr : 0 < r) (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k))
    (hj : j ∈ complTau hr τ) : tauKernelEntry hr M w τ j hj =
      lambdaVec M w (insertTau hr τ j hj) j * (fragmentMatrix M (insertTau hr τ j hj)).det := rfl

/-- Vector $\mathbf{h} \in \mathbb{R}^{k+1}$ indexed by increasing enumeration of
$\widehat{\tau}$. -/
noncomputable def tauKernelVec {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) : Fin (k + 1) → ℝ :=
  fun b ↦ tauKernelEntry hr M w τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
    (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b)
theorem tauKernelVec_def {r k : ℕ} (hr : 0 < r) (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    tauKernelVec hr M w τ = fun b ↦ tauKernelEntry hr M w τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b) := rfl
@[simp, grind =] theorem tauKernelVec_apply {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1)) :
    tauKernelVec hr M w τ b = tauKernelEntry hr M w τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b) := rfl

/-- The `j`-th kernel entry $\overline{h}_j = \lambda^{\gamma \setminus j}_j
\det(S_{\gamma \setminus j}(M))$ for $j \in \gamma$. -/
noncomputable def gammaKernelEntry {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k))
    (hj : j ∈ γ) : ℝ :=
  lambdaVec M w (eraseGamma γ j hj) j * (fragmentMatrix M (eraseGamma γ j hj)).det
theorem gammaKernelEntry_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k))
    (hj : j ∈ γ) : gammaKernelEntry M w γ j hj =
      lambdaVec M w (eraseGamma γ j hj) j * (fragmentMatrix M (eraseGamma γ j hj)).det := rfl

/-- Vector $\overline{\mathbf{h}} \in \mathbb{R}^{r+1}$ indexed by increasing enumeration of
$\gamma$. -/
noncomputable def gammaKernelVec {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) : Fin (r + 1) → ℝ :=
  fun a ↦ gammaKernelEntry M w γ (γ.val.orderEmbOfFin γ.prop a)
    (Finset.orderEmbOfFin_mem γ.val γ.prop a)
theorem gammaKernelVec_def {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    gammaKernelVec M w γ = fun a ↦ gammaKernelEntry M w γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a) := rfl
@[simp, grind =] theorem gammaKernelVec_apply {r k : ℕ} (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1)) :
    gammaKernelVec M w γ a = gammaKernelEntry M w γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a) := rfl

/-- Nonvanishing of `tauKernelEntry` when $S_{\tau \cup \{j\}}(M)$ is invertible and `w` is
generic. -/
theorem tauKernelEntry_ne_zero {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {τ : Set.powersetCard (Fin (r + k)) (r - 1)}
    {j : Fin (r + k)} {hj : j ∈ complTau hr τ}
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    tauKernelEntry hr M w τ j hj ≠ 0 :=
  mul_ne_zero ((isColGeneric_iff_inv_mulVec_ne_zero _ hσ w).mp
    (hw.fragmentMatrix (insertTau hr τ j hj)) j) hσ.ne_zero

/-- Nonvanishing of `gammaKernelEntry` when $S_{\gamma \setminus \{j\}}(M)$ is invertible and `w`
is generic. -/
theorem gammaKernelEntry_ne_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) {γ : Set.powersetCard (Fin (r + k)) (r + 1)}
    {j : Fin (r + k)} {hj : j ∈ γ}
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    gammaKernelEntry M w γ j hj ≠ 0 :=
  mul_ne_zero ((isColGeneric_iff_inv_mulVec_ne_zero _ hσ w).mp
    (hw.fragmentMatrix (eraseGamma γ j hj)) j) hσ.ne_zero

private theorem finset_attach_image_eq_univ_image_orderEmb {n m : ℕ}
    (s : Set.powersetCard (Fin n) m) {α : Type*} [DecidableEq α]
    (g : ∀ j : Fin n, j ∈ s.val → α) :
    s.val.attach.image (fun j ↦ g j.val j.prop) = (Finset.univ : Finset (Fin m)).image fun b ↦
      g (s.val.orderEmbOfFin s.prop b) (Finset.orderEmbOfFin_mem s.val s.prop b) := by
  ext x; simp only [Finset.mem_image, Finset.mem_attach, true_and, Finset.mem_univ, Subtype.exists]
  exact ⟨fun ⟨j, hj, h⟩ ↦ by
      obtain ⟨b, rfl⟩ := (Finset.range_orderEmbOfFin s.val s.prop).symm.subset hj; exact ⟨b, h⟩,
    fun ⟨b, h⟩ ↦ ⟨s.val.orderEmbOfFin s.prop b, Finset.orderEmbOfFin_mem s.val s.prop b, h⟩⟩

private theorem wsgn_mul_tsgn_tildeFacet_pos_neg_iff {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    {σ : Set.powersetCard (Fin (r + k)) r} (hσ : IsUnit (fragmentMatrix M σ).det)
    (j : Fin (r + k)) (s : Fin 2) (hne : lambdaVec M w σ j * (fragmentMatrix M σ).det ≠ 0) :
    (0 < wsgn M w (tildeFacet z σ j s) * tsgn M (tildeFacet z σ j s) ↔
        s = if 0 < lambdaVec M w σ j * (fragmentMatrix M σ).det then 0 else 1) ∧
      (wsgn M w (tildeFacet z σ j s) * tsgn M (tildeFacet z σ j s) < 0 ↔
        s = if lambdaVec M w σ j * (fragmentMatrix M σ).det < 0 then 0 else 1) := by
  rw [wsgn_mul_tsgn_tildeFacet_eq hw z hσ j s]
  rcases Fin.eq_zero_or_eq_succ s with rfl | ⟨s₀, rfl⟩ <;> rcases lt_or_gt_of_ne hne with hn | hp
  · rw [realSign_of_neg hn, ite_eq_right (not_lt_of_gt hn), ite_eq_left hn]; simp
  · rw [realSign_of_pos hp, ite_eq_left hp, ite_eq_right (not_lt_of_gt hp)]; simp
  · rw [show Fin.succ s₀ = (1 : Fin 2) from by rw [Fin.eq_zero s₀]; rfl, realSign_of_neg hn,
      ite_eq_right (not_lt_of_gt hn), ite_eq_left hn]; simp [Fin.zero_ne_one.symm]
  · rw [show Fin.succ s₀ = (1 : Fin 2) from by rw [Fin.eq_zero s₀]; rfl, realSign_of_pos hp,
      ite_eq_left hp, ite_eq_right (not_lt_of_gt hp)]; simp [Fin.zero_ne_one.symm]

private theorem ite_fin2_eq_of_iff {P Q : Prop} [Decidable P] [Decidable Q] (h : P ↔ Q) :
    (if P then (0 : Fin 2) else 1) = if Q then 0 else 1 := by
  by_cases hp : P; · simp [hp, h.mp hp]
  · simp [hp, mt h.mpr hp]

private theorem facetGroup_upDown_image {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (S : Finset (Fin (r + k))) (σ : ∀ j ∈ S, Set.powersetCard (Fin (r + k)) r)
    (hdet : ∀ j (hj : j ∈ S), IsUnit (fragmentMatrix M (σ j hj)).det) (c : ∀ j ∈ S, ℝ)
    (hc : ∀ j hj, c j hj = lambdaVec M w (σ j hj) j * (fragmentMatrix M (σ j hj)).det)
    (hne : ∀ j hj, c j hj ≠ 0) (up : Bool) (T : Finset (FacetIndex r k))
    (hT : ∀ f, f ∈ T ↔ (∃ j, ∃ hj : j ∈ S, ∃ s, f = tildeFacet z (σ j hj) j s) ∧
      if up then 0 < wsgn M w f * tsgn M f else wsgn M w f * tsgn M f < 0) :
    T = S.attach.image fun j ↦ tildeFacet z (σ j.val j.prop) j.val
      (if (if up then 0 < c j.val j.prop else c j.val j.prop < 0) then 0 else 1) := by
  classical
  ext f; rw [hT]; simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨⟨j, hj, s, rfl⟩, hp⟩
    have hiff := wsgn_mul_tsgn_tildeFacet_pos_neg_iff hw z (hdet j hj) j s (hc j hj ▸ hne j hj)
    refine ⟨j, hj, ?_⟩
    cases up <;> [rw [hiff.2.mp hp]; rw [hiff.1.mp hp]] <;> dsimp <;> congr 1 <;>
      exact ite_fin2_eq_of_iff (by rw [hc j hj]; rfl)
  · rintro ⟨j, hj, rfl⟩
    let s : Fin 2 := if (if up then 0 < c j hj else c j hj < 0) then 0 else 1
    have hiff := wsgn_mul_tsgn_tildeFacet_pos_neg_iff hw z (hdet j hj) j s (hc j hj ▸ hne j hj)
    refine ⟨⟨j, hj, s, rfl⟩, ?_⟩
    cases up <;> [refine hiff.2.mpr ?_; refine hiff.1.mpr ?_] <;>
      exact ite_fin2_eq_of_iff (by rw [hc j hj]; rfl)

/-- Alternate characterization of $\mathbf{F}^\uparrow(\mathbf{z}, \tau)$ in terms of the sign
of `tauKernelEntry`. -/
theorem facetGroupTauUp_eq_image {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    facetGroupTauUp hr M w z τ = (complTau hr τ).val.attach.image fun j ↦
      tildeFacet z (insertTau hr τ j.val j.prop) j.val
        (if 0 < tauKernelEntry hr M w τ j.val j.prop then 0 else 1) :=
  facetGroup_upDown_image hw z _ _ hdet _ (fun _ _ ↦ rfl)
    (fun _ hj ↦ tauKernelEntry_ne_zero hr hw (hdet _ hj)) true _ fun f ↦ by
      simp only [mem_facetGroupTauUp_iff, mem_facetGroupTau_iff]; rfl

/-- Alternate characterization of $\mathbf{F}^\downarrow(\mathbf{z}, \tau)$ in terms of the sign
of `tauKernelEntry`. -/
theorem facetGroupTauDown_eq_image {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    facetGroupTauDown hr M w z τ = (complTau hr τ).val.attach.image fun j ↦
      tildeFacet z (insertTau hr τ j.val j.prop) j.val
        (if tauKernelEntry hr M w τ j.val j.prop < 0 then 0 else 1) :=
  facetGroup_upDown_image hw z _ _ hdet _ (fun _ _ ↦ rfl)
    (fun _ hj ↦ tauKernelEntry_ne_zero hr hw (hdet _ hj)) false _ fun f ↦ by
      simp only [mem_facetGroupTauDown_iff, mem_facetGroupTau_iff]; rfl

/-- `Fin (k + 1)`-indexed image form of `facetGroupTauUp_eq_image`. -/
theorem facetGroupTauUp_eq_image_fin {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    facetGroupTauUp hr M w z τ = (Finset.univ : Finset (Fin (k + 1))).image fun b ↦
      let j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
      let hj := Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b
      tildeFacet z (insertTau hr τ j hj) j (if 0 < tauKernelVec hr M w τ b then 0 else 1) := by
  rw [facetGroupTauUp_eq_image hr hw z τ hdet]
  exact finset_attach_image_eq_univ_image_orderEmb (complTau hr τ) fun j hj ↦
    tildeFacet z (insertTau hr τ j hj) j (if 0 < tauKernelEntry hr M w τ j hj then 0 else 1)

/-- `Fin (k + 1)`-indexed image form of `facetGroupTauDown_eq_image`. -/
theorem facetGroupTauDown_eq_image_fin {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    facetGroupTauDown hr M w z τ = (Finset.univ : Finset (Fin (k + 1))).image fun b ↦
      let j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
      let hj := Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b
      tildeFacet z (insertTau hr τ j hj) j (if tauKernelVec hr M w τ b < 0 then 0 else 1) := by
  rw [facetGroupTauDown_eq_image hr hw z τ hdet]
  exact finset_attach_image_eq_univ_image_orderEmb (complTau hr τ) fun j hj ↦
    tildeFacet z (insertTau hr τ j hj) j (if tauKernelEntry hr M w τ j hj < 0 then 0 else 1)

/-- Alternate characterization of $\overline{\mathbf{F}}^\uparrow(\mathbf{z}, \gamma)$ in terms
of the sign of `gammaKernelEntry`. -/
theorem facetGroupGammaUp_eq_image {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    facetGroupGammaUp M w z γ = γ.val.attach.image fun j ↦
      tildeFacet z (eraseGamma γ j.val j.prop) j.val
        (if 0 < gammaKernelEntry M w γ j.val j.prop then 0 else 1) :=
  facetGroup_upDown_image hw z _ _ hdet _ (fun _ _ ↦ rfl)
    (fun _ hj ↦ gammaKernelEntry_ne_zero hw (hdet _ hj)) true _ fun f ↦ by
      simp only [mem_facetGroupGammaUp_iff, mem_facetGroupGamma_iff]; rfl

/-- Alternate characterization of $\overline{\mathbf{F}}^\downarrow(\mathbf{z}, \gamma)$ in terms
of the sign of `gammaKernelEntry`. -/
theorem facetGroupGammaDown_eq_image {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    facetGroupGammaDown M w z γ = γ.val.attach.image fun j ↦
      tildeFacet z (eraseGamma γ j.val j.prop) j.val
        (if gammaKernelEntry M w γ j.val j.prop < 0 then 0 else 1) :=
  facetGroup_upDown_image hw z _ _ hdet _ (fun _ _ ↦ rfl)
    (fun _ hj ↦ gammaKernelEntry_ne_zero hw (hdet _ hj)) false _ fun f ↦ by
      simp only [mem_facetGroupGammaDown_iff, mem_facetGroupGamma_iff]; rfl

/-- `Fin (r + 1)`-indexed image form of `facetGroupGammaUp_eq_image`. -/
theorem facetGroupGammaUp_eq_image_fin {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    facetGroupGammaUp M w z γ = (Finset.univ : Finset (Fin (r + 1))).image fun a ↦
      let j := γ.val.orderEmbOfFin γ.prop a
      let hj := Finset.orderEmbOfFin_mem γ.val γ.prop a
      tildeFacet z (eraseGamma γ j hj) j (if 0 < gammaKernelVec M w γ a then 0 else 1) := by
  rw [facetGroupGammaUp_eq_image hw z γ hdet]
  exact finset_attach_image_eq_univ_image_orderEmb γ fun j hj ↦
    tildeFacet z (eraseGamma γ j hj) j (if 0 < gammaKernelEntry M w γ j hj then 0 else 1)

/-- `Fin (r + 1)`-indexed image form of `facetGroupGammaDown_eq_image`. -/
theorem facetGroupGammaDown_eq_image_fin {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    facetGroupGammaDown M w z γ = (Finset.univ : Finset (Fin (r + 1))).image fun a ↦
      let j := γ.val.orderEmbOfFin γ.prop a
      let hj := Finset.orderEmbOfFin_mem γ.val γ.prop a
      tildeFacet z (eraseGamma γ j hj) j (if gammaKernelVec M w γ a < 0 then 0 else 1) := by
  rw [facetGroupGammaDown_eq_image hw z γ hdet]
  exact finset_attach_image_eq_univ_image_orderEmb γ fun j hj ↦
    tildeFacet z (eraseGamma γ j hj) j (if gammaKernelEntry M w γ j hj < 0 then 0 else 1)

private theorem orderEmbOfFin_comp_succAbove {n m : ℕ} (s : Set.powersetCard (Fin n) (m + 1))
    (b : Fin (m + 1)) (hcard : (s.val.erase (s.val.orderEmbOfFin s.prop b)).card = m) (c : Fin m) :
    s.val.orderEmbOfFin s.prop (b.succAbove c) =
      (s.val.erase (s.val.orderEmbOfFin s.prop b)).orderEmbOfFin hcard c := by
  let f : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun c ↦ s.val.orderEmbOfFin s.prop (b.succAbove c))
    ((s.val.orderEmbOfFin s.prop).strictMono.comp (Fin.strictMono_succAbove b))
  exact congrArg (fun (e : Fin m ↪o Fin n) ↦ e c) <|
    Finset.orderEmbOfFin_unique' (s := s.val.erase (s.val.orderEmbOfFin s.prop b))
      hcard (f := f) fun c ↦ Finset.mem_erase.mpr
        ⟨fun h ↦ Fin.succAbove_ne b c ((s.val.orderEmbOfFin s.prop).injective h),
          Finset.orderEmbOfFin_mem s.val s.prop (b.succAbove c)⟩

/-- Deleting column `b` of $\overline{C}_{\widehat{\tau}}(M)$ equals
$\overline{C}_{\widehat{\tau} \setminus \{j\}}(M)$. -/
theorem botSubmatrix_complTau_submatrix_succAbove {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1)) :
    (botSubmatrix M (complTau hr τ)).submatrix id b.succAbove =
      botSubmatrix M (eraseComplTau hr τ
        ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b)) := by
  ext row c; simp only [Matrix.submatrix_apply, id_eq, botSubmatrix_apply]
  rw [orderEmbOfFin_comp_succAbove (complTau hr τ) b (eraseComplTau hr τ _
    (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b)).prop c]; rfl

/-- Deleting column `a` of $C_\gamma(M)$ equals $C_{\gamma \setminus \{j\}}(M)$. -/
theorem topSubmatrix_gamma_submatrix_succAbove {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1)) :
    (topSubmatrix M γ).submatrix id a.succAbove = topSubmatrix M (eraseGamma γ
      (γ.val.orderEmbOfFin γ.prop a) (Finset.orderEmbOfFin_mem γ.val γ.prop a)) := by
  ext row c; simp only [Matrix.submatrix_apply, id_eq, topSubmatrix_apply]
  rw [orderEmbOfFin_comp_succAbove γ a
    (eraseGamma γ _ (Finset.orderEmbOfFin_mem γ.val γ.prop a)).prop c]; rfl

private theorem image_add_comm {α : Type*} [AddCommMonoid α] (S : Set α) (u v : α) :
    (· + u) '' ((· + v) '' S) = (· + v) '' ((· + u) '' S) := by
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, h1⟩, h2⟩ ↦ ⟨y + u, ⟨y, hy, rfl⟩, by rw [← h2, ← h1]; abel⟩,
    fun ⟨_, ⟨y, hy, h1⟩, h2⟩ ↦ ⟨y + v, ⟨y, hy, rfl⟩, by rw [← h2, ← h1]; abel⟩⟩

private theorem image_sub_image_add {α : Type*} [AddCommGroup α] (S : Set α) (v : α) :
    (· - v) '' ((· + v) '' S) = S := by
  ext x; simp only [Set.mem_image]
  exact ⟨fun ⟨_, ⟨y, hy, h1⟩, h2⟩ ↦ by rw [← h2, ← h1, add_sub_cancel_right]; exact hy,
    fun hx ↦ ⟨x + v, ⟨x, hx, rfl⟩, add_sub_cancel_right x v⟩⟩

private theorem projLast_tau_aux {r k : ℕ} (hr : 0 < r) {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1))
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))).det)
    (u : Fin (k + 1) → ℝ) (hu : u b ≠ 0) :
    projLast '' facetSet M w (tildeFacet z (insertTau hr τ
        ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (if u b < 0 then 0 else 1)) = (· + projLast (M *ᵥ intVec z)) ''
      doubleCoverPiece (botSubmatrix M (complTau hr τ)) (wLast w) u b := by
  set j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
  set hj := Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b
  have hmem : j ∈ (insertTau hr τ j hj).val := Finset.mem_insert_self j τ.val
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [ite_eq_left hn, projLast_tildeFacet_zero_insertTau hr hw z τ j hj hσ,
      doubleCoverPiece_of_neg _ _ hn, botSubmatrix_complTau_submatrix_succAbove]
  · rw [ite_eq_right (not_lt_of_gt hp), projLast_tildeFacet_one, ite_eq_left hmem,
      projLast_tildeFacet_zero_insertTau hr hw z τ j hj hσ, doubleCoverPiece_of_pos _ _ hp,
      botSubmatrix_complTau_submatrix_succAbove, col_botSubmatrix]
    exact image_add_comm _ (colLastNeg M j) (projLast (M *ᵥ intVec z))

private theorem projFirst_gamma_aux {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1))
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a))).det)
    (u : Fin (r + 1) → ℝ) (hu : u a ≠ 0) :
    projFirst '' facetSet M w (tildeFacet z (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
        (Finset.orderEmbOfFin_mem γ.val γ.prop a))
      (γ.val.orderEmbOfFin γ.prop a) (if u a < 0 then 0 else 1)) =
      (· + projFirst (M *ᵥ intVec z)) '' doubleCoverPiece (topSubmatrix M γ) (wFirst w) u a := by
  set j := γ.val.orderEmbOfFin γ.prop a; set hj := Finset.orderEmbOfFin_mem γ.val γ.prop a
  have hnot : j ∉ (eraseGamma γ j hj).val := Finset.notMem_erase j γ.val
  rcases lt_or_gt_of_ne hu with hn | hp
  · rw [ite_eq_left hn, projFirst_tildeFacet_zero_eraseGamma hw z γ j hj hσ,
      doubleCoverPiece_of_neg _ _ hn, topSubmatrix_gamma_submatrix_succAbove]
  · rw [ite_eq_right (not_lt_of_gt hp), projFirst_tildeFacet_one, ite_eq_right hnot,
      projFirst_tildeFacet_zero_eraseGamma hw z γ j hj hσ, doubleCoverPiece_of_pos _ _ hp,
      topSubmatrix_gamma_submatrix_succAbove, col_topSubmatrix]
    exact image_add_comm _ (colFirst M j) (projFirst (M *ᵥ intVec z))

/-- Projection onto the last $k$ coordinates of the $b$-th upward facet in
$\mathbf{F}^\uparrow(\mathbf{z}, \tau)$ equals the translated `doubleCoverPiece` for
$-\mathbf{h}$. -/
theorem projLast_facetSet_tauUp {r k : ℕ} (hr : 0 < r) {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1))
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))).det) :
    projLast '' facetSet M w (tildeFacet z (insertTau hr τ
        ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (if 0 < tauKernelVec hr M w τ b then 0 else 1)) = (· + projLast (M *ᵥ intVec z)) ''
      doubleCoverPiece (botSubmatrix M (complTau hr τ)) (wLast w) (-tauKernelVec hr M w τ) b := by
  simpa only [Pi.neg_apply, neg_lt_zero] using projLast_tau_aux hr hw z τ b hσ
    (-tauKernelVec hr M w τ) (neg_ne_zero.mpr (tauKernelEntry_ne_zero hr hw hσ))

/-- Projection onto the last $k$ coordinates of the $b$-th downward facet in
$\mathbf{F}^\downarrow(\mathbf{z}, \tau)$ equals the translated `doubleCoverPiece` for
$\mathbf{h}$. -/
theorem projLast_facetSet_tauDown {r k : ℕ} (hr : 0 < r) {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1))
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))).det) :
    projLast '' facetSet M w (tildeFacet z (insertTau hr τ
        ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (if tauKernelVec hr M w τ b < 0 then 0 else 1)) = (· + projLast (M *ᵥ intVec z)) ''
      doubleCoverPiece (botSubmatrix M (complTau hr τ)) (wLast w) (tauKernelVec hr M w τ) b :=
  projLast_tau_aux hr hw z τ b hσ (tauKernelVec hr M w τ) (tauKernelEntry_ne_zero hr hw hσ)

/-- Shifted projection onto the last $k$ coordinates of the $b$-th upward facet in
$\mathbf{F}^\uparrow(\mathbf{z}, \tau)$. -/
theorem sub_projLast_facetSet_tauUp {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1))
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))).det) :
    (· - projLast (M *ᵥ intVec z)) '' (projLast '' facetSet M w (tildeFacet z
      (insertTau hr τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (if 0 < tauKernelVec hr M w τ b then 0 else 1))) =
      doubleCoverPiece (botSubmatrix M (complTau hr τ)) (wLast w) (-tauKernelVec hr M w τ) b := by
  rw [projLast_facetSet_tauUp hr hw z τ b hσ]; exact image_sub_image_add _ _

/-- Shifted projection onto the last $k$ coordinates of the $b$-th downward facet in
$\mathbf{F}^\downarrow(\mathbf{z}, \tau)$. -/
theorem sub_projLast_facetSet_tauDown {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (b : Fin (k + 1))
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))).det) :
    (· - projLast (M *ᵥ intVec z)) '' (projLast '' facetSet M w (tildeFacet z
      (insertTau hr τ ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
        (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b))
      ((complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b)
      (if tauKernelVec hr M w τ b < 0 then 0 else 1))) =
      doubleCoverPiece (botSubmatrix M (complTau hr τ)) (wLast w) (tauKernelVec hr M w τ) b := by
  rw [projLast_facetSet_tauDown hr hw z τ b hσ]; exact image_sub_image_add _ _

/-- Projection onto the first $r$ coordinates of the $a$-th upward facet in
$\overline{\mathbf{F}}^\uparrow(\mathbf{z}, \gamma)$ equals the translated `doubleCoverPiece`
for $-\overline{\mathbf{h}}$. -/
theorem projFirst_facetSet_gammaUp {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1))
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a))).det) :
    projFirst '' facetSet M w (tildeFacet z (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
        (Finset.orderEmbOfFin_mem γ.val γ.prop a))
      (γ.val.orderEmbOfFin γ.prop a) (if 0 < gammaKernelVec M w γ a then 0 else 1)) =
      (· + projFirst (M *ᵥ intVec z)) ''
        doubleCoverPiece (topSubmatrix M γ) (wFirst w) (-gammaKernelVec M w γ) a := by
  simpa only [Pi.neg_apply, neg_lt_zero] using projFirst_gamma_aux hw z γ a hσ
    (-gammaKernelVec M w γ) (neg_ne_zero.mpr (gammaKernelEntry_ne_zero hw hσ))

/-- Projection onto the first $r$ coordinates of the $a$-th downward facet in
$\overline{\mathbf{F}}^\downarrow(\mathbf{z}, \gamma)$ equals the translated `doubleCoverPiece`
for $\overline{\mathbf{h}}$. -/
theorem projFirst_facetSet_gammaDown {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1))
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a))).det) :
    projFirst '' facetSet M w (tildeFacet z (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
        (Finset.orderEmbOfFin_mem γ.val γ.prop a))
      (γ.val.orderEmbOfFin γ.prop a) (if gammaKernelVec M w γ a < 0 then 0 else 1)) =
      (· + projFirst (M *ᵥ intVec z)) ''
        doubleCoverPiece (topSubmatrix M γ) (wFirst w) (gammaKernelVec M w γ) a :=
  projFirst_gamma_aux hw z γ a hσ (gammaKernelVec M w γ) (gammaKernelEntry_ne_zero hw hσ)

/-- Shifted version of `projFirst_facetSet_gammaUp`. -/
theorem sub_projFirst_facetSet_gammaUp {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1))
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a))).det) :
    (· - projFirst (M *ᵥ intVec z)) '' (projFirst '' facetSet M w (tildeFacet z
      (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a) (Finset.orderEmbOfFin_mem γ.val γ.prop a))
      (γ.val.orderEmbOfFin γ.prop a) (if 0 < gammaKernelVec M w γ a then 0 else 1))) =
      doubleCoverPiece (topSubmatrix M γ) (wFirst w) (-gammaKernelVec M w γ) a := by
  rw [projFirst_facetSet_gammaUp hw z γ a hσ]; exact image_sub_image_add _ _

/-- Shifted version of `projFirst_facetSet_gammaDown`. -/
theorem sub_projFirst_facetSet_gammaDown {r k : ℕ} {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ}
    {w : Fin (r + k) → ℝ} (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (a : Fin (r + 1))
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a)
      (Finset.orderEmbOfFin_mem γ.val γ.prop a))).det) :
    (· - projFirst (M *ᵥ intVec z)) '' (projFirst '' facetSet M w (tildeFacet z
      (eraseGamma γ (γ.val.orderEmbOfFin γ.prop a) (Finset.orderEmbOfFin_mem γ.val γ.prop a))
      (γ.val.orderEmbOfFin γ.prop a) (if gammaKernelVec M w γ a < 0 then 0 else 1))) =
      doubleCoverPiece (topSubmatrix M γ) (wFirst w) (gammaKernelVec M w γ) a := by
  rw [projFirst_facetSet_gammaDown hw z γ a hσ]; exact image_sub_image_add _ _

end Papers.arxiv_2307_07900
