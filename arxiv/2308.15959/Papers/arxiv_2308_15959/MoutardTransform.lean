module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v1),
   https://arxiv.org/abs/2308.15959v1, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15959.HyperbolicSurfaces

import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# The Moutard Transformation, Weingarten Congruence, and Permutability

Formalization of Section 2.2 of Adam Doliwa,
*Bäcklund transformations as integrable discretization. The geometric approach*
(`arXiv:2308.15959v1`, `OCNMP_Special_1_Doliwa.tex`, lines 345–442) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_15959.IsMoutardTransformOn`,
  `Papers.arxiv_2308_15959.moutardTransform_compatibility`,
  `Papers.arxiv_2308_15959.exists_moutardTransform_on_rect`, and
  `Papers.arxiv_2308_15959.exists_scalarMoutardTransform_on_rect`: the first-order Moutard
  transformation PDE system, its Frobenius compatibility, and local existence on open convex
  rectangles.
* `Papers.arxiv_2308_15959.moutardTransform_potential_eq`,
  `Papers.arxiv_2308_15959.moutardTransform_eq`, and
  `Papers.arxiv_2308_15959.moutardTransform_involution`: invariance of the Moutard equation with
  transformed potential $\hat{f} = \hat{\theta}_{,uv} / \hat{\theta}$ ($\hat{\theta} = \theta^{-1}$)
  and involution property.
* `Papers.arxiv_2308_15959.weingartenTransform`,
  `Papers.arxiv_2308_15959.weingartenTransform_lelieuvre`,
  `Papers.arxiv_2308_15959.weingartenTransform_isAsymptoticSurface`, and
  `Papers.arxiv_2308_15959.weingartenTransform_tangency`: the Weingarten transform
  $\hat{\boldsymbol{r}} = \boldsymbol{r} + \hat{\boldsymbol{\nu}} \times \boldsymbol{\nu}$, its
  Lelieuvre representation, preservation of asymptotic coordinates, and tangency of the congruence
  lines $\langle \boldsymbol{r}, \hat{\boldsymbol{r}} \rangle$ to both surfaces.
* `Papers.arxiv_2308_15959.moutardPermutability_potential_deriv_zero`,
  `Papers.arxiv_2308_15959.moutardPermutability_potential_const`,
  `Papers.arxiv_2308_15959.moutardPermutability`, and
  `Papers.arxiv_2308_15959.weingartenPermutability`: constancy of
  $\theta^1 \theta^{2\{1\}} + \theta^2 \theta^{1\{2\}}$ and Bianchi-type algebraic superposition
  formulas for iterated Moutard and Weingarten transformations.
* `Papers.arxiv_2308_15959.saddle_moutard_weingarten_witness`: explicit rational curved Moutard
  and Weingarten transformation and permutability witness on `saddleSurface`.

## Source correspondence

* Section 2.2 (`OCNMP_Special_1_Doliwa.tex`, lines 345–442):
  * Eqs. `(2.8)`–`(2.9)`: `IsMoutardTransformOn`, `moutardTransform_compatibility`,
    `exists_moutardTransform_on_rect`, `exists_scalarMoutardTransform_on_rect`.
  * Theorem 2.1, Eq. `(2.10)`: `moutardTransform_potential_eq`, `moutardTransform_eq`.
  * Corollary 2.2: `moutardTransform_involution`.
  * Corollary 2.3, Eq. `(2.12)`, and Remark (lines 398–401):
    `weingartenTransform`, `weingartenTransform_lelieuvre`,
    `weingartenTransform_isAsymptoticSurface`, `weingartenTransform_tangency`.
  * Eqs. `(2.13)`–`(2.15)`: `moutardPermutability_potential_deriv_zero`,
    `moutardPermutability_potential_const`.
  * Theorem 2.4, Eq. `(2.16)`: `moutardPermutability`.
  * Corollary 2.5, Eq. `(2.17)`: `weingartenPermutability`.
-/

public section

open Filter Matrix Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2308_15959

/-! ### 1. Local Cross-Product and Planar Calculus Helpers -/

section Helpers

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[local simp] private lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; simp [cross3_def]

private lemma cross3_anticomm (u v : EuclideanSpace ℝ (Fin 3)) : cross3 u v = -cross3 v u := by
  rw [cross3_def, cross3_def, ← WithLp.toLp_neg, cross_anticomm]

@[local simp] private lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by ext i; simp [cross3_def]

@[local simp] private lemma cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext i; simp [cross3_def, map_smul]

private lemma cross3_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by ext i; simp [cross3_def]

private lemma cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by ext i; simp [cross3_def, map_add]

private lemma cross3_sub_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u - v) w = cross3 u w - cross3 v w := by ext i; simp [cross3_def]

private lemma cross3_sub_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v - w) = cross3 u v - cross3 u w := by ext i; simp [cross3_def, map_sub]

@[local simp] private lemma inner_self_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

@[local simp] private lemma inner_cross3_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

@[local simp] private lemma inner_cross3_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫ = 0 := by rw [real_inner_comm, inner_self_cross3]

@[local simp] private lemma inner_cross3_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫ = 0 := by rw [real_inner_comm, inner_cross3_self]

private noncomputable def coordProj (i : Fin 3) : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
  PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i

private lemma ext_fin3 {u v : EuclideanSpace ℝ (Fin 3)}
    (h0 : u 0 = v 0) (h1 : u 1 = v 1) (h2 : u 2 = v 2) : u = v := by
  ext i; fin_cases i
  · exact h0
  · exact h1
  · exact h2

@[local simp] private lemma vec3_val_two {α : Type*} (a b c : α) :
    ![a, b, c] (2 : Fin 3) = c := rfl

private lemma hasDerivAt_euclidean_iff {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ} :
    HasDerivAt f f' t ↔ ∀ i : Fin 3, HasDerivAt (fun s ↦ f s i) (f' i) t := by
  refine ⟨fun h i ↦ (coordProj i).hasFDerivAt.comp_hasDerivAt t h, fun h ↦ ?_⟩
  have hf : f = fun s ↦ ∑ i : Fin 3, f s i • EuclideanSpace.single i (1 : ℝ) := by
    ext s i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  have hf' : f' = ∑ i : Fin 3, f' i • EuclideanSpace.single i (1 : ℝ) := by
    ext i; fin_cases i <;> simp [Fin.sum_univ_three, EuclideanSpace.single]
  rw [hf, hf']
  exact HasDerivAt.fun_sum fun i _ ↦ (h i).smul_const (EuclideanSpace.single i (1 : ℝ))

private lemma hasDerivAt_euclidean3 {f : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (h0 : HasDerivAt (fun s ↦ f s 0) (f' 0) t)
    (h1 : HasDerivAt (fun s ↦ f s 1) (f' 1) t)
    (h2 : HasDerivAt (fun s ↦ f s 2) (f' 2) t) :
    HasDerivAt f f' t := by
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

private lemma hasDerivAt_cross3 {f g : ℝ → EuclideanSpace ℝ (Fin 3)}
    {f' g' : EuclideanSpace ℝ (Fin 3)} {t : ℝ}
    (hf : HasDerivAt f f' t) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s ↦ cross3 (f s) (g s)) (cross3 f' (g t) + cross3 (f t) g') t := by
  have hfi := hasDerivAt_euclidean_iff.mp hf
  have hgi := hasDerivAt_euclidean_iff.mp hg
  refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
  fin_cases i
  · exact (((hfi 1).mul (hgi 2)).sub ((hfi 2).mul (hgi 1))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [ofLp_cross3, cross_apply]) |>.congr_deriv
      (by simp [ofLp_cross3, cross_apply]; ring)
  · exact (((hfi 2).mul (hgi 0)).sub ((hfi 0).mul (hgi 2))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [ofLp_cross3, cross_apply]) |>.congr_deriv
      (by simp [ofLp_cross3, cross_apply]; ring)
  · exact (((hfi 0).mul (hgi 1)).sub ((hfi 1).mul (hgi 0))).congr_of_eventuallyEq
      (Eventually.of_forall fun s ↦ by simp [ofLp_cross3, cross_apply]) |>.congr_deriv
      (by simp [ofLp_cross3, cross_apply]; ring)

private lemma contDiffOn_cross3 {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ n F Ω) (hG : ContDiffOn ℝ n G Ω) :
    ContDiffOn ℝ n (fun q ↦ cross3 (F q) (G q)) Ω := by
  have hcoord : ∀ i : Fin 3, ContDiffOn ℝ n (fun q ↦ F q i) Ω := fun i ↦
    (coordProj i).contDiff.comp_contDiffOn hF
  have hgcoord : ∀ i : Fin 3, ContDiffOn ℝ n (fun q ↦ G q i) Ω := fun i ↦
    (coordProj i).contDiff.comp_contDiffOn hG
  have heq : (fun q ↦ cross3 (F q) (G q)) =
      fun q ↦ WithLp.toLp 2 (WithLp.ofLp (F q) ⨯₃ WithLp.ofLp (G q)) :=
    funext fun q ↦ cross3_def (F q) (G q)
  rw [heq]
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((hcoord 1).mul (hgcoord 2)).sub ((hcoord 2).mul (hgcoord 1))
  · exact ((hcoord 2).mul (hgcoord 0)).sub ((hcoord 0).mul (hgcoord 2))
  · exact ((hcoord 0).mul (hgcoord 1)).sub ((hcoord 1).mul (hgcoord 0))

private lemma partialFst_proj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (i : Fin 3) :
    partialFst (fun q ↦ F q i) p = partialFst F p i :=
  ((coordProj i).hasFDerivAt.comp_hasDerivAt p.1
    (hF.differentiableAt_fst hΩ le_rfl hp).hasDerivAt).deriv

private lemma partialSnd_proj {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} (hF : ContDiffOn ℝ 1 F Ω)
    {p : ℝ × ℝ} (hp : p ∈ Ω) (i : Fin 3) :
    partialSnd (fun q ↦ F q i) p = partialSnd F p i :=
  ((coordProj i).hasFDerivAt.comp_hasDerivAt p.2
    (hF.differentiableAt_snd hΩ le_rfl hp).hasDerivAt).deriv

private lemma partialFst_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F Ω) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (partialFst F) Ω := by
  have hF' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F Ω := by simpa [Nat.cast_add] using hF
  exact hF'.partialFst hΩ

private lemma partialSnd_cd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (k : ℕ) {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {F : ℝ × ℝ → E}
    (hF : ContDiffOn ℝ ((k + 1 : ℕ) : WithTop ℕ∞) F Ω) :
    ContDiffOn ℝ (k : WithTop ℕ∞) (partialSnd F) Ω := by
  have hF' : ContDiffOn ℝ ((k : WithTop ℕ∞) + 1) F Ω := by simpa [Nat.cast_add] using hF
  exact hF'.partialSnd hΩ

private lemma contDiffOn_partialFst_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ 1 c Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ c q • F q) p = partialFst c p • F p + c p • partialFst F p :=
  partialFst_smul (hc.differentiableAt_fst hΩ le_rfl hp) (hF.differentiableAt_fst hΩ le_rfl hp)

private lemma contDiffOn_partialSnd_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {c : ℝ × ℝ → ℝ} {F : ℝ × ℝ → E}
    (hc : ContDiffOn ℝ 1 c Ω) (hF : ContDiffOn ℝ 1 F Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ c q • F q) p = partialSnd c p • F p + c p • partialSnd F p :=
  partialSnd_smul (hc.differentiableAt_snd hΩ le_rfl hp) (hF.differentiableAt_snd hΩ le_rfl hp)

private lemma contDiffOn_partialFst_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a b : ℝ × ℝ → ℝ} {F G : ℝ × ℝ → E}
    (ha : ContDiffOn ℝ 1 a Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ a q • F q + b q • G q) p =
      (partialFst a p • F p + a p • partialFst F p) +
        (partialFst b p • G p + b p • partialFst G p) := by
  rw [partialFst_add
      ((ha.differentiableAt_fst hΩ le_rfl hp).smul (hF.differentiableAt_fst hΩ le_rfl hp))
      ((hb.differentiableAt_fst hΩ le_rfl hp).smul (hG.differentiableAt_fst hΩ le_rfl hp)),
    contDiffOn_partialFst_smul hΩ ha hF hp, contDiffOn_partialFst_smul hΩ hb hG hp]

private lemma contDiffOn_partialSnd_smul_add_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a b : ℝ × ℝ → ℝ} {F G : ℝ × ℝ → E}
    (ha : ContDiffOn ℝ 1 a Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ a q • F q + b q • G q) p =
      (partialSnd a p • F p + a p • partialSnd F p) +
        (partialSnd b p • G p + b p • partialSnd G p) := by
  rw [partialSnd_add
      ((ha.differentiableAt_snd hΩ le_rfl hp).smul (hF.differentiableAt_snd hΩ le_rfl hp))
      ((hb.differentiableAt_snd hΩ le_rfl hp).smul (hG.differentiableAt_snd hΩ le_rfl hp)),
    contDiffOn_partialSnd_smul hΩ ha hF hp, contDiffOn_partialSnd_smul hΩ hb hG hp]

private lemma contDiffOn_partialFst_smul_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a b : ℝ × ℝ → ℝ} {F G : ℝ × ℝ → E}
    (ha : ContDiffOn ℝ 1 a Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ a q • F q - b q • G q) p =
      (partialFst a p • F p + a p • partialFst F p) -
        (partialFst b p • G p + b p • partialFst G p) := by
  rw [partialFst_sub
      ((ha.differentiableAt_fst hΩ le_rfl hp).smul (hF.differentiableAt_fst hΩ le_rfl hp))
      ((hb.differentiableAt_fst hΩ le_rfl hp).smul (hG.differentiableAt_fst hΩ le_rfl hp)),
    contDiffOn_partialFst_smul hΩ ha hF hp, contDiffOn_partialFst_smul hΩ hb hG hp]

private lemma contDiffOn_partialSnd_smul_sub_smul {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω) {a b : ℝ × ℝ → ℝ} {F G : ℝ × ℝ → E}
    (ha : ContDiffOn ℝ 1 a Ω) (hF : ContDiffOn ℝ 1 F Ω)
    (hb : ContDiffOn ℝ 1 b Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ a q • F q - b q • G q) p =
      (partialSnd a p • F p + a p • partialSnd F p) -
        (partialSnd b p • G p + b p • partialSnd G p) := by
  rw [partialSnd_sub
      ((ha.differentiableAt_snd hΩ le_rfl hp).smul (hF.differentiableAt_snd hΩ le_rfl hp))
      ((hb.differentiableAt_snd hΩ le_rfl hp).smul (hG.differentiableAt_snd hΩ le_rfl hp)),
    contDiffOn_partialSnd_smul hΩ ha hF hp, contDiffOn_partialSnd_smul hΩ hb hG hp]

private lemma contDiffOn_partialFst_cross3 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (fun q ↦ cross3 (F q) (G q)) p =
      cross3 (partialFst F p) (G p) + cross3 (F p) (partialFst G p) :=
  (hasDerivAt_cross3 (hF.differentiableAt_fst hΩ le_rfl hp).hasDerivAt
    (hG.differentiableAt_fst hΩ le_rfl hp).hasDerivAt).deriv

private lemma contDiffOn_partialSnd_cross3 {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ 1 F Ω) (hG : ContDiffOn ℝ 1 G Ω) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (fun q ↦ cross3 (F q) (G q)) p =
      cross3 (partialSnd F p) (G p) + cross3 (F p) (partialSnd G p) :=
  (hasDerivAt_cross3 (hF.differentiableAt_snd hΩ le_rfl hp).hasDerivAt
    (hG.differentiableAt_snd hΩ le_rfl hp).hasDerivAt).deriv

private lemma exists_vector_potential_of_closed_rect {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J) (w₀ : EuclideanSpace ℝ (Fin 3))
    {P Q : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hP : ContDiffOn ℝ n P (I ×ˢ J)) (hQ : ContDiffOn ℝ n Q (I ×ˢ J))
    (hclosed : ∀ p ∈ I ×ˢ J, partialSnd P p = partialFst Q p) :
    ∃ W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ (n + 1 : ℕ∞) W (I ×ˢ J) ∧
      W (z₀, y₀) = w₀ ∧
      (∀ p ∈ I ×ˢ J, partialFst W p = P p) ∧
      (∀ p ∈ I ×ˢ J, partialSnd W p = Q p) := by
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hP1 : ContDiffOn ℝ 1 P (I ×ˢ J) := hP.of_le hn'
  have hQ1 : ContDiffOn ℝ 1 Q (I ×ˢ J) := hQ.of_le hn'
  have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
  have hcomp : ∀ i : Fin 3,
      ∃ Φ : ℝ × ℝ → ℝ, ContDiffOn ℝ (n + 1 : ℕ∞) Φ (I ×ˢ J) ∧
        Φ (z₀, y₀) = w₀ i ∧
        (∀ p ∈ I ×ˢ J, partialFst Φ p = P p i) ∧
        (∀ p ∈ I ×ˢ J, partialSnd Φ p = Q p i) := by
    intro i
    refine exists_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀ (c₀ := w₀ i)
      ((coordProj i).contDiff.comp_contDiffOn hP) ((coordProj i).contDiff.comp_contDiffOn hQ) ?_
    intro p hp
    rw [partialSnd_proj hIJ hP1 hp i, partialFst_proj hIJ hQ1 hp i, hclosed p hp]
  choose Φ hΦ_cd hΦ_init hΦ_fst hΦ_snd using hcomp
  let W : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p ↦ WithLp.toLp 2 (fun i ↦ Φ i p)
  have hW_cd : ContDiffOn ℝ (n + 1 : ℕ∞) W (I ×ˢ J) :=
    (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn (contDiffOn_pi.mpr hΦ_cd)
  have h1 : (1 : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) :=
    hn'.trans (by exact_mod_cast (le_self_add : n ≤ n + 1))
  refine ⟨W, hW_cd, ?_, ?_, ?_⟩
  · ext i; exact hΦ_init i
  · intro p hp; ext i; rw [← partialFst_proj hIJ (hW_cd.of_le h1) hp i]; exact hΦ_fst i p hp
  · intro p hp; ext i; rw [← partialSnd_proj hIJ (hW_cd.of_le h1) hp i]; exact hΦ_snd i p hp

private lemma two_le_coe_add_one {n : ℕ∞} (hn : 1 ≤ n) :
    (2 : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by
  have h : (2 : ℕ∞) ≤ n + 1 := by rw [add_comm]; exact add_le_add_right hn 1
  exact WithTop.coe_le_coe.mpr h

end Helpers

/-! ### 2. The Moutard Transformation, Weingarten Congruence, and Permutability -/

section MoutardTransformation

/-- First-order Moutard transformation relation on an open planar domain `Ω`:
`(θ • νhat)_{,u} = θ_{,u} • ν - θ • ν_{,u}` and
`(θ • νhat)_{,v} = -θ_{,v} • ν + θ • ν_{,v}`. -/
def IsMoutardTransformOn {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (ℝ × ℝ)) (ν : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (νhat : ℝ × ℝ → E) : Prop :=
  (∀ p ∈ Ω, partialFst (fun q ↦ θ q • νhat q) p =
    partialFst θ p • ν p - θ p • partialFst ν p) ∧
  (∀ p ∈ Ω, partialSnd (fun q ↦ θ q • νhat q) p =
    -partialSnd θ p • ν p + θ p • partialSnd ν p)

/-- Definitional unfolding of `IsMoutardTransformOn`. -/
theorem isMoutardTransformOn_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (ℝ × ℝ)) (ν : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (νhat : ℝ × ℝ → E) :
    IsMoutardTransformOn Ω ν θ νhat ↔
      (∀ p ∈ Ω, partialFst (fun q ↦ θ q • νhat q) p =
        partialFst θ p • ν p - θ p • partialFst ν p) ∧
      (∀ p ∈ Ω, partialSnd (fun q ↦ θ q • νhat q) p =
        -partialSnd θ p • ν p + θ p • partialSnd ν p) := by
  rfl

/-- Characterization of `IsMoutardTransformOn`. -/
@[simp, grind =]
theorem isMoutardTransformOn_iff {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Ω : Set (ℝ × ℝ)) (ν : ℝ × ℝ → E) (θ : ℝ × ℝ → ℝ) (νhat : ℝ × ℝ → E) :
    IsMoutardTransformOn Ω ν θ νhat ↔
      (∀ p ∈ Ω, partialFst (fun q ↦ θ q • νhat q) p =
        partialFst θ p • ν p - θ p • partialFst ν p) ∧
      (∀ p ∈ Ω, partialSnd (fun q ↦ θ q • νhat q) p =
        -partialSnd θ p • ν p + θ p • partialSnd ν p) := by
  rfl

/-- Frobenius compatibility of the Moutard transformation system when `ν` and `θ` solve the
Moutard equation with the same potential `f`. -/
theorem moutardTransform_compatibility {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν : ℝ × ℝ → E} {θ f : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 2 ν Ω) (hθ : ContDiffOn ℝ 2 θ Ω)
    (hν_eq : ∀ p ∈ Ω, partialFst (partialSnd ν) p = f p • ν p)
    (hθ_eq : ∀ p ∈ Ω, partialFst (partialSnd θ) p = f p * θ p) :
    ∀ p ∈ Ω,
      partialSnd (fun q ↦ partialFst θ q • ν q - θ q • partialFst ν q) p =
      partialFst (fun q ↦ -partialSnd θ q • ν q + θ q • partialSnd ν q) p := by
  have hν1 : ContDiffOn ℝ 1 ν Ω := hν.of_le (by norm_num)
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hθ.of_le (by norm_num)
  have hνu := partialFst_cd 1 hΩ hν
  have hνv := partialSnd_cd 1 hΩ hν
  have hθu := partialFst_cd 1 hΩ hθ
  have hθv := partialSnd_cd 1 hΩ hθ
  intro p hp
  rw [contDiffOn_partialSnd_smul_sub_smul hΩ hθu hν1 hθ1 hνu hp,
    contDiffOn_partialFst_smul_add_smul hΩ hθv.neg hν1 hθ1 hνv hp,
    partialFst_neg, ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hν hp,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hθ hp, hν_eq p hp, hθ_eq p hp]
  module

/-- Local existence of a vector-valued Moutard transform on an open convex rectangle `I ×ˢ J`
whenever `θ` is nonvanishing on `I ×ˢ J`. -/
theorem exists_moutardTransform_on_rect {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J) (v₀ : EuclideanSpace ℝ (Fin 3))
    {ν : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ f : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) ν (I ×ˢ J))
    (hθ : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) θ (I ×ˢ J))
    (hθ_ne : ∀ p ∈ I ×ˢ J, θ p ≠ 0)
    (hν_eq : ∀ p ∈ I ×ˢ J, partialFst (partialSnd ν) p = f p • ν p)
    (hθ_eq : ∀ p ∈ I ×ˢ J, partialFst (partialSnd θ) p = f p * θ p) :
    ∃ νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) νhat (I ×ˢ J) ∧
      νhat (z₀, y₀) = v₀ ∧
      IsMoutardTransformOn (I ×ˢ J) ν θ νhat := by
  have hIJ := hI.prod hJ
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_self_add
  have h2 := two_le_coe_add_one hn
  have hν' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) ν (I ×ˢ J) := by
    simpa [WithTop.coe_add] using hν
  have hθ' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) θ (I ×ˢ J) := by
    simpa [WithTop.coe_add] using hθ
  have hν_n := hν.of_le hle
  have hθ_n := hθ.of_le hle
  obtain ⟨W, hW_cd, hW_init, hW_fst, hW_snd⟩ :=
    exists_vector_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀ (θ (z₀, y₀) • v₀)
      (((hθ'.partialFst hIJ).smul hν_n).sub (hθ_n.smul (hν'.partialFst hIJ)))
      (((hθ'.partialSnd hIJ).neg.smul hν_n).add (hθ_n.smul (hν'.partialSnd hIJ)))
      (moutardTransform_compatibility hIJ (hν.of_le h2) (hθ.of_le h2) hν_eq hθ_eq)
  let νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦ (θ q)⁻¹ • W q
  have hmul_W : EqOn (fun q ↦ θ q • νhat q) W (I ×ˢ J) := fun q hq ↦
    smul_inv_smul₀ (hθ_ne q hq) (W q)
  refine ⟨νhat, (hθ.inv hθ_ne).smul hW_cd, ?_, ?_, ?_⟩
  · simp only [νhat, hW_init, inv_smul_smul₀ (hθ_ne (z₀, y₀) ⟨hz₀, hy₀⟩)]
  · intro p hp; rw [partialFst_congrOn hIJ hp hmul_W, hW_fst p hp]; rfl
  · intro p hp; rw [partialSnd_congrOn hIJ hp hmul_W, hW_snd p hp]; rfl

/-- Local existence of a scalar Moutard transform on an open convex rectangle `I ×ˢ J` whenever
`θ₁` is nonvanishing on `I ×ˢ J`. -/
theorem exists_scalarMoutardTransform_on_rect {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J) (v₀ : ℝ)
    {θ₂ θ₁ f : ℝ × ℝ → ℝ}
    (hθ₂ : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) θ₂ (I ×ˢ J))
    (hθ₁ : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) θ₁ (I ×ˢ J))
    (hθ₁_ne : ∀ p ∈ I ×ˢ J, θ₁ p ≠ 0)
    (hθ₂_eq : ∀ p ∈ I ×ˢ J, partialFst (partialSnd θ₂) p = f p * θ₂ p)
    (hθ₁_eq : ∀ p ∈ I ×ˢ J, partialFst (partialSnd θ₁) p = f p * θ₁ p) :
    ∃ θ₂₁ : ℝ × ℝ → ℝ,
      ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) θ₂₁ (I ×ˢ J) ∧
      θ₂₁ (z₀, y₀) = v₀ ∧
      IsMoutardTransformOn (I ×ˢ J) θ₂ θ₁ θ₂₁ := by
  have hIJ := hI.prod hJ
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_self_add
  have h2 := two_le_coe_add_one hn
  have hθ₂' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) θ₂ (I ×ˢ J) := by
    simpa [WithTop.coe_add] using hθ₂
  have hθ₁' : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) θ₁ (I ×ˢ J) := by
    simpa [WithTop.coe_add] using hθ₁
  have hθ₂_n := hθ₂.of_le hle
  have hθ₁_n := hθ₁.of_le hle
  obtain ⟨W, hW_cd, hW_init, hW_fst, hW_snd⟩ :=
    exists_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀ (c₀ := θ₁ (z₀, y₀) * v₀)
      (((hθ₁'.partialFst hIJ).mul hθ₂_n).sub (hθ₁_n.mul (hθ₂'.partialFst hIJ)))
      (((hθ₁'.partialSnd hIJ).neg.mul hθ₂_n).add (hθ₁_n.mul (hθ₂'.partialSnd hIJ)))
      (moutardTransform_compatibility hIJ (hθ₂.of_le h2) (hθ₁.of_le h2) hθ₂_eq hθ₁_eq)
  let θ₂₁ : ℝ × ℝ → ℝ := fun q ↦ (θ₁ q)⁻¹ * W q
  have hmul_W : EqOn (fun q ↦ θ₁ q * θ₂₁ q) W (I ×ˢ J) := fun q hq ↦ by
    simp only [θ₂₁, ← mul_assoc, mul_inv_cancel₀ (hθ₁_ne q hq), one_mul]
  refine ⟨θ₂₁, (hθ₁.inv hθ₁_ne).mul hW_cd, ?_, ?_, ?_⟩
  · simp only [θ₂₁, hW_init, ← mul_assoc, inv_mul_cancel₀ (hθ₁_ne (z₀, y₀) ⟨hz₀, hy₀⟩), one_mul]
  · intro p hp; simp only [smul_eq_mul]; rw [partialFst_congrOn hIJ hp hmul_W, hW_fst p hp]
  · intro p hp; simp only [smul_eq_mul]; rw [partialSnd_congrOn hIJ hp hmul_W, hW_snd p hp]

/-- Closed-form potential identity for the reciprocal transformation function `θhat = θ⁻¹`:
`θhat_{,uv} / θhat = 2 * θ_{,u} * θ_{,v} / θ^2 - f` when `θ_{,uv} = f * θ`. -/
theorem moutardTransform_potential_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {θ f : ℝ × ℝ → ℝ} (hθ : ContDiffOn ℝ 2 θ Ω) (hθ_ne : ∀ p ∈ Ω, θ p ≠ 0)
    (hθ_eq : ∀ p ∈ Ω, partialFst (partialSnd θ) p = f p * θ p) :
    ∀ p ∈ Ω,
      partialFst (partialSnd (fun q ↦ (θ q)⁻¹)) p / (θ p)⁻¹ =
        2 * partialFst θ p * partialSnd θ p / θ p ^ 2 - f p := by
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hθ.of_le (by norm_num)
  have hθv := partialSnd_cd 1 hΩ hθ
  have hθinv_v : EqOn (partialSnd (fun q ↦ (θ q)⁻¹))
      (fun q ↦ -partialSnd θ q / θ q ^ 2) Ω := fun q hq ↦
    partialSnd_inv (hθ1.differentiableAt_snd hΩ le_rfl hq) (hθ_ne q hq)
  intro p hp
  have hp0 : θ p ≠ 0 := hθ_ne p hp
  have hden_u : partialFst (fun q ↦ θ q ^ 2) p = 2 * θ p * partialFst θ p := by
    simpa [mul_assoc] using partialFst_pow 2 (hθ1.differentiableAt_fst hΩ le_rfl hp)
  rw [partialFst_congrOn hΩ hp hθinv_v,
    partialFst_div (hθv.neg.differentiableAt_fst hΩ le_rfl hp)
      ((hθ1.pow 2).differentiableAt_fst hΩ le_rfl hp) (pow_ne_zero 2 hp0),
    partialFst_neg, hden_u, hθ_eq p hp]
  field_simp; ring

/-- **Moutard theorem**: if `ν` solves `ν_{,uv} = f • ν` and `θ` solves `θ_{,uv} = f * θ`
with `θ ≠ 0` on `Ω`, then any Moutard transform `νhat` of `ν` with respect to `θ` solves the
Moutard equation `νhat_{,uv} = (θhat_{,uv} / θhat) • νhat`, where `θhat = θ⁻¹`. -/
theorem moutardTransform_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν νhat : ℝ × ℝ → E} {θ f : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 2 ν Ω) (hθ : ContDiffOn ℝ 2 θ Ω) (hνhat : ContDiffOn ℝ 2 νhat Ω)
    (hθ_ne : ∀ p ∈ Ω, θ p ≠ 0)
    (hν_eq : ∀ p ∈ Ω, partialFst (partialSnd ν) p = f p • ν p)
    (hθ_eq : ∀ p ∈ Ω, partialFst (partialSnd θ) p = f p * θ p)
    (hMT : IsMoutardTransformOn Ω ν θ νhat) :
    ∀ p ∈ Ω,
      partialFst (partialSnd νhat) p =
        (partialFst (partialSnd (fun q ↦ (θ q)⁻¹)) p / (θ p)⁻¹) • νhat p := by
  have hν1 : ContDiffOn ℝ 1 ν Ω := hν.of_le (by norm_num)
  have hθ1 : ContDiffOn ℝ 1 θ Ω := hθ.of_le (by norm_num)
  have hνhat1 : ContDiffOn ℝ 1 νhat Ω := hνhat.of_le (by norm_num)
  have hνu := partialFst_cd 1 hΩ hν
  have hθu := partialFst_cd 1 hΩ hθ
  have hνhatu := partialFst_cd 1 hΩ hνhat
  have hprod_u_eq : EqOn (partialFst (fun q ↦ θ q • νhat q))
      (fun q ↦ partialFst θ q • νhat q + θ q • partialFst νhat q) Ω := fun q hq ↦
    contDiffOn_partialFst_smul hΩ hθ1 hνhat1 hq
  intro p hp
  have hp0 : θ p ≠ 0 := hθ_ne p hp
  have hway1 : partialSnd (partialFst (fun q ↦ θ q • νhat q)) p =
      partialSnd (partialFst θ) p • νhat p + partialFst θ p • partialSnd νhat p +
      partialSnd θ p • partialFst νhat p + θ p • partialSnd (partialFst νhat) p := by
    rw [partialSnd_congrOn hΩ hp hprod_u_eq,
      contDiffOn_partialSnd_smul_add_smul hΩ hθu hνhat1 hθ1 hνhatu hp]
    module
  have hway2 : partialSnd (partialFst (fun q ↦ θ q • νhat q)) p =
      partialFst θ p • partialSnd ν p - partialSnd θ p • partialFst ν p := by
    rw [partialSnd_congrOn hΩ hp hMT.1,
      contDiffOn_partialSnd_smul_sub_smul hΩ hθu hν1 hθ1 hνu hp,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hν hp,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hθ hp, hν_eq p hp, hθ_eq p hp]
    module
  have hMTu := hMT.1 p hp
  rw [contDiffOn_partialFst_smul hΩ hθ1 hνhat1 hp] at hMTu
  have hMTv := hMT.2 p hp
  rw [contDiffOn_partialSnd_smul hΩ hθ1 hνhat1 hp] at hMTv
  have hθνu : θ p • partialFst ν p =
      partialFst θ p • ν p - partialFst θ p • νhat p - θ p • partialFst νhat p := by
    calc θ p • partialFst ν p
        = partialFst θ p • ν p - (partialFst θ p • ν p - θ p • partialFst ν p) := by module
      _ = partialFst θ p • ν p - (partialFst θ p • νhat p + θ p • partialFst νhat p) := by
        rw [← hMTu]
      _ = _ := by module
  have hθνv : θ p • partialSnd ν p =
      partialSnd θ p • ν p + partialSnd θ p • νhat p + θ p • partialSnd νhat p := by
    calc θ p • partialSnd ν p
        = partialSnd θ p • ν p + (-partialSnd θ p • ν p + θ p • partialSnd ν p) := by module
      _ = partialSnd θ p • ν p + (partialSnd θ p • νhat p + θ p • partialSnd νhat p) := by
        rw [← hMTv]
      _ = _ := by module
  have hcomb : θ p • partialSnd (partialFst (fun q ↦ θ q • νhat q)) p =
      partialFst θ p • (θ p • partialSnd ν p) - partialSnd θ p • (θ p • partialFst ν p) := by
    rw [hway2]; module
  rw [hway1, hθνv, hθνu, ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hθ hp,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hνhat hp] at hcomb
  have hsq_eq : (θ p * θ p) • partialFst (partialSnd νhat) p =
      (2 * partialFst θ p * partialSnd θ p - θ p * (f p * θ p)) • νhat p := by
    have h1 : (θ p * θ p) • partialFst (partialSnd νhat) p =
        θ p • (partialSnd (partialFst θ) p • νhat p + partialFst θ p • partialSnd νhat p +
          partialSnd θ p • partialFst νhat p + θ p • partialFst (partialSnd νhat) p) -
        θ p • (partialSnd (partialFst θ) p • νhat p + partialFst θ p • partialSnd νhat p +
          partialSnd θ p • partialFst νhat p) := by
      rw [smul_add, smul_add, smul_add, smul_smul]; module
    rw [← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hθ hp, hcomb] at h1
    rw [h1, hθ_eq p hp]; module
  have hpot := moutardTransform_potential_eq hΩ hθ hθ_ne hθ_eq p hp
  have hpot_num : partialFst (partialSnd (fun q ↦ (θ q)⁻¹)) p / (θ p)⁻¹ =
      (2 * partialFst θ p * partialSnd θ p - θ p * (f p * θ p)) / (θ p * θ p) := by
    rw [hpot]; field_simp
  rw [hpot_num]
  calc partialFst (partialSnd νhat) p
      = (θ p * θ p)⁻¹ • ((θ p * θ p) • partialFst (partialSnd νhat) p) := by
        rw [inv_smul_smul₀ (mul_ne_zero hp0 hp0)]
    _ = _ := by rw [hsq_eq, smul_smul, div_eq_inv_mul]

/-- **Involution property of the Moutard transformation**: `ν` is the Moutard transform of `νhat`
with respect to `θhat = θ⁻¹`. -/
theorem moutardTransform_involution {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν νhat : ℝ × ℝ → E} {θ : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 1 ν Ω) (hθ : ContDiffOn ℝ 1 θ Ω) (hνhat : ContDiffOn ℝ 1 νhat Ω)
    (hθ_ne : ∀ p ∈ Ω, θ p ≠ 0)
    (hMT : IsMoutardTransformOn Ω ν θ νhat) :
    IsMoutardTransformOn Ω νhat (fun q ↦ (θ q)⁻¹) ν := by
  have hθinv : ContDiffOn ℝ 1 (fun q ↦ (θ q)⁻¹) Ω := hθ.inv hθ_ne
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp0 : θ p ≠ 0 := hθ_ne p hp
    have hMTu := hMT.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ hνhat hp] at hMTu
    rw [contDiffOn_partialFst_smul hΩ hθinv hν hp,
      partialFst_inv (hθ.differentiableAt_fst hΩ le_rfl hp) hp0]
    have c1 : (-(θ p ^ 2)) * (-partialFst θ p / θ p ^ 2) = partialFst θ p := by field_simp
    have c2 : (-(θ p ^ 2)) * (θ p)⁻¹ = -θ p := by field_simp
    refine smul_right_injective E (neg_ne_zero.mpr (pow_ne_zero 2 hp0)) ?_
    calc (-(θ p ^ 2)) • ((-partialFst θ p / θ p ^ 2) • ν p + (θ p)⁻¹ • partialFst ν p)
        = partialFst θ p • ν p - θ p • partialFst ν p := by
          rw [smul_add, smul_smul, smul_smul, c1, c2]; module
      _ = partialFst θ p • νhat p + θ p • partialFst νhat p := hMTu.symm
      _ = (-(θ p ^ 2)) • ((-partialFst θ p / θ p ^ 2) • νhat p - (θ p)⁻¹ • partialFst νhat p) := by
          rw [smul_sub, smul_smul, smul_smul, c1, c2]; module
  · have hp0 : θ p ≠ 0 := hθ_ne p hp
    have hMTv := hMT.2 p hp
    rw [contDiffOn_partialSnd_smul hΩ hθ hνhat hp] at hMTv
    rw [contDiffOn_partialSnd_smul hΩ hθinv hν hp,
      partialSnd_inv (hθ.differentiableAt_snd hΩ le_rfl hp) hp0]
    have c1 : θ p ^ 2 * (-partialSnd θ p / θ p ^ 2) = -partialSnd θ p := by field_simp
    have c2 : θ p ^ 2 * -(-partialSnd θ p / θ p ^ 2) = partialSnd θ p := by field_simp
    have c3 : θ p ^ 2 * (θ p)⁻¹ = θ p := by field_simp
    refine smul_right_injective E (pow_ne_zero 2 hp0) ?_
    calc (θ p ^ 2) • ((-partialSnd θ p / θ p ^ 2) • ν p + (θ p)⁻¹ • partialSnd ν p)
        = -partialSnd θ p • ν p + θ p • partialSnd ν p := by
          rw [smul_add, smul_smul, smul_smul, c1, c3]
      _ = partialSnd θ p • νhat p + θ p • partialSnd νhat p := hMTv.symm
      _ = (θ p ^ 2) • (-(-partialSnd θ p / θ p ^ 2) • νhat p + (θ p)⁻¹ • partialSnd νhat p) := by
          rw [smul_add, smul_smul, smul_smul, c2, c3]

/-- The Weingarten transformation `rhat = r + νhat × ν` associated with a Moutard
transformation `ν ↦ νhat`. -/
def weingartenTransform (r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  r p + cross3 (νhat p) (ν p)

/-- Definitional unfolding of `weingartenTransform`. -/
theorem weingartenTransform_def (r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : ℝ × ℝ) :
    weingartenTransform r ν νhat p = r p + cross3 (νhat p) (ν p) := by rfl

/-- Pointwise evaluation formula for `weingartenTransform`. -/
@[simp, grind =]
theorem weingartenTransform_apply (r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (p : ℝ × ℝ) :
    weingartenTransform r ν νhat p = r p + cross3 (νhat p) (ν p) := by rfl

/-- Lelieuvre representation of the Weingarten transform: if `r` satisfies the Lelieuvre
formulas for `ν` and `νhat` is a Moutard transform of `ν` with respect to `θ ≠ 0`, then
`rhat = weingartenTransform r ν νhat` satisfies the Lelieuvre formulas for `νhat`. -/
theorem weingartenTransform_lelieuvre {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 1 r Ω) (hν : ContDiffOn ℝ 1 ν Ω)
    (hθ : ContDiffOn ℝ 1 θ Ω) (hνhat : ContDiffOn ℝ 1 νhat Ω)
    (hθ_ne : ∀ p ∈ Ω, θ p ≠ 0)
    (hr_u : ∀ p ∈ Ω, partialFst r p = cross3 (partialFst ν p) (ν p))
    (hr_v : ∀ p ∈ Ω, partialSnd r p = cross3 (ν p) (partialSnd ν p))
    (hMT : IsMoutardTransformOn Ω ν θ νhat) :
    (∀ p ∈ Ω, partialFst (weingartenTransform r ν νhat) p =
      cross3 (partialFst νhat p) (νhat p)) ∧
    (∀ p ∈ Ω, partialSnd (weingartenTransform r ν νhat) p =
      cross3 (νhat p) (partialSnd νhat p)) := by
  have hcross_cd := contDiffOn_cross3 hνhat hν
  have hwt : weingartenTransform r ν νhat = fun q ↦ r q + cross3 (νhat q) (ν q) := rfl
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp0 : θ p ≠ 0 := hθ_ne p hp
    have hMTu := hMT.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ hνhat hp] at hMTu
    have hνu : partialFst ν p =
        (partialFst θ p / θ p) • (ν p - νhat p) - partialFst νhat p := by
      refine smul_right_injective _ hp0 ?_
      simp only [smul_sub, smul_smul, mul_div_cancel₀ _ hp0]
      calc θ p • partialFst ν p
          = partialFst θ p • ν p - (partialFst θ p • ν p - θ p • partialFst ν p) := by module
        _ = partialFst θ p • ν p - (partialFst θ p • νhat p + θ p • partialFst νhat p) := by
          rw [← hMTu]
        _ = _ := by module
    rw [hwt, partialFst_add (hr.differentiableAt_fst hΩ le_rfl hp)
        (hcross_cd.differentiableAt_fst hΩ le_rfl hp),
      contDiffOn_partialFst_cross3 hΩ hνhat hν hp, hr_u p hp, hνu]
    simp only [cross3_sub_left, cross3_sub_right, cross3_smul_left, cross3_smul_right,
      cross3_self, zero_sub, sub_zero]
    rw [cross3_anticomm (νhat p) (partialFst νhat p)]
    module
  · have hp0 : θ p ≠ 0 := hθ_ne p hp
    have hMTv := hMT.2 p hp
    rw [contDiffOn_partialSnd_smul hΩ hθ hνhat hp] at hMTv
    have hνv : partialSnd ν p =
        (partialSnd θ p / θ p) • (ν p + νhat p) + partialSnd νhat p := by
      refine smul_right_injective _ hp0 ?_
      simp only [smul_add, smul_smul, mul_div_cancel₀ _ hp0]
      calc θ p • partialSnd ν p
          = partialSnd θ p • ν p + (-partialSnd θ p • ν p + θ p • partialSnd ν p) := by module
        _ = partialSnd θ p • ν p + (partialSnd θ p • νhat p + θ p • partialSnd νhat p) := by
          rw [← hMTv]
        _ = _ := by module
    rw [hwt, partialSnd_add (hr.differentiableAt_snd hΩ le_rfl hp)
        (hcross_cd.differentiableAt_snd hΩ le_rfl hp),
      contDiffOn_partialSnd_cross3 hΩ hνhat hν hp, hr_v p hp, hνv]
    simp only [cross3_add_right, cross3_smul_right, cross3_self, add_zero, zero_add]
    rw [cross3_anticomm (ν p) (νhat p), cross3_anticomm (ν p) (partialSnd νhat p)]
    module

/-- Asymptotic coordinates on the Weingarten transform: if `νhat` is a `C³` Moutard transform of
`ν` with nonvanishing scalar triple product `⟪νhat, νhat_{,u} × νhat_{,v}⟫ ≠ 0` on `Ω`, then the
parameters `(u, v)` form an asymptotic coordinate system on `weingartenTransform r ν νhat`. -/
theorem weingartenTransform_isAsymptoticSurface {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {θ f : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r Ω) (hν : ContDiffOn ℝ 2 ν Ω)
    (hθ : ContDiffOn ℝ 2 θ Ω) (hνhat : ContDiffOn ℝ 3 νhat Ω)
    (hθ_ne : ∀ p ∈ Ω, θ p ≠ 0)
    (hν_eq : ∀ p ∈ Ω, partialFst (partialSnd ν) p = f p • ν p)
    (hθ_eq : ∀ p ∈ Ω, partialFst (partialSnd θ) p = f p * θ p)
    (hr_u : ∀ p ∈ Ω, partialFst r p = cross3 (partialFst ν p) (ν p))
    (hr_v : ∀ p ∈ Ω, partialSnd r p = cross3 (ν p) (partialSnd ν p))
    (hMT : IsMoutardTransformOn Ω ν θ νhat)
    (hνhat_nondeg : ∀ p ∈ Ω, ⟪νhat p, cross3 (partialFst νhat p) (partialSnd νhat p)⟫ ≠ 0) :
    ∃ a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ,
      IsAsymptoticSurfaceOn Ω (weingartenTransform r ν νhat) a₁ b₁ a₂ b₂ := by
  have hνhat2 : ContDiffOn ℝ 2 νhat Ω := hνhat.of_le (by norm_num)
  have hlel := weingartenTransform_lelieuvre hΩ (hr.of_le (by norm_num))
    (hν.of_le (by norm_num)) (hθ.of_le (by norm_num)) (hνhat.of_le (by norm_num))
    hθ_ne hr_u hr_v hMT
  have hrhat_cd : ContDiffOn ℝ 2 (weingartenTransform r ν νhat) Ω :=
    hr.add (contDiffOn_cross3 hνhat2 hν)
  exact isAsymptoticSurface_of_lelieuvre hΩ hrhat_cd hνhat
    (moutardTransform_eq hΩ hν hθ hνhat2 hθ_ne hν_eq hθ_eq hMT)
    hνhat_nondeg hlel.1 hlel.2

/-- Tangency of the Weingarten congruence: the chord `weingartenTransform r ν νhat p - r p` is
orthogonal to both normal vectors `ν p` and `νhat p` at every point `p`. -/
theorem weingartenTransform_tangency
    (r ν νhat : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (p : ℝ × ℝ) :
    ⟪weingartenTransform r ν νhat p - r p, ν p⟫ = 0 ∧
    ⟪weingartenTransform r ν νhat p - r p, νhat p⟫ = 0 := by
  have hsub : weingartenTransform r ν νhat p - r p = cross3 (νhat p) (ν p) := by
    rw [weingartenTransform_def, add_sub_cancel_left]
  rw [hsub]
  exact ⟨inner_cross3_right_self (νhat p) (ν p), inner_cross3_left_self (νhat p) (ν p)⟩

/-- Vanishing of first partial derivatives of `θ₁ * θ₂₁ + θ₂ * θ₁₂` when `θ₂₁` is a Moutard
transform of `θ₂` wrt `θ₁` and `θ₁₂` is a Moutard transform of `θ₁` wrt `θ₂`. -/
theorem moutardPermutability_potential_deriv_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {θ₁ θ₂ θ₂₁ θ₁₂ : ℝ × ℝ → ℝ}
    (hθ₁ : ContDiffOn ℝ 1 θ₁ Ω) (hθ₂ : ContDiffOn ℝ 1 θ₂ Ω)
    (hθ₂₁ : ContDiffOn ℝ 1 θ₂₁ Ω) (hθ₁₂ : ContDiffOn ℝ 1 θ₁₂ Ω)
    (hMT₂₁ : IsMoutardTransformOn Ω θ₂ θ₁ θ₂₁)
    (hMT₁₂ : IsMoutardTransformOn Ω θ₁ θ₂ θ₁₂) :
    ∀ p ∈ Ω,
      partialFst (fun q ↦ θ₁ q * θ₂₁ q + θ₂ q * θ₁₂ q) p = 0 ∧
      partialSnd (fun q ↦ θ₁ q * θ₂₁ q + θ₂ q * θ₁₂ q) p = 0 := by
  intro p hp
  refine ⟨?_, ?_⟩
  · rw [partialFst_add ((hθ₁.mul hθ₂₁).differentiableAt_fst hΩ le_rfl hp)
      ((hθ₂.mul hθ₁₂).differentiableAt_fst hΩ le_rfl hp)]
    have h1 : partialFst (fun q ↦ θ₁ q * θ₂₁ q) p =
        partialFst θ₁ p * θ₂ p - θ₁ p * partialFst θ₂ p := by
      simpa [smul_eq_mul] using hMT₂₁.1 p hp
    have h2 : partialFst (fun q ↦ θ₂ q * θ₁₂ q) p =
        partialFst θ₂ p * θ₁ p - θ₂ p * partialFst θ₁ p := by
      simpa [smul_eq_mul] using hMT₁₂.1 p hp
    rw [h1, h2]; ring
  · rw [partialSnd_add ((hθ₁.mul hθ₂₁).differentiableAt_snd hΩ le_rfl hp)
      ((hθ₂.mul hθ₁₂).differentiableAt_snd hΩ le_rfl hp)]
    have h1 : partialSnd (fun q ↦ θ₁ q * θ₂₁ q) p =
        -partialSnd θ₁ p * θ₂ p + θ₁ p * partialSnd θ₂ p := by
      simpa [smul_eq_mul] using hMT₂₁.2 p hp
    have h2 : partialSnd (fun q ↦ θ₂ q * θ₁₂ q) p =
        -partialSnd θ₂ p * θ₁ p + θ₂ p * partialSnd θ₁ p := by
      simpa [smul_eq_mul] using hMT₁₂.2 p hp
    rw [h1, h2]; ring

/-- Constancy on open convex rectangles `I ×ˢ J` of the permutability sum
`θ₁ * θ₂₁ + θ₂ * θ₁₂`. -/
theorem moutardPermutability_potential_const
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {θ₁ θ₂ θ₂₁ θ₁₂ : ℝ × ℝ → ℝ}
    (hθ₁ : ContDiffOn ℝ 1 θ₁ (I ×ˢ J)) (hθ₂ : ContDiffOn ℝ 1 θ₂ (I ×ˢ J))
    (hθ₂₁ : ContDiffOn ℝ 1 θ₂₁ (I ×ˢ J)) (hθ₁₂ : ContDiffOn ℝ 1 θ₁₂ (I ×ˢ J))
    (hMT₂₁ : IsMoutardTransformOn (I ×ˢ J) θ₂ θ₁ θ₂₁)
    (hMT₁₂ : IsMoutardTransformOn (I ×ˢ J) θ₁ θ₂ θ₁₂)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ I ×ˢ J) (hp₂ : p₂ ∈ I ×ˢ J) :
    θ₁ p₁ * θ₂₁ p₁ + θ₂ p₁ * θ₁₂ p₁ = θ₁ p₂ * θ₂₁ p₂ + θ₂ p₂ * θ₁₂ p₂ := by
  have hderiv := moutardPermutability_potential_deriv_zero (hI.prod hJ)
    hθ₁ hθ₂ hθ₂₁ hθ₁₂ hMT₂₁ hMT₁₂
  exact eq_const_of_partialFst_partialSnd_eq_zero hI hIc hJ hJc
    ((hθ₁.mul hθ₂₁).add (hθ₂.mul hθ₁₂))
    (fun p hp ↦ (hderiv p hp).1) (fun p hp ↦ (hderiv p hp).2) hp₁ hp₂

private lemma permutability_fst_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ₁ θ₂ θ₂₁ θ₁u θ₂u θ₂₁u : ℝ) (ν ν₁ νu ν₁u : E)
    (hA : θ₁ * θ₂₁u = θ₁u * θ₂ - θ₁ * θ₂u - θ₁u * θ₂₁)
    (hB : θ₁ • ν₁u = θ₁u • ν - θ₁ • νu - θ₁u • ν₁) :
    θ₁ • ((θ₂₁u • ν + θ₂₁ • νu) - (θ₂u • ν₁ + θ₂ • ν₁u) + (θ₂u • ν - θ₂ • νu)) =
      θ₁ • (θ₂₁u • ν₁ - θ₂₁ • ν₁u) := by
  calc θ₁ • ((θ₂₁u • ν + θ₂₁ • νu) - (θ₂u • ν₁ + θ₂ • ν₁u) + (θ₂u • ν - θ₂ • νu))
      = (θ₁ * θ₂₁u) • ν + (θ₁ * θ₂₁) • νu - (θ₁ * θ₂u) • ν₁ -
          θ₂ • (θ₁ • ν₁u) + (θ₁ * θ₂u) • ν - (θ₁ * θ₂) • νu := by module
    _ = (θ₁ * θ₂₁u) • ν₁ - θ₂₁ • (θ₁ • ν₁u) := by rw [hA, hB]; module
    _ = θ₁ • (θ₂₁u • ν₁ - θ₂₁ • ν₁u) := by module

private lemma permutability_snd_identity {E : Type*} [AddCommGroup E] [Module ℝ E]
    (θ₁ θ₂ θ₂₁ θ₁v θ₂v θ₂₁v : ℝ) (ν ν₁ νv ν₁v : E)
    (hA : θ₁ * θ₂₁v = -θ₁v * θ₂ + θ₁ * θ₂v - θ₁v * θ₂₁)
    (hB : θ₁ • ν₁v = -θ₁v • ν + θ₁ • νv - θ₁v • ν₁) :
    θ₁ • ((θ₂₁v • ν + θ₂₁ • νv) - (θ₂v • ν₁ + θ₂ • ν₁v) + (-θ₂v • ν + θ₂ • νv)) =
      θ₁ • (-θ₂₁v • ν₁ + θ₂₁ • ν₁v) := by
  calc θ₁ • ((θ₂₁v • ν + θ₂₁ • νv) - (θ₂v • ν₁ + θ₂ • ν₁v) + (-θ₂v • ν + θ₂ • νv))
      = (θ₁ * θ₂₁v) • ν + (θ₁ * θ₂₁) • νv - (θ₁ * θ₂v) • ν₁ -
          θ₂ • (θ₁ • ν₁v) - (θ₁ * θ₂v) • ν + (θ₁ * θ₂) • νv := by module
    _ = -(θ₁ * θ₂₁v) • ν₁ + θ₂₁ • (θ₁ • ν₁v) := by rw [hA, hB]; module
    _ = θ₁ • (-θ₂₁v • ν₁ + θ₂₁ • ν₁v) := by module

private lemma moutardPermutability_one_branch {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν ν₁ ν₂ : ℝ × ℝ → E} {θ₁ θ₂ θ₂₁ θ₁₂_pot : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 1 ν Ω) (hν₁ : ContDiffOn ℝ 1 ν₁ Ω) (hν₂ : ContDiffOn ℝ 1 ν₂ Ω)
    (hθ₁ : ContDiffOn ℝ 1 θ₁ Ω) (hθ₂ : ContDiffOn ℝ 1 θ₂ Ω)
    (hθ₂₁ : ContDiffOn ℝ 1 θ₂₁ Ω)
    (hθ₁_ne : ∀ p ∈ Ω, θ₁ p ≠ 0) (hθ₁₂_ne : ∀ p ∈ Ω, θ₁₂_pot p ≠ 0)
    (hMT₁ : IsMoutardTransformOn Ω ν θ₁ ν₁)
    (hMT₂ : IsMoutardTransformOn Ω ν θ₂ ν₂)
    (hMT₂₁ : IsMoutardTransformOn Ω θ₂ θ₁ θ₂₁)
    (hpot₁ : ∀ p ∈ Ω, θ₁₂_pot p = -θ₁ p * θ₂₁ p) :
    IsMoutardTransformOn Ω ν₁ θ₂₁
      (fun p ↦ ν p + (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)) := by
  have hprod_eq : EqOn
      (fun p ↦ θ₂₁ p • (ν p + (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)))
      (fun p ↦ θ₂₁ p • ν p - θ₂ p • ν₁ p + θ₂ p • ν₂ p) Ω := by
    intro p hp
    have hp1 : θ₁ p ≠ 0 := hθ₁_ne p hp
    have hp21 : θ₂₁ p ≠ 0 := fun h0 ↦ hθ₁₂_ne p hp (by rw [hpot₁ p hp, h0, mul_zero])
    have hcoeff_mul : θ₂₁ p * (θ₁ p * θ₂ p / θ₁₂_pot p) = -θ₂ p := by
      rw [hpot₁ p hp]; field_simp
    dsimp only; rw [smul_add, smul_smul, hcoeff_mul]; module
  refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hp1 : θ₁ p ≠ 0 := hθ₁_ne p hp
    rw [partialFst_congrOn hΩ hp hprod_eq, partialFst_add
      ((hθ₂₁.differentiableAt_fst hΩ le_rfl hp).smul (hν.differentiableAt_fst hΩ le_rfl hp) |>.sub
        ((hθ₂.differentiableAt_fst hΩ le_rfl hp).smul (hν₁.differentiableAt_fst hΩ le_rfl hp)))
      ((hθ₂.differentiableAt_fst hΩ le_rfl hp).smul (hν₂.differentiableAt_fst hΩ le_rfl hp)),
      contDiffOn_partialFst_smul_sub_smul hΩ hθ₂₁ hν hθ₂ hν₁ hp, hMT₂.1 p hp]
    have hMT₁u := hMT₁.1 p hp
    rw [contDiffOn_partialFst_smul hΩ hθ₁ hν₁ hp] at hMT₁u
    have hMT₂₁u : partialFst (fun q ↦ θ₁ q * θ₂₁ q) p =
        partialFst θ₁ p * θ₂ p - θ₁ p * partialFst θ₂ p := by
      simpa [smul_eq_mul] using hMT₂₁.1 p hp
    rw [partialFst_mul (hθ₁.differentiableAt_fst hΩ le_rfl hp)
      (hθ₂₁.differentiableAt_fst hΩ le_rfl hp)] at hMT₂₁u
    have hA : θ₁ p * partialFst θ₂₁ p =
        partialFst θ₁ p * θ₂ p - θ₁ p * partialFst θ₂ p - partialFst θ₁ p * θ₂₁ p := by linarith
    have hB : θ₁ p • partialFst ν₁ p =
        partialFst θ₁ p • ν p - θ₁ p • partialFst ν p - partialFst θ₁ p • ν₁ p := by
      calc θ₁ p • partialFst ν₁ p
          = (partialFst θ₁ p • ν₁ p + θ₁ p • partialFst ν₁ p) - partialFst θ₁ p • ν₁ p := by
            module
        _ = (partialFst θ₁ p • ν p - θ₁ p • partialFst ν p) - partialFst θ₁ p • ν₁ p := by
            rw [hMT₁u]
    exact smul_right_injective E hp1 (permutability_fst_identity _ _ _ _ _ _ _ _ _ _ hA hB)
  · have hp1 : θ₁ p ≠ 0 := hθ₁_ne p hp
    rw [partialSnd_congrOn hΩ hp hprod_eq, partialSnd_add
      ((hθ₂₁.differentiableAt_snd hΩ le_rfl hp).smul (hν.differentiableAt_snd hΩ le_rfl hp) |>.sub
        ((hθ₂.differentiableAt_snd hΩ le_rfl hp).smul (hν₁.differentiableAt_snd hΩ le_rfl hp)))
      ((hθ₂.differentiableAt_snd hΩ le_rfl hp).smul (hν₂.differentiableAt_snd hΩ le_rfl hp)),
      contDiffOn_partialSnd_smul_sub_smul hΩ hθ₂₁ hν hθ₂ hν₁ hp, hMT₂.2 p hp]
    have hMT₁v := hMT₁.2 p hp
    rw [contDiffOn_partialSnd_smul hΩ hθ₁ hν₁ hp] at hMT₁v
    have hMT₂₁v : partialSnd (fun q ↦ θ₁ q * θ₂₁ q) p =
        -partialSnd θ₁ p * θ₂ p + θ₁ p * partialSnd θ₂ p := by
      simpa [smul_eq_mul] using hMT₂₁.2 p hp
    rw [partialSnd_mul (hθ₁.differentiableAt_snd hΩ le_rfl hp)
      (hθ₂₁.differentiableAt_snd hΩ le_rfl hp)] at hMT₂₁v
    have hA : θ₁ p * partialSnd θ₂₁ p =
        -partialSnd θ₁ p * θ₂ p + θ₁ p * partialSnd θ₂ p - partialSnd θ₁ p * θ₂₁ p := by linarith
    have hB : θ₁ p • partialSnd ν₁ p =
        -partialSnd θ₁ p • ν p + θ₁ p • partialSnd ν p - partialSnd θ₁ p • ν₁ p := by
      calc θ₁ p • partialSnd ν₁ p
          = (partialSnd θ₁ p • ν₁ p + θ₁ p • partialSnd ν₁ p) - partialSnd θ₁ p • ν₁ p := by
            module
        _ = (-partialSnd θ₁ p • ν p + θ₁ p • partialSnd ν p) - partialSnd θ₁ p • ν₁ p := by
            rw [hMT₁v]
    exact smul_right_injective E hp1 (permutability_snd_identity _ _ _ _ _ _ _ _ _ _ hA hB)

/-- **Permutability of the Moutard transformations**: given Moutard transforms `ν₁` (wrt `θ₁`)
and `ν₂` (wrt `θ₂`) of `ν`, and scalar Moutard transforms `θ₂₁` of `θ₂` (wrt `θ₁`) and `θ₁₂`
of `θ₁` (wrt `θ₂`) normalized by `θ₂ * θ₁₂ = θ₁₂_pot = -θ₁ * θ₂₁`, the algebraic superposition
`ν₁₂ = ν + (θ₁ * θ₂ / θ₁₂_pot) • (ν₁ - ν₂)` is simultaneously a Moutard transform of `ν₁` wrt
`θ₂₁` and of `ν₂` wrt `θ₁₂`. -/
theorem moutardPermutability {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {ν ν₁ ν₂ : ℝ × ℝ → E} {θ₁ θ₂ θ₂₁ θ₁₂ θ₁₂_pot : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ 1 ν Ω) (hν₁ : ContDiffOn ℝ 1 ν₁ Ω) (hν₂ : ContDiffOn ℝ 1 ν₂ Ω)
    (hθ₁ : ContDiffOn ℝ 1 θ₁ Ω) (hθ₂ : ContDiffOn ℝ 1 θ₂ Ω)
    (hθ₂₁ : ContDiffOn ℝ 1 θ₂₁ Ω) (hθ₁₂ : ContDiffOn ℝ 1 θ₁₂ Ω)
    (hθ₁_ne : ∀ p ∈ Ω, θ₁ p ≠ 0) (hθ₂_ne : ∀ p ∈ Ω, θ₂ p ≠ 0)
    (hθ₁₂_ne : ∀ p ∈ Ω, θ₁₂_pot p ≠ 0)
    (hMT₁ : IsMoutardTransformOn Ω ν θ₁ ν₁)
    (hMT₂ : IsMoutardTransformOn Ω ν θ₂ ν₂)
    (hMT₂₁ : IsMoutardTransformOn Ω θ₂ θ₁ θ₂₁)
    (hMT₁₂ : IsMoutardTransformOn Ω θ₁ θ₂ θ₁₂)
    (hpot₁ : ∀ p ∈ Ω, θ₁₂_pot p = -θ₁ p * θ₂₁ p)
    (hpot₂ : ∀ p ∈ Ω, θ₁₂_pot p = θ₂ p * θ₁₂ p) :
    IsMoutardTransformOn Ω ν₁ θ₂₁
      (fun p ↦ ν p + (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)) ∧
    IsMoutardTransformOn Ω ν₂ θ₁₂
      (fun p ↦ ν p + (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)) := by
  refine ⟨moutardPermutability_one_branch hΩ hν hν₁ hν₂ hθ₁ hθ₂ hθ₂₁
    hθ₁_ne hθ₁₂_ne hMT₁ hMT₂ hMT₂₁ hpot₁, ?_⟩
  have hswap : (fun p ↦ ν p + (θ₂ p * θ₁ p / (-θ₁₂_pot p)) • (ν₂ p - ν₁ p)) =
      (fun p ↦ ν p + (θ₁ p * θ₂ p / θ₁₂_pot p) • (ν₁ p - ν₂ p)) := by
    funext p
    have : θ₂ p * θ₁ p / (-θ₁₂_pot p) = -(θ₁ p * θ₂ p / θ₁₂_pot p) := by ring
    rw [this, neg_smul, ← smul_neg, neg_sub]
  rw [← hswap]
  exact moutardPermutability_one_branch hΩ hν hν₂ hν₁ hθ₂ hθ₁ hθ₁₂
    hθ₂_ne (fun p hp ↦ neg_ne_zero.mpr (hθ₁₂_ne p hp)) hMT₂ hMT₁ hMT₁₂
    (fun p hp ↦ by rw [hpot₂ p hp]; ring)

/-- **Permutability of Weingarten transformations**: for `r₁ = weingartenTransform r ν ν₁`,
`r₂ = weingartenTransform r ν ν₂`, and `ν₁₂ = ν + (θ₁ * θ₂ / θ₁₂_pot) • (ν₁ - ν₂)`, the
algebraic surface `r₁₂ = r + (θ₁ * θ₂ / θ₁₂_pot) • (ν₁ × ν₂)` equals both
`weingartenTransform r₁ ν₁ ν₁₂` and `weingartenTransform r₂ ν₂ ν₁₂`. -/
theorem weingartenPermutability
    (r ν ν₁ ν₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (θ₁ θ₂ θ₁₂_pot : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    weingartenTransform (weingartenTransform r ν ν₁) ν₁
      (fun q ↦ ν q + (θ₁ q * θ₂ q / θ₁₂_pot q) • (ν₁ q - ν₂ q)) p =
      r p + (θ₁ p * θ₂ p / θ₁₂_pot p) • cross3 (ν₁ p) (ν₂ p) ∧
    weingartenTransform (weingartenTransform r ν ν₂) ν₂
      (fun q ↦ ν q + (θ₁ q * θ₂ q / θ₁₂_pot q) • (ν₁ q - ν₂ q)) p =
      r p + (θ₁ p * θ₂ p / θ₁₂_pot p) • cross3 (ν₁ p) (ν₂ p) := by
  refine ⟨?_, ?_⟩
  · simp only [weingartenTransform_apply, cross3_add_left, cross3_smul_left, cross3_sub_left,
      cross3_self, zero_sub, smul_neg]
    rw [cross3_anticomm (ν₁ p) (ν p), cross3_anticomm (ν₂ p) (ν₁ p)]; module
  · simp only [weingartenTransform_apply, cross3_add_left, cross3_smul_left, cross3_sub_left,
      cross3_self, sub_zero]
    rw [cross3_anticomm (ν₂ p) (ν p)]; module

end MoutardTransformation

/-! ### 3. Rational Moutard and Weingarten Permutability Witness -/

section Witnesses

/-- Normal vector `ν (u, v) = (v, u, 1)` of `saddleSurface` corresponding to `φ = 0`. -/
noncomputable def saddleNormal (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2, p.1, 1]

/-- Pointwise evaluation formula for `saddleNormal`. -/
@[simp, grind =]
theorem saddleNormal_apply (p : ℝ × ℝ) :
    saddleNormal p = !₂[p.2, p.1, 1] := by rfl

/-- First non-constant Moutard transformation function `θ₁ (u, v) = u + 2` for `saddleNormal`. -/
def saddleTheta₁ (p : ℝ × ℝ) : ℝ := p.1 + 2

/-- Pointwise evaluation formula for `saddleTheta₁`. -/
@[simp, grind =]
theorem saddleTheta₁_apply (p : ℝ × ℝ) :
    saddleTheta₁ p = p.1 + 2 := by rfl

/-- Second non-constant Moutard transformation function `θ₂ (u, v) = v + 2` for `saddleNormal`. -/
def saddleTheta₂ (p : ℝ × ℝ) : ℝ := p.2 + 2

/-- Pointwise evaluation formula for `saddleTheta₂`. -/
@[simp, grind =]
theorem saddleTheta₂_apply (p : ℝ × ℝ) :
    saddleTheta₂ p = p.2 + 2 := by rfl

/-- First curved vector Moutard transform of `saddleNormal` with respect to `saddleTheta₁`. -/
noncomputable def saddleMoutard₁ (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.2, -2, 1 + (p.1 + 2)⁻¹]

/-- Pointwise evaluation formula for `saddleMoutard₁`. -/
@[simp, grind =]
theorem saddleMoutard₁_apply (p : ℝ × ℝ) :
    saddleMoutard₁ p = !₂[p.2, -2, 1 + (p.1 + 2)⁻¹] := by rfl

/-- Second curved vector Moutard transform of `saddleNormal` with respect to `saddleTheta₂`. -/
noncomputable def saddleMoutard₂ (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[2, -p.1, -1 + (p.2 + 2)⁻¹]

/-- Pointwise evaluation formula for `saddleMoutard₂`. -/
@[simp, grind =]
theorem saddleMoutard₂_apply (p : ℝ × ℝ) :
    saddleMoutard₂ p = !₂[2, -p.1, -1 + (p.2 + 2)⁻¹] := by rfl

/-- Scalar Moutard transform `θ₂₁` of `saddleTheta₂` with respect to `saddleTheta₁`. -/
noncomputable def saddleTheta₂₁ (p : ℝ × ℝ) : ℝ :=
  p.2 + 2 + (p.1 + 2)⁻¹

/-- Pointwise evaluation formula for `saddleTheta₂₁`. -/
@[simp, grind =]
theorem saddleTheta₂₁_apply (p : ℝ × ℝ) :
    saddleTheta₂₁ p = p.2 + 2 + (p.1 + 2)⁻¹ := by rfl

/-- Scalar Moutard transform `θ₁₂` of `saddleTheta₁` with respect to `saddleTheta₂`. -/
noncomputable def saddleTheta₁₂ (p : ℝ × ℝ) : ℝ :=
  -(p.1 + 2) - (p.2 + 2)⁻¹

/-- Pointwise evaluation formula for `saddleTheta₁₂`. -/
@[simp, grind =]
theorem saddleTheta₁₂_apply (p : ℝ × ℝ) :
    saddleTheta₁₂ p = -(p.1 + 2) - (p.2 + 2)⁻¹ := by rfl

/-- Superposition potential `θ₁₂_pot` normalizing `saddleTheta₂₁` and `saddleTheta₁₂`. -/
def saddlePot₁₂ (p : ℝ × ℝ) : ℝ :=
  -((p.1 + 2) * (p.2 + 2) + 1)

/-- Pointwise evaluation formula for `saddlePot₁₂`. -/
@[simp, grind =]
theorem saddlePot₁₂_apply (p : ℝ × ℝ) :
    saddlePot₁₂ p = -((p.1 + 2) * (p.2 + 2) + 1) := by rfl

private lemma saddleSurface_contDiffOn {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)} :
    ContDiffOn ℝ n saddleSurface Ω := by
  rw [funext saddleSurface_apply]
  refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
  fin_cases i
  · exact contDiff_fst
  · exact contDiff_snd
  · exact contDiff_fst.neg.mul contDiff_snd

private lemma saddleSurface_partialFst (p : ℝ × ℝ) :
    partialFst saddleSurface p = !₂[1, 0, -p.2] := by
  rw [funext saddleSurface_apply, partialFst_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_id' p.1
  · exact hasDerivAt_const p.1 p.2
  · exact ((hasDerivAt_id' p.1).neg.mul_const p.2).congr_deriv (by simp)

private lemma saddleSurface_partialSnd (p : ℝ × ℝ) :
    partialSnd saddleSurface p = !₂[0, 1, -p.1] := by
  rw [funext saddleSurface_apply, partialSnd_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_const p.2 p.1
  · exact hasDerivAt_id' p.2
  · exact ((hasDerivAt_id' p.2).const_mul (-p.1)).congr_deriv (by simp)

private lemma saddleNormal_partialFst (p : ℝ × ℝ) :
    partialFst saddleNormal p = !₂[0, 1, 0] := by
  rw [partialFst_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_const p.1 p.2
  · exact hasDerivAt_id' p.1
  · exact hasDerivAt_const p.1 (1 : ℝ)

private lemma saddleNormal_partialSnd (p : ℝ × ℝ) :
    partialSnd saddleNormal p = !₂[1, 0, 0] := by
  rw [partialSnd_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_id' p.2
  · exact hasDerivAt_const p.2 p.1
  · exact hasDerivAt_const p.2 (1 : ℝ)

private lemma saddleTheta₁_partial (p : ℝ × ℝ) :
    partialFst saddleTheta₁ p = 1 ∧ partialSnd saddleTheta₁ p = 0 := by
  refine ⟨?_, ?_⟩
  · rw [partialFst_def]; exact ((hasDerivAt_id' p.1).add_const (2 : ℝ)).deriv
  · rw [partialSnd_def]; exact (hasDerivAt_const p.2 (p.1 + 2)).deriv

private lemma saddleTheta₂_partial (p : ℝ × ℝ) :
    partialFst saddleTheta₂ p = 0 ∧ partialSnd saddleTheta₂ p = 1 := by
  refine ⟨?_, ?_⟩
  · rw [partialFst_def]; exact (hasDerivAt_const p.1 (p.2 + 2)).deriv
  · rw [partialSnd_def]; exact ((hasDerivAt_id' p.2).add_const (2 : ℝ)).deriv

/-- Explicit non-degenerate witness on `Ioo 0 2 ×ˢ Ioo 0 2` instantiating Moutard and Weingarten
transformations, transformed asymptotic coordinates, and Bianchi-type permutability on
`saddleSurface` with rational curved transforms `saddleMoutard₁` and `saddleMoutard₂`. -/
theorem saddle_moutard_weingarten_witness :
    let Ω : Set (ℝ × ℝ) := Ioo 0 2 ×ˢ Ioo 0 2
    let r₁ := weingartenTransform saddleSurface saddleNormal saddleMoutard₁
    let r₂ := weingartenTransform saddleSurface saddleNormal saddleMoutard₂
    let ν₁₂ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun q ↦
      saddleNormal q +
        (saddleTheta₁ q * saddleTheta₂ q / saddlePot₁₂ q) •
          (saddleMoutard₁ q - saddleMoutard₂ q)
    IsMoutardTransformOn Ω saddleNormal saddleTheta₁ saddleMoutard₁ ∧
    IsMoutardTransformOn Ω saddleNormal saddleTheta₂ saddleMoutard₂ ∧
    IsMoutardTransformOn Ω saddleMoutard₁ saddleTheta₂₁ ν₁₂ ∧
    IsMoutardTransformOn Ω saddleMoutard₂ saddleTheta₁₂ ν₁₂ ∧
    (∃ a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ, IsAsymptoticSurfaceOn Ω r₁ a₁ b₁ a₂ b₂) ∧
    (∀ p ∈ Ω, weingartenTransform r₁ saddleMoutard₁ ν₁₂ p =
      weingartenTransform r₂ saddleMoutard₂ ν₁₂ p) := by
  let Ω : Set (ℝ × ℝ) := Ioo 0 2 ×ˢ Ioo 0 2
  have hΩ : IsOpen Ω := isOpen_Ioo.prod isOpen_Ioo
  have hθ₁_ne : ∀ p ∈ Ω, saddleTheta₁ p ≠ 0 := fun p hp ↦ by
    simp only [saddleTheta₁]; linarith [hp.1.1]
  have hθ₂_ne : ∀ p ∈ Ω, saddleTheta₂ p ≠ 0 := fun p hp ↦ by
    simp only [saddleTheta₂]; linarith [hp.2.1]
  have hpot_ne : ∀ p ∈ Ω, saddlePot₁₂ p ≠ 0 := fun p hp ↦ by
    simp only [saddlePot₁₂]; nlinarith [hp.1.1, hp.2.1]
  have hν_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n saddleNormal Ω := fun {n} ↦ by
    refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
      (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
    fin_cases i
    · exact contDiff_snd
    · exact contDiff_fst
    · exact contDiff_const
  have hθ₁_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n saddleTheta₁ Ω := fun {n} ↦
    contDiffOn_fst.add contDiffOn_const
  have hθ₂_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n saddleTheta₂ Ω := fun {n} ↦
    contDiffOn_snd.add contDiffOn_const
  have hν₁_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n saddleMoutard₁ Ω := fun {n} ↦ by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiffOn_snd
    · exact contDiffOn_const
    · exact contDiffOn_const.add (hθ₁_cd.inv hθ₁_ne)
  have hν₂_cd : ∀ {n : WithTop ℕ∞}, ContDiffOn ℝ n saddleMoutard₂ Ω := fun {n} ↦ by
    refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun i ↦ ?_)
    fin_cases i
    · exact contDiffOn_const
    · exact contDiffOn_fst.neg
    · exact contDiffOn_const.add (hθ₂_cd.inv hθ₂_ne)
  have hθ₂₁_cd : ContDiffOn ℝ 1 saddleTheta₂₁ Ω :=
    (contDiffOn_snd.add contDiffOn_const).add (hθ₁_cd.inv hθ₁_ne)
  have hθ₁₂_cd : ContDiffOn ℝ 1 saddleTheta₁₂ Ω :=
    (contDiffOn_fst.add contDiffOn_const).neg.sub (hθ₂_cd.inv hθ₂_ne)
  have hMT₁ : IsMoutardTransformOn Ω saddleNormal saddleTheta₁ saddleMoutard₁ := by
    have heq : EqOn (fun q ↦ saddleTheta₁ q • saddleMoutard₁ q)
        (fun q : ℝ × ℝ ↦ !₂[(q.1 + 2) * q.2, -2 * (q.1 + 2), q.1 + 3]) Ω := fun q hq ↦ by
      have h1 : q.1 + 2 ≠ 0 := hθ₁_ne q hq
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleTheta₁, saddleMoutard₁] <;> field_simp; ring
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialFst_congrOn hΩ hp heq, (saddleTheta₁_partial p).1, saddleNormal_partialFst]
      have hd : HasDerivAt (fun x : ℝ ↦ !₂[(x + 2) * p.2, -2 * (x + 2), x + 3])
          !₂[p.2, -2, 1] p.1 :=
        hasDerivAt_euclidean3
          ((((hasDerivAt_id' p.1).add_const 2).mul_const p.2).congr_deriv (by simp))
          ((((hasDerivAt_id' p.1).add_const 2).const_mul (-2)).congr_deriv (by simp))
          ((hasDerivAt_id' p.1).add_const 3)
      rw [partialFst_def, hd.deriv]
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, saddleTheta₁]
    · rw [partialSnd_congrOn hΩ hp heq, (saddleTheta₁_partial p).2, saddleNormal_partialSnd]
      have hd : HasDerivAt (fun y : ℝ ↦ !₂[(p.1 + 2) * y, -2 * (p.1 + 2), p.1 + 3])
          !₂[p.1 + 2, 0, 0] p.2 :=
        hasDerivAt_euclidean3
          (((hasDerivAt_id' p.2).const_mul (p.1 + 2)).congr_deriv (by simp))
          (hasDerivAt_const p.2 (-2 * (p.1 + 2)))
          (hasDerivAt_const p.2 (p.1 + 3))
      rw [partialSnd_def, hd.deriv]
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, saddleTheta₁]
  have hMT₂ : IsMoutardTransformOn Ω saddleNormal saddleTheta₂ saddleMoutard₂ := by
    have heq : EqOn (fun q ↦ saddleTheta₂ q • saddleMoutard₂ q)
        (fun q : ℝ × ℝ ↦ !₂[2 * (q.2 + 2), -q.1 * (q.2 + 2), -q.2 - 1]) Ω := fun q hq ↦ by
      have h2 : q.2 + 2 ≠ 0 := hθ₂_ne q hq
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleTheta₂, saddleMoutard₂] <;> field_simp; ring
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialFst_congrOn hΩ hp heq, (saddleTheta₂_partial p).1, saddleNormal_partialFst]
      have hd : HasDerivAt (fun x : ℝ ↦ !₂[2 * (p.2 + 2), -x * (p.2 + 2), -p.2 - 1])
          !₂[0, -(p.2 + 2), 0] p.1 :=
        hasDerivAt_euclidean3
          (hasDerivAt_const p.1 (2 * (p.2 + 2)))
          (((hasDerivAt_id' p.1).neg.mul_const (p.2 + 2)).congr_deriv (by simp))
          (hasDerivAt_const p.1 (-p.2 - 1))
      rw [partialFst_def, hd.deriv]
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, saddleTheta₂]
    · rw [partialSnd_congrOn hΩ hp heq, (saddleTheta₂_partial p).2, saddleNormal_partialSnd]
      have hd : HasDerivAt (fun y : ℝ ↦ !₂[2 * (y + 2), -p.1 * (y + 2), -y - 1])
          !₂[2, -p.1, -1] p.2 :=
        hasDerivAt_euclidean3
          ((((hasDerivAt_id' p.2).add_const 2).const_mul 2).congr_deriv (by simp))
          ((((hasDerivAt_id' p.2).add_const 2).const_mul (-p.1)).congr_deriv (by simp))
          ((hasDerivAt_id' p.2).neg.sub_const 1)
      rw [partialSnd_def, hd.deriv]
      refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, saddleTheta₂]
  have hMT₂₁ : IsMoutardTransformOn Ω saddleTheta₂ saddleTheta₁ saddleTheta₂₁ := by
    have heq : EqOn (fun q ↦ saddleTheta₁ q • saddleTheta₂₁ q)
        (fun q : ℝ × ℝ ↦ (q.1 + 2) * (q.2 + 2) + 1) Ω := fun q hq ↦ by
      have h1 : q.1 + 2 ≠ 0 := hθ₁_ne q hq
      simp only [smul_eq_mul, saddleTheta₁, saddleTheta₂₁]; field_simp
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialFst_congrOn hΩ hp heq, (saddleTheta₁_partial p).1, (saddleTheta₂_partial p).1,
        partialFst_def,
        ((((hasDerivAt_id' p.1).add_const 2).mul_const (p.2 + 2)).add_const 1).deriv]
      simp [saddleTheta₁, saddleTheta₂]
    · rw [partialSnd_congrOn hΩ hp heq, (saddleTheta₁_partial p).2, (saddleTheta₂_partial p).2,
        partialSnd_def,
        ((((hasDerivAt_id' p.2).add_const 2).const_mul (p.1 + 2)).add_const 1).deriv]
      simp [saddleTheta₁, saddleTheta₂]
  have hMT₁₂ : IsMoutardTransformOn Ω saddleTheta₁ saddleTheta₂ saddleTheta₁₂ := by
    have heq : EqOn (fun q ↦ saddleTheta₂ q • saddleTheta₁₂ q)
        (fun q : ℝ × ℝ ↦ -((q.1 + 2) * (q.2 + 2) + 1)) Ω := fun q hq ↦ by
      have h2 : q.2 + 2 ≠ 0 := hθ₂_ne q hq
      simp only [smul_eq_mul, saddleTheta₂, saddleTheta₁₂]; field_simp; ring
    refine ⟨fun p hp ↦ ?_, fun p hp ↦ ?_⟩
    · rw [partialFst_congrOn hΩ hp heq, partialFst_neg,
        (saddleTheta₂_partial p).1, (saddleTheta₁_partial p).1, partialFst_def,
        ((((hasDerivAt_id' p.1).add_const 2).mul_const (p.2 + 2)).add_const 1).deriv]
      simp [saddleTheta₁, saddleTheta₂]
    · rw [partialSnd_congrOn hΩ hp heq, partialSnd_neg,
        (saddleTheta₂_partial p).2, (saddleTheta₁_partial p).2, partialSnd_def,
        ((((hasDerivAt_id' p.2).add_const 2).const_mul (p.1 + 2)).add_const 1).deriv]
      simp [saddleTheta₁, saddleTheta₂]
  have hpot₁ : ∀ p ∈ Ω, saddlePot₁₂ p = -saddleTheta₁ p * saddleTheta₂₁ p := fun p hp ↦ by
    have h1 : p.1 + 2 ≠ 0 := hθ₁_ne p hp
    simp only [saddlePot₁₂, saddleTheta₁, saddleTheta₂₁]; field_simp
  have hpot₂ : ∀ p ∈ Ω, saddlePot₁₂ p = saddleTheta₂ p * saddleTheta₁₂ p := fun p hp ↦ by
    have h2 : p.2 + 2 ≠ 0 := hθ₂_ne p hp
    simp only [saddlePot₁₂, saddleTheta₂, saddleTheta₁₂]; field_simp; ring
  have hperm := moutardPermutability hΩ hν_cd hν₁_cd hν₂_cd hθ₁_cd hθ₂_cd hθ₂₁_cd hθ₁₂_cd
    hθ₁_ne hθ₂_ne hpot_ne hMT₁ hMT₂ hMT₂₁ hMT₁₂ hpot₁ hpot₂
  have hr_u : ∀ p ∈ Ω,
      partialFst saddleSurface p = cross3 (partialFst saddleNormal p) (saddleNormal p) := by
    intro p _; rw [saddleSurface_partialFst, saddleNormal_partialFst]
    refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, ofLp_cross3, cross_apply]
  have hr_v : ∀ p ∈ Ω,
      partialSnd saddleSurface p = cross3 (saddleNormal p) (partialSnd saddleNormal p) := by
    intro p _; rw [saddleSurface_partialSnd, saddleNormal_partialSnd]
    refine ext_fin3 ?_ ?_ ?_ <;> simp [saddleNormal, ofLp_cross3, cross_apply]
  have hlel₁ := weingartenTransform_lelieuvre hΩ saddleSurface_contDiffOn hν_cd hθ₁_cd hν₁_cd
    hθ₁_ne hr_u hr_v hMT₁
  have hν_eq : ∀ p ∈ Ω, partialFst (partialSnd saddleNormal) p = (0 : ℝ) • saddleNormal p := by
    intro p _
    rw [funext saddleNormal_partialSnd, partialFst_const, zero_smul]
  have hθ₁_eq : ∀ p ∈ Ω, partialFst (partialSnd saddleTheta₁) p = (0 : ℝ) * saddleTheta₁ p := by
    intro p _
    rw [funext fun q ↦ (saddleTheta₁_partial q).2, partialFst_const, zero_mul]
  have hν₁_eq := moutardTransform_eq hΩ hν_cd hθ₁_cd hν₁_cd hθ₁_ne hν_eq hθ₁_eq hMT₁
  have hν₁_nondeg : ∀ p ∈ Ω,
      ⟪saddleMoutard₁ p, cross3 (partialFst saddleMoutard₁ p) (partialSnd saddleMoutard₁ p)⟫ ≠
        0 := by
    intro p hp
    have h1 : p.1 + 2 ≠ 0 := hθ₁_ne p hp
    have hfst : partialFst saddleMoutard₁ p = !₂[0, 0, -(1 / (p.1 + 2) ^ 2)] := by
      rw [partialFst_def]
      exact (hasDerivAt_euclidean3
        (hasDerivAt_const p.1 p.2)
        (hasDerivAt_const p.1 (-2 : ℝ))
        (((hasDerivAt_const p.1 (1 : ℝ)).add
          (((hasDerivAt_id' p.1).add_const 2).inv h1)).congr_deriv
            (by simp; ring))).deriv
    have hsnd : partialSnd saddleMoutard₁ p = !₂[1, 0, 0] := by
      rw [partialSnd_def]
      exact (hasDerivAt_euclidean3
        (hasDerivAt_id' p.2)
        (hasDerivAt_const p.2 (-2 : ℝ))
        (hasDerivAt_const p.2 (1 + (p.1 + 2)⁻¹))).deriv
    rw [hfst, hsnd]
    have hval : ⟪saddleMoutard₁ p, cross3 !₂[0, 0, -(1 / (p.1 + 2) ^ 2)] !₂[1, 0, 0]⟫ =
        2 / (p.1 + 2) ^ 2 := by
      simp [saddleMoutard₁, inner_eq_dotProduct, ofLp_cross3, cross_apply]; ring
    rw [hval]
    exact div_ne_zero two_ne_zero (pow_ne_zero 2 h1)
  have hr₁_cd : ContDiffOn ℝ 2 (weingartenTransform saddleSurface saddleNormal saddleMoutard₁) Ω :=
    saddleSurface_contDiffOn.add (contDiffOn_cross3 hν₁_cd hν_cd)
  have hasymp₁ := isAsymptoticSurface_of_lelieuvre hΩ hr₁_cd hν₁_cd hν₁_eq hν₁_nondeg
    hlel₁.1 hlel₁.2
  refine ⟨hMT₁, hMT₂, hperm.1, hperm.2, hasymp₁, fun p _ ↦ ?_⟩
  have hw := weingartenPermutability saddleSurface saddleNormal saddleMoutard₁ saddleMoutard₂
    saddleTheta₁ saddleTheta₂ saddlePot₁₂ p
  exact hw.1.trans hw.2.symm

end Witnesses

end Papers.arxiv_2308_15959
