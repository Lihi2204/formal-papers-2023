module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adam Doliwa, "B\"{a}cklund transformations
   as integrable discretization. The geometric approach", arXiv:2308.15959 (v3),
   https://arxiv.org/abs/2308.15959v3, DOI: https://doi.org/10.46298/ocnmp.12215. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.PlanarPartial
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Angle.Unoriented.CrossProduct

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Hyperbolic Surfaces, the Moutard Equation, and the Lelieuvre Formulas

Formalization of Section 2.1 of Adam Doliwa,
*Bäcklund transformations as integrable discretization. The geometric approach*
(`arXiv:2308.15959v3`, `OCNMP_Special_1_Doliwa.tex`, lines 314–344) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_15959.cross3`: Euclidean 3-space cross product on
  `EuclideanSpace ℝ (Fin 3)` lifted from `Matrix.crossProduct`.
* `Papers.arxiv_2308_15959.IsAsymptoticSurfaceOn`: asymptotic coordinate equations
  $\boldsymbol{r}_{,uu} = a_1 \boldsymbol{r}_{,u} + b_1 \boldsymbol{r}_{,v}$ and
  $\boldsymbol{r}_{,vv} = a_2 \boldsymbol{r}_{,u} + b_2 \boldsymbol{r}_{,v}$ on an open planar
  domain with nonvanishing mixed-partial normal component
  $\langle \boldsymbol{r}_{,uv}, \boldsymbol{r}_{,u} \times \boldsymbol{r}_{,v} \rangle \neq 0$.
* `Papers.arxiv_2308_15959.asymptoticCompatibility_closed`,
  `Papers.arxiv_2308_15959.asymptoticCompatibility_on_rect`, and
  `Papers.arxiv_2308_15959.asymptoticPotential_unique_up_to_const`: compatibility
  $\boldsymbol{r}_{,uuvv} = \boldsymbol{r}_{,vvuu}$ implies $a_{1,v} = b_{2,u}$ and existence
  (unique up to an additive constant) of a potential $\phi$ on any open convex rectangle
  $I \times J$ with $a_1 = \phi_{,u}$ and $b_2 = \phi_{,v}$.
* `Papers.arxiv_2308_15959.asymptoticNormal` and
  `Papers.arxiv_2308_15959.asymptoticNormal_moutardEq`: the rescaled normal vector
  $\boldsymbol{\nu} = e^{-\phi} \boldsymbol{r}_{,u} \times \boldsymbol{r}_{,v}$ and derivation of
  the Moutard equation $\boldsymbol{\nu}_{,uv} = f \boldsymbol{\nu}$ with potential
  $f = \phi_{,uv} + b_1 a_2$.
* `Papers.arxiv_2308_15959.asymptoticNormal_cross_eq`,
  `Papers.arxiv_2308_15959.asymptoticNormal_scale_deriv_zero`,
  `Papers.arxiv_2308_15959.lelieuvre_of_asymptoticPotential_on_rect`,
  `Papers.arxiv_2308_15959.exists_lelieuvre_of_isAsymptoticSurfaceOn_rect`,
  `Papers.arxiv_2308_15959.lelieuvreSurface_of_moutardEq`, and
  `Papers.arxiv_2308_15959.isAsymptoticSurface_of_lelieuvre`: forward derivation and converse
  integrability of the Lelieuvre system
  $\boldsymbol{r}_{,u} = \boldsymbol{\nu}_{,u} \times \boldsymbol{\nu}$,
  $\boldsymbol{r}_{,v} = \boldsymbol{\nu} \times \boldsymbol{\nu}_{,v}$ on open convex rectangles.
* `Papers.arxiv_2308_15959.saddleSurface`,
  `Papers.arxiv_2308_15959.isAsymptoticSurfaceOn_saddleSurface`,
  `Papers.arxiv_2308_15959.erratumSurface`,
  `Papers.arxiv_2308_15959.isAsymptoticSurfaceOn_erratumSurface`, and
  `Papers.arxiv_2308_15959.not_paper_eq_two_six_erratumSurface`: non-degenerate hyperbolic
  surface witnesses and counterexample to the printed sign in Eq. `(2.6)`.

## Source correspondence

* Section 2.1 (`OCNMP_Special_1_Doliwa.tex`, lines 314–344):
  * Eqs. `(2.1)`–`(2.2)`: `IsAsymptoticSurfaceOn`, `IsAsymptoticSurfaceOn.cross_ne_zero`.
  * Eq. `(2.3)`: `asymptoticCompatibility_closed`, `asymptoticCompatibility_on_rect`,
    `asymptoticPotential_unique_up_to_const`.
  * Eq. `(2.4)`: `asymptoticNormal`.
  * Eqs. `(2.5)`–`(2.6)`: `asymptoticNormal_moutardEq` (repaired potential sign) and
    `not_paper_eq_two_six_erratumSurface`.
  * Eq. `(2.7)`: `asymptoticNormal_cross_eq`, `asymptoticNormal_scale_deriv_zero`,
    `lelieuvre_of_asymptoticPotential_on_rect`, `exists_lelieuvre_of_isAsymptoticSurfaceOn_rect`,
    `lelieuvreSurface_of_moutardEq`, `isAsymptoticSurface_of_lelieuvre`.

## Formalization Notes

* **Eq. `(2.6)` (`arXiv:2308.15959v3`, `OCNMP_Special_1_Doliwa.tex`, line 337)**:
  For $\boldsymbol{\nu} = e^{-\phi} \boldsymbol{r}_{,u} \times \boldsymbol{r}_{,v}$ defined in
  Eq. `(2.4)`, differentiating $\boldsymbol{\nu}_{,u} = e^{-\phi} (\boldsymbol{r}_{,u} \times
  \boldsymbol{r}_{,uv})$ with respect to $v$ and substituting $\boldsymbol{r}_{,uvv} =
  (\boldsymbol{r}_{,vv})_{,u} = (a_2 \boldsymbol{r}_{,u} + b_2 \boldsymbol{r}_{,v})_{,u}$ yields
  $\boldsymbol{\nu}_{,uv} = (b_{2,u} + b_1 a_2) \boldsymbol{\nu} = (\phi_{,uv} + b_1 a_2)
  \boldsymbol{\nu}$. Eq. `(2.6)` in the preprint prints $f = \phi_{,uv} - b_1 a_2$ with a minus
  sign before $b_1 a_2$. Both the repaired theorem (`asymptoticNormal_moutardEq`) and an explicit
  real-analytic counterexample (`not_paper_eq_two_six_erratumSurface`) are formalized below.
-/

public section

open Filter Matrix Set WithLp
open scoped ContDiff Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2308_15959

/-! ### 1. Euclidean 3-Space Cross Product and Planar Calculus Helpers -/

section Helpers

/-- Cross product on `EuclideanSpace ℝ (Fin 3)` lifted from `Matrix.crossProduct`. -/
def cross3 (u v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v)

/-- Definitional unfolding of `cross3`. -/
theorem cross3_def (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u v = WithLp.toLp 2 (WithLp.ofLp u ⨯₃ WithLp.ofLp v) := by rfl

/-- Underlying `Fin 3 → ℝ` vector of `cross3 u v`. -/
@[simp, grind =]
theorem ofLp_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    WithLp.ofLp (cross3 u v) = WithLp.ofLp u ⨯₃ WithLp.ofLp v := by rfl

private lemma inner_eq_dotProduct (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, v⟫ = WithLp.ofLp u ⬝ᵥ WithLp.ofLp v := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]

@[local simp] private lemma cross3_self (u : EuclideanSpace ℝ (Fin 3)) : cross3 u u = 0 := by
  ext i; simp [cross3_def]

@[local simp] private lemma cross3_zero_left (u : EuclideanSpace ℝ (Fin 3)) : cross3 0 u = 0 := by
  ext i; simp [cross3_def]

@[local simp] private lemma cross3_smul_left (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 (c • u) v = c • cross3 u v := by ext i; simp [cross3_def]

@[local simp] private lemma cross3_smul_right (c : ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (c • v) = c • cross3 u v := by ext i; simp [cross3_def, map_smul]

private lemma cross3_add_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (u + v) w = cross3 u w + cross3 v w := by ext i; simp [cross3_def]

private lemma cross3_add_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (v + w) = cross3 u v + cross3 u w := by ext i; simp [cross3_def, map_add]

@[local simp] private lemma inner_self_cross3 (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_self_cross]

@[local simp] private lemma inner_cross3_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪v, cross3 u v⟫ = 0 := by rw [inner_eq_dotProduct, ofLp_cross3, dot_cross_self]

@[local simp] private lemma inner_cross3_left_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, u⟫ = 0 := by rw [real_inner_comm, inner_self_cross3]

@[local simp] private lemma inner_cross3_right_self (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪cross3 u v, v⟫ = 0 := by rw [real_inner_comm, inner_cross3_self]

private lemma inner_cross3_swap_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    ⟪u, cross3 v w⟫ = -⟪v, cross3 u w⟫ := by
  simp [inner_eq_dotProduct, ofLp_cross3, cross_apply, dotProduct, Fin.sum_univ_three]
  ring

private lemma cross3_cross3_right (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 u (cross3 v w) = ⟪u, w⟫ • v - ⟪u, v⟫ • w := by
  ext i
  simpa [inner_eq_dotProduct, dotProduct_comm v.ofLp u.ofLp] using
    congrFun (cross_cross_eq_smul_sub_smul' u.ofLp v.ofLp w.ofLp) i

private lemma cross3_cross3_left (u v w : EuclideanSpace ℝ (Fin 3)) :
    cross3 (cross3 u v) w = ⟪u, w⟫ • v - ⟪v, w⟫ • u := by
  ext i
  simpa [inner_eq_dotProduct] using congrFun (cross_cross_eq_smul_sub_smul u.ofLp v.ofLp w.ofLp) i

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
  refine (EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp_contDiffOn
    (contDiffOn_pi.mpr fun i ↦ ?_)
  fin_cases i
  · exact ((hcoord 1).mul (hgcoord 2)).sub ((hcoord 2).mul (hgcoord 1))
  · exact ((hcoord 2).mul (hgcoord 0)).sub ((hcoord 0).mul (hgcoord 2))
  · exact ((hcoord 0).mul (hgcoord 1)).sub ((hcoord 1).mul (hgcoord 0))

private lemma contDiffOn_inner3 {n : WithTop ℕ∞} {Ω : Set (ℝ × ℝ)}
    {F G : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hF : ContDiffOn ℝ n F Ω) (hG : ContDiffOn ℝ n G Ω) :
    ContDiffOn ℝ n (fun q ↦ ⟪F q, G q⟫) Ω := by
  have hcoord : ∀ i : Fin 3, ContDiffOn ℝ n (fun q ↦ F q i) Ω := fun i ↦
    (coordProj i).contDiff.comp_contDiffOn hF
  have hgcoord : ∀ i : Fin 3, ContDiffOn ℝ n (fun q ↦ G q i) Ω := fun i ↦
    (coordProj i).contDiff.comp_contDiffOn hG
  have heq : (fun q ↦ ⟪F q, G q⟫) =
      fun q ↦ F q 0 * G q 0 + F q 1 * G q 1 + F q 2 * G q 2 := by
    ext q; simp [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three]
  rw [heq]
  exact (((hcoord 0).mul (hgcoord 0)).add ((hcoord 1).mul (hgcoord 1))).add
    ((hcoord 2).mul (hgcoord 2))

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

/-! ### 2. Hyperbolic Surfaces, the Moutard Equation, and the Lelieuvre Formulas -/

section HyperbolicSurfaces

/-- A smooth surface parametrization `r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)` on an open planar
domain `Ω` is an asymptotic coordinate parametrization of a hyperbolic surface with coefficients
`a₁, b₁, a₂, b₂` if `r_{,uu} = a₁ • r_{,u} + b₁ • r_{,v}`,
`r_{,vv} = a₂ • r_{,u} + b₂ • r_{,v}`, and the mixed-partial normal component
`⟪r_{,uv}, r_{,u} × r_{,v}⟫` does not vanish on `Ω`. -/
def IsAsymptoticSurfaceOn (Ω : Set (ℝ × ℝ))
    (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ) : Prop :=
  (∀ p ∈ Ω, partialFst (partialFst r) p = a₁ p • partialFst r p + b₁ p • partialSnd r p) ∧
  (∀ p ∈ Ω, partialSnd (partialSnd r) p = a₂ p • partialFst r p + b₂ p • partialSnd r p) ∧
  (∀ p ∈ Ω, ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫ ≠ 0)

/-- Definitional unfolding of `IsAsymptoticSurfaceOn`. -/
theorem isAsymptoticSurfaceOn_def (Ω : Set (ℝ × ℝ))
    (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ) :
    IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂ ↔
      (∀ p ∈ Ω, partialFst (partialFst r) p = a₁ p • partialFst r p + b₁ p • partialSnd r p) ∧
      (∀ p ∈ Ω, partialSnd (partialSnd r) p = a₂ p • partialFst r p + b₂ p • partialSnd r p) ∧
      (∀ p ∈ Ω, ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫ ≠ 0) := by
  rfl

/-- Characterization of `IsAsymptoticSurfaceOn`. -/
@[simp, grind =]
theorem isAsymptoticSurfaceOn_iff (Ω : Set (ℝ × ℝ))
    (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ) :
    IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂ ↔
      (∀ p ∈ Ω, partialFst (partialFst r) p = a₁ p • partialFst r p + b₁ p • partialSnd r p) ∧
      (∀ p ∈ Ω, partialSnd (partialSnd r) p = a₂ p • partialFst r p + b₂ p • partialSnd r p) ∧
      (∀ p ∈ Ω, ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫ ≠ 0) := by
  rfl

/-- On an asymptotic surface, the coordinate tangent cross product `r_{,u} × r_{,v}` is nowhere
zero on `Ω`. -/
theorem IsAsymptoticSurfaceOn.cross_ne_zero {Ω : Set (ℝ × ℝ)}
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (h : IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    cross3 (partialFst r p) (partialSnd r p) ≠ 0 := by
  intro h0; have hne := h.2.2 p hp; rw [h0, inner_zero_right] at hne; exact hne rfl

/-- Pointwise compatibility of asymptotic surface coefficients: mixed fourth-order partial
symmetry `r_{,uuvv} = r_{,vvuu}` together with `⟪r_{,uv}, r_{,u} × r_{,v}⟫ ≠ 0` forces
`partialSnd a₁ p = partialFst b₂ p`. -/
theorem asymptoticCompatibility_closed {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r Ω)
    (ha₁ : ContDiffOn ℝ 2 a₁ Ω) (hb₁ : ContDiffOn ℝ 2 b₁ Ω)
    (ha₂ : ContDiffOn ℝ 2 a₂ Ω) (hb₂ : ContDiffOn ℝ 2 b₂ Ω)
    (hasymp : IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂) :
    ∀ p ∈ Ω, partialSnd a₁ p = partialFst b₂ p := by
  rcases hasymp with ⟨hr_uu, hr_vv, hr_nondeg⟩
  have hr3 : ContDiffOn ℝ 3 r Ω := hr.of_le (by norm_num)
  have hr2 : ContDiffOn ℝ 2 r Ω := hr.of_le (by norm_num)
  have hr_u := partialFst_cd 2 hΩ hr3
  have hr_v := partialSnd_cd 2 hΩ hr3
  have hr_vu2 := partialFst_cd 2 hΩ (partialSnd_cd 3 hΩ hr)
  have ha₁_1 : ContDiffOn ℝ 1 a₁ Ω := ha₁.of_le (by norm_num)
  have hb₁_1 : ContDiffOn ℝ 1 b₁ Ω := hb₁.of_le (by norm_num)
  have ha₂_1 : ContDiffOn ℝ 1 a₂ Ω := ha₂.of_le (by norm_num)
  have hb₂_1 : ContDiffOn ℝ 1 b₂ Ω := hb₂.of_le (by norm_num)
  have hr_u1 := partialFst_cd 1 hΩ hr2
  have hr_v1 := partialSnd_cd 1 hΩ hr2
  have hr_uv1 := partialSnd_cd 1 hΩ hr_u
  have hr_vu1 := partialFst_cd 1 hΩ hr_v
  let A₁ : ℝ × ℝ → ℝ := fun q ↦ partialSnd a₁ q + b₁ q * a₂ q
  let B₁ : ℝ × ℝ → ℝ := fun q ↦ partialSnd b₁ q + b₁ q * b₂ q
  have hA₁_cd : ContDiffOn ℝ 1 A₁ Ω := (partialSnd_cd 1 hΩ ha₁).add (hb₁_1.mul ha₂_1)
  have hB₁_cd : ContDiffOn ℝ 1 B₁ Ω := (partialSnd_cd 1 hΩ hb₁).add (hb₁_1.mul hb₂_1)
  have huuv_eq : EqOn (partialSnd (partialFst (partialFst r)))
      (fun q ↦ A₁ q • partialFst r q + B₁ q • partialSnd r q +
        a₁ q • partialSnd (partialFst r) q) Ω := fun q hq ↦ by
    rw [partialSnd_congrOn hΩ hq hr_uu,
      contDiffOn_partialSnd_smul_add_smul hΩ ha₁_1 hr_u1 hb₁_1 hr_v1 hq, hr_vv q hq]
    simp only [A₁, B₁]; module
  let A₂ : ℝ × ℝ → ℝ := fun q ↦ partialFst a₂ q + a₂ q * a₁ q
  let B₂ : ℝ × ℝ → ℝ := fun q ↦ partialFst b₂ q + a₂ q * b₁ q
  have hA₂_cd : ContDiffOn ℝ 1 A₂ Ω := (partialFst_cd 1 hΩ ha₂).add (ha₂_1.mul ha₁_1)
  have hB₂_cd : ContDiffOn ℝ 1 B₂ Ω := (partialFst_cd 1 hΩ hb₂).add (ha₂_1.mul hb₁_1)
  have hvvu_eq : EqOn (partialFst (partialSnd (partialSnd r)))
      (fun q ↦ A₂ q • partialFst r q + B₂ q • partialSnd r q +
        b₂ q • partialFst (partialSnd r) q) Ω := fun q hq ↦ by
    rw [partialFst_congrOn hΩ hq hr_vv,
      contDiffOn_partialFst_smul_add_smul hΩ ha₂_1 hr_u1 hb₂_1 hr_v1 hq, hr_uu q hq]
    simp only [A₂, B₂]; module
  intro p hp
  have huv_eq : EqOn (partialSnd (partialFst r)) (partialFst (partialSnd r)) Ω := fun q hq ↦
    (partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr2 hq).symm
  have hfourth : partialSnd (partialSnd (partialFst (partialFst r))) p =
      partialFst (partialFst (partialSnd (partialSnd r))) p := by
    have h1 := partialSnd_congrOn hΩ hp fun q hq ↦
      (partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr_u hq).symm
    have h2 := partialFst_congrOn hΩ hp fun q hq ↦
      partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr_v hq
    have h3 : partialSnd (partialFst (partialSnd (partialFst r))) p =
        partialFst (partialSnd (partialFst (partialSnd r))) p := by
      rw [partialSnd_congrOn hΩ hp (fun q hq ↦ partialFst_congrOn hΩ hq huv_eq)]
      exact (partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr_vu2 hp).symm
    exact h1.trans (h3.trans h2.symm)
  have huuvv : partialSnd (partialSnd (partialFst (partialFst r))) p =
      (partialSnd A₁ p + B₁ p * a₂ p + a₁ p * A₂ p) • partialFst r p +
      (partialSnd B₁ p + B₁ p * b₂ p + a₁ p * B₂ p) • partialSnd r p +
      (2 * partialSnd a₁ p + b₁ p * a₂ p + a₁ p * b₂ p) • partialFst (partialSnd r) p := by
    rw [partialSnd_congrOn hΩ hp huuv_eq]
    have d12 := (hA₁_cd.differentiableAt_snd hΩ le_rfl hp).smul
      (hr_u1.differentiableAt_snd hΩ le_rfl hp) |>.add
      ((hB₁_cd.differentiableAt_snd hΩ le_rfl hp).smul (hr_v1.differentiableAt_snd hΩ le_rfl hp))
    have d3 := (ha₁_1.differentiableAt_snd hΩ le_rfl hp).smul
      (hr_uv1.differentiableAt_snd hΩ le_rfl hp)
    have huvv : partialSnd (partialSnd (partialFst r)) p =
        A₂ p • partialFst r p + B₂ p • partialSnd r p + b₂ p • partialFst (partialSnd r) p := by
      rw [partialSnd_congrOn hΩ hp huv_eq,
        ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr_v hp, hvvu_eq hp]
    rw [partialSnd_add d12 d3, contDiffOn_partialSnd_smul_add_smul hΩ hA₁_cd hr_u1 hB₁_cd hr_v1 hp,
      contDiffOn_partialSnd_smul hΩ ha₁_1 hr_uv1 hp, huvv, hr_vv p hp, huv_eq hp]
    simp only [A₁]; module
  have hvvuu : partialFst (partialFst (partialSnd (partialSnd r))) p =
      (partialFst A₂ p + A₂ p * a₁ p + b₂ p * A₁ p) • partialFst r p +
      (partialFst B₂ p + A₂ p * b₁ p + b₂ p * B₁ p) • partialSnd r p +
      (2 * partialFst b₂ p + a₂ p * b₁ p + b₂ p * a₁ p) • partialFst (partialSnd r) p := by
    rw [partialFst_congrOn hΩ hp hvvu_eq]
    have d12 := (hA₂_cd.differentiableAt_fst hΩ le_rfl hp).smul
      (hr_u1.differentiableAt_fst hΩ le_rfl hp) |>.add
      ((hB₂_cd.differentiableAt_fst hΩ le_rfl hp).smul (hr_v1.differentiableAt_fst hΩ le_rfl hp))
    have d3 := (hb₂_1.differentiableAt_fst hΩ le_rfl hp).smul
      (hr_vu1.differentiableAt_fst hΩ le_rfl hp)
    have hvuu : partialFst (partialFst (partialSnd r)) p =
        A₁ p • partialFst r p + B₁ p • partialSnd r p + a₁ p • partialFst (partialSnd r) p := by
      rw [← partialFst_congrOn hΩ hp huv_eq,
        partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr_u hp, huuv_eq hp]
      dsimp only
      rw [huv_eq hp]
    rw [partialFst_add d12 d3, contDiffOn_partialFst_smul_add_smul hΩ hA₂_cd hr_u1 hB₂_cd hr_v1 hp,
      contDiffOn_partialFst_smul hΩ hb₂_1 hr_vu1 hp, hvuu, hr_uu p hp]
    simp only [B₂]; module
  have hdot : ⟪partialSnd (partialSnd (partialFst (partialFst r))) p,
        cross3 (partialFst r p) (partialSnd r p)⟫ =
      ⟪partialFst (partialFst (partialSnd (partialSnd r))) p,
        cross3 (partialFst r p) (partialSnd r p)⟫ := by rw [hfourth]
  rw [huuvv, hvvuu] at hdot
  simp only [inner_add_left, real_inner_smul_left, inner_self_cross3,
    inner_cross3_self, mul_zero, zero_add] at hdot
  have hdiff : 2 * (partialSnd a₁ p - partialFst b₂ p) *
      ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫ = 0 := by
    linear_combination hdot
  rcases mul_eq_zero.mp hdiff with h2 | hM
  · linarith
  · exact absurd hM (hr_nondeg p hp)

/-- Existence of the potential `φ` on an open convex rectangle `I ×ˢ J` for an asymptotic
coordinate parametrization `r`, satisfying `partialFst φ = a₁` and `partialSnd φ = b₂`. -/
theorem asymptoticCompatibility_on_rect
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ c₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (I ×ˢ J))
    (ha₁ : ContDiffOn ℝ 2 a₁ (I ×ˢ J)) (hb₁ : ContDiffOn ℝ 2 b₁ (I ×ˢ J))
    (ha₂ : ContDiffOn ℝ 2 a₂ (I ×ˢ J)) (hb₂ : ContDiffOn ℝ 2 b₂ (I ×ˢ J))
    (hasymp : IsAsymptoticSurfaceOn (I ×ˢ J) r a₁ b₁ a₂ b₂) :
    ∃ φ : ℝ × ℝ → ℝ, ContDiffOn ℝ 3 φ (I ×ˢ J) ∧
      φ (z₀, y₀) = c₀ ∧
      (∀ p ∈ I ×ˢ J, partialFst φ p = a₁ p) ∧
      (∀ p ∈ I ×ˢ J, partialSnd φ p = b₂ p) :=
  exists_potential_of_closed_rect (n := 2) (by norm_num) hI hIc hJ hJc hz₀ hy₀ ha₁ hb₂
    (asymptoticCompatibility_closed (hI.prod hJ) hr ha₁ hb₁ ha₂ hb₂ hasymp)

/-- Uniqueness up to an additive constant of the asymptotic potential `φ` on an open convex
rectangle `I ×ˢ J`. -/
theorem asymptoticPotential_unique_up_to_const
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {φ₁ φ₂ a₁ b₂ : ℝ × ℝ → ℝ}
    (hφ₁ : ContDiffOn ℝ 1 φ₁ (I ×ˢ J)) (hφ₂ : ContDiffOn ℝ 1 φ₂ (I ×ˢ J))
    (h1u : ∀ p ∈ I ×ˢ J, partialFst φ₁ p = a₁ p)
    (h1v : ∀ p ∈ I ×ˢ J, partialSnd φ₁ p = b₂ p)
    (h2u : ∀ p ∈ I ×ˢ J, partialFst φ₂ p = a₁ p)
    (h2v : ∀ p ∈ I ×ˢ J, partialSnd φ₂ p = b₂ p)
    {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ I ×ˢ J) (hp₂ : p₂ ∈ I ×ˢ J) :
    φ₁ p₁ - φ₂ p₁ = φ₁ p₂ - φ₂ p₂ := by
  have hIJ := hI.prod hJ
  refine eq_const_of_partialFst_partialSnd_eq_zero hI hIc hJ hJc (hφ₁.sub hφ₂) ?_ ?_ hp₁ hp₂
  · intro p hp
    rw [partialFst_sub (hφ₁.differentiableAt_fst hIJ le_rfl hp)
      (hφ₂.differentiableAt_fst hIJ le_rfl hp), h1u p hp, h2u p hp, sub_self]
  · intro p hp
    rw [partialSnd_sub (hφ₁.differentiableAt_snd hIJ le_rfl hp)
      (hφ₂.differentiableAt_snd hIJ le_rfl hp), h1v p hp, h2v p hp, sub_self]

/-- The rescaled normal vector `ν = exp (-φ) • (r_{,u} × r_{,v})` of an asymptotic surface. -/
noncomputable def asymptoticNormal (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  Real.exp (-φ p) • cross3 (partialFst r p) (partialSnd r p)

/-- Definitional unfolding of `asymptoticNormal`. -/
theorem asymptoticNormal_def (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    asymptoticNormal r φ p = Real.exp (-φ p) • cross3 (partialFst r p) (partialSnd r p) := by rfl

/-- Pointwise evaluation formula for `asymptoticNormal`. -/
@[simp, grind =]
theorem asymptoticNormal_apply (r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3))
    (φ : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    asymptoticNormal r φ p = Real.exp (-φ p) • cross3 (partialFst r p) (partialSnd r p) := by rfl

private lemma asymptoticNormal_partialFst {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hr_uu : ∀ p ∈ Ω, partialFst (partialFst r) p = a₁ p • partialFst r p + b₁ p • partialSnd r p)
    (hφ_u : ∀ p ∈ Ω, partialFst φ p = a₁ p) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst (asymptoticNormal r φ) p =
      Real.exp (-φ p) • cross3 (partialFst r p) (partialFst (partialSnd r) p) := by
  have hru := partialFst_cd 1 hΩ hr
  have hrv := partialSnd_cd 1 hΩ hr
  have han : asymptoticNormal r φ =
      fun q ↦ Real.exp (-φ q) • cross3 (partialFst r q) (partialSnd r q) := rfl
  have hexp_u : partialFst (fun q ↦ Real.exp (-φ q)) p = -partialFst φ p * Real.exp (-φ p) :=
    ((hφ.differentiableAt_fst hΩ le_rfl hp).hasDerivAt.neg).exp.deriv.trans (mul_comm _ _)
  rw [han, contDiffOn_partialFst_smul hΩ hφ.neg.exp (contDiffOn_cross3 hru hrv) hp,
    hexp_u, contDiffOn_partialFst_cross3 hΩ hru hrv hp, hr_uu p hp, hφ_u p hp]
  simp only [cross3_add_left, cross3_smul_left, cross3_self, smul_zero, add_zero]
  module

/-- The normal vector `ν = exp (-φ) • (r_{,u} × r_{,v})` satisfies the Moutard equation
`ν_{,uv} = (φ_{,uv} + b₁ * a₂) • ν` on `Ω`.

Note: this is the repaired form of the potential (with `+ b₁ * a₂` instead of `- b₁ * a₂`). -/
theorem asymptoticNormal_moutardEq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r Ω)
    (ha₂ : ContDiffOn ℝ 1 a₂ Ω) (hb₂ : ContDiffOn ℝ 1 b₂ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω)
    (hasymp : IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂)
    (hφ_u : ∀ p ∈ Ω, partialFst φ p = a₁ p)
    (hφ_v : ∀ p ∈ Ω, partialSnd φ p = b₂ p) :
    ∀ p ∈ Ω, partialFst (partialSnd (asymptoticNormal r φ)) p =
      (partialFst (partialSnd φ) p + b₁ p * a₂ p) • asymptoticNormal r φ p := by
  rcases hasymp with ⟨hr_uu, hr_vv, _⟩
  have hr2 : ContDiffOn ℝ 2 r Ω := hr.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hru := partialFst_cd 2 hΩ hr
  have hrv := partialSnd_cd 2 hΩ hr
  have hν_cd : ContDiffOn ℝ 2 (asymptoticNormal r φ) Ω :=
    hφ.neg.exp.smul (contDiffOn_cross3 hru hrv)
  have hν_u_eq : EqOn (partialFst (asymptoticNormal r φ))
      (fun q ↦ Real.exp (-φ q) • cross3 (partialFst r q) (partialFst (partialSnd r) q)) Ω :=
    fun q hq ↦ asymptoticNormal_partialFst hΩ hr2 hφ1 hr_uu hφ_u hq
  have hruv := partialFst_cd 1 hΩ hrv
  have hru1 : ContDiffOn ℝ 1 (partialFst r) Ω := hru.of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialSnd r) Ω := hrv.of_le (by norm_num)
  intro p hp
  have hexp_v : partialSnd (fun q ↦ Real.exp (-φ q)) p = -partialSnd φ p * Real.exp (-φ p) :=
    ((hφ1.differentiableAt_snd hΩ le_rfl hp).hasDerivAt.neg).exp.deriv.trans (mul_comm _ _)
  have hrvv_u : partialFst (partialSnd (partialSnd r)) p =
      (partialFst a₂ p + a₂ p * a₁ p) • partialFst r p +
        (partialFst b₂ p + a₂ p * b₁ p) • partialSnd r p +
        b₂ p • partialFst (partialSnd r) p := by
    rw [partialFst_congrOn hΩ hp hr_vv,
      contDiffOn_partialFst_smul_add_smul hΩ ha₂ hru1 hb₂ hrv1 hp, hr_uu p hp]
    module
  rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hν_cd hp,
    partialSnd_congrOn hΩ hp hν_u_eq,
    contDiffOn_partialSnd_smul hΩ hφ1.neg.exp (contDiffOn_cross3 hru1 hruv) hp,
    hexp_v, contDiffOn_partialSnd_cross3 hΩ hru1 hruv hp,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr2 hp,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hrv hp,
    hrvv_u, hφ_v p hp, partialFst_congrOn hΩ hp hφ_v, asymptoticNormal_def]
  simp only [cross3_self, zero_add, cross3_add_right, cross3_smul_right, smul_zero]
  module

/-- Existence of a Lelieuvre surface `r` satisfying `r_{,u} = ν_{,u} × ν` and
`r_{,v} = ν × ν_{,v}` on an open convex rectangle `I ×ˢ J` for any vector-valued solution `ν`
of the Moutard equation `ν_{,uv} = f • ν`. -/
theorem lelieuvreSurface_of_moutardEq {n : ℕ∞} (hn : 1 ≤ n)
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J) (r₀ : EuclideanSpace ℝ (Fin 3))
    {ν : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ × ℝ → ℝ}
    (hν : ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) ν (I ×ˢ J))
    (hν_eq : ∀ p ∈ I ×ˢ J, partialFst (partialSnd ν) p = f p • ν p) :
    ∃ r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3),
      ContDiffOn ℝ ((n + 1 : ℕ∞) : WithTop ℕ∞) r (I ×ˢ J) ∧
      r (z₀, y₀) = r₀ ∧
      (∀ p ∈ I ×ˢ J, partialFst r p = cross3 (partialFst ν p) (ν p)) ∧
      (∀ p ∈ I ×ˢ J, partialSnd r p = cross3 (ν p) (partialSnd ν p)) := by
  have hIJ := hI.prod hJ
  have hn' : (1 : WithTop ℕ∞) ≤ (n : WithTop ℕ∞) := by exact_mod_cast hn
  have hle : (n : WithTop ℕ∞) ≤ ((n + 1 : ℕ∞) : WithTop ℕ∞) := by exact_mod_cast le_self_add
  have hν_add : ContDiffOn ℝ ((n : WithTop ℕ∞) + 1) ν (I ×ˢ J) := by
    simpa [WithTop.coe_add] using hν
  have hν_u := hν_add.partialFst hIJ
  have hν_v := hν_add.partialSnd hIJ
  have hν_n := hν.of_le hle
  refine exists_vector_potential_of_closed_rect hn hI hIc hJ hJc hz₀ hy₀ r₀
    (contDiffOn_cross3 hν_u hν_n) (contDiffOn_cross3 hν_n hν_v) ?_
  intro p hp
  have hν_1 := hν.of_le (hn'.trans hle)
  have huv : partialSnd (partialFst ν) p = partialFst (partialSnd ν) p :=
    (partialFst_partialSnd_eq_partialSnd_partialFst hIJ (hν.of_le (two_le_coe_add_one hn)) hp).symm
  rw [contDiffOn_partialSnd_cross3 hIJ (hν_u.of_le hn') hν_1 hp,
    contDiffOn_partialFst_cross3 hIJ hν_1 (hν_v.of_le hn') hp, huv, hν_eq p hp]
  simp only [cross3_smul_left, cross3_smul_right, cross3_self, smul_zero, zero_add, add_zero]

private lemma orthogonal_tangent_expansion (w u₁ u₂ v : EuclideanSpace ℝ (Fin 3))
    (hwv : ⟪w, v⟫ = 0) (hD : ⟪v, cross3 u₁ u₂⟫ ≠ 0) :
    w = (-⟪w, u₂⟫ / ⟪v, cross3 u₁ u₂⟫) • cross3 u₁ v +
      (-⟪w, u₁⟫ / ⟪v, cross3 u₁ u₂⟫) • cross3 v u₂ := by
  have hexp : ⟪v, cross3 u₁ u₂⟫ • w =
      -⟪w, u₂⟫ • cross3 u₁ v + (-⟪w, u₁⟫) • cross3 v u₂ := by
    have hwv' : w.ofLp 0 * v.ofLp 0 + w.ofLp 1 * v.ofLp 1 + w.ofLp 2 * v.ofLp 2 = 0 := by
      simpa [inner_eq_dotProduct, dotProduct, Fin.sum_univ_three] using hwv
    refine ext_fin3 ?_ ?_ ?_ <;>
      simp only [PiLp.smul_apply, PiLp.add_apply, smul_eq_mul, inner_eq_dotProduct,
        ofLp_cross3, cross_apply, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two]
    · linear_combination (u₁.ofLp 1 * u₂.ofLp 2 - u₁.ofLp 2 * u₂.ofLp 1) * hwv'
    · linear_combination (u₁.ofLp 2 * u₂.ofLp 0 - u₁.ofLp 0 * u₂.ofLp 2) * hwv'
    · linear_combination (u₁.ofLp 0 * u₂.ofLp 1 - u₁.ofLp 1 * u₂.ofLp 0) * hwv'
  calc w = (⟪v, cross3 u₁ u₂⟫)⁻¹ • (⟪v, cross3 u₁ u₂⟫ • w) := by rw [inv_smul_smul₀ hD]
    _ = _ := by rw [hexp]; simp only [div_eq_inv_mul, smul_add, smul_smul]

/-- Converse Lelieuvre characterization: if `r` satisfies the Lelieuvre formulas for a `C³`
Moutard solution `ν` with nonvanishing scalar triple product `⟪ν, ν_{,u} × ν_{,v}⟫ ≠ 0`, then
`r` is an asymptotic coordinate parametrization on `Ω`. -/
theorem isAsymptoticSurface_of_lelieuvre {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r ν : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {f : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r Ω) (hν : ContDiffOn ℝ 3 ν Ω)
    (hν_eq : ∀ p ∈ Ω, partialFst (partialSnd ν) p = f p • ν p)
    (hν_nondeg : ∀ p ∈ Ω, ⟪ν p, cross3 (partialFst ν p) (partialSnd ν p)⟫ ≠ 0)
    (hr_u : ∀ p ∈ Ω, partialFst r p = cross3 (partialFst ν p) (ν p))
    (hr_v : ∀ p ∈ Ω, partialSnd r p = cross3 (ν p) (partialSnd ν p)) :
    ∃ a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ, IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂ := by
  let D : ℝ × ℝ → ℝ := fun q ↦ ⟪ν q, cross3 (partialFst ν q) (partialSnd ν q)⟫
  let a₁ : ℝ × ℝ → ℝ := fun q ↦
    -⟪cross3 (partialFst (partialFst ν) q) (ν q), partialSnd ν q⟫ / D q
  let b₁ : ℝ × ℝ → ℝ := fun q ↦
    -⟪cross3 (partialFst (partialFst ν) q) (ν q), partialFst ν q⟫ / D q
  let a₂ : ℝ × ℝ → ℝ := fun q ↦
    -⟪cross3 (ν q) (partialSnd (partialSnd ν) q), partialSnd ν q⟫ / D q
  let b₂ : ℝ × ℝ → ℝ := fun q ↦
    -⟪cross3 (ν q) (partialSnd (partialSnd ν) q), partialFst ν q⟫ / D q
  have hν2 : ContDiffOn ℝ 2 ν Ω := hν.of_le (by norm_num)
  have hν1 : ContDiffOn ℝ 1 ν Ω := hν.of_le (by norm_num)
  have hνu1 : ContDiffOn ℝ 1 (partialFst ν) Ω := (partialFst_cd 2 hΩ hν).of_le (by norm_num)
  have hνv1 : ContDiffOn ℝ 1 (partialSnd ν) Ω := (partialSnd_cd 2 hΩ hν).of_le (by norm_num)
  refine ⟨a₁, b₁, a₂, b₂, fun p hp ↦ ?_, fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · have hexp := orthogonal_tangent_expansion (cross3 (partialFst (partialFst ν) p) (ν p))
      (partialFst ν p) (partialSnd ν p) (ν p) (inner_cross3_right_self _ _) (hν_nondeg p hp)
    rw [← hr_u p hp, ← hr_v p hp] at hexp
    rw [partialFst_congrOn hΩ hp hr_u, contDiffOn_partialFst_cross3 hΩ hνu1 hν1 hp,
      cross3_self, add_zero]
    exact hexp
  · have hexp := orthogonal_tangent_expansion (cross3 (ν p) (partialSnd (partialSnd ν) p))
      (partialFst ν p) (partialSnd ν p) (ν p) (inner_cross3_left_self _ _) (hν_nondeg p hp)
    rw [← hr_u p hp, ← hr_v p hp] at hexp
    rw [partialSnd_congrOn hΩ hp hr_v, contDiffOn_partialSnd_cross3 hΩ hν1 hνv1 hp,
      cross3_self, zero_add]
    exact hexp
  · have hruv_val : partialFst (partialSnd r) p = cross3 (partialFst ν p) (partialSnd ν p) := by
      rw [partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr hp,
        partialSnd_congrOn hΩ hp hr_u, contDiffOn_partialSnd_cross3 hΩ hνu1 hν1 hp,
        ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hν2 hp, hν_eq p hp,
        cross3_smul_left, cross3_self, smul_zero, zero_add]
    have hcross_val : cross3 (partialFst r p) (partialSnd r p) = (-D p) • ν p := by
      rw [hr_u p hp, hr_v p hp, cross3_cross3_left, inner_self_cross3, zero_smul, sub_zero,
        inner_cross3_swap_left]
    rw [hruv_val, hcross_val, real_inner_smul_right, real_inner_comm (ν p)]
    exact mul_ne_zero (neg_ne_zero.mpr (hν_nondeg p hp)) (hν_nondeg p hp)

private lemma asymptoticNormal_partialSnd {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₂ b₂ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hr_vv : ∀ p ∈ Ω, partialSnd (partialSnd r) p = a₂ p • partialFst r p + b₂ p • partialSnd r p)
    (hφ_v : ∀ p ∈ Ω, partialSnd φ p = b₂ p) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (asymptoticNormal r φ) p =
      Real.exp (-φ p) • cross3 (partialFst (partialSnd r) p) (partialSnd r p) := by
  have hru := partialFst_cd 1 hΩ hr
  have hrv := partialSnd_cd 1 hΩ hr
  have han : asymptoticNormal r φ =
      fun q ↦ Real.exp (-φ q) • cross3 (partialFst r q) (partialSnd r q) := rfl
  have hexp_v : partialSnd (fun q ↦ Real.exp (-φ q)) p = -partialSnd φ p * Real.exp (-φ p) :=
    ((hφ.differentiableAt_snd hΩ le_rfl hp).hasDerivAt.neg).exp.deriv.trans (mul_comm _ _)
  rw [han, contDiffOn_partialSnd_smul hΩ hφ.neg.exp (contDiffOn_cross3 hru hrv) hp,
    hexp_v, contDiffOn_partialSnd_cross3 hΩ hru hrv hp,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr hp, hr_vv p hp, hφ_v p hp]
  simp only [cross3_add_right, cross3_smul_right, cross3_self, smul_zero, zero_add]
  module

/-- Pointwise Lelieuvre-type cross-product identities for the rescaled normal
`ν = asymptoticNormal r φ` of a `C²` asymptotic surface on an open domain `Ω`. -/
theorem asymptoticNormal_cross_eq {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r Ω) (hφ : ContDiffOn ℝ 1 φ Ω)
    (hasymp : IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂)
    (hφ_u : ∀ p ∈ Ω, partialFst φ p = a₁ p)
    (hφ_v : ∀ p ∈ Ω, partialSnd φ p = b₂ p) :
    ∀ p ∈ Ω,
      cross3 (partialFst (asymptoticNormal r φ) p) (asymptoticNormal r φ p) =
        (-Real.exp (-2 * φ p) *
          ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫) •
          partialFst r p ∧
      cross3 (asymptoticNormal r φ p) (partialSnd (asymptoticNormal r φ) p) =
        (-Real.exp (-2 * φ p) *
          ⟪partialFst (partialSnd r) p, cross3 (partialFst r p) (partialSnd r p)⟫) •
          partialSnd r p := by
  rcases hasymp with ⟨hr_uu, hr_vv, _⟩
  intro p hp
  have hexp2 : Real.exp (-φ p) * Real.exp (-φ p) = Real.exp (-2 * φ p) := by
    rw [← Real.exp_add]; congr 1; ring
  refine ⟨?_, ?_⟩
  · rw [asymptoticNormal_partialFst hΩ hr hφ hr_uu hφ_u hp, asymptoticNormal_apply,
      cross3_smul_left, cross3_smul_right, smul_smul, hexp2, cross3_cross3_left,
      inner_self_cross3, zero_smul, zero_sub, ← neg_smul, smul_smul]
    congr 1; ring
  · rw [asymptoticNormal_partialSnd hΩ hr hφ hr_vv hφ_v hp, asymptoticNormal_apply,
      cross3_smul_left, cross3_smul_right, smul_smul, hexp2, cross3_cross3_right,
      inner_cross3_right_self, zero_smul, zero_sub,
      real_inner_comm (cross3 (partialFst r p) (partialSnd r p)), ← neg_smul, smul_smul]
    congr 1; ring

private lemma asymptoticScale_contDiffOn {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r Ω) (hφ : ContDiffOn ℝ 1 φ Ω) :
    ContDiffOn ℝ 1 (fun q ↦ Real.exp (-2 * φ q) *
      ⟪partialFst (partialSnd r) q, cross3 (partialFst r q) (partialSnd r q)⟫) Ω := by
  have hru1 : ContDiffOn ℝ 1 (partialFst r) Ω := (partialFst_cd 2 hΩ hr).of_le (by norm_num)
  have hrv : ContDiffOn ℝ 2 (partialSnd r) Ω := partialSnd_cd 2 hΩ hr
  have hrv1 : ContDiffOn ℝ 1 (partialSnd r) Ω := hrv.of_le (by norm_num)
  have hruv1 : ContDiffOn ℝ 1 (partialFst (partialSnd r)) Ω := partialFst_cd 1 hΩ hrv
  exact ((contDiffOn_const.mul hφ).exp).mul
    (contDiffOn_inner3 hruv1 (contDiffOn_cross3 hru1 hrv1))

/-- Vanishing of both first partial derivatives of the Lelieuvre scaling factor
`exp (-2 * φ) * ⟪r_{,uv}, r_{,u} × r_{,v}⟫` on an open domain `Ω`. -/
theorem asymptoticNormal_scale_deriv_zero {Ω : Set (ℝ × ℝ)} (hΩ : IsOpen Ω)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r Ω)
    (ha₂ : ContDiffOn ℝ 1 a₂ Ω)
    (hφ : ContDiffOn ℝ 2 φ Ω)
    (hasymp : IsAsymptoticSurfaceOn Ω r a₁ b₁ a₂ b₂)
    (hφ_u : ∀ p ∈ Ω, partialFst φ p = a₁ p)
    (hφ_v : ∀ p ∈ Ω, partialSnd φ p = b₂ p) :
    ∀ p ∈ Ω,
      partialFst (fun q ↦ Real.exp (-2 * φ q) *
        ⟪partialFst (partialSnd r) q, cross3 (partialFst r q) (partialSnd r q)⟫) p = 0 ∧
      partialSnd (fun q ↦ Real.exp (-2 * φ q) *
        ⟪partialFst (partialSnd r) q, cross3 (partialFst r q) (partialSnd r q)⟫) p = 0 := by
  let S : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-2 * φ q) *
    ⟪partialFst (partialSnd r) q, cross3 (partialFst r q) (partialSnd r q)⟫
  let ν := asymptoticNormal r φ
  have hr2 : ContDiffOn ℝ 2 r Ω := hr.of_le (by norm_num)
  have hφ1 : ContDiffOn ℝ 1 φ Ω := hφ.of_le (by norm_num)
  have hb₂ : ContDiffOn ℝ 1 b₂ Ω :=
    (partialSnd_cd 1 hΩ hφ).congr fun q hq ↦ (hφ_v q hq).symm
  have hS_cd : ContDiffOn ℝ 1 S Ω := asymptoticScale_contDiffOn hΩ hr hφ1
  have hru := partialFst_cd 2 hΩ hr
  have hrv := partialSnd_cd 2 hΩ hr
  have hru1 : ContDiffOn ℝ 1 (partialFst r) Ω := hru.of_le (by norm_num)
  have hrv1 : ContDiffOn ℝ 1 (partialSnd r) Ω := hrv.of_le (by norm_num)
  have hν_cd : ContDiffOn ℝ 2 ν Ω := hφ.neg.exp.smul (contDiffOn_cross3 hru hrv)
  have hν1 : ContDiffOn ℝ 1 ν Ω := hν_cd.of_le (by norm_num)
  have hνu1 : ContDiffOn ℝ 1 (partialFst ν) Ω := partialFst_cd 1 hΩ hν_cd
  have hνv1 : ContDiffOn ℝ 1 (partialSnd ν) Ω := partialSnd_cd 1 hΩ hν_cd
  have hcross := asymptoticNormal_cross_eq hΩ hr2 hφ1 hasymp hφ_u hφ_v
  have h1 : EqOn (fun q ↦ cross3 (partialFst ν q) (ν q))
      (fun q ↦ (-S q) • partialFst r q) Ω := fun q hq ↦ by
    simpa only [ν, S, neg_mul] using (hcross q hq).1
  have h2 : EqOn (fun q ↦ cross3 (ν q) (partialSnd ν q))
      (fun q ↦ (-S q) • partialSnd r q) Ω := fun q hq ↦ by
    simpa only [ν, S, neg_mul] using (hcross q hq).2
  have hmout := asymptoticNormal_moutardEq hΩ hr ha₂ hb₂ hφ hasymp hφ_u hφ_v
  intro p hp
  have hd1 : (-partialSnd S p) • partialFst r p + (-S p) • partialFst (partialSnd r) p =
      cross3 (partialFst ν p) (partialSnd ν p) := by
    have h := partialSnd_congrOn hΩ hp h1
    rw [contDiffOn_partialSnd_cross3 hΩ hνu1 hν1 hp,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hν_cd hp, hmout p hp,
      cross3_smul_left, cross3_self, smul_zero, zero_add,
      contDiffOn_partialSnd_smul hΩ hS_cd.neg hru1 hp, partialSnd_neg,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hr2 hp] at h
    exact h.symm
  have hd2 : (-partialFst S p) • partialSnd r p + (-S p) • partialFst (partialSnd r) p =
      cross3 (partialFst ν p) (partialSnd ν p) := by
    have h := partialFst_congrOn hΩ hp h2
    rw [contDiffOn_partialFst_cross3 hΩ hν1 hνv1 hp, hmout p hp,
      cross3_smul_right, cross3_self, smul_zero, add_zero,
      contDiffOn_partialFst_smul hΩ hS_cd.neg hrv1 hp, partialFst_neg] at h
    exact h.symm
  have hlin : partialFst S p • partialSnd r p = partialSnd S p • partialFst r p := by
    have heq := add_right_cancel (hd1.trans hd2.symm)
    rw [neg_smul, neg_smul, neg_inj] at heq
    exact heq.symm
  have hc_ne : cross3 (partialFst r p) (partialSnd r p) ≠ 0 := hasymp.cross_ne_zero hp
  have hSu : partialFst S p = 0 := by
    have hc := congrArg (cross3 (partialFst r p)) hlin
    rw [cross3_smul_right, cross3_smul_right, cross3_self, smul_zero] at hc
    exact (smul_eq_zero.mp hc).resolve_right hc_ne
  have hSv : partialSnd S p = 0 := by
    rw [hSu, zero_smul] at hlin
    have hc := congrArg (fun w ↦ cross3 w (partialSnd r p)) hlin.symm
    rw [cross3_smul_left, cross3_zero_left] at hc
    exact (smul_eq_zero.mp hc).resolve_right hc_ne
  exact ⟨hSu, hSv⟩

/-- Forward Lelieuvre derivation on an open convex rectangle `I ×ˢ J`: for any `C³` asymptotic
surface `r` with `C²` potential `φ` (`partialFst φ = a₁`, `partialSnd φ = b₂`), there exist an
additive shift `c : ℝ` and an orientation sign `σ : ℝ` (`σ = 1 ∨ σ = -1`, with `σ = 1` whenever
`⟪r_{,uv} (z₀, y₀), r_{,u} (z₀, y₀) × r_{,v} (z₀, y₀)⟫ < 0`) such that for
`φ' = fun q ↦ φ q + c` and `ν' = asymptoticNormal r φ'`, the rescaled position vector `σ • r`
satisfies the Lelieuvre equations `(σ • r)_{,u} = ν'_{,u} × ν'` and
`(σ • r)_{,v} = ν' × ν'_{,v}` throughout `I ×ˢ J`. -/
theorem lelieuvre_of_asymptoticPotential_on_rect
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ φ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 3 r (I ×ˢ J))
    (ha₂ : ContDiffOn ℝ 1 a₂ (I ×ˢ J))
    (hφ : ContDiffOn ℝ 2 φ (I ×ˢ J))
    (hasymp : IsAsymptoticSurfaceOn (I ×ˢ J) r a₁ b₁ a₂ b₂)
    (hφ_u : ∀ p ∈ I ×ˢ J, partialFst φ p = a₁ p)
    (hφ_v : ∀ p ∈ I ×ˢ J, partialSnd φ p = b₂ p) :
    ∃ c σ : ℝ,
      (σ = 1 ∨ σ = -1) ∧
      (⟪partialFst (partialSnd r) (z₀, y₀),
        cross3 (partialFst r (z₀, y₀)) (partialSnd r (z₀, y₀))⟫ < 0 → σ = 1) ∧
      (∀ p ∈ I ×ˢ J,
        partialFst (fun q ↦ σ • r q) p =
          cross3 (partialFst (asymptoticNormal r (fun q ↦ φ q + c)) p)
            (asymptoticNormal r (fun q ↦ φ q + c) p)) ∧
      (∀ p ∈ I ×ˢ J,
        partialSnd (fun q ↦ σ • r q) p =
          cross3 (asymptoticNormal r (fun q ↦ φ q + c) p)
            (partialSnd (asymptoticNormal r (fun q ↦ φ q + c)) p)) := by
  have hIJ := hI.prod hJ
  let p₀ : ℝ × ℝ := (z₀, y₀)
  have hp₀ : p₀ ∈ I ×ˢ J := ⟨hz₀, hy₀⟩
  let M : ℝ × ℝ → ℝ := fun q ↦
    ⟪partialFst (partialSnd r) q, cross3 (partialFst r q) (partialSnd r q)⟫
  let S : ℝ × ℝ → ℝ := fun q ↦ Real.exp (-2 * φ q) * M q
  have hφ1 : ContDiffOn ℝ 1 φ (I ×ˢ J) := hφ.of_le (by norm_num)
  have hS_cd : ContDiffOn ℝ 1 S (I ×ˢ J) := asymptoticScale_contDiffOn hIJ hr hφ1
  have hderiv := asymptoticNormal_scale_deriv_zero hIJ hr ha₂ hφ hasymp hφ_u hφ_v
  have hS_const : ∀ p ∈ I ×ˢ J, S p = S p₀ := fun p hp ↦
    eq_const_of_partialFst_partialSnd_eq_zero hI hIc hJ hJc hS_cd
      (fun q hq ↦ (hderiv q hq).1) (fun q hq ↦ (hderiv q hq).2) hp hp₀
  have hM₀ : M p₀ ≠ 0 := hasymp.2.2 p₀ hp₀
  have hexp₀ : 0 < Real.exp (-2 * φ p₀) := Real.exp_pos _
  have hS₀ : S p₀ ≠ 0 := mul_ne_zero hexp₀.ne' hM₀
  let c : ℝ := (1 / 2) * Real.log |S p₀|
  let σ : ℝ := if M p₀ < 0 then 1 else -1
  have hexp_c : Real.exp (-2 * c) = |S p₀|⁻¹ := by
    have harg : -2 * c = -Real.log |S p₀| := by simp only [c]; ring
    rw [harg, Real.exp_neg, Real.exp_log (abs_pos.mpr hS₀)]
  have hscale_base : -Real.exp (-2 * c) * S p₀ = σ := by
    rw [hexp_c]
    rcases lt_or_gt_of_ne hM₀ with hneg | hpos
    · have hSneg : S p₀ < 0 := mul_neg_of_pos_of_neg hexp₀ hneg
      have hσ : σ = 1 := by simp [σ, hneg]
      rw [hσ, abs_of_neg hSneg]
      field_simp
    · have hSpos : 0 < S p₀ := mul_pos hexp₀ hpos
      have hnot : ¬ M p₀ < 0 := not_lt_of_gt hpos
      have hσ : σ = -1 := by simp [σ, hnot]
      rw [hσ, abs_of_pos hSpos]
      field_simp
  let φ' : ℝ × ℝ → ℝ := fun q ↦ φ q + c
  have hφ'1 : ContDiffOn ℝ 1 φ' (I ×ˢ J) := hφ1.add contDiffOn_const
  have hφ'_u : ∀ p ∈ I ×ˢ J, partialFst φ' p = a₁ p := fun p hp ↦ by
    rw [partialFst_add (hφ1.differentiableAt_fst hIJ le_rfl hp) (differentiableAt_const c),
      partialFst_const, add_zero, hφ_u p hp]
  have hφ'_v : ∀ p ∈ I ×ˢ J, partialSnd φ' p = b₂ p := fun p hp ↦ by
    rw [partialSnd_add (hφ1.differentiableAt_snd hIJ le_rfl hp) (differentiableAt_const c),
      partialSnd_const, add_zero, hφ_v p hp]
  have hcross' := asymptoticNormal_cross_eq hIJ (hr.of_le (by norm_num)) hφ'1 hasymp hφ'_u hφ'_v
  have hscale_all : ∀ p ∈ I ×ˢ J, -Real.exp (-2 * φ' p) * M p = σ := fun p hp ↦ by
    have hsplit : -2 * φ' p = -2 * c + (-2 * φ p) := by simp only [φ']; ring
    calc -Real.exp (-2 * φ' p) * M p
        = -Real.exp (-2 * c) * S p := by rw [hsplit, Real.exp_add]; simp only [S]; ring
      _ = -Real.exp (-2 * c) * S p₀ := by rw [hS_const p hp]
      _ = σ := hscale_base
  refine ⟨c, σ, ?_, fun h ↦ by simp [σ, M, p₀, h], fun p hp ↦ ?_, fun p hp ↦ ?_⟩
  · by_cases h : M p₀ < 0 <;> simp [σ, h]
  · rw [partialFst_const_smul, (hcross' p hp).1, hscale_all p hp]
  · rw [partialSnd_const_smul, (hcross' p hp).2, hscale_all p hp]

/-- End-to-end forward Lelieuvre representation on an open convex rectangle `I ×ˢ J`: any `C⁴`
asymptotic surface `r` with `C²` coefficients `a₁, b₁, a₂, b₂` admits a `C³` potential `φ` and
an orientation sign `σ ∈ {1, -1}` (`σ = 1` when `⟪r_{,uv} (z₀, y₀), r_{,u} (z₀, y₀) × r_{,v}
(z₀, y₀)⟫ < 0`) such that `ν = asymptoticNormal r φ` solves the Moutard equation with potential
`φ_{,uv} + b₁ * a₂` and generates `σ • r` via the Lelieuvre formulas on `I ×ˢ J`. -/
theorem exists_lelieuvre_of_isAsymptoticSurfaceOn_rect
    {I J : Set ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J) (hJc : Convex ℝ J)
    {z₀ y₀ : ℝ} (hz₀ : z₀ ∈ I) (hy₀ : y₀ ∈ J)
    {r : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)} {a₁ b₁ a₂ b₂ : ℝ × ℝ → ℝ}
    (hr : ContDiffOn ℝ 4 r (I ×ˢ J))
    (ha₁ : ContDiffOn ℝ 2 a₁ (I ×ˢ J)) (hb₁ : ContDiffOn ℝ 2 b₁ (I ×ˢ J))
    (ha₂ : ContDiffOn ℝ 2 a₂ (I ×ˢ J)) (hb₂ : ContDiffOn ℝ 2 b₂ (I ×ˢ J))
    (hasymp : IsAsymptoticSurfaceOn (I ×ˢ J) r a₁ b₁ a₂ b₂) :
    ∃ (φ : ℝ × ℝ → ℝ) (σ : ℝ),
      ContDiffOn ℝ 3 φ (I ×ˢ J) ∧
      (σ = 1 ∨ σ = -1) ∧
      (⟪partialFst (partialSnd r) (z₀, y₀),
        cross3 (partialFst r (z₀, y₀)) (partialSnd r (z₀, y₀))⟫ < 0 → σ = 1) ∧
      (∀ p ∈ I ×ˢ J, partialFst φ p = a₁ p) ∧
      (∀ p ∈ I ×ˢ J, partialSnd φ p = b₂ p) ∧
      (∀ p ∈ I ×ˢ J, partialFst (partialSnd (asymptoticNormal r φ)) p =
        (partialFst (partialSnd φ) p + b₁ p * a₂ p) • asymptoticNormal r φ p) ∧
      (∀ p ∈ I ×ˢ J, partialFst (fun q ↦ σ • r q) p =
        cross3 (partialFst (asymptoticNormal r φ) p) (asymptoticNormal r φ p)) ∧
      (∀ p ∈ I ×ˢ J, partialSnd (fun q ↦ σ • r q) p =
        cross3 (asymptoticNormal r φ p) (partialSnd (asymptoticNormal r φ) p)) := by
  have hIJ := hI.prod hJ
  obtain ⟨φ₀, hφ₀_cd, -, hφ₀_u, hφ₀_v⟩ :=
    asymptoticCompatibility_on_rect hI hIc hJ hJc (c₀ := 0) hz₀ hy₀ hr ha₁ hb₁ ha₂ hb₂ hasymp
  obtain ⟨c, σ, hσ, hσ_neg, hlel_u, hlel_v⟩ :=
    lelieuvre_of_asymptoticPotential_on_rect hI hIc hJ hJc hz₀ hy₀
      (hr.of_le (by norm_num)) (ha₂.of_le (by norm_num)) (hφ₀_cd.of_le (by norm_num))
      hasymp hφ₀_u hφ₀_v
  let φ : ℝ × ℝ → ℝ := fun q ↦ φ₀ q + c
  have hφ_cd : ContDiffOn ℝ 3 φ (I ×ˢ J) := hφ₀_cd.add contDiffOn_const
  have hφ₀_1 : ContDiffOn ℝ 1 φ₀ (I ×ˢ J) := hφ₀_cd.of_le (by norm_num)
  have hφ_u : ∀ p ∈ I ×ˢ J, partialFst φ p = a₁ p := fun p hp ↦ by
    rw [partialFst_add (hφ₀_1.differentiableAt_fst hIJ le_rfl hp) (differentiableAt_const c),
      partialFst_const, add_zero, hφ₀_u p hp]
  have hφ_v : ∀ p ∈ I ×ˢ J, partialSnd φ p = b₂ p := fun p hp ↦ by
    rw [partialSnd_add (hφ₀_1.differentiableAt_snd hIJ le_rfl hp) (differentiableAt_const c),
      partialSnd_const, add_zero, hφ₀_v p hp]
  refine ⟨φ, σ, hφ_cd, hσ, hσ_neg, hφ_u, hφ_v,
    asymptoticNormal_moutardEq hIJ (hr.of_le (by norm_num)) (ha₂.of_le (by norm_num))
      (hb₂.of_le (by norm_num)) (hφ_cd.of_le (by norm_num)) hasymp hφ_u hφ_v,
    hlel_u, hlel_v⟩

end HyperbolicSurfaces

/-! ### 3. Hyperbolic Surface Witnesses and Potential-Sign Counterexample -/

section Witnesses

/-- Hyperbolic saddle surface `r (u, v) = (u, v, -u * v)` in asymptotic coordinates. -/
noncomputable def saddleSurface (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[p.1, p.2, -p.1 * p.2]

/-- Definitional unfolding of `saddleSurface`. -/
theorem saddleSurface_def (p : ℝ × ℝ) :
    saddleSurface p = !₂[p.1, p.2, -p.1 * p.2] := by rfl

/-- Pointwise evaluation formula for `saddleSurface`. -/
@[simp, grind =]
theorem saddleSurface_apply (p : ℝ × ℝ) :
    saddleSurface p = !₂[p.1, p.2, -p.1 * p.2] := by rfl

private lemma saddleSurface_partialFst (p : ℝ × ℝ) :
    partialFst saddleSurface p = !₂[1, 0, -p.2] := by
  rw [partialFst_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_id' p.1
  · exact hasDerivAt_const p.1 p.2
  · exact ((hasDerivAt_id' p.1).neg.mul_const p.2).congr_deriv (by simp)

private lemma saddleSurface_partialSnd (p : ℝ × ℝ) :
    partialSnd saddleSurface p = !₂[0, 1, -p.1] := by
  rw [partialSnd_def]
  refine HasDerivAt.deriv (hasDerivAt_euclidean_iff.mpr fun i ↦ ?_)
  fin_cases i
  · exact hasDerivAt_const p.2 p.1
  · exact hasDerivAt_id' p.2
  · exact ((hasDerivAt_id' p.2).const_mul (-p.1)).congr_deriv (by simp)

/-- The hyperbolic saddle `r (u, v) = (u, v, -u * v)` is a global asymptotic surface with
vanishing coefficients `a₁ = b₁ = a₂ = b₂ = 0`. -/
theorem isAsymptoticSurfaceOn_saddleSurface :
    IsAsymptoticSurfaceOn Set.univ saddleSurface
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 0) := by
  have hru : partialFst saddleSurface = fun p ↦ !₂[1, 0, -p.2] := funext saddleSurface_partialFst
  have hrv : partialSnd saddleSurface = fun p ↦ !₂[0, 1, -p.1] := funext saddleSurface_partialSnd
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [hru, partialFst_def]; simp [(hasDerivAt_const p.1 !₂[(1 : ℝ), 0, -p.2]).deriv]
  · rw [hrv, partialSnd_def]; simp [(hasDerivAt_const p.2 !₂[(0 : ℝ), 1, -p.1]).deriv]
  · rw [hrv, partialFst_def]
    have hd : HasDerivAt (fun x : ℝ ↦ !₂[(0 : ℝ), 1, -x]) !₂[0, 0, -1] p.1 := by
      refine hasDerivAt_euclidean_iff.mpr fun i ↦ ?_
      fin_cases i
      · exact hasDerivAt_const p.1 (0 : ℝ)
      · exact hasDerivAt_const p.1 (1 : ℝ)
      · exact (hasDerivAt_id' p.1).neg
    rw [hd.deriv, saddleSurface_partialFst]
    have hval : ⟪!₂[(0 : ℝ), 0, -1], cross3 !₂[1, 0, -p.2] !₂[0, 1, -p.1]⟫ = -1 := by
      simp [inner_eq_dotProduct, ofLp_cross3, cross_apply]
    rw [hval]; norm_num

/-- Exponential-trigonometric building block for `erratumSurface`. -/
noncomputable def erratumComp (a b c d p q x y : ℝ) : ℝ :=
  Real.exp (a * x + b * y) * (p * Real.cos (c * x + d * y) + q * Real.sin (c * x + d * y))

/-- Definitional unfolding of `erratumComp`. -/
theorem erratumComp_def (a b c d p q x y : ℝ) :
    erratumComp a b c d p q x y =
      Real.exp (a * x + b * y) *
        (p * Real.cos (c * x + d * y) + q * Real.sin (c * x + d * y)) := by
  rfl

private lemma erratumComp_contDiff (a b c d p q : ℝ) :
    ContDiff ℝ 3 (fun r : ℝ × ℝ ↦ erratumComp a b c d p q r.1 r.2) := by
  have h1 : ContDiff ℝ 3 (fun r : ℝ × ℝ ↦ a * r.1 + b * r.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  have h2 : ContDiff ℝ 3 (fun r : ℝ × ℝ ↦ c * r.1 + d * r.2) :=
    (contDiff_const.mul contDiff_fst).add (contDiff_const.mul contDiff_snd)
  exact h1.exp.mul ((contDiff_const.mul h2.cos).add (contDiff_const.mul h2.sin))

private lemma erratumComp_partialFst (a b c d p q : ℝ) (r : ℝ × ℝ) :
    partialFst (fun s : ℝ × ℝ ↦ erratumComp a b c d p q s.1 s.2) r =
      erratumComp a b c d (a * p + c * q) (a * q - c * p) r.1 r.2 := by
  rw [partialFst_def]
  have hexp : HasDerivAt (fun x ↦ Real.exp (a * x + b * r.2))
      (a * Real.exp (a * r.1 + b * r.2)) r.1 :=
    (((hasDerivAt_id' r.1).const_mul a).add_const (b * r.2)).exp.congr_deriv (by ring)
  have harg : HasDerivAt (fun x ↦ c * x + d * r.2) c r.1 :=
    (((hasDerivAt_id' r.1).const_mul c).add_const (d * r.2)).congr_deriv (by ring)
  exact (hexp.mul ((harg.cos.const_mul p).add (harg.sin.const_mul q))).congr_deriv
    (by simp only [erratumComp, Pi.add_apply]; ring) |>.deriv

private lemma erratumComp_partialSnd (a b c d p q : ℝ) (r : ℝ × ℝ) :
    partialSnd (fun s : ℝ × ℝ ↦ erratumComp a b c d p q s.1 s.2) r =
      erratumComp a b c d (b * p + d * q) (b * q - d * p) r.1 r.2 := by
  rw [partialSnd_def]
  have hexp : HasDerivAt (fun y ↦ Real.exp (a * r.1 + b * y))
      (b * Real.exp (a * r.1 + b * r.2)) r.2 :=
    (((hasDerivAt_id' r.2).const_mul b).const_add (a * r.1)).exp.congr_deriv (by ring)
  have harg : HasDerivAt (fun y ↦ c * r.1 + d * y) d r.2 :=
    (((hasDerivAt_id' r.2).const_mul d).const_add (c * r.1)).congr_deriv (by ring)
  exact (hexp.mul ((harg.cos.const_mul p).add (harg.sin.const_mul q))).congr_deriv
    (by simp only [erratumComp, Pi.add_apply]; ring) |>.deriv

private lemma erratumComp_fst_norm (p q p' q' : ℝ)
    (hp : -(1 / 2) * p + Real.sqrt 3 / 2 * q = p')
    (hq : -(1 / 2) * q - Real.sqrt 3 / 2 * p = q') (r : ℝ × ℝ) :
    partialFst (fun s : ℝ × ℝ ↦ erratumComp (-(1 / 2)) (-(1 / 2))
      (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) p q s.1 s.2) r =
      erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
        p' q' r.1 r.2 := by
  rw [erratumComp_partialFst, hp, hq]

private lemma erratumComp_snd_norm (p q p' q' : ℝ)
    (hp : -(1 / 2) * p + -(Real.sqrt 3 / 2) * q = p')
    (hq : -(1 / 2) * q - -(Real.sqrt 3 / 2) * p = q') (r : ℝ × ℝ) :
    partialSnd (fun s : ℝ × ℝ ↦ erratumComp (-(1 / 2)) (-(1 / 2))
      (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) p q s.1 s.2) r =
      erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
        p' q' r.1 r.2 := by
  rw [erratumComp_partialSnd, hp, hq]

/-- Real-analytic hyperbolic surface `r (u, v) = (exp(u+v), exp(-(u+v)/2) cos(√3(u-v)/2),
exp(-(u+v)/2) sin(√3(u-v)/2))` with `a₁ = 0`, `b₁ = 1`, `a₂ = 1`, `b₂ = 0`, and `φ = 0`,
witnessing the sign `+ b₁ * a₂` in `asymptoticNormal_moutardEq` and refuting `- b₁ * a₂`. -/
noncomputable def erratumSurface (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p.1 + p.2),
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) 1 0 p.1 p.2,
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) 0 1 p.1 p.2]

/-- Definitional unfolding of `erratumSurface`. -/
theorem erratumSurface_def (p : ℝ × ℝ) :
    erratumSurface p =
      !₂[Real.exp (p.1 + p.2),
        erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) 1 0 p.1 p.2,
        erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2)) 0 1 p.1 p.2] := by
  rfl

private lemma erratumSurface_contDiffOn : ContDiffOn ℝ 3 erratumSurface Set.univ := by
  refine ((EuclideanSpace.equiv (Fin 3) ℝ).symm.contDiff.comp
    (contDiff_pi.mpr fun i ↦ ?_)).contDiffOn
  fin_cases i
  · exact (contDiff_fst.add contDiff_snd).exp
  · exact erratumComp_contDiff _ _ _ _ 1 0
  · exact erratumComp_contDiff _ _ _ _ 0 1

private noncomputable def erratumU (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p.1 + p.2),
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
      (-(1 / 2)) (-(Real.sqrt 3 / 2)) p.1 p.2,
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
      (Real.sqrt 3 / 2) (-(1 / 2)) p.1 p.2]

private noncomputable def erratumV (p : ℝ × ℝ) : EuclideanSpace ℝ (Fin 3) :=
  !₂[Real.exp (p.1 + p.2),
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
      (-(1 / 2)) (Real.sqrt 3 / 2) p.1 p.2,
    erratumComp (-(1 / 2)) (-(1 / 2)) (Real.sqrt 3 / 2) (-(Real.sqrt 3 / 2))
      (-(Real.sqrt 3 / 2)) (-(1 / 2)) p.1 p.2]

private lemma erratumSurface_partialFst : partialFst erratumSurface = erratumU := by
  ext1 p
  refine ext_fin3 ?_ ?_ ?_ <;>
    rw [← partialFst_proj isOpen_univ (erratumSurface_contDiffOn.of_le (by norm_num)) (mem_univ p)]
  · dsimp only [erratumSurface, erratumU, Matrix.cons_val_zero]
    rw [partialFst_def]
    exact (((hasDerivAt_id' p.1).add_const p.2).exp.congr_deriv (mul_one _)).deriv
  · exact erratumComp_fst_norm 1 0 _ _ (by ring) (by ring) p
  · exact erratumComp_fst_norm 0 1 _ _ (by ring) (by ring) p

private lemma erratumSurface_partialSnd : partialSnd erratumSurface = erratumV := by
  ext1 p
  refine ext_fin3 ?_ ?_ ?_ <;>
    rw [← partialSnd_proj isOpen_univ (erratumSurface_contDiffOn.of_le (by norm_num)) (mem_univ p)]
  · dsimp only [erratumSurface, erratumV, Matrix.cons_val_zero]
    rw [partialSnd_def]
    exact (((hasDerivAt_id' p.2).const_add p.1).exp.congr_deriv (mul_one _)).deriv
  · exact erratumComp_snd_norm 1 0 _ _ (by ring) (by ring) p
  · exact erratumComp_snd_norm 0 1 _ _ (by ring) (by ring) p

/-- `erratumSurface` is a global asymptotic surface on `ℝ × ℝ` with `a₁ = 0`, `b₁ = 1`,
`a₂ = 1`, `b₂ = 0`. -/
theorem isAsymptoticSurfaceOn_erratumSurface :
    IsAsymptoticSurfaceOn Set.univ erratumSurface
      (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 0) := by
  have hsqrt : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hru_cd := partialFst_cd 1 isOpen_univ (erratumSurface_contDiffOn.of_le (by norm_num))
  have hrv_cd := partialSnd_cd 1 isOpen_univ (erratumSurface_contDiffOn.of_le (by norm_num))
  refine ⟨fun p _ ↦ ?_, fun p _ ↦ ?_, fun p _ ↦ ?_⟩
  · rw [erratumSurface_partialFst, erratumSurface_partialSnd]
    refine ext_fin3 ?_ ?_ ?_ <;>
      rw [← partialFst_proj isOpen_univ (erratumSurface_partialFst ▸ hru_cd) (mem_univ p)]
    · dsimp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      rw [partialFst_def, ((hasDerivAt_id' p.1).add_const p.2).exp.deriv]; ring
    · simp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, zero_mul, one_mul, zero_add]
      exact erratumComp_fst_norm _ _ _ _ (by linear_combination -(1 / 4) * hsqrt) (by ring) p
    · simp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec3_val_two, zero_mul, one_mul, zero_add]
      exact erratumComp_fst_norm _ _ _ _ (by ring) (by linear_combination -(1 / 4) * hsqrt) p
  · rw [erratumSurface_partialFst, erratumSurface_partialSnd]
    refine ext_fin3 ?_ ?_ ?_ <;>
      rw [← partialSnd_proj isOpen_univ (erratumSurface_partialSnd ▸ hrv_cd) (mem_univ p)]
    · dsimp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_zero]
      rw [partialSnd_def, ((hasDerivAt_id' p.2).const_add p.1).exp.deriv]; ring
    · simp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        Matrix.cons_val_one, zero_mul, one_mul, add_zero]
      exact erratumComp_snd_norm _ _ _ _ (by linear_combination -(1 / 4) * hsqrt) (by ring) p
    · simp only [erratumU, erratumV, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        vec3_val_two, zero_mul, one_mul, add_zero]
      exact erratumComp_snd_norm _ _ _ _ (by ring) (by linear_combination -(1 / 4) * hsqrt) p
  · have hruv : partialFst (partialSnd erratumSurface) p = erratumSurface p := by
      rw [erratumSurface_partialSnd]
      refine ext_fin3 ?_ ?_ ?_ <;>
        rw [← partialFst_proj isOpen_univ (erratumSurface_partialSnd ▸ hrv_cd) (mem_univ p)]
      · dsimp only [erratumV, erratumSurface, Matrix.cons_val_zero]
        rw [partialFst_def]
        exact (((hasDerivAt_id' p.1).add_const p.2).exp.congr_deriv (mul_one _)).deriv
      · exact erratumComp_fst_norm _ _ 1 0 (by linear_combination 1 / 4 * hsqrt) (by ring) p
      · exact erratumComp_fst_norm _ _ 0 1 (by ring) (by linear_combination 1 / 4 * hsqrt) p
    rw [hruv, erratumSurface_partialFst, erratumSurface_partialSnd]
    set α := Real.sqrt 3 / 2 * p.1 + -(Real.sqrt 3 / 2) * p.2
    have hexp_cancel : Real.exp (p.1 + p.2) *
        (Real.exp (-(1 / 2) * p.1 + -(1 / 2) * p.2) *
          Real.exp (-(1 / 2) * p.1 + -(1 / 2) * p.2)) = 1 := by
      rw [← Real.exp_add, ← Real.exp_add]
      have harg0 : p.1 + p.2 + (-(1 / 2) * p.1 + -(1 / 2) * p.2 +
          (-(1 / 2) * p.1 + -(1 / 2) * p.2)) = 0 := by ring
      rw [harg0, Real.exp_zero]
    have hval : ⟪erratumSurface p, cross3 (erratumU p) (erratumV p)⟫ =
        (3 / 2 * Real.sqrt 3) * (Real.exp (p.1 + p.2) *
          (Real.exp (-(1 / 2) * p.1 + -(1 / 2) * p.2) *
            Real.exp (-(1 / 2) * p.1 + -(1 / 2) * p.2))) *
          (Real.cos α ^ 2 + Real.sin α ^ 2) := by
      simp only [erratumSurface, erratumU, erratumV, erratumComp, α, inner_eq_dotProduct,
        ofLp_cross3, cross_apply, dotProduct, Fin.sum_univ_three,
        Matrix.cons_val_zero, Matrix.cons_val_one, vec3_val_two]
      ring
    rw [hval, hexp_cancel, Real.cos_sq_add_sin_sq α, mul_one, mul_one]
    positivity

/-- Explicit counterexample showing that the sign `- b₁ * a₂` in the Moutard potential fails on
`erratumSurface` at `(0, 0)`, whereas the potential `φ_{,uv} + b₁ * a₂` holds. -/
theorem not_paper_eq_two_six_erratumSurface :
    let a₁ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let b₁ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let a₂ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let b₂ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let φ : ℝ × ℝ → ℝ := fun _ ↦ 0
    let ν := asymptoticNormal erratumSurface φ
    IsAsymptoticSurfaceOn Set.univ erratumSurface a₁ b₁ a₂ b₂ ∧
    partialFst (partialSnd ν) (0, 0) =
      (partialFst (partialSnd φ) (0, 0) + b₁ (0, 0) * a₂ (0, 0)) • ν (0, 0) ∧
    partialFst (partialSnd ν) (0, 0) ≠
      (partialFst (partialSnd φ) (0, 0) - b₁ (0, 0) * a₂ (0, 0)) • ν (0, 0) := by
  have hpos := asymptoticNormal_moutardEq isOpen_univ erratumSurface_contDiffOn
    (contDiffOn_const (c := (1 : ℝ))) (contDiffOn_const (c := (0 : ℝ)))
    (contDiffOn_const (c := (0 : ℝ))) isAsymptoticSurfaceOn_erratumSurface
    (fun _ _ ↦ by simp) (fun _ _ ↦ by simp) (0, 0) (mem_univ _)
  refine ⟨isAsymptoticSurfaceOn_erratumSurface, hpos, ?_⟩
  have h00 : partialFst (partialSnd (fun _ : ℝ × ℝ ↦ (0 : ℝ))) (0, 0) = 0 := by
    simp [partialFst_def]
  rw [h00, zero_add, one_mul, one_smul] at hpos
  dsimp only
  rw [hpos, h00, zero_sub, one_mul, neg_one_smul]
  intro heq
  have hν0 : asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0) = 0 := by
    have : (2 : ℝ) • asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0) = 0 := by
      calc (2 : ℝ) • asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0)
          = asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0) -
              -asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0) := by module
        _ = 0 := sub_eq_zero.mpr heq
    exact (smul_eq_zero.mp this).resolve_left (by norm_num)
  have h0_coord : asymptoticNormal erratumSurface (fun _ ↦ 0) (0, 0) 0 = Real.sqrt 3 / 2 := by
    simp [erratumSurface_partialFst, erratumSurface_partialSnd,
      erratumU, erratumV, erratumComp, ofLp_cross3, cross_apply]
    ring
  rw [hν0] at h0_coord
  have hgt : (0 : ℝ) < Real.sqrt 3 / 2 := by positivity
  simp only [PiLp.zero_apply] at h0_coord
  linarith

end Witnesses

end Papers.arxiv_2308_15959
