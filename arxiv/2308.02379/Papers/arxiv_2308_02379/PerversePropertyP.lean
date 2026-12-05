module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Meirav Amram, Michael Dettweiler, Stefan
   Reiter, "Monodromy of the Radon transform", arXiv:2308.02379,
   https://arxiv.org/abs/2308.02379. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.PerverseSheaves.AbelianHeart.Cohomology
public import Mathlib.Algebra.Category.ModuleCat.Biproducts
public import Mathlib.Algebra.Category.ModuleCat.Simple
public import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Perverse Sheaves with Property `P` and Simplicity of the Radon Transform

This module formalizes the cohomological vanishing condition **property `P`** for perverse sheaves
on $\mathbb{P}^2$ and its consequences for the perversity and simplicity of the Brylinski--Radon
transform $\mathcal{R}(K) = Rp_{2*} p_1^*(K)[1]$, following Section 1 of Amram, Dettweiler, and
Reiter (`arXiv:2308.02379v1`).

## Main declarations

- `Papers.arxiv_2308_02379.HasPropertyP`, `hasPropertyP_def`, `hasPropertyP_iff`,
  `hasPropertyP_zero`, `hasPropertyP_biprod`, `hasPropertyP_biprod_iff`,
  `HasPropertyP.of_iso`, `hasPropertyP_iff_of_iso`:
  hypercohomological vanishing $\mathcal{K}^i = 0$ for all $i \neq 0$ (Definition 1.2).
- `Papers.arxiv_2308_02379.IsReducedPerverse`, `isReducedPerverse_def`,
  `isReducedPerverse_iff`, `isReducedPerverse_of_isZero`, `IsReducedPerverse.of_iso`,
  `isReducedPerverse_iff_of_iso`:
  perverse objects admitting no nontrivial constant subobject (Kiehl--Weissauer p. 211 convention).
- `Papers.arxiv_2308_02379.subsingleton_mid_of_exact`,
  `subsingleton_mid_of_range_eq_ker`, `hasPropertyP_of_vanishing_criterion`:
  exact-sequence middle vanishing in `ModuleCat k` and the Artin vanishing + trivial local
  monodromy criterion for property `P` (Remark 1.3).
- `Papers.arxiv_2308_02379.isZero_pStar_of_preservesZeroMorphisms`,
  `isZero_radon_ne_zero_of_hasPropertyP`,
  `isZero_radon_ne_zero_of_simple_deg_neg_two`,
  `mem_heart_of_bounded_of_forall_isZero_heartCohomology`,
  `isZero_const_summand_of_hasPropertyP`,
  `radon_iso_simple_of_hasPropertyP`,
  `simple_radon_of_simple_hasPropertyP`,
  `not_simple_biprod_of_not_isZero`:
  perversity of $\mathcal{R}(K)$ in degree $0$, vanishing of the maximal constant subobject
  $\tilde{p}^*[2]\mathcal{K}^{-1}$, and simplicity of $\mathcal{R}(K)$ for simple objects with
  property `P` (Proposition 1.4).
- `Papers.arxiv_2308_02379.example51Hypercohomology`,
  `example51RadonDegZero`, `example51Radon`,
  `hasPropertyP_example51Hypercohomology`, `simple_example51RadonDegZero`,
  `isZero_example51Radon_ne_zero`, `simple_example51Radon_decomp`,
  `zariskiCurveCHypercohomology`, `zariskiCurveCRadonDegZero`,
  `not_hasPropertyP_zariskiCurveCHypercohomology`,
  `not_simple_zariskiCurveCRadonDegZero`:
  concrete non-vacuous instantiations on `ModuleCat ℚ` for the four-line elliptic fibration
  example (Example 5.1) and the six-cuspidal Zariski sextic with cusps on a conic (Theorem 5.3
  and Remark 5.4(1)).

## Source correspondence

- `main.tex` (`arXiv:2308.02379v1`):
  - Definition 1.2 (`\label{catP}`, lines 814--818): `HasPropertyP`, `hasPropertyP_iff`,
    `hasPropertyP_zero`, `hasPropertyP_biprod`, `HasPropertyP.of_iso`, and `IsReducedPerverse`
    (lines 810--812, citing Kiehl--Weissauer p. 211).
  - Remark 1.3 (`\label{remp}`, lines 819--836): `subsingleton_mid_of_exact`,
    `subsingleton_mid_of_range_eq_ker`, and `hasPropertyP_of_vanishing_criterion`.
  - Proposition 1.4 (`\label{propP}`, lines 838--880):
    - Part (1), first claim: `isZero_radon_ne_zero_of_hasPropertyP` and
      `mem_heart_of_bounded_of_forall_isZero_heartCohomology`.
    - Part (1), second claim: `isZero_radon_ne_zero_of_simple_deg_neg_two`.
    - Part (2): `isZero_const_summand_of_hasPropertyP`, `radon_iso_simple_of_hasPropertyP`,
      and `simple_radon_of_simple_hasPropertyP`.
  - Section 5, Example 5.1 (`\label{prop4}`, lines 1543--1597) and Theorem 5.3 / Remark 5.4(1)
    (`\label{thmzariski}`, lines 1690--1700): positive and negative `ModuleCat ℚ` witnesses.

## Formalization Notes

None.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Triangulated

namespace Papers.arxiv_2308_02379

/-! ### Definition 1.2: Property `P` and reduced perverse objects -/

section PropertyP

/-- A graded `k`-module `K : ℤ → ModuleCat k` (representing the hypercohomology
$\mathcal{K}^i = R^i p_*(K)$ of a perverse sheaf $K$ on $\mathbb{P}^2$) satisfies **property `P`**
if $\mathcal{K}^i = 0$ for every $i \neq 0$ (Definition 1.2 of `arXiv:2308.02379v1`). -/
def HasPropertyP {k : Type*} [Ring k] (K : ℤ → ModuleCat k) : Prop :=
  ∀ i : ℤ, i ≠ 0 → Subsingleton (K i)

/-- Definitional unfolding of `HasPropertyP`. -/
theorem hasPropertyP_def {k : Type*} [Ring k] (K : ℤ → ModuleCat k) :
    HasPropertyP K = (∀ i : ℤ, i ≠ 0 → Subsingleton (K i)) :=
  rfl

/-- Characterization of `HasPropertyP` by vanishing outside degree `0`. -/
@[simp, grind =]
theorem hasPropertyP_iff {k : Type*} [Ring k] (K : ℤ → ModuleCat k) :
    HasPropertyP K ↔ ∀ i : ℤ, i ≠ 0 → Subsingleton (K i) :=
  Iff.rfl

/-- The identically zero graded `k`-module satisfies property `P`. -/
theorem hasPropertyP_zero (k : Type*) [Ring k] :
    HasPropertyP (fun _ : ℤ ↦ ModuleCat.of k PUnit) :=
  fun _ _ ↦ inferInstance

/-- Property `P` is closed under binary biproducts of graded `k`-modules. -/
theorem hasPropertyP_biprod {k : Type*} [Ring k] {K₁ K₂ : ℤ → ModuleCat k}
    (h₁ : HasPropertyP K₁) (h₂ : HasPropertyP K₂) :
    HasPropertyP (fun i ↦ K₁ i ⊞ K₂ i) := by
  intro i hi
  have hs₁ : Subsingleton (K₁ i) := h₁ i hi
  have hs₂ : Subsingleton (K₂ i) := h₂ i hi
  exact (ModuleCat.biprodIsoProd (K₁ i) (K₂ i)).toLinearEquiv.toEquiv.subsingleton

/-- A binary biproduct of graded `k`-modules satisfies property `P` if and only if both summands
satisfy property `P`. -/
theorem hasPropertyP_biprod_iff {k : Type*} [Ring k] (K₁ K₂ : ℤ → ModuleCat k) :
    HasPropertyP (fun i ↦ K₁ i ⊞ K₂ i) ↔ HasPropertyP K₁ ∧ HasPropertyP K₂ := by
  refine ⟨fun h ↦ ⟨fun i hi ↦ ?_, fun i hi ↦ ?_⟩, fun ⟨h₁, h₂⟩ ↦ hasPropertyP_biprod h₁ h₂⟩
  · have hzero : IsZero (K₁ i ⊞ K₂ i) := @ModuleCat.isZero_of_subsingleton k _ _ (h i hi)
    have hinl : (biprod.inl : K₁ i ⟶ K₁ i ⊞ K₂ i) = 0 := hzero.eq_of_tgt _ _
    exact ModuleCat.subsingleton_of_isZero
      ((IsZero.iff_isSplitMono_eq_zero (biprod.inl : K₁ i ⟶ K₁ i ⊞ K₂ i)).2 hinl)
  · have hzero : IsZero (K₁ i ⊞ K₂ i) := @ModuleCat.isZero_of_subsingleton k _ _ (h i hi)
    have hinr : (biprod.inr : K₂ i ⟶ K₁ i ⊞ K₂ i) = 0 := hzero.eq_of_tgt _ _
    exact ModuleCat.subsingleton_of_isZero
      ((IsZero.iff_isSplitMono_eq_zero (biprod.inr : K₂ i ⟶ K₁ i ⊞ K₂ i)).2 hinr)

/-- Property `P` is invariant under degreewise isomorphism of graded `k`-modules. -/
theorem HasPropertyP.of_iso {k : Type*} [Ring k] {K₁ K₂ : ℤ → ModuleCat k}
    (e : ∀ i : ℤ, K₁ i ≅ K₂ i) (h : HasPropertyP K₁) : HasPropertyP K₂ := by
  intro i hi
  have hs : Subsingleton (K₁ i) := h i hi
  exact (e i).symm.toLinearEquiv.toEquiv.subsingleton

/-- Degreewise isomorphic graded `k`-modules satisfy property `P` simultaneously. -/
theorem hasPropertyP_iff_of_iso {k : Type*} [Ring k] {K₁ K₂ : ℤ → ModuleCat k}
    (e : ∀ i : ℤ, K₁ i ≅ K₂ i) : HasPropertyP K₁ ↔ HasPropertyP K₂ :=
  ⟨HasPropertyP.of_iso e, HasPropertyP.of_iso fun i ↦ (e i).symm⟩

/-- An object `X` in a category `𝒜` equipped with a constant-sheaf functor
`pStar : ModuleCat k ⥤ 𝒜` is **reduced** (Kiehl--Weissauer, p. 211) if every monomorphism
`f : pStar.obj M ⟶ X` from a constant object has `IsZero (pStar.obj M)`. -/
def IsReducedPerverse {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜) (X : 𝒜) : Prop :=
  ∀ (M : ModuleCat k) (f : pStar.obj M ⟶ X), Mono f → IsZero (pStar.obj M)

/-- Definitional unfolding of `IsReducedPerverse`. -/
theorem isReducedPerverse_def {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜) (X : 𝒜) :
    IsReducedPerverse pStar X =
      (∀ (M : ModuleCat k) (f : pStar.obj M ⟶ X), Mono f → IsZero (pStar.obj M)) :=
  rfl

/-- Characterization of `IsReducedPerverse` via triviality of constant subobjects. -/
@[simp, grind =]
theorem isReducedPerverse_iff {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜) (X : 𝒜) :
    IsReducedPerverse pStar X ↔
      ∀ (M : ModuleCat k) (f : pStar.obj M ⟶ X), Mono f → IsZero (pStar.obj M) :=
  Iff.rfl

/-- Every zero object in `𝒜` is trivially reduced perverse. -/
theorem isReducedPerverse_of_isZero {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    [HasZeroMorphisms 𝒜] (pStar : ModuleCat k ⥤ 𝒜) {X : 𝒜} (hX : IsZero X) :
    IsReducedPerverse pStar X := by
  intro M f _
  have hf : f = 0 := hX.eq_of_tgt f 0
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← cancel_mono f, Category.id_comp, hf, Limits.zero_comp]

/-- `IsReducedPerverse` is invariant under isomorphism in `𝒜`. -/
theorem IsReducedPerverse.of_iso {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    {pStar : ModuleCat k ⥤ 𝒜} {X Y : 𝒜} (e : X ≅ Y) (hX : IsReducedPerverse pStar X) :
    IsReducedPerverse pStar Y := by
  intro M f _
  exact hX M (f ≫ e.inv) inferInstance

/-- Isomorphic objects in `𝒜` are reduced perverse simultaneously. -/
theorem isReducedPerverse_iff_of_iso {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜) {X Y : 𝒜} (e : X ≅ Y) :
    IsReducedPerverse pStar X ↔ IsReducedPerverse pStar Y :=
  ⟨IsReducedPerverse.of_iso e, IsReducedPerverse.of_iso e.symm⟩

end PropertyP

/-! ### Remark 1.3: Exact-sequence vanishing criterion for property `P` -/

section VanishingCriterion

/-- If `S` is an exact short complex `S.X₁ ⟶ S.X₂ ⟶ S.X₃` in `ModuleCat k` whose outer terms
`S.X₁` and `S.X₃` are subsingleton, then the middle term `S.X₂` is also subsingleton. -/
theorem subsingleton_mid_of_exact {k : Type*} [Ring k] (S : ShortComplex (ModuleCat k))
    (hS : S.Exact) [Subsingleton S.X₁] [Subsingleton S.X₃] :
    Subsingleton S.X₂ := by
  refine subsingleton_of_forall_eq (0 : S.X₂) fun x ↦ ?_
  obtain ⟨a, rfl⟩ := (S.moduleCat_exact_iff).1 hS x (Subsingleton.elim (S.g x) 0)
  rw [Subsingleton.elim a 0, map_zero]

/-- Kernel-image formulation of `subsingleton_mid_of_exact`: if `LinearMap.range f.hom =
LinearMap.ker g.hom` for `f : A ⟶ B` and `g : B ⟶ C` in `ModuleCat k` with `Subsingleton A`
and `Subsingleton C`, then `Subsingleton B`. -/
theorem subsingleton_mid_of_range_eq_ker {k : Type*} [Ring k] {A B C : ModuleCat k}
    (f : A ⟶ B) (g : B ⟶ C) (hfg : LinearMap.range f.hom = LinearMap.ker g.hom)
    [Subsingleton A] [Subsingleton C] :
    Subsingleton B :=
  @subsingleton_mid_of_exact k _ (ShortComplex.moduleCatMkOfKerLERange f g (by rw [hfg]))
    (ShortComplex.Exact.moduleCat_of_range_eq_ker f g hfg) ‹_› ‹_›

/-- **Remark 1.3**: if `𝒦 i` vanishes for `|i| ≥ 2`, `𝒦 1` vanishes, and
`𝒦 (-1)` sits in the middle of an exact sequence `H1cA2 ⟶ 𝒦 (-1) ⟶ H1L` in `ModuleCat k`
with `Subsingleton H1cA2` (Artin vanishing on $\mathbb{A}^2$) and `Subsingleton H1L` (trivial
$1$-eigenspace of local monodromy along $L$), then `𝒦` satisfies property `P`. -/
theorem hasPropertyP_of_vanishing_criterion {k : Type*} [Ring k]
    {𝒦 : ℤ → ModuleCat k}
    (h_abs : ∀ i : ℤ, 2 ≤ |i| → Subsingleton (𝒦 i))
    (h_one : Subsingleton (𝒦 1))
    {H1cA2 H1L : ModuleCat k} (f : H1cA2 ⟶ 𝒦 (-1)) (g : 𝒦 (-1) ⟶ H1L)
    (hfg : f ≫ g = 0) (hex : (ShortComplex.mk f g hfg).Exact)
    (h_artin : Subsingleton H1cA2) (h_line : Subsingleton H1L) :
    HasPropertyP 𝒦 := by
  have h_neg_one : Subsingleton (𝒦 (-1)) :=
    @subsingleton_mid_of_exact k _ (ShortComplex.mk f g hfg) hex h_artin h_line
  intro i hi
  rcases lt_trichotomy i (-1) with hlt | rfl | hgt
  · exact h_abs i (by rw [le_abs]; right; lia)
  · exact h_neg_one
  · rcases eq_or_lt_of_le (show (1 : ℤ) ≤ i by lia) with rfl | hgt1
    · exact h_one
    · exact h_abs i (by rw [le_abs]; left; lia)

end VanishingCriterion

/-! ### Proposition 1.4: Perversity and simplicity of the Radon transform -/

section RadonPerversityAndSimplicity

/-- Any functor `pStar : ModuleCat k ⥤ 𝒜` preserving zero morphisms sends subsingleton
`k`-modules to zero objects in `𝒜`. -/
theorem isZero_pStar_of_preservesZeroMorphisms {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    [Abelian 𝒜] (pStar : ModuleCat k ⥤ 𝒜) [pStar.PreservesZeroMorphisms]
    (M : ModuleCat k) [Subsingleton M] :
    IsZero (pStar.obj M) := by
  have hM : IsZero M := ModuleCat.isZero_of_subsingleton M
  refine (IsZero.iff_id_eq_zero _).2 ?_
  rw [← pStar.map_id, hM.eq_of_src (𝟙 M) 0, pStar.map_zero]

/-- **Proposition 1.4(1), first claim**: under the Kiehl--Weissauer Lemma IV.2.2
identities $\mathcal{R}^n(K) \simeq \tilde{p}^*[2]\mathcal{K}^{n-1}$ ($n < 0$) and
$\mathcal{R}^n(K) \simeq \tilde{p}^*[2]\mathcal{K}^{n+1}$ ($n > 0$), if $\mathcal{K}$ satisfies
property `P`, then $\mathcal{R}^n(K) = 0$ for every $n \neq 0$. -/
theorem isZero_radon_ne_zero_of_hasPropertyP {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜)
    (hpStar : ∀ M : ModuleCat k, Subsingleton M → IsZero (pStar.obj M))
    {ℛ : ℤ → 𝒜} {𝒦 : ℤ → ModuleCat k}
    (hneg : ∀ n < 0, Nonempty (ℛ n ≅ pStar.obj (𝒦 (n - 1))))
    (hpos : ∀ n > 0, Nonempty (ℛ n ≅ pStar.obj (𝒦 (n + 1))))
    (hK : HasPropertyP 𝒦) :
    ∀ n : ℤ, n ≠ 0 → IsZero (ℛ n) := by
  intro n hn
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · obtain ⟨e⟩ := hneg n hn_neg
    exact (hpStar (𝒦 (n - 1)) (hK (n - 1) (by lia))).of_iso e
  · exact absurd rfl hn
  · obtain ⟨e⟩ := hpos n hn_pos
    exact (hpStar (𝒦 (n + 1)) (hK (n + 1) (by lia))).of_iso e

/-- **Proposition 1.4(1), second claim**: under the same Kiehl--Weissauer
identities, if $\mathcal{K}^i = 0$ outside $\{-1, 0, 1\}$ (amplitude $[-1, 1]$, as for a simple
non-constant perverse sheaf in degree $-2$), then $\mathcal{R}^n(K) = 0$ for every $n \neq 0$. -/
theorem isZero_radon_ne_zero_of_simple_deg_neg_two {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜)
    (hpStar : ∀ M : ModuleCat k, Subsingleton M → IsZero (pStar.obj M))
    {ℛ : ℤ → 𝒜} {𝒦 : ℤ → ModuleCat k}
    (hneg : ∀ n < 0, Nonempty (ℛ n ≅ pStar.obj (𝒦 (n - 1))))
    (hpos : ∀ n > 0, Nonempty (ℛ n ≅ pStar.obj (𝒦 (n + 1))))
    (hamp : ∀ i : ℤ, i ≠ -1 → i ≠ 0 → i ≠ 1 → Subsingleton (𝒦 i)) :
    ∀ n : ℤ, n ≠ 0 → IsZero (ℛ n) := by
  intro n hn
  rcases lt_trichotomy n 0 with hn_neg | rfl | hn_pos
  · obtain ⟨e⟩ := hneg n hn_neg
    exact (hpStar (𝒦 (n - 1)) (hamp (n - 1) (by lia) (by lia) (by lia))).of_iso e
  · exact absurd rfl hn
  · obtain ⟨e⟩ := hpos n hn_pos
    exact (hpStar (𝒦 (n + 1)) (hamp (n + 1) (by lia) (by lia) (by lia))).of_iso e

/-- In any triangulated category `C` with a `t`-structure `t`, a `t`-bounded object `RK` whose
`t`-cohomology `(t.heartCohomology n).obj RK` vanishes for every `n ≠ 0` lies in the heart
`t.heart`. -/
theorem mem_heart_of_bounded_of_forall_isZero_heartCohomology {C : Type*} [Category C]
    [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
    [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C] [IsTriangulated C]
    (t : TStructure C) {RK : C} (hRK : t.bounded RK)
    (hH : ∀ n : ℤ, n ≠ 0 → IsZero ((t.heartCohomology n).obj RK)) :
    t.heart RK := by
  obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := hRK
  have hLE_step : ∀ m : ℤ, m ≠ 0 → t.IsLE RK m → t.IsLE RK (m - 1) := by
    intro m hm hLEm
    have hLE0 : t.IsLE (RK⟦m⟧) 0 := t.isLE_shift RK m m 0 (by lia)
    have hZ : IsZero ((t.truncGE 0).obj (RK⟦m⟧)) :=
      (t.heart.ι.map_isZero (hH m hm)).of_iso
        ((t.truncGE 0).mapIso (asIso ((t.truncLEι 0).app (RK⟦m⟧)))).symm
    have hIso : IsIso ((t.truncLEι (-1)).app (RK⟦m⟧)) :=
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
        (t.triangleLEGE_distinguished (-1) 0 (by lia) (RK⟦m⟧))).1 hZ
    have hLE_neg1 : t.IsLE (RK⟦m⟧) (-1) :=
      (t.isLE_iff_isIso_truncLEι_app (-1) (RK⟦m⟧)).2 hIso
    exact t.isLE_of_shift RK (m - 1) m (-1) (by lia)
  have hGE_step : ∀ m : ℤ, m ≠ 0 → t.IsGE RK m → t.IsGE RK (m + 1) := by
    intro m hm hGEm
    have hGE0 : t.IsGE (RK⟦m⟧) 0 := t.isGE_shift RK m m 0 (by lia)
    have hZ0 : IsZero ((t.truncLE 0).obj ((t.truncGE 0).obj (RK⟦m⟧))) :=
      (t.heart.ι.map_isZero (hH m hm)).of_iso
        ((t.heart.ι.mapIso ((t.heartCohomology₀IsoLE).app (RK⟦m⟧))).symm)
    have hZ : IsZero ((t.truncLE 0).obj (RK⟦m⟧)) :=
      hZ0.of_iso ((t.truncLE 0).mapIso (asIso ((t.truncGEπ 0).app (RK⟦m⟧))))
    have hIso : IsIso ((t.truncGEπ 1).app (RK⟦m⟧)) :=
      (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _
        (Pretriangulated.rot_of_distTriang _
          (t.triangleLEGE_distinguished 0 1 (by lia) (RK⟦m⟧)))).1
        ((shiftFunctor C (1 : ℤ)).map_isZero hZ)
    have hGE_one : t.IsGE (RK⟦m⟧) 1 :=
      (t.isGE_iff_isIso_truncGEπ_app 1 (RK⟦m⟧)).2 hIso
    exact t.isGE_of_shift RK (m + 1) m 1 (by lia)
  have hLE0 : t.IsLE RK 0 := by
    have down : ∀ (k : ℕ) (m : ℤ), m ≤ (k : ℤ) → t.IsLE RK m → t.IsLE RK 0 := by
      intro k
      induction k with
      | zero => intro m hm hLEm; exact t.isLE_of_le RK m 0 (by lia)
      | succ k ih =>
        intro m hm hLEm
        by_cases hm0 : m ≤ 0
        · exact t.isLE_of_le RK m 0 hm0
        · exact ih (m - 1) (by lia) (hLE_step m (by lia) hLEm)
    exact down (Int.toNat b) b (by lia) hb
  have hGE0 : t.IsGE RK 0 := by
    have up : ∀ (k : ℕ) (m : ℤ), -(k : ℤ) ≤ m → t.IsGE RK m → t.IsGE RK 0 := by
      intro k
      induction k with
      | zero => intro m hm hGEm; exact t.isGE_of_ge RK 0 m (by lia)
      | succ k ih =>
        intro m hm hGEm
        by_cases hm0 : 0 ≤ m
        · exact t.isGE_of_ge RK 0 m hm0
        · exact ih (m + 1) (by lia) (hGE_step m (by lia) hGEm)
    exact up (Int.toNat (-a)) a (by lia) ha
  exact (t.mem_heart_iff RK).2 ⟨hLE0, hGE0⟩

/-- **Proposition 1.4(2), maximal constant subobject vanishing**: if `C` is
isomorphic to `pStar.obj (𝒦 (-1))` (the maximal constant subobject $\tilde{p}^*[2]\mathcal{K}^{-1}$
from the Lefschetz sequence on Kiehl--Weissauer p. 211) and `𝒦` has property `P`, then `IsZero C`.
-/
theorem isZero_const_summand_of_hasPropertyP {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    (pStar : ModuleCat k ⥤ 𝒜)
    (hpStar : ∀ M : ModuleCat k, Subsingleton M → IsZero (pStar.obj M))
    {𝒦 : ℤ → ModuleCat k} (hK : HasPropertyP 𝒦)
    {C : 𝒜} (hconst : C ≅ pStar.obj (𝒦 (-1))) :
    IsZero C :=
  (hpStar (𝒦 (-1)) (hK (-1) (by decide))).of_iso hconst

/-- **Proposition 1.4(2), reduction to the non-constant simple subfactor**: if
`R₀ ≅ S ⊞ C` where `C ≅ pStar.obj (𝒦 (-1))` and `HasPropertyP 𝒦`, then `R₀ ≅ S`. -/
theorem radon_iso_simple_of_hasPropertyP {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    [Abelian 𝒜] (pStar : ModuleCat k ⥤ 𝒜)
    (hpStar : ∀ M : ModuleCat k, Subsingleton M → IsZero (pStar.obj M))
    {𝒦 : ℤ → ModuleCat k} (hK : HasPropertyP 𝒦)
    {R₀ S C : 𝒜} (hdecomp : R₀ ≅ S ⊞ C) (hconst : C ≅ pStar.obj (𝒦 (-1))) :
    Nonempty (R₀ ≅ S) := by
  have hC : IsZero C := isZero_const_summand_of_hasPropertyP pStar hpStar hK hconst
  have : IsIso (biprod.inl : S ⟶ S ⊞ C) := (Biprod.isIso_inl_iff_isZero S C).2 hC
  exact ⟨hdecomp ≪≫ (asIso (biprod.inl : S ⟶ S ⊞ C)).symm⟩

/-- **Proposition 1.4(2), simplicity of the Radon transform**: if `R₀ ≅ S ⊞ C`
with `Simple S` (the unique non-constant simple subfactor from Radon inversion) and
`C ≅ pStar.obj (𝒦 (-1))` (the maximal constant subobject), and `HasPropertyP 𝒦`, then `Simple R₀`.
-/
theorem simple_radon_of_simple_hasPropertyP {k : Type*} [Ring k] {𝒜 : Type*} [Category 𝒜]
    [Abelian 𝒜] (pStar : ModuleCat k ⥤ 𝒜)
    (hpStar : ∀ M : ModuleCat k, Subsingleton M → IsZero (pStar.obj M))
    {𝒦 : ℤ → ModuleCat k} (hK : HasPropertyP 𝒦)
    {R₀ S C : 𝒜} [Simple S] (hdecomp : R₀ ≅ S ⊞ C) (hconst : C ≅ pStar.obj (𝒦 (-1))) :
    Simple R₀ := by
  obtain ⟨e⟩ := radon_iso_simple_of_hasPropertyP pStar hpStar hK hdecomp hconst
  exact Simple.of_iso e

/-- Sharpness converse for Proposition 1.4(2): in any abelian category `𝒜`, a binary biproduct
`S ⊞ C` of two non-zero objects `S` and `C` is never simple. -/
theorem not_simple_biprod_of_not_isZero {𝒜 : Type*} [Category 𝒜] [Abelian 𝒜]
    {S C : 𝒜} (hS : ¬ IsZero S) (hC : ¬ IsZero C) :
    ¬ Simple (S ⊞ C) := by
  intro hSimple
  have hinl : (biprod.inl : S ⟶ S ⊞ C) ≠ 0 := by
    intro h0
    exact hS ((IsZero.iff_isSplitMono_eq_zero (biprod.inl : S ⟶ S ⊞ C)).2 h0)
  have hiso : IsIso (biprod.inl : S ⟶ S ⊞ C) :=
    (Simple.mono_isIso_iff_nonzero (biprod.inl : S ⟶ S ⊞ C)).2 hinl
  exact hC ((Biprod.isIso_inl_iff_isZero S C).1 hiso)

end RadonPerversityAndSimplicity

/-! ### Concrete non-vacuous instantiations on `ModuleCat ℚ` -/

section ConcreteWitnesses

/-- Graded hypercohomology `𝒦 : ℤ → ModuleCat.{0} ℚ` for the four-line elliptic fibration
example (Example 5.1): concentrated in degree `0` with `2`-dimensional
hypercohomology `Fin 2 → ℚ` and trivial outside degree `0`. -/
def example51Hypercohomology (i : ℤ) : ModuleCat.{0} ℚ :=
  if i = 0 then ModuleCat.of ℚ (Fin 2 → ℚ) else ModuleCat.of ℚ PUnit

/-- Degree-`0` simple subfactor `R₀ = ModuleCat.of ℚ (Fin 1 → ℚ)` for the Example 5.1 witness. -/
def example51RadonDegZero : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Fin 1 → ℚ)

/-- Graded Radon cohomology `ℛ : ℤ → ModuleCat.{0} ℚ` associated to `example51Hypercohomology`,
satisfying the Kiehl--Weissauer vanishing outside degree `0`. -/
def example51Radon (n : ℤ) : ModuleCat.{0} ℚ :=
  if n = 0 then example51RadonDegZero else ModuleCat.of ℚ PUnit

/-- `example51Hypercohomology` satisfies property `P` (`HasPropertyP`). -/
theorem hasPropertyP_example51Hypercohomology :
    HasPropertyP example51Hypercohomology := by
  intro i hi
  simp only [example51Hypercohomology, ite_eq_right, hi, not_false_eq_true]
  infer_instance

/-- `example51RadonDegZero` is a simple object in `ModuleCat.{0} ℚ`. -/
theorem simple_example51RadonDegZero :
    Simple example51RadonDegZero :=
  simple_iff_isSimpleModule.mpr <| (isSimpleModule_iff ..).mpr <|
    is_simple_module_of_finrank_eq_one (by rw [Module.finrank_pi, Fintype.card_fin])

/-- Applying `isZero_radon_ne_zero_of_hasPropertyP` with `𝒜 = ModuleCat.{0} ℚ` and
`pStar = 𝟭 (ModuleCat.{0} ℚ)` shows that `example51Radon n` vanishes for every `n ≠ 0`. -/
theorem isZero_example51Radon_ne_zero :
    ∀ n : ℤ, n ≠ 0 → IsZero (example51Radon n) := by
  refine isZero_radon_ne_zero_of_hasPropertyP (𝟭 (ModuleCat.{0} ℚ))
    (fun M _ ↦ ModuleCat.isZero_of_subsingleton M) ?_ ?_ hasPropertyP_example51Hypercohomology
  · intro n hn
    refine ⟨?_⟩
    have hn0 : n ≠ 0 := by lia
    have hn1 : n - 1 ≠ 0 := by lia
    simp only [example51Radon, example51Hypercohomology, Functor.id_obj,
      ite_eq_right, hn0, hn1, not_false_eq_true]
    exact Iso.refl _
  · intro n hn
    refine ⟨?_⟩
    have hn0 : n ≠ 0 := by lia
    have hn1 : n + 1 ≠ 0 := by lia
    simp only [example51Radon, example51Hypercohomology, Functor.id_obj,
      ite_eq_right, hn0, hn1, not_false_eq_true]
    exact Iso.refl _

/-- Applying `simple_radon_of_simple_hasPropertyP` with `𝒜 = ModuleCat.{0} ℚ` and
`pStar = 𝟭 (ModuleCat.{0} ℚ)` shows that `example51RadonDegZero ⊞ example51Hypercohomology (-1)`
is simple in `ModuleCat.{0} ℚ`. -/
theorem simple_example51Radon_decomp :
    Simple (example51RadonDegZero ⊞
      (𝟭 (ModuleCat.{0} ℚ)).obj (example51Hypercohomology (-1))) := by
  have : Simple example51RadonDegZero := simple_example51RadonDegZero
  exact simple_radon_of_simple_hasPropertyP (𝟭 (ModuleCat.{0} ℚ))
    (fun M _ ↦ ModuleCat.isZero_of_subsingleton M)
    hasPropertyP_example51Hypercohomology (Iso.refl _) (Iso.refl _)

/-- Graded hypercohomology `𝒦 : ℤ → ModuleCat.{0} ℚ` for the first six-cuspidal Zariski sextic
`C` (Theorem 5.3 `\label{thmzariski}` and Remark 5.4(1)): `𝒦 (-1) = ModuleCat.of ℚ (Fin 1 → ℚ)`
is `1`-dimensional, obstructing property `P`. -/
def zariskiCurveCHypercohomology (i : ℤ) : ModuleCat.{0} ℚ :=
  if i = -1 then ModuleCat.of ℚ (Fin 1 → ℚ) else ModuleCat.of ℚ PUnit

/-- Degree-`0` Radon decomposition `R₀ = ModuleCat.of ℚ (Fin 3 → ℚ) ⊞ ModuleCat.of ℚ (Fin 1 → ℚ)`
for the Zariski curve `C` (Remark 5.4(1)), splitting into a simple rank-`3` subfactor and a
constant rank-`1` subfactor. -/
noncomputable def zariskiCurveCRadonDegZero : ModuleCat.{0} ℚ :=
  ModuleCat.of ℚ (Fin 3 → ℚ) ⊞ ModuleCat.of ℚ (Fin 1 → ℚ)

/-- Sharpness witness (Theorem 5.3 Curve `C`, Remark 5.4(1)): `zariskiCurveCHypercohomology` fails
property `P` because `𝒦 (-1)` is `1`-dimensional. -/
theorem not_hasPropertyP_zariskiCurveCHypercohomology :
    ¬ HasPropertyP zariskiCurveCHypercohomology := by
  intro h
  have hs : Subsingleton (zariskiCurveCHypercohomology (-1)) := h (-1) (by decide)
  have h1 : Subsingleton (Fin 1 → ℚ) := by
    simpa [zariskiCurveCHypercohomology] using hs
  have heq : (0 : Fin 1 → ℚ) = fun _ ↦ 1 := @Subsingleton.elim _ h1 _ _
  exact zero_ne_one (congr_fun heq 0)

/-- Sharpness witness (Theorem 5.3 Curve `C`, Remark 5.4(1)): `zariskiCurveCRadonDegZero` is not
simple in `ModuleCat.{0} ℚ` because both summands of `Fin 3 → ℚ ⊞ Fin 1 → ℚ` are non-zero. -/
theorem not_simple_zariskiCurveCRadonDegZero :
    ¬ Simple zariskiCurveCRadonDegZero := by
  refine not_simple_biprod_of_not_isZero ?_ ?_
  · intro h0
    have hs : Subsingleton (Fin 3 → ℚ) := ModuleCat.subsingleton_of_isZero h0
    have heq : (0 : Fin 3 → ℚ) = fun _ ↦ 1 := @Subsingleton.elim _ hs _ _
    exact zero_ne_one (congr_fun heq 0)
  · intro h0
    have hs : Subsingleton (Fin 1 → ℚ) := ModuleCat.subsingleton_of_isZero h0
    have heq : (0 : Fin 1 → ℚ) = fun _ ↦ 1 := @Subsingleton.elim _ hs _ _
    exact zero_ne_one (congr_fun heq 0)

end ConcreteWitnesses

end Papers.arxiv_2308_02379
