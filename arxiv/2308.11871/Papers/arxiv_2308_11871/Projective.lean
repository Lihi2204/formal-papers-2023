module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wajid Mannan, "Homotopy types of truncated
   projective resolutions", arXiv:2308.11871, https://arxiv.org/abs/2308.11871, DOI:
   https://doi.org/10.4310/HHA.2007.v9.n2.a16. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Category.ModuleCat.Projective
public import Mathlib.CategoryTheory.Preadditive.Projective.Resolution
public import Papers.arxiv_2308_11871.Comparison
public import TauCeti.Algebra.Category.ModuleCat.Biproducts

/-!
# Projective Stabilization and Comparison for Truncated Resolutions

This file formalizes Sections 1 and 2 of W. H. Mannan, *"Homotopy types of truncated projective
resolutions"* (`arXiv:2308.11871`, *Homology, Homotopy and Applications* 9(2), 445–449, 2007) over
an arbitrary unital ring `R` using right `R`-modules (`ModuleCat.{v} Rᵐᵒᵖ`).

## Main declarations

- Section 2 elementwise bridges (`ModuleCat.biprodIsoProd` formulas):
  - `Papers.arxiv_2308_11871.biprodDesc_biprodIsoProd_symm_apply`: the map-sum convention
    `(f ⊕ g)(a, b) = f a + g b`.
  - `Papers.arxiv_2308_11871.stabilizeTopChain_d_top_biprodIsoProd_apply`: the top stabilized
    differential `(∂ₙ ⊕ 0)(p, s) = ∂ₙ(p)`.
  - `Papers.arxiv_2308_11871.stabilizeAltDiff_biprodIsoProd_apply`: the stabilized differential
    `δ_{i+1}(s, p) = (ιᵢ(∂_{i+1} p), s)`.
  - `Papers.arxiv_2308_11871.mannanMatrixIso_hom_biprodIsoProd_apply`,
    `Papers.arxiv_2308_11871.mannanMatrixIso_inv_biprodIsoProd_apply`: explicit `2 × 2` matrix
    action of `mannanMatrixIso f g` sending `(a, b) ↦ (f a + (b - f (g b)), a - g b)`.
- Section 1 & 2 main results:
  - `Papers.arxiv_2308_11871.mannanAlternatingProjective`: `Module.Projective Rᵐᵒᵖ` for
    alternating stabilizing modules `Tᵢ` and `Sᵢ` (`i ≤ n`).
  - `Papers.arxiv_2308_11871.mannanComparisonIso`,
    `Papers.arxiv_2308_11871.mannanComparisonIso_hom_f_zero_comp`,
    `Papers.arxiv_2308_11871.mannanComparisonIso_inv_f_zero_comp`: chain isomorphism `𝒞ₙ ≅ 𝒟ₙ`
    over `id_M`.
  - `Papers.arxiv_2308_11871.mannanComparisonLemma`: Section 2 Lemma asserting mutually inverse
    maps `hᵢ, kᵢ` (`0 ≤ i ≤ n`) making the three-row augmented diagram commute.
  - `Papers.arxiv_2308_11871.mannanProjectiveHomotopyEquiv` and its degree-`0` augmentation
    compatibility theorems (`_hom_f_zero_comp_of_pos`, `_inv_f_zero_comp_of_pos`,
    `_hom_f_zero_comp_zero`, `_inv_f_zero_comp_zero`).
  - `Papers.arxiv_2308_11871.mannanProjectiveStabilization`: Section 1 Theorem combining
    projectivity of `Tᵢ, Sᵢ` (`i ≤ n`) with augmentation-compatible chain homotopy equivalence of
    `(1)` and `(2)`.
  - `Papers.arxiv_2308_11871.mannanOfProjectiveResolution`: categorical corollary for Mathlib's
    `CategoryTheory.ProjectiveResolution`.

## Source correspondence

- `main.tex`:
  - Map-sum convention (`(a, b) ↦ f(a) + g(b)`): lines 128–130.
  - Section 1 Theorem (`thm`): `mannanAlternatingProjective`, `mannanProjectiveHomotopyEquiv`,
    `mannanProjectiveStabilization`.
  - Section 2 Constructions (`ιᵢ, δᵢ, 𝒞ᵣ, 𝒟ᵣ`):
    `stabilizeTopChain_d_top_biprodIsoProd_apply`, `stabilizeAltDiff_biprodIsoProd_apply`,
    `mannanMatrixIso_hom_biprodIsoProd_apply`, `mannanMatrixIso_inv_biprodIsoProd_apply`.
  - Section 2 Lemma (`lemma`): `mannanComparisonIso`, `mannanComparisonLemma`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2308_11871

open CategoryTheory Category Limits Opposite

section ElementwiseBridges

universe u v

variable {R : Type u} [Ring R]

private lemma ofHom_comp_apply {X Y Z : ModuleCat.{v} Rᵐᵒᵖ}
    (f : X ⟶ Y) (g : Y ⟶ Z) (x : X) : (f ≫ g).hom x = g.hom (f.hom x) :=
  rfl

/-- Map-sum convention (`f ⊕ g : (a, b) ↦ f a + g b`) for binary biproducts in `ModuleCat Rᵐᵒᵖ`
via `ModuleCat.biprodIsoProd`. -/
theorem biprodDesc_biprodIsoProd_symm_apply {A B C : ModuleCat.{v} Rᵐᵒᵖ}
    (f : A ⟶ C) (g : B ⟶ C) (a : A) (b : B) :
    (biprod.desc f g).hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b)) =
      f.hom a + g.hom b := by
  have h0 : (a, b) = (a, (0 : B)) + ((0 : A), b) := by ext <;> simp
  have hinl :
      (ModuleCat.biprodIsoProd A B).inv.hom (a, (0 : B)) =
        (biprod.inl : A ⟶ A ⊞ B).hom a := by
    have heq := congrArg (fun h ↦ h.hom a) (ModuleCat.inl_comp_biprodIsoProd_hom A B)
    have hcomp :
        (biprod.inl ≫ (ModuleCat.biprodIsoProd A B).hom).hom a =
          (ModuleCat.biprodIsoProd A B).hom.hom ((biprod.inl : A ⟶ A ⊞ B).hom a) := rfl
    rw [hcomp, ModuleCat.hom_ofHom, LinearMap.inl_apply] at heq
    have hinj := congrArg (fun x ↦ (ModuleCat.biprodIsoProd A B).inv.hom x) heq.symm
    simpa [← ofHom_comp_apply] using hinj
  have hinr :
      (ModuleCat.biprodIsoProd A B).inv.hom ((0 : A), b) =
        (biprod.inr : B ⟶ A ⊞ B).hom b := by
    have heq := congrArg (fun h ↦ h.hom b) (ModuleCat.inr_comp_biprodIsoProd_hom A B)
    have hcomp :
        (biprod.inr ≫ (ModuleCat.biprodIsoProd A B).hom).hom b =
          (ModuleCat.biprodIsoProd A B).hom.hom ((biprod.inr : B ⟶ A ⊞ B).hom b) := rfl
    rw [hcomp, ModuleCat.hom_ofHom, LinearMap.inr_apply] at heq
    have hinj := congrArg (fun x ↦ (ModuleCat.biprodIsoProd A B).inv.hom x) heq.symm
    simpa [← ofHom_comp_apply] using hinj
  rw [h0, map_add, map_add, hinl, hinr, ← ofHom_comp_apply, ← ofHom_comp_apply,
    biprod.inl_desc, biprod.inr_desc]

private lemma biprodIsoProd_inv_fst_snd {A B : ModuleCat.{v} Rᵐᵒᵖ} (a : A) (b : B) :
    ((biprod.fst : A ⊞ B ⟶ A).hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b))) = a ∧
      ((biprod.snd : A ⊞ B ⟶ B).hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b))) = b := by
  have h := congrArg (fun h ↦ h.hom (a, b)) (ModuleCat.biprodIsoProd_inv_comp_fst A B)
  have h' := congrArg (fun h ↦ h.hom (a, b)) (ModuleCat.biprodIsoProd_inv_comp_snd A B)
  exact ⟨h, h'⟩

/-- The top differential `(∂_{m+1} ⊕ 0)` of `stabilizeTopChain P (m + 1) S` sends `(p, s)` in
`P_{m+1} × S` to `∂_{m+1} p` in `P_m`. -/
theorem stabilizeTopChain_d_top_biprodIsoProd_apply (P : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    (m : ℕ) (S : ModuleCat.{v} Rᵐᵒᵖ) (p : P.X (m + 1)) (s : S) :
    ((stabilizeTopChain P (m + 1) S).d (m + 1) m).hom
        ((stabilizeTopChainXIsoEq P (m + 1) S).inv.hom
          ((ModuleCat.biprodIsoProd (P.X (m + 1)) S).inv.hom (p, s))) =
      (stabilizeTopChainXIsoLt P (m + 1) S (Nat.lt_succ_self m)).inv.hom
        ((P.d (m + 1) m).hom p) := by
  rw [stabilizeTopChain_d_top, ofHom_comp_apply, ofHom_comp_apply,
    ← ofHom_comp_apply (stabilizeTopChainXIsoEq P (m + 1) S).inv, Iso.inv_hom_id,
    ModuleCat.id_apply, (biprodIsoProd_inv_fst_snd p s).1]
  rfl

@[reassoc]
private lemma inl_comp_stabilizeAltObjSuccIso_inv (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    (i : ℕ) :
    (biprod.inl : stabilizeAltObj Q.X P.X i ⟶ stabilizeAltObj Q.X P.X i ⊞ P.X (i + 1)) ≫
        (stabilizeAltObjSuccIso P.X Q.X i).inv =
      stabilizeAltPrevIncl P.X Q.X i := by
  rw [Iso.comp_inv_eq, stabilizeAltPrevIncl_comp_stabilizeAltObjSuccIso_hom]

@[reassoc]
private lemma inr_comp_stabilizeAltObjSuccIso_inv (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    (i : ℕ) :
    (biprod.inr : P.X (i + 1) ⟶ stabilizeAltObj Q.X P.X i ⊞ P.X (i + 1)) ≫
        (stabilizeAltObjSuccIso P.X Q.X i).inv =
      stabilizeAltIncl P.X Q.X (i + 1) := by
  rw [Iso.comp_inv_eq, stabilizeAltIncl_comp_stabilizeAltObjSuccIso_hom]

/-- Under `ModuleCat.biprodIsoProd`, the stabilized differential `stabilizeAltDiff P Q i` sends
`(s, p)` in `Sᵢ × P_{i+1}` (representing `T_{i+1} = Sᵢ ⊞ P_{i+1}`) to `(ιᵢ(∂_{i+1} p), s)` in
`Tᵢ × Sᵢ`. -/
theorem stabilizeAltDiff_biprodIsoProd_apply (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    (i : ℕ) (s : ↑(stabilizeAltObj Q.X P.X i)) (p : ↑(P.X (i + 1))) :
    (ModuleCat.biprodIsoProd (stabilizeAltObj P.X Q.X i)
        (stabilizeAltObj Q.X P.X i)).hom.hom
        ((stabilizeAltDiff P Q i).hom
          ((stabilizeAltObjSuccIso P.X Q.X i).inv.hom
            ((ModuleCat.biprodIsoProd (stabilizeAltObj Q.X P.X i)
              (P.X (i + 1))).inv.hom (s, p)))) =
      ((stabilizeAltIncl P.X Q.X i).hom ((P.d (i + 1) i).hom p), s) := by
  rw [ModuleCat.biprodIsoProd_hom_apply]
  let x :=
    (ModuleCat.biprodIsoProd (stabilizeAltObj Q.X P.X i) (P.X (i + 1))).inv.hom (s, p)
  have hfst :
      (biprod.fst :
          stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i ⟶
            stabilizeAltObj P.X Q.X i).hom
          ((stabilizeAltDiff P Q i).hom ((stabilizeAltObjSuccIso P.X Q.X i).inv.hom x)) =
        (stabilizeAltIncl P.X Q.X i).hom ((P.d (i + 1) i).hom p) := by
    have hcompEq :
        (stabilizeAltObjSuccIso P.X Q.X i).inv ≫ stabilizeAltDiff P Q i ≫ biprod.fst =
          biprod.desc (0 : stabilizeAltObj Q.X P.X i ⟶ stabilizeAltObj P.X Q.X i)
            (P.d (i + 1) i ≫ stabilizeAltIncl P.X Q.X i) := by
      apply biprod.hom_ext'
      · rw [inl_comp_stabilizeAltObjSuccIso_inv_assoc,
          stabilizeAltPrevIncl_comp_stabilizeAltDiff_assoc, biprod.inr_fst, biprod.inl_desc]
      · rw [inr_comp_stabilizeAltObjSuccIso_inv_assoc,
          stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc, biprod.inl_fst, Category.comp_id,
          biprod.inr_desc]
    have hcomp := congrArg (fun f ↦ f.hom x) hcompEq
    rw [ofHom_comp_apply, ofHom_comp_apply] at hcomp
    dsimp only [x] at hcomp
    rw [biprodDesc_biprodIsoProd_symm_apply, ModuleCat.hom_zero, LinearMap.zero_apply, zero_add,
      ofHom_comp_apply] at hcomp
    exact hcomp
  have hsnd :
      (biprod.snd :
          stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i ⟶
            stabilizeAltObj Q.X P.X i).hom
          ((stabilizeAltDiff P Q i).hom ((stabilizeAltObjSuccIso P.X Q.X i).inv.hom x)) =
        s := by
    have hcompEq :
        (stabilizeAltObjSuccIso P.X Q.X i).inv ≫ stabilizeAltDiff P Q i ≫ biprod.snd =
          biprod.desc (𝟙 (stabilizeAltObj Q.X P.X i))
            (0 : P.X (i + 1) ⟶ stabilizeAltObj Q.X P.X i) := by
      apply biprod.hom_ext'
      · rw [inl_comp_stabilizeAltObjSuccIso_inv_assoc,
          stabilizeAltPrevIncl_comp_stabilizeAltDiff_assoc, biprod.inr_snd, biprod.inl_desc]
      · rw [inr_comp_stabilizeAltObjSuccIso_inv_assoc,
          stabilizeAltIncl_succ_comp_stabilizeAltDiff_assoc, biprod.inl_snd, comp_zero, comp_zero,
          biprod.inr_desc]
    have hcomp := congrArg (fun f ↦ f.hom x) hcompEq
    rw [ofHom_comp_apply, ofHom_comp_apply] at hcomp
    dsimp only [x] at hcomp
    rw [biprodDesc_biprodIsoProd_symm_apply, ModuleCat.id_apply, ModuleCat.hom_zero,
      LinearMap.zero_apply, add_zero] at hcomp
    exact hcomp
  exact Prod.ext hfst hsnd

/-- Under `ModuleCat.biprodIsoProd`, the forward `2 × 2` Mannan matrix isomorphism
`mannanMatrixIso f g : A ⊞ B ≅ B ⊞ A` sends `(a, b)` to `(f a + (b - f (g b)), a - g b)`. -/
theorem mannanMatrixIso_hom_biprodIsoProd_apply {A B : ModuleCat.{v} Rᵐᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ A) (a : A) (b : B) :
    ((ModuleCat.biprodIsoProd B A).hom.hom
        ((mannanMatrixIso f g).hom.hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b)))) =
      (f.hom a + (b - f.hom (g.hom b)), a - g.hom b) := by
  rw [ModuleCat.biprodIsoProd_hom_apply]
  have hfst :
      ((biprod.fst : B ⊞ A ⟶ B).hom
          ((mannanMatrixIso f g).hom.hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b)))) =
        f.hom a + (b - f.hom (g.hom b)) := by
    have hcomp :
        (mannanMatrixIso f g).hom ≫ biprod.fst = biprod.desc f (𝟙 B - g ≫ f) := by
      apply biprod.hom_ext'
      · rw [inl_comp_mannanMatrixIso_hom_assoc, biprod.lift_fst, biprod.inl_desc]
      · rw [inr_comp_mannanMatrixIso_hom_assoc, biprod.lift_fst, biprod.inr_desc]
    have h :=
      congrArg (fun k ↦ k.hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b))) hcomp
    rw [ofHom_comp_apply, biprodDesc_biprodIsoProd_symm_apply] at h
    simpa [sub_eq_add_neg] using h
  have hsnd :
      ((biprod.snd : B ⊞ A ⟶ A).hom
          ((mannanMatrixIso f g).hom.hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b)))) =
        a - g.hom b := by
    have hcomp :
        (mannanMatrixIso f g).hom ≫ biprod.snd = biprod.desc (𝟙 A) (-g) := by
      apply biprod.hom_ext'
      · rw [inl_comp_mannanMatrixIso_hom_assoc, biprod.lift_snd, biprod.inl_desc]
      · rw [inr_comp_mannanMatrixIso_hom_assoc, biprod.lift_snd, biprod.inr_desc]
    have h :=
      congrArg (fun k ↦ k.hom ((ModuleCat.biprodIsoProd A B).inv.hom (a, b))) hcomp
    rw [ofHom_comp_apply, biprodDesc_biprodIsoProd_symm_apply] at h
    simpa [sub_eq_add_neg] using h
  exact Prod.ext hfst hsnd

/-- Under `ModuleCat.biprodIsoProd`, the inverse `2 × 2` Mannan matrix isomorphism
`(mannanMatrixIso f g).inv : B ⊞ A ⟶ A ⊞ B` sends `(b, a)` to `(g b + (a - g (f a)), b - f a)`. -/
theorem mannanMatrixIso_inv_biprodIsoProd_apply {A B : ModuleCat.{v} Rᵐᵒᵖ}
    (f : A ⟶ B) (g : B ⟶ A) (b : B) (a : A) :
    ((ModuleCat.biprodIsoProd A B).hom.hom
        ((mannanMatrixIso f g).inv.hom ((ModuleCat.biprodIsoProd B A).inv.hom (b, a)))) =
      (g.hom b + (a - g.hom (f.hom a)), b - f.hom a) := by
  have hinv : (mannanMatrixIso f g).inv = (mannanMatrixIso g f).hom := by
    apply biprod.hom_ext' <;> simp
  rw [hinv]
  exact mannanMatrixIso_hom_biprodIsoProd_apply g f b a

end ElementwiseBridges

section ProjectiveMain

universe u v

variable {R : Type u} [Ring R]

private lemma module_projective_of_stabilizeAltObj (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) :
    ∀ (n : ℕ), (∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i)) →
      (∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) →
      ∀ i ≤ n, Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj P.X Q.X i)
  | 0, hP, _, 0, _ => hP 0 (le_refl 0)
  | 0, _, _, _ + 1, hi => absurd hi (Nat.not_succ_le_zero _)
  | n + 1, hP, hQ, 0, _ => hP 0 (Nat.zero_le _)
  | n + 1, hP, hQ, i + 1, hi => by
    have hS : Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj Q.X P.X i) :=
      module_projective_of_stabilizeAltObj Q P n
        (fun j hj ↦ hQ j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hP j (Nat.le_succ_of_le hj))
        i (Nat.le_of_succ_le_succ hi)
    have hPi : Module.Projective Rᵐᵒᵖ (P.X (i + 1)) := hP (i + 1) hi
    have hprod : Module.Projective Rᵐᵒᵖ
        (↥(stabilizeAltObj Q.X P.X i) × ↥(P.X (i + 1))) :=
      inferInstance
    exact Module.Projective.of_equiv'
      ((stabilizeAltObjSuccIso P.X Q.X i ≪≫
        ModuleCat.biprodIsoProd (stabilizeAltObj Q.X P.X i) (P.X (i + 1))).symm.toLinearEquiv)

private lemma category_projective_of_module_projective
    {P : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ} {n : ℕ}
    (hP : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i)) :
    ∀ i ≤ n, Projective (P.X i) := fun i hi ↦
  let _ : Module.Projective Rᵐᵒᵖ (P.X i) := hP i hi
  ModuleCat.projective_of_categoryTheory_projective (P.X i)

private lemma range_eq_ker_comp_eq_zero {A B : ModuleCat.{v} Rᵐᵒᵖ}
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (f : A ⟶ B) (g : B →ₗ[Rᵐᵒᵖ] M) (h : LinearMap.range f.hom = LinearMap.ker g) :
    f ≫ ModuleCat.ofHom g = 0 := by
  apply ModuleCat.hom_ext
  ext x
  have hx : f.hom x ∈ LinearMap.ker g := h ▸ ⟨x, rfl⟩
  exact LinearMap.mem_ker.mp hx

private lemma exact_aug_of_range_eq_ker (P : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M] (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M)
    (h : LinearMap.range (P.d 1 0).hom = LinearMap.ker ε) :
    (ShortComplex.mk (P.d 1 0) (ModuleCat.ofHom ε)
      (by exact range_eq_ker_comp_eq_zero (P.d 1 0) ε h)).Exact := by
  rw [ShortComplex.moduleCat_exact_iff_range_eq_ker]
  exact h

private lemma exactAt_of_range_eq_ker (P : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (k : ℕ)
    (hk : 1 ≤ k)
    (h : LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom) :
    P.ExactAt k := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
  rw [Nat.add_sub_cancel] at h
  rw [P.exactAt_iff' (m + 2) (m + 1) m (by simp) (by simp)]
  exact ShortComplex.Exact.moduleCat_of_range_eq_ker _ _ h

/-- Alternating stabilizing right `R`-modules `Tᵢ` and `Sᵢ` are projective for all `0 ≤ i ≤ n`
whenever all `Pᵢ` and `Qᵢ` (`0 ≤ i ≤ n`) are projective right `R`-modules. -/
theorem mannanAlternatingProjective (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ}
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    ∀ i ≤ n,
      Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj P.X Q.X i) ∧
        Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj Q.X P.X i) :=
  fun i hi ↦
    ⟨module_projective_of_stabilizeAltObj P Q n hPproj hQproj i hi,
      module_projective_of_stabilizeAltObj Q P n hQproj hPproj i hi⟩

/-- Constructive chain isomorphism `𝒞ₙ ≅ 𝒟ₙ` between the fully stabilized complexes of two
length-`n` truncated projective resolutions of a right `R`-module `M`. -/
def mannanComparisonIso (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    stabilizedFull P Q n ≅ stabilizedFull Q P n :=
  stabilizedFullIso P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
    ((ModuleCat.epi_iff_surjective _).mpr hε) ((ModuleCat.epi_iff_surjective _).mpr hε')
    (fun hn ↦ range_eq_ker_comp_eq_zero (P.d 1 0) ε (hP₀ hn))
    (fun hn ↦ range_eq_ker_comp_eq_zero (Q.d 1 0) ε' (hQ₀ hn))
    (fun hn ↦ exact_aug_of_range_eq_ker P ε (hP₀ hn))
    (fun hn ↦ exact_aug_of_range_eq_ker Q ε' (hQ₀ hn))
    (fun k hk1 hkn ↦ exactAt_of_range_eq_ker P k hk1 (hP k hk1 hkn))
    (fun k hk1 hkn ↦ exactAt_of_range_eq_ker Q k hk1 (hQ k hk1 hkn))
    (category_projective_of_module_projective hPproj)
    (category_projective_of_module_projective hQproj)

/-- Forward degree-`0` augmentation compatibility of `mannanComparisonIso`. -/
@[reassoc]
theorem mannanComparisonIso_hom_f_zero_comp
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanComparisonIso P Q n ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).hom.f 0 ≫
        (stabilizedFullXIsoLe Q P n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ModuleCat.ofHom ε' =
      (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ModuleCat.ofHom ε := by
  rw [mannanComparisonIso]
  exact stabilizedFullIso_hom_f_zero_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε') _ _ _ _
    _ _ _ _ _ _

/-- Backward degree-`0` augmentation compatibility of `mannanComparisonIso`. -/
@[reassoc]
theorem mannanComparisonIso_inv_f_zero_comp
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanComparisonIso P Q n ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).inv.f 0 ≫
        (stabilizedFullXIsoLe P Q n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso P.X Q.X).hom ≫ ModuleCat.ofHom ε =
      (stabilizedFullXIsoLe Q P n (Nat.zero_le n)).hom ≫
        biprod.fst ≫ (stabilizeAltObjZeroIso Q.X P.X).hom ≫ ModuleCat.ofHom ε' := by
  rw [mannanComparisonIso]
  exact stabilizedFullIso_inv_f_zero_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε') _ _ _ _
    _ _ _ _ _ _

/-- Given two length-`n` truncated projective resolutions `(P, ε)` and `(Q, ε')` of a right
`R`-module `M`, there exist mutually inverse `R`-linear maps `hᵢ : Tᵢ ⊕ Sᵢ → Sᵢ ⊕ Tᵢ` and
`kᵢ : Sᵢ ⊕ Tᵢ → Tᵢ ⊕ Sᵢ` for `0 ≤ i ≤ n` making the augmented comparison diagram with differentials
`δᵢ ⊕ 0`, `δ'ᵢ ⊕ 0` and augmentations `ε ⊕ 0`, `ε' ⊕ 0` commute. -/
theorem mannanComparisonLemma (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    ∃ (h : ∀ i ≤ n,
        ↥(stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i) →ₗ[Rᵐᵒᵖ]
          ↥(stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i))
      (k : ∀ i ≤ n,
        ↥(stabilizeAltObj Q.X P.X i ⊞ stabilizeAltObj P.X Q.X i) →ₗ[Rᵐᵒᵖ]
          ↥(stabilizeAltObj P.X Q.X i ⊞ stabilizeAltObj Q.X P.X i)),
      (∀ (i : ℕ) (hi : i ≤ n),
        k i hi ∘ₗ h i hi = LinearMap.id ∧ h i hi ∘ₗ k i hi = LinearMap.id) ∧
      ((ε' ∘ₗ (biprod.fst : stabilizeAltObj Q.X P.X 0 ⊞ stabilizeAltObj P.X Q.X 0 ⟶
          Q.X 0).hom) ∘ₗ h 0 (Nat.zero_le n) =
        ε ∘ₗ (biprod.fst : stabilizeAltObj P.X Q.X 0 ⊞ stabilizeAltObj Q.X P.X 0 ⟶
          P.X 0).hom) ∧
      ((ε ∘ₗ (biprod.fst : stabilizeAltObj P.X Q.X 0 ⊞ stabilizeAltObj Q.X P.X 0 ⟶
          P.X 0).hom) ∘ₗ k 0 (Nat.zero_le n) =
        ε' ∘ₗ (biprod.fst : stabilizeAltObj Q.X P.X 0 ⊞ stabilizeAltObj P.X Q.X 0 ⟶
          Q.X 0).hom) ∧
      (∀ (i : ℕ) (hi : i + 1 ≤ n),
        (biprod.fst ≫ stabilizeAltDiff Q P i).hom ∘ₗ h (i + 1) hi =
          h i (Nat.le_of_lt hi) ∘ₗ (biprod.fst ≫ stabilizeAltDiff P Q i).hom) ∧
      (∀ (i : ℕ) (hi : i + 1 ≤ n),
        (biprod.fst ≫ stabilizeAltDiff P Q i).hom ∘ₗ k (i + 1) hi =
          k i (Nat.le_of_lt hi) ∘ₗ (biprod.fst ≫ stabilizeAltDiff Q P i).hom) := by
  have hepi : Epi (ModuleCat.ofHom ε) := (ModuleCat.epi_iff_surjective _).mpr hε
  have hepi' : Epi (ModuleCat.ofHom ε') := (ModuleCat.epi_iff_surjective _).mpr hε'
  have hwP : 0 < n → P.d 1 0 ≫ ModuleCat.ofHom ε = 0 :=
    fun hn ↦ range_eq_ker_comp_eq_zero (P.d 1 0) ε (hP₀ hn)
  have hwQ : 0 < n → Q.d 1 0 ≫ ModuleCat.ofHom ε' = 0 :=
    fun hn ↦ range_eq_ker_comp_eq_zero (Q.d 1 0) ε' (hQ₀ hn)
  have hexP₀ : ∀ hn : 0 < n, (ShortComplex.mk (P.d 1 0) (ModuleCat.ofHom ε) (hwP hn)).Exact :=
    fun hn ↦ exact_aug_of_range_eq_ker P ε (hP₀ hn)
  have hexQ₀ : ∀ hn : 0 < n, (ShortComplex.mk (Q.d 1 0) (ModuleCat.ofHom ε') (hwQ hn)).Exact :=
    fun hn ↦ exact_aug_of_range_eq_ker Q ε' (hQ₀ hn)
  have hexP : ∀ k, 1 ≤ k → k < n → P.ExactAt k :=
    fun k hk1 hkn ↦ exactAt_of_range_eq_ker P k hk1 (hP k hk1 hkn)
  have hexQ : ∀ k, 1 ≤ k → k < n → Q.ExactAt k :=
    fun k hk1 hkn ↦ exactAt_of_range_eq_ker Q k hk1 (hQ k hk1 hkn)
  have hpP : ∀ i ≤ n, Projective (P.X i) := category_projective_of_module_projective hPproj
  have hpQ : ∀ i ≤ n, Projective (Q.X i) := category_projective_of_module_projective hQproj
  let e := fun i hi ↦
    stabilizedComparisonXIso P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
      hepi hepi' hwP hwQ hexP₀ hexQ₀ hexP hexQ hpP hpQ i hi
  refine ⟨fun i hi ↦ (e i hi).hom.hom, fun i hi ↦ (e i hi).inv.hom,
    fun i hi ↦ ⟨ModuleCat.hom_ext_iff.mp (e i hi).hom_inv_id,
      ModuleCat.hom_ext_iff.mp (e i hi).inv_hom_id⟩, ?_, ?_, ?_, ?_⟩
  · exact ModuleCat.hom_ext_iff.mp
      (stabilizedComparisonXIso_zero_hom_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
        hepi hepi' hwP hwQ hexP₀ hexQ₀ hexP hexQ hpP hpQ)
  · exact ModuleCat.hom_ext_iff.mp
      (stabilizedComparisonXIso_zero_inv_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
        hepi hepi' hwP hwQ hexP₀ hexQ₀ hexP hexQ hpP hpQ)
  · intro i hi
    exact ModuleCat.hom_ext_iff.mp
      (stabilizedComparisonXIso_succ_hom_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
        hepi hepi' hwP hwQ hexP₀ hexQ₀ hexP hexQ hpP hpQ hi)
  · intro i hi
    exact ModuleCat.hom_ext_iff.mp
      (stabilizedComparisonXIso_succ_inv_comp P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
        hepi hepi' hwP hwQ hexP₀ hexQ₀ hexP hexQ hpP hpQ hi)

/-- Constructive chain homotopy equivalence between the top-stabilized truncated complexes
`stabilizeTopChain P n (Sₙ)` and `stabilizeTopChain Q n (Tₙ)` of two length-`n` truncated
projective resolutions `(P, ε)` and `(Q, ε')` of a right `R`-module `M`. -/
def mannanProjectiveHomotopyEquiv (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    HomotopyEquiv (stabilizeTopChain P n (stabilizeAltObj Q.X P.X n))
      (stabilizeTopChain Q n (stabilizeAltObj P.X Q.X n)) :=
  stabilizeTopHomotopyEquivOfProjective P Q n (ModuleCat.ofHom ε) (ModuleCat.ofHom ε')
    ((ModuleCat.epi_iff_surjective _).mpr hε) ((ModuleCat.epi_iff_surjective _).mpr hε')
    (fun hn ↦ range_eq_ker_comp_eq_zero (P.d 1 0) ε (hP₀ hn))
    (fun hn ↦ range_eq_ker_comp_eq_zero (Q.d 1 0) ε' (hQ₀ hn))
    (fun hn ↦ exact_aug_of_range_eq_ker P ε (hP₀ hn))
    (fun hn ↦ exact_aug_of_range_eq_ker Q ε' (hQ₀ hn))
    (fun k hk1 hkn ↦ exactAt_of_range_eq_ker P k hk1 (hP k hk1 hkn))
    (fun k hk1 hkn ↦ exactAt_of_range_eq_ker Q k hk1 (hQ k hk1 hkn))
    (category_projective_of_module_projective hPproj)
    (category_projective_of_module_projective hQproj)

/-- Forward degree-`0` augmentation compatibility for `mannanProjectiveHomotopyEquiv` when
`0 < n`. -/
@[reassoc]
theorem mannanProjectiveHomotopyEquiv_hom_f_zero_comp_of_pos
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ} (hn : 0 < n)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanProjectiveHomotopyEquiv P Q n ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).hom.f 0 ≫
        (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫
        ModuleCat.ofHom ε' =
      (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫
        ModuleCat.ofHom ε := by
  rw [mannanProjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_of_pos P Q hn (ModuleCat.ofHom ε)
    (ModuleCat.ofHom ε') _ _ _ _ _ _ _ _ _ _

/-- Backward degree-`0` augmentation compatibility for `mannanProjectiveHomotopyEquiv` when
`0 < n`. -/
@[reassoc]
theorem mannanProjectiveHomotopyEquiv_inv_f_zero_comp_of_pos
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) {n : ℕ} (hn : 0 < n)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanProjectiveHomotopyEquiv P Q n ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).inv.f 0 ≫
        (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫
        ModuleCat.ofHom ε =
      (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫
        ModuleCat.ofHom ε' := by
  rw [mannanProjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_of_pos P Q hn (ModuleCat.ofHom ε)
    (ModuleCat.ofHom ε') _ _ _ _ _ _ _ _ _ _

/-- Forward degree-`0` augmentation compatibility for `mannanProjectiveHomotopyEquiv` at
truncation length `n = 0`. -/
@[reassoc]
theorem mannanProjectiveHomotopyEquiv_hom_f_zero_comp_zero
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < 0 → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < 0 → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ 0, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ 0, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanProjectiveHomotopyEquiv P Q 0 ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).hom.f 0 ≫
        (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫
        biprod.fst ≫ ModuleCat.ofHom ε' =
      (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
        biprod.fst ≫ ModuleCat.ofHom ε := by
  rw [mannanProjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfProjective_hom_f_zero_comp_zero P Q (ModuleCat.ofHom ε)
    (ModuleCat.ofHom ε') _ _ _ _ _ _ _ _ _ _

/-- Backward degree-`0` augmentation compatibility for `mannanProjectiveHomotopyEquiv` at
truncation length `n = 0`. -/
@[reassoc]
theorem mannanProjectiveHomotopyEquiv_inv_f_zero_comp_zero
    (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < 0 → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < 0 → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < 0 →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ 0, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ 0, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (mannanProjectiveHomotopyEquiv P Q 0 ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj).inv.f 0 ≫
        (stabilizeTopChainXIsoEq P 0 (stabilizeAltObj Q.X P.X 0)).hom ≫
        biprod.fst ≫ ModuleCat.ofHom ε =
      (stabilizeTopChainXIsoEq Q 0 (stabilizeAltObj P.X Q.X 0)).hom ≫
        biprod.fst ≫ ModuleCat.ofHom ε' := by
  rw [mannanProjectiveHomotopyEquiv]
  exact stabilizeTopHomotopyEquivOfProjective_inv_f_zero_comp_zero P Q (ModuleCat.ofHom ε)
    (ModuleCat.ofHom ε') _ _ _ _ _ _ _ _ _ _

/-- Let `R` be a ring and let `(P, ε)` and `(Q, ε')` be length-`n` truncated projective resolutions
of the same right `R`-module `M`. Then the alternating stabilizing modules `Tᵢ, Sᵢ` (`0 ≤ i ≤ n`)
are projective, and the top-stabilized truncated chain complexes
`Pₙ ⊕ Sₙ → P_{n-1} → … → P₀` and `Qₙ ⊕ Tₙ → Q_{n-1} → … → Q₀` are chain homotopy equivalent
compatibly with the augmentations to `M`. -/
theorem mannanProjectiveStabilization (P Q : ChainComplex (ModuleCat.{v} Rᵐᵒᵖ) ℕ) (n : ℕ)
    {M : Type v} [AddCommGroup M] [Module Rᵐᵒᵖ M]
    (ε : P.X 0 →ₗ[Rᵐᵒᵖ] M) (ε' : Q.X 0 →ₗ[Rᵐᵒᵖ] M)
    (hε : Function.Surjective ε) (hε' : Function.Surjective ε')
    (hP₀ : 0 < n → LinearMap.range (P.d 1 0).hom = LinearMap.ker ε)
    (hQ₀ : 0 < n → LinearMap.range (Q.d 1 0).hom = LinearMap.ker ε')
    (hP : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (P.d (k + 1) k).hom = LinearMap.ker (P.d k (k - 1)).hom)
    (hQ : ∀ k, 1 ≤ k → k < n →
      LinearMap.range (Q.d (k + 1) k).hom = LinearMap.ker (Q.d k (k - 1)).hom)
    (hPproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (P.X i))
    (hQproj : ∀ i ≤ n, Module.Projective Rᵐᵒᵖ (Q.X i)) :
    (∀ i ≤ n,
      Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj P.X Q.X i) ∧
        Module.Projective Rᵐᵒᵖ ↥(stabilizeAltObj Q.X P.X i)) ∧
      ∃ e : HomotopyEquiv (stabilizeTopChain P n (stabilizeAltObj Q.X P.X n))
          (stabilizeTopChain Q n (stabilizeAltObj P.X Q.X n)),
        (∀ hn : 0 < n,
          e.hom.f 0 ≫ (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫
              ModuleCat.ofHom ε' =
            (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫
              ModuleCat.ofHom ε ∧
          e.inv.f 0 ≫ (stabilizeTopChainXIsoLt P n (stabilizeAltObj Q.X P.X n) hn).hom ≫
              ModuleCat.ofHom ε =
            (stabilizeTopChainXIsoLt Q n (stabilizeAltObj P.X Q.X n) hn).hom ≫
              ModuleCat.ofHom ε') ∧
        (∀ hn : n = 0,
          e.hom.f 0 ≫
              ((stabilizeTopChain Q n (stabilizeAltObj P.X Q.X n)).XIsoOfEq hn.symm).hom ≫
              (stabilizeTopChainXIsoEq Q n (stabilizeAltObj P.X Q.X n)).hom ≫
              biprod.fst ≫ (Q.XIsoOfEq hn).hom ≫ ModuleCat.ofHom ε' =
            ((stabilizeTopChain P n (stabilizeAltObj Q.X P.X n)).XIsoOfEq hn.symm).hom ≫
              (stabilizeTopChainXIsoEq P n (stabilizeAltObj Q.X P.X n)).hom ≫
              biprod.fst ≫ (P.XIsoOfEq hn).hom ≫ ModuleCat.ofHom ε ∧
          e.inv.f 0 ≫
              ((stabilizeTopChain P n (stabilizeAltObj Q.X P.X n)).XIsoOfEq hn.symm).hom ≫
              (stabilizeTopChainXIsoEq P n (stabilizeAltObj Q.X P.X n)).hom ≫
              biprod.fst ≫ (P.XIsoOfEq hn).hom ≫ ModuleCat.ofHom ε =
            ((stabilizeTopChain Q n (stabilizeAltObj P.X Q.X n)).XIsoOfEq hn.symm).hom ≫
              (stabilizeTopChainXIsoEq Q n (stabilizeAltObj P.X Q.X n)).hom ≫
              biprod.fst ≫ (Q.XIsoOfEq hn).hom ≫ ModuleCat.ofHom ε') := by
  refine ⟨mannanAlternatingProjective P Q hPproj hQproj,
    mannanProjectiveHomotopyEquiv P Q n ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj,
    fun hn ↦ ⟨mannanProjectiveHomotopyEquiv_hom_f_zero_comp_of_pos
        P Q hn ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj,
      mannanProjectiveHomotopyEquiv_inv_f_zero_comp_of_pos
        P Q hn ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj⟩, ?_⟩
  intro hn
  subst hn
  simp only [HomologicalComplex.XIsoOfEq, eqToIso_refl, Iso.refl_hom, Category.id_comp]
  exact ⟨mannanProjectiveHomotopyEquiv_hom_f_zero_comp_zero
      P Q ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj,
    mannanProjectiveHomotopyEquiv_inv_f_zero_comp_zero
      P Q ε ε' hε hε' hP₀ hQ₀ hP hQ hPproj hQproj⟩

end ProjectiveMain

section ProjectiveResolutionBridge

private lemma exact_of_cokernelCofork {C : Type*} [Category* C] [Preadditive C]
    [CategoryWithHomology C] {X₁ X₀ M : C}
    {d : X₁ ⟶ X₀} {ε : X₀ ⟶ M} {w : d ≫ ε = 0}
    (hc : IsColimit (CokernelCofork.ofπ ε w)) :
    (ShortComplex.mk d ε w).Exact :=
  ShortComplex.exact_of_g_is_cokernel _ hc

/-- Categorical corollary for Mathlib's `CategoryTheory.ProjectiveResolution`: stabilizing any two
`n`-step truncations of projective resolutions of the same object `M` yields chain homotopy
equivalent complexes. -/
def mannanOfProjectiveResolution {C : Type*} [Category* C] [Preadditive C]
    [HasZeroObject C] [HasBinaryBiproducts C] [CategoryWithHomology C]
    {M : C} (P Q : ProjectiveResolution M) (n : ℕ) :
    HomotopyEquiv
      (stabilizeTopChain P.complex n (stabilizeAltObj Q.complex.X P.complex.X n))
      (stabilizeTopChain Q.complex n (stabilizeAltObj P.complex.X Q.complex.X n)) :=
  stabilizeTopHomotopyEquivOfProjective P.complex Q.complex n (P.π.f 0) (Q.π.f 0)
    inferInstance inferInstance
    (fun _ ↦ P.complex_d_comp_π_f_zero) (fun _ ↦ Q.complex_d_comp_π_f_zero)
    (fun _ ↦ exact_of_cokernelCofork P.isColimitCokernelCofork)
    (fun _ ↦ exact_of_cokernelCofork Q.isColimitCokernelCofork)
    (fun k hk _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact P.complex_exactAt_succ m)
    (fun k hk _ ↦ by
      obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hk
      exact Q.complex_exactAt_succ m)
    (fun i _ ↦ P.projective i) (fun i _ ↦ Q.projective i)

end ProjectiveResolutionBridge

end Papers.arxiv_2308_11871
