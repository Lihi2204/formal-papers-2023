module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Achintya Raya Polavarapu, Vladimir G.
   Troitsky, "A representation of sup-completion", arXiv:2306.06248v1,
   https://arxiv.org/abs/2306.06248v1, DOI: https://doi.org/10.1090/proc/16796. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06248.Defs

/-!
# Riesz Decomposition, Distributivity, and Uniqueness of Sup-Completion

Axiomatic consequences of Donner's sup-completion axioms and the uniqueness theorem for
sup-completions of Dedekind complete vector lattices from Polavarapu–Troitsky (*A representation of
sup-completion*, `arXiv:2306.06248`):

1. **Cone automorphisms and top absorption**: order automorphisms of cones given by translation by
   invertible elements (`IsSupCompletion.addInvertibleOrderIso`) and positive scalar multiplication
   (`IsSupCompletion.smulPosOrderIso`), together with top absorption `u + ⊤ = ⊤`
   (`IsSupCompletion.add_top`).
2. **Riesz decomposition in a sup-completion**: decomposition of any invertible element below
   `u + v` (`0 ≤ v`) as a sum of invertible elements below `u` and `v`
   (`IsSupCompletion.exists_add_eq_of_le_add`, `IsSupCompletion.riesz_decomposition`).
3. **Distributivity of addition over suprema of invertible subsets**: derived directly from Donner's
   axioms for arbitrary sup-completions (`IsSupCompletion.isLUB_add_invertible`,
   `IsSupCompletion.supC_add_invertible`, `IsSupCompletion.isLUB_add_riesz`,
   `IsSupCompletion.supC_add_riesz`).
4. **Uniqueness of sup-completion**: canonical ordered cone isomorphism `supCompletionOrderIso`
   between any two sup-completions of a vector lattice `X`, its existence and uniqueness
   (`existsUnique_supCompletionOrderIso`, `exists_bijective_supCompletion_iso`), and the intrinsic
   form `IsSupCompletion.coneOrderIsoOfRieszEquiv`.

## Main declarations

- `Papers.«arxiv-2306.06248».IsSupCompletion.addInvertibleOrderIso`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.smulPosOrderIso`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.add_top`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.top_add`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.supC_empty`
- `Papers.«arxiv-2306.06248».IsSupCompletion.exists_add_eq_of_le_add`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.riesz_decomposition`
- `Papers.«arxiv-2306.06248».IsSupCompletion.isLUB_add_invertible`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.supC_add_invertible`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.isLUB_add_riesz`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.supC_add_riesz`
- `Papers.«arxiv-2306.06248».supCompletionOrderIso`,
  `Papers.«arxiv-2306.06248».supCompletionOrderIso_supC`,
  `Papers.«arxiv-2306.06248».supCompletionOrderIso_coe_apply`,
  `Papers.«arxiv-2306.06248».supCompletionOrderIso_symm`,
  `Papers.«arxiv-2306.06248».supCompletionOrderIso_refl`,
  `Papers.«arxiv-2306.06248».supCompletionOrderIso_trans`,
  `Papers.«arxiv-2306.06248».existsUnique_supCompletionOrderIso`,
  `Papers.«arxiv-2306.06248».exists_bijective_supCompletion_iso`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.coneOrderIsoOfRieszEquiv`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.coneOrderIsoOfRieszEquiv_trans`,
  `Papers.«arxiv-2306.06248».IsSupCompletion.existsUnique_coneOrderIsoOfRieszEquiv`

## Source correspondence

- `\label{distr}` (`main.tex`, lines 391–412): axiomatic
  distributivity of cone addition over suprema of invertible subsets
  `IsSupCompletion.isLUB_add_invertible`, `IsSupCompletion.supC_add_invertible`,
  `IsSupCompletion.isLUB_add_riesz`, and `IsSupCompletion.supC_add_riesz`.
- `\label{RDP}` (`main.tex`, lines 424–438): Riesz decomposition in
  a sup-completion `IsSupCompletion.exists_add_eq_of_le_add` and
  `IsSupCompletion.riesz_decomposition`.
- Section 3 uniqueness theorem (`main.tex`, lines 440–512,
  `\label{Ju}`): `supCompletionOrderIso`, `existsUnique_supCompletionOrderIso`,
  `exists_bijective_supCompletion_iso`, and `IsSupCompletion.coneOrderIsoOfRieszEquiv`.
-/

@[expose] public section

namespace Papers.arxiv_2306_06248

open Set
open scoped NNReal

/-! ### Cone Translation, Positive Scaling, and Top Absorption -/

namespace IsSupCompletion

section AddInvertibleOrderIso

variable {C : Type*} [AddCommMonoid C] [PartialOrder C] [IsOrderedAddMonoid C]

/-- Order automorphism of an ordered commutative monoid `C` given by left translation
`w ↦ x.val + w` by an invertible element `x : InvertiblePart C`, with inverse
`w ↦ (-x).val + w`. -/
noncomputable def addInvertibleOrderIso (x : InvertiblePart C) : C ≃o C where
  toFun w := x.val + w
  invFun w := (-x).val + w
  left_inv w := by
    dsimp only
    rw [← add_assoc, InvertiblePart.val_neg_add, zero_add]
  right_inv w := by
    dsimp only
    rw [← add_assoc, InvertiblePart.val_add_neg, zero_add]
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ add_le_add_right h x.val⟩
    have h' := add_le_add_right h (-x).val
    simpa [← add_assoc, InvertiblePart.val_neg_add] using h'

/-- Evaluating `addInvertibleOrderIso x` translates on the left by `x.val`. -/
@[simp, grind =]
lemma addInvertibleOrderIso_apply (x : InvertiblePart C) (w : C) :
    addInvertibleOrderIso x w = x.val + w := rfl

/-- Evaluating `(addInvertibleOrderIso x).symm` translates on the left by `(-x).val`. -/
@[simp, grind =]
lemma addInvertibleOrderIso_symm_apply (x : InvertiblePart C) (w : C) :
    (addInvertibleOrderIso x).symm w = (-x).val + w := rfl

end AddInvertibleOrderIso

section SmulPosOrderIso

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [PartialOrder C] [PosSMulMono ℝ≥0 C]

/-- Order automorphism of an ordered cone `C` given by scaling `w ↦ r • w` by a strictly positive
scalar `0 < r` in `ℝ≥0`, with inverse `w ↦ r⁻¹ • w`. -/
noncomputable def smulPosOrderIso {r : ℝ≥0} (hr : 0 < r) : C ≃o C where
  toFun w := r • w
  invFun w := r⁻¹ • w
  left_inv w := by
    dsimp only
    rw [← mul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  right_inv w := by
    dsimp only
    rw [← mul_smul, mul_inv_cancel₀ hr.ne', one_smul]
  map_rel_iff' {a b} := by
    refine ⟨fun h ↦ ?_, fun h ↦ smul_le_smul_of_nonneg_left h r.2⟩
    have h' : r⁻¹ • (r • a) ≤ r⁻¹ • (r • b) :=
      smul_le_smul_of_nonneg_left h r⁻¹.2
    simpa [← mul_smul, inv_mul_cancel₀ hr.ne'] using h'

/-- Evaluating `smulPosOrderIso hr` scales by `r`. -/
@[simp, grind =]
lemma smulPosOrderIso_apply {r : ℝ≥0} (hr : 0 < r) (w : C) :
    smulPosOrderIso hr w = r • w := rfl

/-- Evaluating `(smulPosOrderIso hr).symm` scales by `r⁻¹`. -/
@[simp, grind =]
lemma smulPosOrderIso_symm_apply {r : ℝ≥0} (hr : 0 < r) (w : C) :
    (smulPosOrderIso hr).symm w = r⁻¹ • w := rfl

end SmulPosOrderIso

section SupCompletionCone

variable {C : Type*} [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C]
  [OrderTop C] [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- In any sup-completion `C`, the greatest element `⊤` absorbs every `u : C` on the right:
`u + ⊤ = ⊤`. -/
@[scoped simp]
theorem add_top (u : C) : u + ⊤ = ⊤ := by
  obtain ⟨x, hx, hxu⟩ := invertible_le_nonempty u
  let x₀ : InvertiblePart C := ⟨x, hx⟩
  have h1 : (⊤ : C) ≤ x₀.val + ⊤ := by
    calc
      (⊤ : C) = x₀.val + ((-x₀).val + ⊤) := by
        rw [← add_assoc, InvertiblePart.val_add_neg, zero_add]
      _ ≤ x₀.val + ⊤ := add_le_add_right le_top x₀.val
  have h2 : x₀.val + ⊤ ≤ u + ⊤ := add_le_add_left hxu ⊤
  exact le_antisymm le_top (h1.trans h2)

/-- In any sup-completion `C`, the greatest element `⊤` absorbs every `u : C` on the left:
`⊤ + u = ⊤`. -/
@[scoped simp]
theorem top_add (u : C) : ⊤ + u = ⊤ := by
  rw [add_comm, add_top]

/-- Evaluating `IsSupCompletion.supC` on the empty set yields `⊤`. -/
@[simp]
theorem supC_empty : supC (∅ : Set C) = ⊤ := by
  rw [supC_def]
  simp

/-! ### Riesz Decomposition Property in a Sup-Completion -/

/-- Riesz decomposition in a sup-completion `C`: if `x : InvertiblePart C` and `u, v : C` satisfy
`0 ≤ v` and `x.val ≤ u + v`, then `x` decomposes as `x = y + z` for invertible elements
`y, z : InvertiblePart C` with `y.val ≤ u` and `z.val ≤ v`. -/
theorem exists_add_eq_of_le_add {x : InvertiblePart C} {u v : C}
    (hv : 0 ≤ v) (hle : x.val ≤ u + v) :
    ∃ y z : InvertiblePart C, x = y + z ∧ y.val ≤ u ∧ z.val ≤ v := by
  let y : InvertiblePart C := ⟨x.val ⊓ u, isAddUnit_of_le x.isAddUnit inf_le_left⟩
  let z : InvertiblePart C := x - y
  refine ⟨y, z, (add_sub_cancel y x).symm, inf_le_right, ?_⟩
  have hneg_z : (-z).val = (-x).val + (x.val ⊓ u) := by
    have hz_eq : -z = -x + y := by
      dsimp [z]
      abel
    rw [hz_eq, InvertiblePart.val_add]
  have hdist : v + (-z).val = v ⊓ ((u + v) + (-x).val) := by
    calc
      v + (-z).val = v + ((-x).val + (x.val ⊓ u)) := by rw [hneg_z]
      _ = (v + (-x).val) + (x.val ⊓ u) := (add_assoc _ _ _).symm
      _ = ((v + (-x).val) + x.val) ⊓ ((v + (-x).val) + u) :=
        add_inf_of_isAddUnit x.isAddUnit
      _ = v ⊓ ((u + v) + (-x).val) := by
        rw [add_assoc v (-x).val x.val, InvertiblePart.val_neg_add, add_zero,
          add_right_comm v (-x).val u, add_comm v u]
  have hdiff_nonneg : 0 ≤ (u + v) + (-x).val := by
    have h := add_le_add_left hle (-x).val
    rwa [InvertiblePart.val_add_neg] at h
  have hvz_nonneg : 0 ≤ v + (-z).val := by
    rw [hdist]
    exact le_inf hv hdiff_nonneg
  have hzv := add_le_add_left hvz_nonneg z.val
  rwa [zero_add, add_assoc, InvertiblePart.val_neg_add, add_zero] at hzv

/-- Riesz decomposition along a Riesz equivalence `e : RieszEquiv X (InvertiblePart C)`: if
`0 ≤ v` and `(e x : C) ≤ u + v`, then `x = y + z` for some `y, z : X` with `(e y : C) ≤ u` and
`(e z : C) ≤ v`. -/
theorem riesz_decomposition {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (e : RieszEquiv X (InvertiblePart C)) {x : X} {u v : C}
    (hv : 0 ≤ v) (hle : (e x : C) ≤ u + v) :
    ∃ y z : X, x = y + z ∧ (e y : C) ≤ u ∧ (e z : C) ≤ v := by
  obtain ⟨y₀, z₀, hx₀, hy₀, hz₀⟩ := exists_add_eq_of_le_add hv hle
  refine ⟨e.symm y₀, e.symm z₀, ?_, ?_, ?_⟩
  · calc
      x = e.symm (e x) := (e.symm_apply_apply x).symm
      _ = e.symm (y₀ + z₀) := by rw [hx₀]
      _ = e.symm y₀ + e.symm z₀ := map_add e.symm y₀ z₀
  · simpa only [e.apply_symm_apply] using hy₀
  · simpa only [e.apply_symm_apply] using hz₀

/-! ### Distributivity of Addition over Suprema of Invertible Subsets -/

/-- In any sup-completion `C`, left addition by `u : C` preserves the least upper bound of every
nonempty subset `A` of `InvertiblePart C`. -/
theorem isLUB_add_invertible (u : C) {A : Set (InvertiblePart C)} {s : C}
    (hA : A.Nonempty) (hs : IsLUB (InvertiblePart.val '' A) s) :
    IsLUB ((fun x : InvertiblePart C ↦ u + x.val) '' A) (u + s) := by
  refine ⟨?_, fun b hb ↦ ?_⟩
  · rintro _ ⟨a, ha, rfl⟩
    exact add_le_add_right (hs.1 ⟨a, ha, rfl⟩) u
  · refine (isLUB_invertible_le (u + s)).2 fun w ⟨hw_unit, hw_le⟩ ↦ ?_
    let x : InvertiblePart C := ⟨w, hw_unit⟩
    obtain ⟨a₀, ha₀⟩ := hA
    let B' : Set (InvertiblePart C) := (fun a ↦ a - a₀) '' A
    let s' : C := (-a₀).val + s
    have hB'_img : InvertiblePart.val '' B' =
        addInvertibleOrderIso (-a₀) '' (InvertiblePart.val '' A) := by
      ext c
      simp only [B', mem_image, exists_exists_and_eq_and, addInvertibleOrderIso_apply]
      refine ⟨fun ⟨a, ha, hca⟩ ↦ ⟨a, ha, ?_⟩, fun ⟨a, ha, hca⟩ ↦ ⟨a, ha, ?_⟩⟩
      · have hsub : a - a₀ = -a₀ + a := by abel
        rwa [hsub, InvertiblePart.val_add] at hca
      · have hsub : a - a₀ = -a₀ + a := by abel
        rwa [hsub, InvertiblePart.val_add]
    have hs'_lub : IsLUB (InvertiblePart.val '' B') s' := by
      rw [hB'_img]
      exact (addInvertibleOrderIso (-a₀)).isLUB_image'.mpr hs
    have h0B' : (0 : InvertiblePart C) ∈ B' := ⟨a₀, ha₀, sub_self a₀⟩
    have hs'_nonneg : 0 ≤ s' := hs'_lub.1 ⟨0, h0B', InvertiblePart.val_zero⟩
    have hus_eq : u + s = (u + a₀.val) + s' := by
      dsimp [s']
      rw [add_assoc u a₀.val ((-a₀).val + s), ← add_assoc a₀.val (-a₀).val s,
        InvertiblePart.val_add_neg, zero_add]
    have hx_le : x.val ≤ (u + a₀.val) + s' := hus_eq ▸ hw_le
    obtain ⟨y, z, hxyz, hy, hz⟩ := exists_add_eq_of_le_add hs'_nonneg hx_le
    have hsing_lub : IsLUB ((· ⊓ z.val) '' ({s'} : Set C)) z.val := by
      rw [image_singleton, inf_eq_right.mpr hz]
      exact isLUB_singleton
    have hz_lub : IsLUB ((· ⊓ z.val) '' (InvertiblePart.val '' B')) z.val :=
      isLUB_inf_of_isLUB_eq (singleton_nonempty s') (Set.Nonempty.image _ ⟨0, h0B'⟩)
        isLUB_singleton hs'_lub z.isAddUnit hsing_lub
    have hx_val : addInvertibleOrderIso y z.val = x.val := by
      rw [addInvertibleOrderIso_apply, ← InvertiblePart.val_add, ← hxyz]
    have hx_lub : IsLUB (addInvertibleOrderIso y '' ((· ⊓ z.val) '' (InvertiblePart.val '' B')))
        x.val := by
      rw [← hx_val]
      exact (addInvertibleOrderIso y).isLUB_image'.mpr hz_lub
    refine hx_lub.2 ?_
    rintro _ ⟨_, ⟨_, ⟨_, ⟨a, ha, rfl⟩, rfl⟩, rfl⟩, rfl⟩
    rw [addInvertibleOrderIso_apply]
    calc
      y.val + ((a - a₀).val ⊓ z.val)
          ≤ y.val + (a - a₀).val := add_le_add_right inf_le_left y.val
      _ ≤ (u + a₀.val) + (a - a₀).val := add_le_add_left hy (a - a₀).val
      _ = u + ((a - a₀).val + a₀.val) := by
        rw [add_assoc, add_comm a₀.val (a - a₀).val]
      _ = u + a.val := by rw [InvertiblePart.val_sub_add]
      _ ≤ b := hb ⟨a, ha, rfl⟩

/-- In any sup-completion `C`, addition by `u : C` distributes over `IsSupCompletion.supC` on
every subset `A` of `InvertiblePart C`. -/
theorem supC_add_invertible (u : C) (A : Set (InvertiblePart C)) :
    supC ((fun x : InvertiblePart C ↦ u + x.val) '' A) =
      u + supC (InvertiblePart.val '' A) := by
  rcases A.eq_empty_or_nonempty with rfl | hA
  · simp
  · exact supC_eq_of_isLUB (hA.image _)
      (isLUB_add_invertible u hA (isLUB_supC (hA.image _)))

/-- Along a Riesz equivalence `e : RieszEquiv X (InvertiblePart C)`, left addition by `u : C`
preserves the least upper bound of every nonempty subset `A` of `X`. -/
theorem isLUB_add_riesz {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (e : RieszEquiv X (InvertiblePart C)) (u : C) {A : Set X} {s : C}
    (hA : A.Nonempty) (hs : IsLUB ((fun x : X ↦ (e x : C)) '' A) s) :
    IsLUB ((fun x : X ↦ u + (e x : C)) '' A) (u + s) := by
  have hs' : IsLUB (InvertiblePart.val '' (e '' A)) s := by
    rwa [image_image]
  have h := isLUB_add_invertible u (hA.image e) hs'
  rwa [image_image] at h

/-- Along a Riesz equivalence `e : RieszEquiv X (InvertiblePart C)`, addition by `u : C`
distributes over `IsSupCompletion.supC` on every subset `A` of `X`. -/
theorem supC_add_riesz {X : Type*} [AddCommGroup X] [Lattice X] [Module ℝ X]
    (e : RieszEquiv X (InvertiblePart C)) (u : C) (A : Set X) :
    supC ((fun x : X ↦ u + (e x : C)) '' A) =
      u + supC ((fun x : X ↦ (e x : C)) '' A) := by
  have h := supC_add_invertible u (e '' A)
  simpa only [image_image] using h

end SupCompletionCone

end IsSupCompletion

/-! ### Uniqueness of Sup-Completion -/

section SupCompletionUniqueness

variable {X D C : Type*}
  [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]
  [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
  [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

private lemma supC_image_le_of_supC_image_eq
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (heq : IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A) =
      IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' B)) :
    IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' A) ≤
      IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' B) := by
  refine IsSupCompletion.supC_le (hA.image _) ?_
  rintro _ ⟨a, ha, rfl⟩
  let sD : D := IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A)
  have hsA : IsLUB ((fun x : X ↦ (eD x : D)) '' A) sD :=
    IsSupCompletion.isLUB_supC (hA.image _)
  have hsB : IsLUB ((fun x : X ↦ (eD x : D)) '' B) sD := by
    change IsLUB _ (IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A))
    rw [heq]
    exact IsSupCompletion.isLUB_supC (hB.image _)
  have hAa_lub : IsLUB ((· ⊓ (eD a : D)) '' ((fun x : X ↦ (eD x : D)) '' A)) (eD a : D) := by
    refine ⟨?_, fun w hw ↦ ?_⟩
    · rintro _ ⟨_, ⟨x, _, rfl⟩, rfl⟩
      exact inf_le_right
    · have hmem : (eD a : D) ⊓ (eD a : D) ∈
          (· ⊓ (eD a : D)) '' ((fun x : X ↦ (eD x : D)) '' A) :=
        ⟨(eD a : D), ⟨a, ha, rfl⟩, rfl⟩
      simpa only [inf_idem] using hw hmem
  have hBa_D : IsLUB ((· ⊓ (eD a : D)) '' ((fun x : X ↦ (eD x : D)) '' B)) (eD a : D) :=
    IsSupCompletion.isLUB_inf_of_isLUB_eq (hA.image _) (hB.image _)
      hsA hsB (eD a).isAddUnit hAa_lub
  let S : Set X := (· ⊓ a) '' B
  have hS_ne : S.Nonempty := hB.image _
  have hSD_bdd : BddAbove (eD '' S) := by
    refine ⟨eD a, ?_⟩
    rintro _ ⟨_, ⟨b, _, rfl⟩, rfl⟩
    rw [eD.map_inf]
    exact inf_le_right
  have hSD_img : InvertiblePart.val '' (eD '' S) =
      (· ⊓ (eD a : D)) '' ((fun x : X ↦ (eD x : D)) '' B) := by
    ext w
    simp only [S, mem_image, exists_exists_and_eq_and, RieszEquiv.map_inf, InvertiblePart.val_inf]
  have hSD_lub : IsLUB (eD '' S) (eD a) := by
    rw [← InvertiblePart.isLUB_val_iff (hS_ne.image eD) hSD_bdd, hSD_img]
    exact hBa_D
  have hS_lub : IsLUB S a := (eD.isLUB_image).mp hSD_lub
  have hSC_lub : IsLUB (eC '' S) (eC a) := (eC.isLUB_image).mpr hS_lub
  have hSC_bdd : BddAbove (eC '' S) := by
    refine ⟨eC a, ?_⟩
    rintro _ ⟨_, ⟨b, _, rfl⟩, rfl⟩
    rw [eC.map_inf]
    exact inf_le_right
  have hBa_C : IsLUB (InvertiblePart.val '' (eC '' S)) (eC a : C) :=
    (InvertiblePart.isLUB_val_iff (hS_ne.image eC) hSC_bdd).mpr hSC_lub
  refine hBa_C.2 ?_
  rintro _ ⟨_, ⟨_, ⟨b, hb, rfl⟩, rfl⟩, rfl⟩
  rw [eC.map_inf, InvertiblePart.val_inf]
  exact inf_le_left.trans (IsSupCompletion.le_supC ⟨b, hb, rfl⟩)

private lemma supC_image_eq_of_supC_image_eq
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {A B : Set X} (hA : A.Nonempty) (hB : B.Nonempty)
    (heq : IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A) =
      IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' B)) :
    IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' A) =
      IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' B) :=
  le_antisymm (supC_image_le_of_supC_image_eq eD eC hA hB heq)
    (supC_image_le_of_supC_image_eq eD eC hB hA heq.symm)

private lemma riesz_le_nonempty (eD : RieszEquiv X (InvertiblePart D)) (u : D) :
    {x : X | (eD x : D) ≤ u}.Nonempty := by
  obtain ⟨w, hw, hwu⟩ := IsSupCompletion.invertible_le_nonempty u
  refine ⟨eD.symm ⟨w, hw⟩, ?_⟩
  change (eD (eD.symm ⟨w, hw⟩) : D) ≤ u
  simpa only [eD.apply_symm_apply, InvertiblePart.val_mk] using hwu

private lemma isLUB_riesz_le (eD : RieszEquiv X (InvertiblePart D)) (u : D) :
    IsLUB ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u}) u := by
  have himg : ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u}) =
      {w : D | IsAddUnit w ∧ w ≤ u} := by
    ext w
    refine ⟨?_, fun ⟨hw_unit, hwu⟩ ↦ ?_⟩
    · rintro ⟨x, hxu, rfl⟩
      exact ⟨(eD x).isAddUnit, hxu⟩
    · refine ⟨eD.symm ⟨w, hw_unit⟩, ?_, ?_⟩
      · change (eD (eD.symm ⟨w, hw_unit⟩) : D) ≤ u
        simpa only [eD.apply_symm_apply, InvertiblePart.val_mk] using hwu
      · change (eD (eD.symm ⟨w, hw_unit⟩) : D) = w
        simp only [eD.apply_symm_apply, InvertiblePart.val_mk]
  rw [himg]
  exact IsSupCompletion.isLUB_invertible_le u

private lemma supC_riesz_le (eD : RieszEquiv X (InvertiblePart D)) (u : D) :
    IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u}) = u :=
  IsSupCompletion.supC_eq_of_isLUB ((riesz_le_nonempty eD u).image _) (isLUB_riesz_le eD u)

private noncomputable def supCompletionMap
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) (u : D) : C :=
  IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u})

private lemma supCompletionMap_supC
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {A : Set X} (hA : A.Nonempty) :
    supCompletionMap eD eC (IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A)) =
      IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' A) := by
  let u : D := IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A)
  exact supC_image_eq_of_supC_image_eq eD eC (riesz_le_nonempty eD u) hA (supC_riesz_le eD u)

private lemma supCompletionMap_coe
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) (x : X) :
    supCompletionMap eD eC (eD x : D) = (eC x : C) := by
  have hxD : IsSupCompletion.supC ((fun y : X ↦ (eD y : D)) '' ({x} : Set X)) = (eD x : D) := by
    rw [image_singleton]
    exact IsSupCompletion.supC_eq_of_isLUB (singleton_nonempty _) isLUB_singleton
  have hxC : IsSupCompletion.supC ((fun y : X ↦ (eC y : C)) '' ({x} : Set X)) = (eC x : C) := by
    rw [image_singleton]
    exact IsSupCompletion.supC_eq_of_isLUB (singleton_nonempty _) isLUB_singleton
  rw [← hxD, supCompletionMap_supC eD eC (singleton_nonempty x), hxC]

private lemma supCompletionMap_left_inv
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) (u : D) :
    supCompletionMap eC eD (supCompletionMap eD eC u) = u := by
  change supCompletionMap eC eD
      (IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u})) = u
  rw [supCompletionMap_supC eC eD (riesz_le_nonempty eD u)]
  exact supC_riesz_le eD u

private lemma supCompletionMap_mono
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {u v : D} (huv : u ≤ v) :
    supCompletionMap eD eC u ≤ supCompletionMap eD eC v := by
  refine IsSupCompletion.supC_le ((riesz_le_nonempty eD u).image _) ?_
  rintro _ ⟨x, hxu, rfl⟩
  exact IsSupCompletion.le_supC ⟨x, hxu.trans huv, rfl⟩

private lemma supCompletionMap_le_iff
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) {u v : D} :
    supCompletionMap eD eC u ≤ supCompletionMap eD eC v ↔ u ≤ v := by
  refine ⟨fun h ↦ ?_, supCompletionMap_mono eD eC⟩
  have h' := supCompletionMap_mono eC eD h
  rwa [supCompletionMap_left_inv, supCompletionMap_left_inv] at h'

private lemma riesz_coe_nnreal_smul
    {E : Type*} [AddCommMonoid E] [Module ℝ≥0 E] [Lattice E]
    [OrderTop E] [IsOrderedAddMonoid E] [PosSMulMono ℝ≥0 E] [IsSupCompletion E]
    (e : RieszEquiv X (InvertiblePart E)) (r : ℝ≥0) (x : X) :
    r • (e x : E) = (e ((r : ℝ) • x) : E) := by
  rw [map_smul, InvertiblePart.coe_nnreal_smul, InvertiblePart.val_smul_nnreal]

private lemma supCompletionMap_smul
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    (r : ℝ≥0) (u : D) :
    supCompletionMap eD eC (r • u) = r • supCompletionMap eD eC u := by
  rcases eq_or_ne r 0 with rfl | hr_ne
  · rw [zero_smul, zero_smul, ← InvertiblePart.val_zero, ← map_zero eD,
      supCompletionMap_coe, map_zero, InvertiblePart.val_zero]
  · have hr : 0 < r := hr_ne.bot_lt
    let A : Set X := {x : X | (eD x : D) ≤ u}
    have hA : A.Nonempty := riesz_le_nonempty eD u
    let B : Set X := ((r : ℝ) • ·) '' A
    have hBD_img : ((fun x : X ↦ (eD x : D)) '' B) =
        IsSupCompletion.smulPosOrderIso hr '' ((fun x : X ↦ (eD x : D)) '' A) := by
      ext w
      simp only [B, mem_image, exists_exists_and_eq_and,
        IsSupCompletion.smulPosOrderIso_apply, riesz_coe_nnreal_smul]
    have hBD_lub : IsLUB ((fun x : X ↦ (eD x : D)) '' B) (r • u) := by
      rw [hBD_img]
      exact (IsSupCompletion.smulPosOrderIso hr).isLUB_image'.mpr (isLUB_riesz_le eD u)
    have hru : r • u = IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' B) :=
      (IsSupCompletion.supC_eq_of_isLUB ((hA.image _).image _) hBD_lub).symm
    have hBC_img : ((fun x : X ↦ (eC x : C)) '' B) =
        IsSupCompletion.smulPosOrderIso hr '' ((fun x : X ↦ (eC x : C)) '' A) := by
      ext w
      simp only [B, mem_image, exists_exists_and_eq_and,
        IsSupCompletion.smulPosOrderIso_apply, riesz_coe_nnreal_smul]
    have hAC_lub : IsLUB ((fun x : X ↦ (eC x : C)) '' A) (supCompletionMap eD eC u) :=
      IsSupCompletion.isLUB_supC (hA.image _)
    have hBC_lub : IsLUB ((fun x : X ↦ (eC x : C)) '' B) (r • supCompletionMap eD eC u) := by
      rw [hBC_img]
      exact (IsSupCompletion.smulPosOrderIso hr).isLUB_image'.mpr hAC_lub
    rw [hru, supCompletionMap_supC eD eC (hA.image _)]
    exact IsSupCompletion.supC_eq_of_isLUB ((hA.image _).image _) hBC_lub

private lemma supCompletionMap_add_riesz_left
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    (y : X) (u : D) :
    supCompletionMap eD eC ((eD y : D) + u) = (eC y : C) + supCompletionMap eD eC u := by
  have hset : {x : X | (eD x : D) ≤ (eD y : D) + u} =
      (y + ·) '' {x : X | (eD x : D) ≤ u} := by
    ext x
    simp only [mem_ofPred_eq, mem_image]
    refine ⟨fun hx ↦ ⟨x - y, ?_, add_sub_cancel y x⟩, ?_⟩
    · have hx' := add_le_add_right hx (-eD y).val
      rw [← add_assoc, InvertiblePart.val_neg_add, zero_add, ← InvertiblePart.val_add] at hx'
      have hsub : -eD y + eD x = eD (x - y) := by
        rw [map_sub]
        abel
      rwa [hsub] at hx'
    · rintro ⟨a, ha, rfl⟩
      rw [map_add, InvertiblePart.val_add]
      exact add_le_add_right ha (eD y : D)
  have himg : ((fun x : X ↦ (eC x : C)) '' ((y + ·) '' {x : X | (eD x : D) ≤ u})) =
      ((fun a : X ↦ (eC y : C) + (eC a : C)) '' {x : X | (eD x : D) ≤ u}) := by
    ext w
    simp only [mem_image, exists_exists_and_eq_and, map_add, InvertiblePart.val_add]
  change IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) ''
      {x : X | (eD x : D) ≤ (eD y : D) + u}) = _
  rw [hset, himg, IsSupCompletion.supC_add_riesz]
  rfl

private lemma add_le_supCompletionMap_add
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    (u v : D) :
    supCompletionMap eD eC u + supCompletionMap eD eC v ≤ supCompletionMap eD eC (u + v) := by
  let A : Set X := {x : X | (eD x : D) ≤ u}
  let B : Set X := {y : X | (eD y : D) ≤ v}
  have hA : A.Nonempty := riesz_le_nonempty eD u
  have hB : B.Nonempty := riesz_le_nonempty eD v
  have hsum_le : ∀ y ∈ B, supCompletionMap eD eC u + (eC y : C) ≤
      supCompletionMap eD eC (u + v) := by
    intro y hy
    have hJu_le : supCompletionMap eD eC u ≤
        supCompletionMap eD eC (u + v) + (-eC y).val := by
      refine IsSupCompletion.supC_le (hA.image _) ?_
      rintro _ ⟨x, hx, rfl⟩
      have hxy : (eD (x + y) : D) ≤ u + v := by
        rw [map_add, InvertiblePart.val_add]
        exact add_le_add hx hy
      have hxyC : (eC x : C) + (eC y : C) ≤ supCompletionMap eD eC (u + v) := by
        have hmem : (eC (x + y) : C) ≤ supCompletionMap eD eC (u + v) :=
          IsSupCompletion.le_supC ⟨x + y, hxy, rfl⟩
        rwa [map_add, InvertiblePart.val_add] at hmem
      have h' := add_le_add_left hxyC (-eC y).val
      rwa [add_assoc, InvertiblePart.val_add_neg, add_zero] at h'
    have h' := add_le_add_left hJu_le (eC y).val
    rwa [add_assoc, InvertiblePart.val_neg_add, add_zero] at h'
  have hdist : supCompletionMap eD eC u + supCompletionMap eD eC v =
      IsSupCompletion.supC ((fun y : X ↦ supCompletionMap eD eC u + (eC y : C)) '' B) :=
    (IsSupCompletion.supC_add_riesz eC (supCompletionMap eD eC u) B).symm
  rw [hdist]
  refine IsSupCompletion.supC_le (hB.image _) ?_
  rintro _ ⟨y, hy, rfl⟩
  exact hsum_le y hy

private lemma supCompletionMap_add_le_of_nonneg
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    (u : D) {v : D} (hv : 0 ≤ v) :
    supCompletionMap eD eC (u + v) ≤ supCompletionMap eD eC u + supCompletionMap eD eC v := by
  refine IsSupCompletion.supC_le ((riesz_le_nonempty eD (u + v)).image _) ?_
  rintro _ ⟨x, hxu, rfl⟩
  obtain ⟨y, z, rfl, hy, hz⟩ := IsSupCompletion.riesz_decomposition eD hv hxu
  dsimp only
  rw [map_add, InvertiblePart.val_add]
  exact add_le_add (IsSupCompletion.le_supC ⟨y, hy, rfl⟩) (IsSupCompletion.le_supC ⟨z, hz, rfl⟩)

private lemma supCompletionMap_add
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    (u v : D) :
    supCompletionMap eD eC (u + v) = supCompletionMap eD eC u + supCompletionMap eD eC v := by
  refine le_antisymm ?_ (add_le_supCompletionMap_add eD eC u v)
  let y : X := eD.symm (IsSupCompletion.negPart v)
  have hyD : (eD y : D) = (IsSupCompletion.negPart v).val := by
    simp only [y, eD.apply_symm_apply]
  have hv_sup : v + (eD y : D) = v ⊔ 0 := by
    rw [hyD, IsSupCompletion.add_negPart_eq_sup_zero]
  have h1 : (eC y : C) + supCompletionMap eD eC (u + v) =
      supCompletionMap eD eC (u + (v ⊔ 0)) := by
    rw [← supCompletionMap_add_riesz_left eD eC y (u + v)]
    congr 1
    rw [add_left_comm, add_comm (eD y : D) v, hv_sup]
  have h2 : supCompletionMap eD eC (u + (v ⊔ 0)) ≤
      supCompletionMap eD eC u + supCompletionMap eD eC (v ⊔ 0) :=
    supCompletionMap_add_le_of_nonneg eD eC u le_sup_right
  have h3 : supCompletionMap eD eC (v ⊔ 0) = (eC y : C) + supCompletionMap eD eC v := by
    rw [← hv_sup, add_comm v (eD y : D), supCompletionMap_add_riesz_left]
  have hle : (eC y : C) + supCompletionMap eD eC (u + v) ≤
      (eC y : C) + (supCompletionMap eD eC u + supCompletionMap eD eC v) := by
    calc
      (eC y : C) + supCompletionMap eD eC (u + v) = supCompletionMap eD eC (u + (v ⊔ 0)) := h1
      _ ≤ supCompletionMap eD eC u + supCompletionMap eD eC (v ⊔ 0) := h2
      _ = supCompletionMap eD eC u + ((eC y : C) + supCompletionMap eD eC v) := by rw [h3]
      _ = (eC y : C) + (supCompletionMap eD eC u + supCompletionMap eD eC v) :=
        add_left_comm _ _ _
  have hle' := add_le_add_right hle (-eC y).val
  simpa [← add_assoc, InvertiblePart.val_neg_add] using hle'

/-- Canonical ordered cone isomorphism (`ConeOrderIso D C`) between two sup-completions `D` and `C`
of a vector lattice `X` equipped with Riesz equivalences `eD : RieszEquiv X (InvertiblePart D)` and
`eC : RieszEquiv X (InvertiblePart C)`, sending `u : D` to
`IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u})`. -/
noncomputable def supCompletionOrderIso
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) :
    ConeOrderIso D C where
  toFun u := IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u})
  invFun v := IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' {x : X | (eC x : C) ≤ v})
  left_inv u := by exact supCompletionMap_left_inv eD eC u
  right_inv v := by exact supCompletionMap_left_inv eC eD v
  map_add' u v := by exact supCompletionMap_add eD eC u v
  map_smul' r u := by exact supCompletionMap_smul eD eC r u
  map_rel_iff' := by exact supCompletionMap_le_iff eD eC

/-- Formula for `supCompletionOrderIso eD eC u` as the supremum in `C` of images of elements of
`X` below `u` in `D`. -/
theorem supCompletionOrderIso_apply
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) (u : D) :
    supCompletionOrderIso eD eC u =
      IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u}) := rfl

/-- On any nonempty subset `A` of `X`, `supCompletionOrderIso eD eC` maps the supremum of `eD '' A`
in `D` to the supremum of `eC '' A` in `C`. -/
theorem supCompletionOrderIso_supC
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {A : Set X} (hA : A.Nonempty) :
    supCompletionOrderIso eD eC (IsSupCompletion.supC ((fun x : X ↦ (eD x : D)) '' A)) =
      IsSupCompletion.supC ((fun x : X ↦ (eC x : C)) '' A) :=
  supCompletionMap_supC eD eC hA

/-- `supCompletionOrderIso eD eC` sends `(eD x : D)` to `(eC x : C)` for every `x : X`. -/
@[simp, grind =]
theorem supCompletionOrderIso_coe_apply
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) (x : X) :
    supCompletionOrderIso eD eC (eD x : D) = (eC x : C) :=
  supCompletionMap_coe eD eC x

/-- Inverting `supCompletionOrderIso eD eC` swaps `eD` and `eC`. -/
@[simp]
theorem supCompletionOrderIso_symm
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) :
    (supCompletionOrderIso eD eC).symm = supCompletionOrderIso eC eD := rfl

/-- Any ordered cone isomorphism `J : ConeOrderIso D C` extending `(eD x : D) ↦ (eC x : C)` on `X`
coincides with `supCompletionOrderIso eD eC`. -/
theorem eq_supCompletionOrderIso
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C))
    {J : ConeOrderIso D C} (hJ : ∀ x : X, J (eD x : D) = (eC x : C)) :
    J = supCompletionOrderIso eD eC := by
  ext u
  have hD_lub : IsLUB ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u}) u :=
    isLUB_riesz_le eD u
  have hC_lub : IsLUB (J '' ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u})) (J u) :=
    (J.isLUB_image).mpr hD_lub
  have himg : J '' ((fun x : X ↦ (eD x : D)) '' {x : X | (eD x : D) ≤ u}) =
      ((fun x : X ↦ (eC x : C)) '' {x : X | (eD x : D) ≤ u}) := by
    ext w
    simp only [mem_image, exists_exists_and_eq_and, hJ]
  rw [himg] at hC_lub
  exact (IsSupCompletion.supC_eq_of_isLUB ((riesz_le_nonempty eD u).image _) hC_lub).symm

/-- Existence and uniqueness of the ordered cone isomorphism `ConeOrderIso D C` between two
sup-completions `D` and `C` of `X` agreeing with the identification of `X` with `InvertiblePart D`
and `InvertiblePart C`. -/
theorem existsUnique_supCompletionOrderIso
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) :
    ∃! J : ConeOrderIso D C, ∀ x : X, J (eD x : D) = (eC x : C) :=
  ⟨supCompletionOrderIso eD eC, supCompletionOrderIso_coe_apply eD eC,
    fun _ hJ ↦ eq_supCompletionOrderIso eD eC hJ⟩

/-- Unpacked existence of an additive, `ℝ≥0`-homogeneous, order-preserving and order-reflecting
bijection `J : D → C` between any two sup-completions `D` and `C` of `X` that agrees with the
embedding of `X`. -/
theorem exists_bijective_supCompletion_iso
    (eD : RieszEquiv X (InvertiblePart D)) (eC : RieszEquiv X (InvertiblePart C)) :
    ∃ J : D → C, Function.Bijective J ∧
      (∀ u v : D, u ≤ v ↔ J u ≤ J v) ∧
      (∀ (α : ℝ≥0) (u : D), J (α • u) = α • J u) ∧
      (∀ u v : D, J (u + v) = J u + J v) ∧
      ∀ x : X, J (eD x : D) = (eC x : C) :=
  ⟨supCompletionOrderIso eD eC,
    EquivLike.bijective (supCompletionOrderIso eD eC),
    fun _ _ ↦ (ConeOrderIso.map_le_iff (supCompletionOrderIso eD eC)).symm,
    ConeOrderIso.map_smul (supCompletionOrderIso eD eC),
    ConeOrderIso.map_add (supCompletionOrderIso eD eC),
    supCompletionOrderIso_coe_apply eD eC⟩

end SupCompletionUniqueness

section SupCompletionRefl

variable {X D : Type*}
  [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]

/-- When both embeddings into `InvertiblePart D` agree, `supCompletionOrderIso eD eD` is the
identity `ConeOrderIso.refl`. -/
@[simp]
theorem supCompletionOrderIso_refl (eD : RieszEquiv X (InvertiblePart D)) :
    supCompletionOrderIso eD eD = ConeOrderIso.refl :=
  (eq_supCompletionOrderIso eD eD fun _ ↦ rfl).symm

end SupCompletionRefl

section SupCompletionTrans

variable {X D C E : Type*}
  [AddCommGroup X] [Lattice X] [Module ℝ X]
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]
  [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
  [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]
  [AddCommMonoid E] [Module ℝ≥0 E] [Lattice E] [OrderTop E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ≥0 E] [IsSupCompletion E]

/-- Composing `supCompletionOrderIso eD eC` with `supCompletionOrderIso eC eE` yields
`supCompletionOrderIso eD eE`. -/
@[simp]
theorem supCompletionOrderIso_trans
    (eD : RieszEquiv X (InvertiblePart D))
    (eC : RieszEquiv X (InvertiblePart C))
    (eE : RieszEquiv X (InvertiblePart E)) :
    (supCompletionOrderIso eD eC).trans (supCompletionOrderIso eC eE) =
      supCompletionOrderIso eD eE :=
  eq_supCompletionOrderIso eD eE fun x ↦ by simp

end SupCompletionTrans

namespace IsSupCompletion

section IntrinsicUniqueness

variable {D C : Type*}
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]
  [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
  [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]

/-- Intrinsic canonical ordered cone isomorphism `ConeOrderIso D C` extending a Riesz equivalence
`e : RieszEquiv (InvertiblePart D) (InvertiblePart C)` between the invertible parts of two
sup-completions `D` and `C`. -/
noncomputable def coneOrderIsoOfRieszEquiv
    (e : RieszEquiv (InvertiblePart D) (InvertiblePart C)) : ConeOrderIso D C :=
  supCompletionOrderIso RieszEquiv.refl e

/-- Definitional unfolding of `IsSupCompletion.coneOrderIsoOfRieszEquiv`. -/
lemma coneOrderIsoOfRieszEquiv_def
    (e : RieszEquiv (InvertiblePart D) (InvertiblePart C)) :
    coneOrderIsoOfRieszEquiv e = supCompletionOrderIso RieszEquiv.refl e := rfl

/-- `coneOrderIsoOfRieszEquiv e` extends `e` on `InvertiblePart D`. -/
@[simp, grind =]
theorem coneOrderIsoOfRieszEquiv_coe_apply
    (e : RieszEquiv (InvertiblePart D) (InvertiblePart C)) (x : InvertiblePart D) :
    coneOrderIsoOfRieszEquiv e (x : D) = (e x : C) :=
  supCompletionOrderIso_coe_apply RieszEquiv.refl e x

/-- Inverting `coneOrderIsoOfRieszEquiv e` corresponds to `e.symm`. -/
@[simp]
theorem coneOrderIsoOfRieszEquiv_symm
    (e : RieszEquiv (InvertiblePart D) (InvertiblePart C)) :
    (coneOrderIsoOfRieszEquiv e).symm = coneOrderIsoOfRieszEquiv e.symm := by
  apply ConeOrderIso.ext
  intro y
  have h : (coneOrderIsoOfRieszEquiv e).symm = supCompletionOrderIso e RieszEquiv.refl :=
    supCompletionOrderIso_symm RieszEquiv.refl e
  have heq : supCompletionOrderIso e RieszEquiv.refl =
      supCompletionOrderIso RieszEquiv.refl e.symm :=
    eq_supCompletionOrderIso RieszEquiv.refl e.symm fun z ↦ by
      have hz : (z : C) = (e (e.symm z) : C) :=
        congrArg InvertiblePart.val (e.apply_symm_apply z).symm
      rw [RieszEquiv.refl_apply, hz, supCompletionOrderIso_coe_apply, RieszEquiv.refl_apply]
  rw [h, heq]
  rfl

/-- Existence and uniqueness of an ordered cone isomorphism `ConeOrderIso D C` extending a given
Riesz equivalence `e : RieszEquiv (InvertiblePart D) (InvertiblePart C)`. -/
theorem existsUnique_coneOrderIsoOfRieszEquiv
    (e : RieszEquiv (InvertiblePart D) (InvertiblePart C)) :
    ∃! J : ConeOrderIso D C, ∀ x : InvertiblePart D, J (x : D) = (e x : C) :=
  existsUnique_supCompletionOrderIso RieszEquiv.refl e

end IntrinsicUniqueness

section IntrinsicRefl

variable {D : Type*}
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]

/-- Extending `RieszEquiv.refl` on `InvertiblePart D` yields `ConeOrderIso.refl` on `D`. -/
@[simp]
theorem coneOrderIsoOfRieszEquiv_refl :
    coneOrderIsoOfRieszEquiv (RieszEquiv.refl (X := InvertiblePart D)) = ConeOrderIso.refl :=
  supCompletionOrderIso_refl RieszEquiv.refl

end IntrinsicRefl

section IntrinsicTrans

variable {D C E : Type*}
  [AddCommMonoid D] [Module ℝ≥0 D] [Lattice D] [OrderTop D]
  [IsOrderedAddMonoid D] [PosSMulMono ℝ≥0 D] [IsSupCompletion D]
  [AddCommMonoid C] [Module ℝ≥0 C] [Lattice C] [OrderTop C]
  [IsOrderedAddMonoid C] [PosSMulMono ℝ≥0 C] [IsSupCompletion C]
  [AddCommMonoid E] [Module ℝ≥0 E] [Lattice E] [OrderTop E]
  [IsOrderedAddMonoid E] [PosSMulMono ℝ≥0 E] [IsSupCompletion E]

/-- Composing `coneOrderIsoOfRieszEquiv` respects composition of `RieszEquiv`s. -/
@[simp]
theorem coneOrderIsoOfRieszEquiv_trans
    (e₁ : RieszEquiv (InvertiblePart D) (InvertiblePart C))
    (e₂ : RieszEquiv (InvertiblePart C) (InvertiblePart E)) :
    (coneOrderIsoOfRieszEquiv e₁).trans (coneOrderIsoOfRieszEquiv e₂) =
      coneOrderIsoOfRieszEquiv (e₁.trans e₂) :=
  eq_supCompletionOrderIso RieszEquiv.refl (e₁.trans e₂) fun x ↦ by simp

end IntrinsicTrans

end IsSupCompletion

end Papers.arxiv_2306_06248
