module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christian Bargetz, Adam Bartoš, Wiesław
   Kubiś, Franz Luggin, "Homogeneous isosceles-free spaces", arXiv:2305.03163,
   https://arxiv.org/abs/2305.03163, DOI: https://doi.org/10.1007/s13398-024-01587-y. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.ProdLp
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Papers.arxiv_2305_03163.Homogeneity

/-!
# $\ell_1$-Products of Homogeneous Spaces and Circle Graph Spaces

This module formalizes the second half of Section 2 of Christian Bargetz, Adam Bartoš, Wiesław
Kubiś, and Franz Luggin, *Homogeneous isosceles-free spaces* (`arXiv:2305.03163`,
`main.tex`, lines 288–347) in Lean under standard Lean axioms.

## Main declarations

- `withLp_one_dist_eq`, `withLpProd_distSet_eq`, `withLpProdEquivHom`,
  `withLpProdEquivHom_injective`, `withLpProd_isQuasiInvariant_slice_fst`, `withLpProdMulEquiv`,
  `withLpProd_isHomogeneousOfDegree_iff`, `withLpProd_isUltrahomogeneous_iff`,
  `withLpProd_isUniquelyHomogeneousOfDegree_iff`, `withLpProd_isUniquelyUltrahomogeneous_iff`:
  automorphism groups and (unique) $n$-homogeneity / ultrahomogeneity of $\ell_1$-products
  `WithLp 1 (X × Y)` under injective distance addition.
- `CycleSpace`, `CycleSpace.dist_eq`, `CycleSpace.rot`, `CycleSpace.refl`,
  `CycleSpace.isAbsolutelyHomogeneous`, `CycleSpace.isUltrahomogeneous`, `CycleSpace.distSet_eq`,
  `CycleSpace.distSet_ncard`: the circle graph space $C_n$.

## Source correspondence

- `\label{thm:homogeneous_product}` (`main.tex` lines 288–330): `withLpProdMulEquiv`,
  `withLpProd_isQuasiInvariant_slice_fst`, `withLpProd_isHomogeneousOfDegree_iff`,
  `withLpProd_isUltrahomogeneous_iff`, `withLpProd_isUniquelyHomogeneousOfDegree_iff`,
  `withLpProd_isUniquelyUltrahomogeneous_iff`.
- `\label{circle-graph}` (`main.tex` lines 332–347): `CycleSpace`, `CycleSpace.dist_eq`,
  `CycleSpace.rot`, `CycleSpace.refl`, `CycleSpace.isAbsolutelyHomogeneous`,
  `CycleSpace.isUltrahomogeneous`, `CycleSpace.distSet_eq`, `CycleSpace.distSet_ncard`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_03163

/-! ### $\ell_1$-products of metric spaces -/

private lemma withLpProd_ext {X Y : Type*} {p q : WithLp 1 (X × Y)}
    (h₁ : p.fst = q.fst) (h₂ : p.snd = q.snd) : p = q :=
  WithLp.ofLp_injective 1 (Prod.ext h₁ h₂)

private noncomputable def withLpProdProjFstWitness {X Y : Type*} {A : Set (WithLp 1 (X × Y))}
    (x : (WithLp.fst '' A : Set X)) : A := ⟨x.2.choose, x.2.choose_spec.1⟩

private lemma withLpProdProjFstWitness_fst {X Y : Type*} {A : Set (WithLp 1 (X × Y))}
    (x : (WithLp.fst '' A : Set X)) : (withLpProdProjFstWitness x).1.fst = x.1 :=
  x.2.choose_spec.2

/-- Explicit sum-of-distances formula on `WithLp 1 (X × Y)`. -/
@[simp, grind =]
theorem withLp_one_dist_eq {X Y : Type*} [Dist X] [Dist Y] (p q : WithLp 1 (X × Y)) :
    dist p q = dist p.fst q.fst + dist p.snd q.snd := by
  rw [WithLp.prod_dist_eq_add (by simp)]
  simp

/-- The distance set of `WithLp 1 (X × Y)` is $\mathrm{Dist}(X) + \mathrm{Dist}(Y)$. -/
theorem withLpProd_distSet_eq (X Y : Type*) [MetricSpace X] [MetricSpace Y] :
    distSet (WithLp 1 (X × Y)) = Set.image2 (· + ·) (distSet X) (distSet Y) := by
  ext r; simp only [mem_distSet, Set.mem_image2, withLp_one_dist_eq]
  exact ⟨fun ⟨p, q, h⟩ ↦
      ⟨dist p.fst q.fst, ⟨p.fst, q.fst, rfl⟩, dist p.snd q.snd, ⟨p.snd, q.snd, rfl⟩, h⟩,
    fun ⟨_, ⟨x₁, x₂, rfl⟩, _, ⟨y₁, y₂, rfl⟩, h⟩ ↦
      ⟨.toLp 1 (x₁, y₁), .toLp 1 (x₂, y₂), h⟩⟩

section WithLpProdMetric
variable {X Y : Type*} [MetricSpace X] [MetricSpace Y]

/-- Product group homomorphism $\mathrm{Aut}(X) \times \mathrm{Aut}(Y) \to
\mathrm{Aut}(X \times_1 Y)$ acting coordinatewise by $(f, g) \mapsto f \times g$. -/
noncomputable def withLpProdEquivHom :
    ((X ≃ᵢ X) × (Y ≃ᵢ Y)) →* (WithLp 1 (X × Y) ≃ᵢ WithLp 1 (X × Y)) where
  toFun fg := IsometryEquiv.withLpProdCongr 1 fg.1 fg.2
  map_one' := IsometryEquiv.ext fun _ ↦ WithLp.ofLp_injective 1 (Prod.ext rfl rfl)
  map_mul' _ _ := IsometryEquiv.ext fun _ ↦ WithLp.ofLp_injective 1 (Prod.ext rfl rfl)

@[simp, grind =]
theorem withLpProdEquivHom_apply (fg : (X ≃ᵢ X) × (Y ≃ᵢ Y)) (p : WithLp 1 (X × Y)) :
    withLpProdEquivHom fg p = .toLp 1 (fg.1 p.fst, fg.2 p.snd) := rfl

/-- When both factors are nonempty, `withLpProdEquivHom` is injective. -/
theorem withLpProdEquivHom_injective [Nonempty X] [Nonempty Y] :
    Function.Injective (withLpProdEquivHom (X := X) (Y := Y)) := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›; intro fg₁ fg₂ h
  refine Prod.ext (IsometryEquiv.ext fun x ↦ ?_) (IsometryEquiv.ext fun y ↦ ?_)
  · simpa using congrArg WithLp.fst (DFunLike.congr_fun h (.toLp 1 (x, y₀)))
  · simpa using congrArg WithLp.snd (DFunLike.congr_fun h (.toLp 1 (x₀, y)))

private lemma withLpProd_dist_components_eq
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    {x₁ x₂ x₁' x₂' : X} {y₁ y₂ y₁' y₂' : Y}
    (h : dist x₁ x₂ + dist y₁ y₂ = dist x₁' x₂' + dist y₁' y₂') :
    dist x₁ x₂ = dist x₁' x₂' ∧ dist y₁ y₂ = dist y₁' y₂' := by
  have hp :=
    h_inj (a₁ := (⟨dist x₁ x₂, dist_mem_distSet x₁ x₂⟩, ⟨dist y₁ y₂, dist_mem_distSet y₁ y₂⟩))
      (a₂ := (⟨dist x₁' x₂', dist_mem_distSet x₁' x₂'⟩, ⟨dist y₁' y₂', dist_mem_distSet y₁' y₂'⟩))
      h
  exact ⟨congrArg (fun q : distSet X × distSet Y ↦ (q.1 : ℝ)) hp,
    congrArg (fun q : distSet X × distSet Y ↦ (q.2 : ℝ)) hp⟩

private lemma withLpProd_inj_symm
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) :
    Function.Injective (fun p : distSet Y × distSet X ↦ (p.1 : ℝ) + (p.2 : ℝ)) := fun p₁ p₂ h ↦ by
  have hp := h_inj (a₁ := (p₁.2, p₁.1)) (a₂ := (p₂.2, p₂.1)) (by simpa only [add_comm] using h)
  exact Prod.ext (congrArg Prod.snd hp) (congrArg Prod.fst hp)

/-- If addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$ is injective, then every horizontal
slice $X \times \{y\}$ is quasi-invariant in `WithLp 1 (X × Y)`. -/
theorem withLpProd_isQuasiInvariant_slice_fst
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) (y : Y) :
    IsQuasiInvariant {p : WithLp 1 (X × Y) | p.snd = y} := by
  intro F ⟨q, ⟨p₀, hp₀, hFp₀⟩, hq⟩; subst hFp₀
  change p₀.snd = y at hp₀; change (F p₀).snd = y at hq; apply Set.Subset.antisymm
  · rintro _ ⟨p, hp, rfl⟩; change p.snd = y at hp
    have hd : dist (F p).fst (F p₀).fst + dist (F p).snd (F p₀).snd =
        dist p.fst p₀.fst + dist y y := by
      simpa only [withLp_one_dist_eq, hp, hp₀] using F.dist_eq p p₀
    have hsnd := (withLpProd_dist_components_eq h_inj hd).2
    rw [dist_self, dist_eq_zero] at hsnd; exact hsnd.trans hq
  · intro r hr; change r.snd = y at hr; refine ⟨F.symm r, ?_, F.apply_symm_apply r⟩
    have hFr := (F.dist_eq (F.symm r) p₀).symm; rw [F.apply_symm_apply] at hFr
    have hd : dist (F.symm r).fst p₀.fst + dist (F.symm r).snd p₀.snd =
        dist r.fst (F p₀).fst + dist y y := by
      simpa only [withLp_one_dist_eq, hr, hq] using hFr
    have hsnd := (withLpProd_dist_components_eq h_inj hd).2
    rw [dist_self, dist_eq_zero] at hsnd; exact hsnd.trans hp₀

private noncomputable def withLpProdSliceFstIsometryEquiv (y : Y) :
    {p : WithLp 1 (X × Y) | p.snd = y} ≃ᵢ X where
  toFun p := p.1.fst
  invFun x := ⟨.toLp 1 (x, y), rfl⟩
  left_inv p := Subtype.ext (withLpProd_ext rfl p.2.symm)
  right_inv _ := rfl
  isometry_toFun := Isometry.of_dist_eq fun p q ↦ by
    change dist p.1.fst q.1.fst = dist p.1 q.1
    rw [withLp_one_dist_eq, p.2, q.2, dist_self, add_zero]

private noncomputable def withLpProdFstFactor
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    (y₀ : Y) (F : WithLp 1 (X × Y) ≃ᵢ WithLp 1 (X × Y)) : X ≃ᵢ X where
  toFun x := (F (.toLp 1 (x, y₀))).fst
  invFun x := (F.symm (.toLp 1 (x, y₀))).fst
  left_inv x := by
    have hf := F.symm.dist_eq (.toLp 1 ((F (.toLp 1 (x, y₀))).fst, y₀)) (F (.toLp 1 (x, y₀)))
    simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hf
    have hd := (withLpProd_dist_components_eq h_inj hf).1
    rwa [F.symm_apply_apply, WithLp.toLp_fst, dist_self, dist_eq_zero] at hd
  right_inv x := by
    have hf := F.dist_eq (.toLp 1 ((F.symm (.toLp 1 (x, y₀))).fst, y₀)) (F.symm (.toLp 1 (x, y₀)))
    simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hf
    have hd := (withLpProd_dist_components_eq h_inj hf).1
    rwa [F.apply_symm_apply, WithLp.toLp_fst, dist_self, dist_eq_zero] at hd
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    have hf := F.dist_eq (.toLp 1 (x₁, y₀)) (.toLp 1 (x₂, y₀))
    simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hf
    exact (withLpProd_dist_components_eq h_inj hf).1

/-- Group isomorphism $\mathrm{Aut}(X) \times \mathrm{Aut}(Y) \simeq^* \mathrm{Aut}(X \times_1 Y)$
on `WithLp 1 (X × Y)` when addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$ is injective. -/
noncomputable def withLpProdMulEquiv [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) :
    ((X ≃ᵢ X) × (Y ≃ᵢ Y)) ≃* (WithLp 1 (X × Y) ≃ᵢ WithLp 1 (X × Y)) :=
  MulEquiv.ofBijective withLpProdEquivHom ⟨withLpProdEquivHom_injective, fun F ↦ by
    obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
    let c : WithLp 1 (X × Y) ≃ᵢ WithLp 1 (Y × X) := IsometryEquiv.withLpProdComm 1 X Y
    refine ⟨(withLpProdFstFactor h_inj y₀ F,
        withLpProdFstFactor (withLpProd_inj_symm h_inj) x₀ (c.symm.trans (F.trans c))),
      IsometryEquiv.ext fun p ↦ withLpProd_ext ?_ ?_⟩
    · have hf := F.dist_eq p (.toLp 1 (p.fst, y₀))
      simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hf
      exact (dist_eq_zero.mp ((withLpProd_dist_components_eq h_inj hf).1.trans
        (dist_self p.fst))).symm
    · have hf := F.dist_eq p (.toLp 1 (x₀, p.snd))
      simp only [withLp_one_dist_eq, WithLp.toLp_fst, WithLp.toLp_snd] at hf
      exact (dist_eq_zero.mp ((withLpProd_dist_components_eq h_inj hf).2.trans
        (dist_self p.snd))).symm⟩

@[simp, grind =]
theorem withLpProdMulEquiv_apply [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    (fg : (X ≃ᵢ X) × (Y ≃ᵢ Y)) :
    withLpProdMulEquiv h_inj fg = withLpProdEquivHom fg := rfl

private noncomputable def withLpProdProjFstPartialIsometryEquiv
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    {A B : Set (WithLp 1 (X × Y))} (φ : A ≃ᵢ B) :
    (WithLp.fst '' A : Set X) ≃ᵢ (WithLp.fst '' B : Set X) where
  toFun x := let p := withLpProdProjFstWitness x; ⟨(φ p).1.fst, (φ p).1, (φ p).2, rfl⟩
  invFun x :=
    let q := withLpProdProjFstWitness x; ⟨(φ.symm q).1.fst, (φ.symm q).1, (φ.symm q).2, rfl⟩
  left_inv x := Subtype.ext <| by
    let p := withLpProdProjFstWitness x
    let y : (WithLp.fst '' B : Set X) := ⟨(φ p).1.fst, (φ p).1, (φ p).2, rfl⟩
    have hf : dist (φ.symm (withLpProdProjFstWitness y)).1 (φ.symm (φ p)).1 =
        dist (withLpProdProjFstWitness y).1 (φ p).1 := φ.symm.dist_eq _ _
    simp only [withLp_one_dist_eq] at hf
    have hd := (withLpProd_dist_components_eq h_inj hf).1
    rw [φ.symm_apply_apply, withLpProdProjFstWitness_fst y, dist_self, dist_eq_zero] at hd
    exact hd.trans (withLpProdProjFstWitness_fst x)
  right_inv x := Subtype.ext <| by
    let q := withLpProdProjFstWitness x
    let y : (WithLp.fst '' A : Set X) := ⟨(φ.symm q).1.fst, (φ.symm q).1, (φ.symm q).2, rfl⟩
    have hf : dist (φ (withLpProdProjFstWitness y)).1 (φ (φ.symm q)).1 =
        dist (withLpProdProjFstWitness y).1 (φ.symm q).1 := φ.dist_eq _ _
    simp only [withLp_one_dist_eq] at hf
    have hd := (withLpProd_dist_components_eq h_inj hf).1
    rw [φ.apply_symm_apply, withLpProdProjFstWitness_fst y, dist_self, dist_eq_zero] at hd
    exact hd.trans (withLpProdProjFstWitness_fst x)
  isometry_toFun := Isometry.of_dist_eq fun x₁ x₂ ↦ by
    change dist (φ (withLpProdProjFstWitness x₁)).1.fst
      (φ (withLpProdProjFstWitness x₂)).1.fst = dist x₁.1 x₂.1
    have hf : dist (φ (withLpProdProjFstWitness x₁)).1 (φ (withLpProdProjFstWitness x₂)).1 =
        dist (withLpProdProjFstWitness x₁).1 (withLpProdProjFstWitness x₂).1 := φ.dist_eq _ _
    simp only [withLp_one_dist_eq] at hf
    rw [(withLpProd_dist_components_eq h_inj hf).1,
      withLpProdProjFstWitness_fst, withLpProdProjFstWitness_fst]

private lemma withLpProdProjFstPartialIsometryEquiv_spec
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    {A B : Set (WithLp 1 (X × Y))} (φ : A ≃ᵢ B) (a : A) :
    ((withLpProdProjFstPartialIsometryEquiv h_inj φ ⟨a.1.fst, a.1, a.2, rfl⟩ :
      (WithLp.fst '' B : Set X)) : X) = (φ a).1.fst := by
  let x : (WithLp.fst '' A : Set X) := ⟨a.1.fst, a.1, a.2, rfl⟩
  have hf : dist (φ (withLpProdProjFstWitness x)).1 (φ a).1 =
      dist (withLpProdProjFstWitness x).1 a.1 := φ.dist_eq _ _
  simp only [withLp_one_dist_eq] at hf
  have hd := (withLpProd_dist_components_eq h_inj hf).1
  rwa [withLpProdProjFstWitness_fst x, dist_self, dist_eq_zero] at hd

/-- For nonempty $X, Y$ with injective addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$,
`WithLp 1 (X × Y)` is $n$-homogeneous iff $X$ and $Y$ are $n$-homogeneous. -/
theorem withLpProd_isHomogeneousOfDegree_iff [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) {n : ℕ} :
    IsHomogeneousOfDegree (WithLp 1 (X × Y)) n ↔
      IsHomogeneousOfDegree X n ∧ IsHomogeneousOfDegree Y n := by
  obtain ⟨x₀⟩ := ‹Nonempty X›; obtain ⟨y₀⟩ := ‹Nonempty Y›
  let c : WithLp 1 (X × Y) ≃ᵢ WithLp 1 (Y × X) := IsometryEquiv.withLpProdComm 1 X Y
  constructor
  · intro hXY
    have hYX := (isHomogeneousOfDegree_congr c).mp hXY
    exact ⟨(isHomogeneousOfDegree_congr (withLpProdSliceFstIsometryEquiv y₀)).mp
        ((withLpProd_isQuasiInvariant_slice_fst h_inj y₀).isHomogeneousOfDegree hXY),
      (isHomogeneousOfDegree_congr (withLpProdSliceFstIsometryEquiv x₀)).mp
        ((withLpProd_isQuasiInvariant_slice_fst
          (withLpProd_inj_symm h_inj) x₀).isHomogeneousOfDegree hYX)⟩
  · rintro ⟨hX, hY⟩ A B φ hfin hcard
    rcases A.eq_empty_or_nonempty with rfl | _
    · exact ⟨withLpProdEquivHom (.refl X, .refl Y), fun ⟨_, ha⟩ ↦ ha.elim⟩
    · let φ' := (subtypeImageIsometryEquiv c A).symm.trans (φ.trans (subtypeImageIsometryEquiv c B))
      have hcfin : (c '' A).Finite := hfin.image _
      have hccard : (c '' A).ncard ≤ n := by rwa [Set.ncard_image_of_injective A c.injective]
      obtain ⟨FX, hFX⟩ := hX _ _ (withLpProdProjFstPartialIsometryEquiv h_inj φ)
        (hfin.image _) ((Set.ncard_image_le hfin).trans hcard)
      obtain ⟨FY, hFY⟩ := hY _ _
        (withLpProdProjFstPartialIsometryEquiv (withLpProd_inj_symm h_inj) φ')
        (hcfin.image _) ((Set.ncard_image_le hcfin).trans hccard)
      refine ⟨withLpProdEquivHom (FX, FY), fun a ↦ withLpProd_ext ?_ ?_⟩
      · exact (hFX ⟨a.1.fst, a.1, a.2, rfl⟩).trans
          (withLpProdProjFstPartialIsometryEquiv_spec h_inj φ a)
      · let ca : (c '' A : Set (WithLp 1 (Y × X))) := ⟨c a.1, a.1, a.2, rfl⟩
        have hφ' : (φ' ca).1.fst = (φ a).1.snd := by
          change (c (φ ((subtypeImageIsometryEquiv c A).symm ca)).1).fst = (φ a).1.snd
          rw [show (subtypeImageIsometryEquiv c A).symm ca = a from Subtype.ext rfl]; rfl
        exact (hFY ⟨ca.1.fst, ca.1, ca.2, rfl⟩).trans
          ((withLpProdProjFstPartialIsometryEquiv_spec (withLpProd_inj_symm h_inj) φ' ca).trans hφ')

/-- For nonempty $X, Y$ with injective addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$,
`WithLp 1 (X × Y)` is ultrahomogeneous iff $X$ and $Y$ are ultrahomogeneous. -/
theorem withLpProd_isUltrahomogeneous_iff [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) :
    IsUltrahomogeneous (WithLp 1 (X × Y)) ↔ IsUltrahomogeneous X ∧ IsUltrahomogeneous Y := by
  simp only [isUltrahomogeneous_def, ← forall_and]
  exact forall₂_congr fun _ _ ↦ withLpProd_isHomogeneousOfDegree_iff h_inj

private lemma withLpProd_isUniquelyHomogeneousOfDegree_one_fst [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    (hXY : IsUniquelyHomogeneousOfDegree (WithLp 1 (X × Y)) 1) :
    IsUniquelyHomogeneousOfDegree X 1 := by
  obtain ⟨y₀⟩ := ‹Nonempty Y›; rw [isUniquelyHomogeneousOfDegree_one_iff] at hXY ⊢; intro x₁ x₂
  obtain ⟨F, hF, huniq⟩ := hXY (.toLp 1 (x₁, y₀)) (.toLp 1 (x₂, y₀))
  obtain ⟨⟨FX, FY⟩, rfl⟩ := (withLpProdMulEquiv h_inj).surjective F
  rw [withLpProdMulEquiv_apply] at hF huniq
  refine ⟨FX, congrArg WithLp.fst hF, fun GX hGX ↦ ?_⟩
  have hG : withLpProdEquivHom (GX, FY) (.toLp 1 (x₁, y₀)) = .toLp 1 (x₂, y₀) :=
    withLpProd_ext hGX (by simpa using congrArg WithLp.snd hF)
  exact congrArg Prod.fst (withLpProdEquivHom_injective ((huniq _ hG).trans (huniq _ hF).symm))

/-- For nonempty $X, Y$ with injective addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$ and
$n > 0$, `WithLp 1 (X × Y)` is uniquely $n$-homogeneous iff $X$ and $Y$ are uniquely
$n$-homogeneous. -/
theorem withLpProd_isUniquelyHomogeneousOfDegree_iff [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ)))
    {n : ℕ} (hn : 0 < n) :
    IsUniquelyHomogeneousOfDegree (WithLp 1 (X × Y)) n ↔
      IsUniquelyHomogeneousOfDegree X n ∧ IsUniquelyHomogeneousOfDegree Y n := by
  rw [Papers.arxiv_2305_03163.isUniquelyHomogeneousOfDegree_iff hn,
    Papers.arxiv_2305_03163.isUniquelyHomogeneousOfDegree_iff hn,
    Papers.arxiv_2305_03163.isUniquelyHomogeneousOfDegree_iff hn,
    withLpProd_isHomogeneousOfDegree_iff h_inj]
  have h1 : IsUniquelyHomogeneousOfDegree (WithLp 1 (X × Y)) 1 ↔
      IsUniquelyHomogeneousOfDegree X 1 ∧ IsUniquelyHomogeneousOfDegree Y 1 := by
    refine ⟨fun hXY ↦ ⟨withLpProd_isUniquelyHomogeneousOfDegree_one_fst h_inj hXY,
        withLpProd_isUniquelyHomogeneousOfDegree_one_fst (withLpProd_inj_symm h_inj)
          ((isUniquelyHomogeneousOfDegree_congr
            (IsometryEquiv.withLpProdComm 1 X Y)).mp hXY)⟩, ?_⟩
    rw [isUniquelyHomogeneousOfDegree_one_iff, isUniquelyHomogeneousOfDegree_one_iff,
      isUniquelyHomogeneousOfDegree_one_iff]
    rintro ⟨hX, hY⟩ p₁ p₂
    obtain ⟨FX, hFX, huniqX⟩ := hX p₁.fst p₂.fst
    obtain ⟨FY, hFY, huniqY⟩ := hY p₁.snd p₂.snd
    refine ⟨withLpProdEquivHom (FX, FY), withLpProd_ext hFX hFY, fun G hG ↦ ?_⟩
    obtain ⟨⟨GX, GY⟩, rfl⟩ := (withLpProdMulEquiv h_inj).surjective G
    simp [huniqX GX (congrArg WithLp.fst hG), huniqY GY (congrArg WithLp.snd hG)]
  rw [h1]; tauto

/-- For nonempty $X, Y$ with injective addition on $\mathrm{Dist}(X) \times \mathrm{Dist}(Y)$,
`WithLp 1 (X × Y)` is uniquely ultrahomogeneous iff $X$ and $Y$ are uniquely ultrahomogeneous. -/
theorem withLpProd_isUniquelyUltrahomogeneous_iff [Nonempty X] [Nonempty Y]
    (h_inj : Function.Injective (fun p : distSet X × distSet Y ↦ (p.1 : ℝ) + (p.2 : ℝ))) :
    IsUniquelyUltrahomogeneous (WithLp 1 (X × Y)) ↔
      IsUniquelyUltrahomogeneous X ∧ IsUniquelyUltrahomogeneous Y := by
  simp only [isUniquelyUltrahomogeneous_def, ← forall_and]
  exact forall₂_congr fun _ hn ↦ withLpProd_isUniquelyHomogeneousOfDegree_iff h_inj hn

end WithLpProdMetric

/-! ### Circle graph metric space $C_n$ -/

/-- The $n$-point circle graph space $C_n$ over `Fin n`, endowed for $n \ge 1$ with the shortest
walk distance on `SimpleGraph.cycleGraph n`. -/
@[ext]
structure CycleSpace (n : ℕ) where
  /-- Underlying vertex in `Fin n`. -/
  val : Fin n
  deriving DecidableEq

/-- Canonical equivalence between `CycleSpace n` and `Fin n`. -/
def CycleSpace.equivFin (n : ℕ) : CycleSpace n ≃ Fin n :=
  ⟨CycleSpace.val, CycleSpace.mk, fun _ ↦ rfl, fun _ ↦ rfl⟩

/-- Finite-type instance on `CycleSpace n`. -/
instance (n : ℕ) : Fintype (CycleSpace n) := Fintype.ofEquiv (Fin n) (CycleSpace.equivFin n).symm

@[simp, grind =]
theorem card_cycleSpace (n : ℕ) : Fintype.card (CycleSpace n) = n := by
  rw [Fintype.ofEquiv_card, Fintype.card_fin]

/-- Nonemptiness of `CycleSpace n` for positive $n$. -/
instance (n : ℕ) [NeZero n] : Nonempty (CycleSpace n) := ⟨⟨0⟩⟩

/-- Shortest-path graph metric on `CycleSpace n` induced by `SimpleGraph.cycleGraph n`. -/
noncomputable instance (n : ℕ) [NeZero n] : MetricSpace (CycleSpace n) where
  dist u v := ((SimpleGraph.cycleGraph n).dist u.val v.val : ℝ)
  dist_self u := by simp
  dist_comm u v := by exact_mod_cast SimpleGraph.dist_comm
  dist_triangle u v w := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact_mod_cast SimpleGraph.connected_cycleGraph_add_one.dist_triangle
  eq_of_dist_eq_zero {u v} h := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
    exact CycleSpace.ext
      (SimpleGraph.connected_cycleGraph_add_one.dist_eq_zero_iff.mp (Nat.cast_eq_zero.mp h))

/-- Definitional relation between distance on `CycleSpace n` and graph distance. -/
theorem CycleSpace.dist_def {n : ℕ} [NeZero n] (u v : CycleSpace n) :
    dist u v = ((SimpleGraph.cycleGraph n).dist u.val v.val : ℝ) := rfl

private lemma cycleGraph_dist_add_ofNat_le {m : ℕ} (u : Fin (m + 2)) (k : ℕ) :
    (SimpleGraph.cycleGraph (m + 2)).dist u (u + Fin.ofNat (m + 2) k) ≤ k := by
  induction k with
  | zero => rw [show u + Fin.ofNat (m + 2) 0 = u from add_zero u, SimpleGraph.dist_self]
  | succ k ih =>
    have hstep : u + Fin.ofNat (m + 2) (k + 1) = u + Fin.ofNat (m + 2) k + 1 := by
      ext; simp [Fin.add_def, Nat.add_assoc]
    have hd1 : (SimpleGraph.cycleGraph (m + 2)).dist
        (u + Fin.ofNat (m + 2) k) (u + Fin.ofNat (m + 2) k + 1) = 1 :=
      SimpleGraph.dist_eq_one_iff_adj.mpr
        (SimpleGraph.cycleGraph_adj.mpr (Or.inr (add_sub_cancel_left _ 1)))
    have htri : (SimpleGraph.cycleGraph (m + 2)).dist u (u + Fin.ofNat (m + 2) k + 1) ≤
        (SimpleGraph.cycleGraph (m + 2)).dist u (u + Fin.ofNat (m + 2) k) +
          (SimpleGraph.cycleGraph (m + 2)).dist
            (u + Fin.ofNat (m + 2) k) (u + Fin.ofNat (m + 2) k + 1) :=
      SimpleGraph.connected_cycleGraph_add_one.dist_triangle
    rw [hstep]; omega

private lemma cycleGraph_dist_eq_min {n : ℕ} [NeZero n] (u v : Fin n) :
    (SimpleGraph.cycleGraph n).dist u v =
      min (Int.natAbs ((u : ℤ) - v)) (n - Int.natAbs ((u : ℤ) - v)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (NeZero.ne n)
  cases m with
  | zero => rw [Subsingleton.elim u 0, Subsingleton.elim v 0]; simp
  | succ m =>
    let G := SimpleGraph.cycleGraph (m + 2)
    let f : Fin (m + 2) → Fin (m + 2) → ℕ := fun x y ↦
      min (Int.natAbs ((x : ℤ) - y)) (m + 2 - Int.natAbs ((x : ℤ) - y))
    change G.dist u v = f u v; apply le_antisymm
    · have hle_of_le : ∀ x y : Fin (m + 2), x.val ≤ y.val → G.dist x y ≤ f x y := by
        intro x y hxy; set a : ℕ := y.val - x.val
        have ha_eq : Int.natAbs ((x : ℤ) - y) = a := by omega
        have hxy_add : x + Fin.ofNat (m + 2) a = y := by
          ext; simp only [Fin.add_def, Fin.val_ofNat, Nat.add_mod_mod]
          rw [show x.val + a = y.val by omega, Nat.mod_eq_of_lt y.isLt]
        have hyx_add : y + Fin.ofNat (m + 2) (m + 2 - a) = x := by
          ext; simp only [Fin.add_def, Fin.val_ofNat, Nat.add_mod_mod]
          rw [show y.val + (m + 2 - a) = x.val + (m + 2) by omega, Nat.add_mod_right,
            Nat.mod_eq_of_lt x.isLt]
        have h₁ : G.dist x y ≤ a := hxy_add ▸ cycleGraph_dist_add_ofNat_le x a
        have h₂ : G.dist x y ≤ m + 2 - a := by
          rw [SimpleGraph.dist_comm, ← hyx_add]; exact cycleGraph_dist_add_ofNat_le y (m + 2 - a)
        dsimp only [f]; rw [ha_eq]; exact le_min h₁ h₂
      rcases le_total u.val v.val with huv | hvu
      · exact hle_of_le u v huv
      · rw [SimpleGraph.dist_comm, show f u v = f v u by dsimp only [f]; omega]
        exact hle_of_le v u hvu
    · have hf_adj : ∀ {x y : Fin (m + 2)}, G.Adj x y → f x y ≤ 1 := by
        intro x y hadj
        have hsub : ∀ a b : Fin (m + 2), a - b = 1 → f a b ≤ 1 := fun a b hab ↦ by
          have hab' : a = 1 + b := sub_eq_iff_eq_add.mp hab; subst hab'; dsimp only [f]; fin_omega
        rcases SimpleGraph.cycleGraph_adj.mp hadj with hxy | hyx
        · exact hsub x y hxy
        · rw [show f x y = f y x by dsimp only [f]; omega]; exact hsub y x hyx
      have hf_walk : ∀ {x y : Fin (m + 2)} (p : G.Walk x y), f x y ≤ p.length := by
        intro x y p; induction p with
        | nil => dsimp only [f]; simp
        | @cons a b c hadj _ ih =>
          simp only [SimpleGraph.Walk.length_cons]
          have h1 := hf_adj hadj; have h2 : f a c ≤ f a b + f b c := by dsimp only [f]; omega
          omega
      obtain ⟨p, hp⟩ := SimpleGraph.connected_cycleGraph_add_one.exists_walk_length_eq_dist u v
      exact hp ▸ hf_walk p

section CycleSpaceNeZero
variable {n : ℕ} [NeZero n]

/-- Closed-form distance formula on `CycleSpace n`: $d(u, v) = \min(|u - v|, n - |u - v|)$.
-/
theorem CycleSpace.dist_eq (u v : CycleSpace n) :
    dist u v =
      (min (Int.natAbs ((u.val : ℤ) - v.val)) (n - Int.natAbs ((u.val : ℤ) - v.val)) : ℕ) := by
  rw [CycleSpace.dist_def]; exact_mod_cast cycleGraph_dist_eq_min u.val v.val

private def cycleGraphRotIso (k : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun i := i + k
  invFun i := i - k
  left_inv i := add_sub_cancel_right i k
  right_inv i := sub_add_cancel i k
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj']
    rw [add_sub_add_right_eq_sub, add_sub_add_right_eq_sub]

private def cycleGraphReflIso (k : Fin n) :
    SimpleGraph.cycleGraph n ≃g SimpleGraph.cycleGraph n where
  toFun i := k - i
  invFun i := k - i
  left_inv i := sub_sub_cancel k i
  right_inv i := sub_sub_cancel k i
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, SimpleGraph.cycleGraph_adj']
    rw [sub_sub_sub_cancel_left, sub_sub_sub_cancel_left, or_comm]

/-- Rotation isometry $i \mapsto i + k \pmod n$ on `CycleSpace n`. -/
noncomputable def CycleSpace.rot (k : Fin n) : CycleSpace n ≃ᵢ CycleSpace n where
  toFun i := ⟨i.val + k⟩
  invFun i := ⟨i.val - k⟩
  left_inv i := CycleSpace.ext (add_sub_cancel_right i.val k)
  right_inv i := CycleSpace.ext (sub_add_cancel i.val k)
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [CycleSpace.dist_def, CycleSpace.dist_def]
    exact_mod_cast (cycleGraphRotIso k).dist_eq u.val v.val

@[simp, grind =]
theorem CycleSpace.rot_apply (k : Fin n) (i : CycleSpace n) : CycleSpace.rot k i = ⟨i.val + k⟩ :=
  rfl

@[simp, grind =]
theorem CycleSpace.rot_symm_apply (k : Fin n) (i : CycleSpace n) :
    (CycleSpace.rot k).symm i = ⟨i.val - k⟩ := rfl

/-- Reflection isometry $i \mapsto k - i \pmod n$ on `CycleSpace n`. -/
noncomputable def CycleSpace.refl (k : Fin n) : CycleSpace n ≃ᵢ CycleSpace n where
  toFun i := ⟨k - i.val⟩
  invFun i := ⟨k - i.val⟩
  left_inv i := CycleSpace.ext (sub_sub_cancel k i.val)
  right_inv i := CycleSpace.ext (sub_sub_cancel k i.val)
  isometry_toFun := Isometry.of_dist_eq fun u v ↦ by
    rw [CycleSpace.dist_def, CycleSpace.dist_def]
    exact_mod_cast (cycleGraphReflIso k).dist_eq u.val v.val

@[simp, grind =]
theorem CycleSpace.refl_apply (k : Fin n) (i : CycleSpace n) : CycleSpace.refl k i = ⟨k - i.val⟩ :=
  rfl

@[simp, grind =]
theorem CycleSpace.refl_symm (k : Fin n) : (CycleSpace.refl k).symm = CycleSpace.refl k := rfl

private lemma CycleSpace.val_refl_zero (x : CycleSpace n) :
    (CycleSpace.refl 0 x).val.val = if x.val.val = 0 then 0 else n - x.val.val := by
  change (0 - x.val).val = _; rw [Fin.sub_def, Fin.val_zero, add_zero]
  by_cases hx : x.val.val = 0; · simp [hx]
  have hlt : n - x.val.val < n := by have hxlt := x.val.isLt; omega
  simp [hx, Nat.mod_eq_of_lt hlt]

private lemma CycleSpace.eq_or_eq_refl_zero_of_dist_zero_eq {w z : CycleSpace n}
    (h : dist (⟨0⟩ : CycleSpace n) w = dist (⟨0⟩ : CycleSpace n) z) :
    w = z ∨ w = CycleSpace.refl 0 z := by
  rw [CycleSpace.dist_eq, CycleSpace.dist_eq] at h
  have hnat := Nat.cast_injective h
  have h0 : (((0 : Fin n) : ℕ) : ℤ) = 0 := rfl
  have hw_lt := w.val.isLt; have hz_lt := z.val.isLt
  have hw_or : w.val.val = z.val.val ∨ (z.val.val ≠ 0 ∧ w.val.val = n - z.val.val) := by
    rw [h0] at hnat; omega
  rcases hw_or with hwz | ⟨hz0, hwz⟩
  · exact Or.inl (CycleSpace.ext (Fin.ext hwz))
  · refine Or.inr (CycleSpace.ext (Fin.ext ?_))
    have hrefl := CycleSpace.val_refl_zero z; simp only [hz0, ↓reduceIte] at hrefl; omega

private lemma CycleSpace.dist_refl_zero_ne_of_ne {x y : CycleSpace n}
    (hx : x ≠ CycleSpace.refl 0 x) (hy : y ≠ CycleSpace.refl 0 y) :
    dist (CycleSpace.refl 0 x) y ≠ dist x y := by
  intro hd; rw [CycleSpace.dist_eq, CycleSpace.dist_eq] at hd
  have hnat := Nat.cast_injective hd
  have hx_val := CycleSpace.val_refl_zero x; have hy_val := CycleSpace.val_refl_zero y
  rcases Nat.eq_zero_or_pos x.val.val with hx0 | hx0
  · simp only [hx0, ↓reduceIte] at hx_val
    exact hx (CycleSpace.ext (Fin.ext (hx0.trans hx_val.symm)))
  · rcases Nat.eq_zero_or_pos y.val.val with hy0 | hy0
    · simp only [hy0, ↓reduceIte] at hy_val
      exact hy (CycleSpace.ext (Fin.ext (hy0.trans hy_val.symm)))
    · simp only [hx0.ne', ↓reduceIte] at hx_val; simp only [hy0.ne', ↓reduceIte] at hy_val
      have hx_mid : x.val.val ≠ n - x.val.val := fun h ↦
        hx (CycleSpace.ext (Fin.ext (h.trans hx_val.symm)))
      have hy_mid : y.val.val ≠ n - y.val.val := fun h ↦
        hy (CycleSpace.ext (Fin.ext (h.trans hy_val.symm)))
      have hx_lt := x.val.isLt; have hy_lt := y.val.isLt
      rw [hx_val] at hnat; omega

end CycleSpaceNeZero

/-- Every circle graph space `CycleSpace n` ($n \ge 1$) is absolutely homogeneous. -/
theorem CycleSpace.isAbsolutelyHomogeneous (n : ℕ) [NeZero n] :
    IsAbsolutelyHomogeneous (CycleSpace n) := by
  classical
  intro A B f; rcases A.eq_empty_or_nonempty with rfl | ⟨x₀, hx₀⟩
  · exact ⟨IsometryEquiv.refl (CycleSpace n), fun ⟨_, ha⟩ ↦ ha.elim⟩
  · let y₀ : CycleSpace n := (f ⟨x₀, hx₀⟩).1
    let rx := CycleSpace.rot x₀.val; let ry := CycleSpace.rot y₀.val
    let A' : Set (CycleSpace n) := rx.symm '' A
    have h0A' : (⟨0⟩ : CycleSpace n) ∈ A' := ⟨x₀, hx₀, by simp [rx]⟩
    have hmemA : ∀ a' : A', rx a'.1 ∈ A := by rintro ⟨_, _, hx, rfl⟩; simpa using hx
    let g : A' → CycleSpace n := fun a' ↦ ry.symm (f ⟨rx a'.1, hmemA a'⟩).1
    have hg_dist : ∀ u v : A', dist (g u) (g v) = dist u.1 v.1 := fun u v ↦ by
      dsimp only [g]; rw [ry.symm.dist_eq]
      exact (f.dist_eq ⟨rx u.1, hmemA u⟩ ⟨rx v.1, hmemA v⟩).trans (rx.dist_eq u.1 v.1)
    have hg0 : g ⟨⟨0⟩, h0A'⟩ = ⟨0⟩ := by
      dsimp only [g]
      rw [show (⟨rx ⟨0⟩, hmemA ⟨⟨0⟩, h0A'⟩⟩ : A) = ⟨x₀, hx₀⟩ from
        Subtype.ext (CycleSpace.ext (zero_add x₀.val))]
      exact CycleSpace.ext (sub_self y₀.val)
    have hg_choice : ∀ a' : A', g a' = a'.1 ∨ g a' = CycleSpace.refl 0 a'.1 := fun a' ↦
      CycleSpace.eq_or_eq_refl_zero_of_dist_zero_eq <|
        (congrArg (dist · (g a')) hg0.symm).trans (hg_dist ⟨⟨0⟩, h0A'⟩ a')
    have hG : ∃ G : CycleSpace n ≃ᵢ CycleSpace n, ∀ a' : A', G a'.1 = g a' := by
      by_cases hid : ∀ a' : A', g a' = a'.1
      · exact ⟨IsometryEquiv.refl (CycleSpace n), fun a' ↦ (hid a').symm⟩
      · push Not at hid; obtain ⟨a₁, ha₁⟩ := hid
        have ha₁_refl : g a₁ = CycleSpace.refl 0 a₁.1 := (hg_choice a₁).resolve_left ha₁
        have ha₁_ne : a₁.1 ≠ CycleSpace.refl 0 a₁.1 := fun h ↦ ha₁ (ha₁_refl.trans h.symm)
        refine ⟨CycleSpace.refl 0, fun a' ↦ ?_⟩; by_contra ha'
        have ha'_id : g a' = a'.1 := (hg_choice a').resolve_right (Ne.symm ha')
        have ha'_ne : a'.1 ≠ CycleSpace.refl 0 a'.1 := fun h ↦ ha' (h.symm.trans ha'_id.symm)
        have hd : dist (CycleSpace.refl 0 a₁.1) a'.1 = dist a₁.1 a'.1 := by
          rw [← ha₁_refl]; nth_rw 1 [← ha'_id]; exact hg_dist a₁ a'
        exact CycleSpace.dist_refl_zero_ne_of_ne ha₁_ne ha'_ne hd
    obtain ⟨G, hG_spec⟩ := hG; refine ⟨ry * G * rx.symm, fun a ↦ ?_⟩
    have ha' : rx.symm a.1 ∈ A' := Set.mem_image_of_mem rx.symm a.2
    have hsub : (⟨rx (rx.symm a.1), hmemA ⟨rx.symm a.1, ha'⟩⟩ : A) = a :=
      Subtype.ext (rx.apply_symm_apply a.1)
    calc (ry * G * rx.symm) a.1 = ry (G (rx.symm a.1)) := by simp [IsometryEquiv.mul_apply]
      _ = ry (g ⟨rx.symm a.1, ha'⟩) := congrArg ry (hG_spec ⟨rx.symm a.1, ha'⟩)
      _ = (f a).1 := by dsimp only [g]; rw [hsub, ry.apply_symm_apply]

/-- Every circle graph space `CycleSpace n` ($n \ge 1$) is ultrahomogeneous. -/
theorem CycleSpace.isUltrahomogeneous (n : ℕ) [NeZero n] : IsUltrahomogeneous (CycleSpace n) :=
  (CycleSpace.isAbsolutelyHomogeneous n).isUltrahomogeneous

/-- The distance set of `CycleSpace n` ($n \ge 1$) is
$\{0, 1, \dots, \lfloor n / 2 \rfloor\}$. -/
theorem CycleSpace.distSet_eq (n : ℕ) [NeZero n] :
    distSet (CycleSpace n) = Set.image (Nat.cast : ℕ → ℝ) (Finset.range (n / 2 + 1)) := by
  ext r; simp only [mem_distSet, Set.mem_image, Finset.mem_coe, Finset.mem_range]
  constructor
  · rintro ⟨u, v, rfl⟩; rw [CycleSpace.dist_eq]
    refine ⟨min (Int.natAbs ((u.val : ℤ) - v.val)) (n - Int.natAbs ((u.val : ℤ) - v.val)), ?_, rfl⟩
    have hu := u.val.isLt; have hv := v.val.isLt; omega
  · rintro ⟨k, hk, rfl⟩
    have hn : 0 < n := NeZero.pos n; have hk_lt : k < n := by omega
    refine ⟨⟨⟨0, hn⟩⟩, ⟨⟨k, hk_lt⟩⟩, ?_⟩; rw [CycleSpace.dist_eq]; congr 1
    have h0val : (((⟨0, hn⟩ : Fin n) : ℕ) : ℤ) = 0 := rfl
    have hkval : (((⟨k, hk_lt⟩ : Fin n) : ℕ) : ℤ) = k := rfl
    rw [h0val, hkval]; omega

/-- `CycleSpace n` ($n \ge 1$) realizes $\lfloor n / 2 \rfloor + 1$ distinct distances. -/
theorem CycleSpace.distSet_ncard (n : ℕ) [NeZero n] :
    (distSet (CycleSpace n)).ncard = n / 2 + 1 := by
  rw [CycleSpace.distSet_eq, Set.ncard_image_of_injective _ Nat.cast_injective,
    Set.ncard_coe_finset, Finset.card_range]


end Papers.arxiv_2305_03163
