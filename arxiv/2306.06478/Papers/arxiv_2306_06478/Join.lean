module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Enrique Macías-Virgós, Reihaneh Mehrabi,
   "Relative De Rham cohomology in diffeological spaces", arXiv:2306.06478,
   https://arxiv.org/abs/2306.06478. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Diffeology.Category

/-!
# Open-Domain Plots, Generating Families, Pullbacks, and Joins of Smooth Maps

This module formalizes the foundational diffeological constructions from Enrique Macías-Virgós and
Reihaneh Mehrabi, *Relative De Rham cohomology in diffeological spaces* (`arXiv:2306.06478v1`,
Sections 3, 4, 7, and 8):

1. **Open-domain plots and generating families**: `OpenPlot X` packages a smooth parametrization
   `toFun : domain → X` defined on an open subset of `EuclideanSpace ℝ (Fin dim)`, and
   `IsGeneratingFamily α` asserts that every plot of `X` locally factors smoothly through some
   member of `α`. We prove covering surjectivity, agreement with `Diffeology.generateFromOpens`,
   and equivalence with subduction of the coproduct map out of `Σ i, (α i).domain`.
2. **Pullbacks and binary joins**: for smooth maps `α : U → X` and `β : V → X` between arbitrary
   diffeological spaces, we define the pullback subspace `Pullback α β` and the binary join
   `Join α β = (U ⊕ V) / ~` with quotient diffeology, universal pushout descent `joinDesc`,
   canonical map `joinMap α β : Join α β → X`, symmetry diffeomorphism `joinSwap`, and the local
   factorization of plots of `Join α β` through `joinInl` or `joinInr`.
3. **Indexed multi-joins and iterated binary joins**: we construct the indexed multi-join
   `MultiJoin α` of an arbitrary family `α : ∀ i, U i → X`, the recursively iterated binary join
   `IterJoin α` of a finite family indexed by `Fin (n + 1)`, the canonical diffeomorphism
   `iterJoinEquivMultiJoin : IterJoin α ≃ᵈ MultiJoin α` commuting with the maps to `X`, and the
   subduction criterion for generating families.

## Main declarations

* `Papers.arxiv_2306_06478.OpenPlot`, `Papers.arxiv_2306_06478.IsGeneratingFamily`,
  `Papers.arxiv_2306_06478.IsGeneratingFamily.surjective_iUnion`,
  `Papers.arxiv_2306_06478.IsGeneratingFamily.eq_generateFromOpens`,
  `Papers.arxiv_2306_06478.isGeneratingFamily_iff_isSubduction_sigma`,
  `Papers.arxiv_2306_06478.isGeneratingFamily_of_locallyLifts_sum`.
* `Papers.arxiv_2306_06478.Pullback`, `Papers.arxiv_2306_06478.pbFst`,
  `Papers.arxiv_2306_06478.pbSnd`, `Papers.arxiv_2306_06478.pbMap`,
  `Papers.arxiv_2306_06478.pullbackMk`, `Papers.arxiv_2306_06478.dSmooth_pullbackMk`.
* `Papers.arxiv_2306_06478.Join`, `Papers.arxiv_2306_06478.joinProj`,
  `Papers.arxiv_2306_06478.joinInl`, `Papers.arxiv_2306_06478.joinInr`,
  `Papers.arxiv_2306_06478.joinDesc`, `Papers.arxiv_2306_06478.joinMap`,
  `Papers.arxiv_2306_06478.dSmooth_joinDesc_iff`, `Papers.arxiv_2306_06478.joinSwap`,
  `Papers.arxiv_2306_06478.locally_factor_join`.
* `Papers.arxiv_2306_06478.MultiJoin`, `Papers.arxiv_2306_06478.multiJoinProj`,
  `Papers.arxiv_2306_06478.multiJoinIn`, `Papers.arxiv_2306_06478.multiJoinMap`,
  `Papers.arxiv_2306_06478.isSubduction_multiJoinMap_of_isGeneratingFamily`.
* `Papers.arxiv_2306_06478.IterJoin`, `Papers.arxiv_2306_06478.iterJoinMap`,
  `Papers.arxiv_2306_06478.iterJoinIn`, `Papers.arxiv_2306_06478.iterJoinEquivMultiJoin`,
  `Papers.arxiv_2306_06478.isSubduction_iterJoinMap_of_isGeneratingFamily`.

## Source correspondence

* `arXiv:2306.06478v1` (`main.tex`):
  Section 3, Section 4, Section 7, Section 8.

## Formalization Notes

None.
-/

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped ContDiff Topology Diffeology

namespace Papers.arxiv_2306_06478

/-! ### Private local-lifting and subduction helpers -/

private lemma exists_univBall_plot_lift {A Q : Type*} [DiffeologicalSpace A]
    {q : A → Q} {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → Q}
    (hlift : LocallyLifts q univ p) (z : EuclideanSpace ℝ (Fin m)) :
    ∃ (r : ℝ) (_ : 0 < r) (g : EuclideanSpace ℝ (Fin m) → A),
      IsPlot g ∧ q ∘ g = p ∘ OpenPartialHomeomorph.univBall z r := by
  obtain ⟨v, hv, hzv, -, lift, hplot, hq⟩ := locallyLifts_iff.mp hlift z (mem_univ z)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hv z hzv
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hφv : MapsTo φ univ v := fun y _ ↦
    hball (htarget ▸ φ.map_source (by simp [φ, OpenPartialHomeomorph.univBall_source]))
  refine ⟨r, hr, lift ∘ φ, hplot.isPlot_comp hφv OpenPartialHomeomorph.contDiff_univBall,
    funext fun y ↦ hq (hφv (mem_univ y))⟩

private lemma exists_ball_dSmooth_factor {U X : Type*} [DiffeologicalSpace U]
    {f : U → X} {m : ℕ} {p : EuclideanSpace ℝ (Fin m) → X}
    {z : EuclideanSpace ℝ (Fin m)} {r : ℝ} (hr : 0 < r)
    {q : EuclideanSpace ℝ (Fin m) → U} (hq : IsPlot q)
    (heq : f ∘ q = p ∘ OpenPartialHomeomorph.univBall z r) :
    ∃ (w : Set (EuclideanSpace ℝ (Fin m))), IsOpen w ∧ z ∈ w ∧
      ∃ (h : w → U), DSmooth h ∧ ∀ y (hy : y ∈ w), f (h ⟨y, hy⟩) = p y := by
  let φ := OpenPartialHomeomorph.univBall z r
  have htarget : φ.target = Metric.ball z r := OpenPartialHomeomorph.univBall_target z hr
  have hsymm : ContDiffOn ℝ ∞ φ.symm (Metric.ball z r) :=
    OpenPartialHomeomorph.contDiffOn_univBall_symm (c := z) (r := r)
  refine ⟨Metric.ball z r, Metric.isOpen_ball, Metric.mem_ball_self hr,
    fun y ↦ q (φ.symm y.1), fun _ g hg ↦ ?_, fun y hy ↦ ?_⟩
  · have hcd : ContDiff ℝ ∞ (φ.symm ∘ Subtype.val ∘ g) :=
      hsymm.comp_contDiff (isPlot_subtype_iff.mp hg).contDiff fun x ↦ (g x).2
    exact isPlot_reparam hq hcd
  · have h1 := congr_fun heq (φ.symm y)
    dsimp only [Function.comp_apply] at h1
    have hinv : OpenPartialHomeomorph.univBall z r (φ.symm y) = y := φ.right_inv (htarget ▸ hy)
    rw [hinv] at h1
    exact h1

private lemma isSubduction_of_comp_dSmooth {A B C : Type*}
    [DiffeologicalSpace A] [DiffeologicalSpace B] [DiffeologicalSpace C]
    {g : A → B} {f : B → C} (hg : DSmooth g) (hf : DSmooth f)
    (hcomp : IsSubduction (f ∘ g)) : IsSubduction f where
  surjective := hcomp.surjective.of_comp
  dSmooth := hf
  locallyLifts {n p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨v, hv, hzv, -, lift, hlift, hEq⟩ :=
      locallyLifts_iff.mp (hcomp.locallyLifts hp) z (mem_univ z)
    exact ⟨v, hv, hzv, subset_univ v, g ∘ lift, hlift.dSmooth_comp hg, hEq⟩

private lemma isSubduction_comp_dDiffeomorph {A B C : Type*}
    [DiffeologicalSpace A] [DiffeologicalSpace B] [DiffeologicalSpace C]
    {q : B → C} (hq : IsSubduction q) (e : A ≃ᵈ B) : IsSubduction (q ∘ e) where
  surjective := hq.surjective.comp (EquivLike.surjective e)
  dSmooth := hq.dSmooth.comp e.dSmooth
  locallyLifts {n p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    obtain ⟨v, hv, hzv, -, lift, hlift, hEq⟩ :=
      locallyLifts_iff.mp (hq.locallyLifts hp) z (mem_univ z)
    refine ⟨v, hv, hzv, subset_univ v, e.symm ∘ lift, hlift.dSmooth_comp e.dSmooth_symm,
      fun y hy ↦ ?_⟩
    simpa only [Function.comp_apply, e.apply_symm_apply] using hEq hy

/-! ### 1. Open-domain plots and generating families -/

section OpenPlotAndGeneratingFamily

/-- An open-domain plot of a diffeological space `X`: a smooth map from an open subset of a
finite-dimensional Euclidean space `EuclideanSpace ℝ (Fin dim)` into `X`. -/
structure OpenPlot (X : Type*) [DiffeologicalSpace X] where
  /-- Dimension of the ambient Euclidean space containing the plot domain. -/
  dim : ℕ
  /-- Open domain of the plot inside `EuclideanSpace ℝ (Fin dim)`. -/
  domain : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin dim))
  /-- Underlying map from the open domain into `X`. -/
  toFun : domain → X
  /-- Diffeological smoothness of `toFun` for the subspace diffeology on `domain`. -/
  dSmooth_toFun : DSmooth toFun

/-- Promote a globally defined plot `p : EuclideanSpace ℝ (Fin n) → X` to an `OpenPlot X` on the
full Euclidean space `⊤`. -/
@[expose] def OpenPlot.ofPlot {X : Type*} [DiffeologicalSpace X] {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p) : OpenPlot X where
  dim := n
  domain := ⊤
  toFun x := p x.1
  dSmooth_toFun _ _ hq := isPlot_reparam hp (isPlot_subtype_iff.mp hq).contDiff

/-- Applying `OpenPlot.ofPlot p hp` evaluates `p` at the underlying Euclidean point. -/
@[simp] theorem OpenPlot.ofPlot_toFun {X : Type*} [DiffeologicalSpace X] {n : ℕ}
    (p : EuclideanSpace ℝ (Fin n) → X) (hp : IsPlot p)
    (x : (⊤ : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)))) :
    (OpenPlot.ofPlot p hp).toFun x = p x.1 := rfl

/-- A family `α : ι → OpenPlot X` of open-domain plots generates the diffeology of `X` if every
plot of `X` locally factors smoothly through some member `α i`. -/
@[expose] def IsGeneratingFamily {X : Type*} [DiffeologicalSpace X] {ι : Type*}
    (α : ι → OpenPlot X) : Prop :=
  ∀ {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → X), IsPlot p →
    ∀ z : EuclideanSpace ℝ (Fin m),
      ∃ (w : Set (EuclideanSpace ℝ (Fin m))), IsOpen w ∧ z ∈ w ∧
        ∃ (i : ι) (h : w → (α i).domain), DSmooth h ∧
          ∀ y (hy : y ∈ w), (α i).toFun (h ⟨y, hy⟩) = p y

variable {X : Type*} [DiffeologicalSpace X]

/-- Every generating family covers `X`: each point of `X` lies in the image of some plot `α i`. -/
theorem IsGeneratingFamily.surjective_iUnion {ι : Type*} {α : ι → OpenPlot X}
    (hgen : IsGeneratingFamily α) (x : X) :
    ∃ (i : ι) (u : (α i).domain), (α i).toFun u = x := by
  obtain ⟨w, -, h0w, i, h, -, hfac⟩ :=
    hgen (m := 0) (fun _ ↦ x) isPlot_const 0
  exact ⟨i, h ⟨0, h0w⟩, hfac 0 h0w⟩

/-- A generating family generates the diffeology of `X` in the sense of
`Diffeology.generateFromOpens`. -/
theorem IsGeneratingFamily.eq_generateFromOpens {ι : Type*} {α : ι → OpenPlot X}
    (hgen : IsGeneratingFamily α) :
    ‹DiffeologicalSpace X› = Diffeology.generateFromOpens
      (Set.range fun i ↦ ⟨(α i).dim, (α i).domain, (α i).toFun⟩) := by
  classical
  refine le_antisymm ?_ ?_
  · refine DiffeologicalSpace.le_iff'.mpr fun m p hp ↦
      isPlot_generateFromOpens_iff.mpr fun z ↦ ?_
    obtain ⟨w, hw, hzw, i, h, hh, hfac⟩ := hgen p hp z
    let f : EuclideanSpace ℝ (Fin m) → EuclideanSpace ℝ (Fin (α i).dim) :=
      fun y ↦ if hy : y ∈ w then (h ⟨y, hy⟩).1 else 0
    have hdom : w.domRestrict f = Subtype.val ∘ h :=
      funext fun y ↦ by simp only [Set.domRestrict_apply, f, y.2, ↓reduceDIte]; rfl
    have hf : ContDiffOn ℝ ∞ f w :=
      (dSmooth_open_iff_contDiffOn hw).mp (hdom ▸ dSmooth_subtype_val.comp hh)
    have hfw : MapsTo f w (α i).domain := fun y hy ↦ by
      simp only [f, hy, ↓reduceDIte]
      exact (h ⟨y, hy⟩).2
    refine ⟨w, hw, hzw, Or.inr ⟨(α i).dim, (α i).domain, (α i).toFun, f, ⟨i, rfl⟩, hf, hfw,
      fun y hy ↦ ?_⟩⟩
    have hsub : (⟨f y, hfw hy⟩ : (α i).domain) = h ⟨y, hy⟩ :=
      Subtype.ext (by simp only [f, hy, ↓reduceDIte])
    rw [hsub, hfac y hy]
  · refine generateFromOpens_le_iff.mpr fun k W q hq ↦ ?_
    obtain ⟨i, hi⟩ := hq
    cases hi
    exact (α i).dSmooth_toFun

/-- Conversely, a covering family of open-domain plots whose generated diffeology equals the
ambient diffeology of `X` is a generating family. -/
theorem isGeneratingFamily_of_eq_generateFromOpens {ι : Type*} (α : ι → OpenPlot X)
    (heq : ‹DiffeologicalSpace X› = Diffeology.generateFromOpens
      (Set.range fun i ↦ ⟨(α i).dim, (α i).domain, (α i).toFun⟩))
    (hcov : ∀ x : X, ∃ (i : ι) (u : (α i).domain), (α i).toFun u = x) :
    IsGeneratingFamily α := by
  intro m p hp z
  have hp' : @IsPlot X (Diffeology.generateFromOpens
      (Set.range fun i ↦ ⟨(α i).dim, (α i).domain, (α i).toFun⟩)) m p := heq ▸ hp
  obtain ⟨v, hv, hzv, ⟨x, hx⟩ | ⟨k, W, q, f, ⟨i, hi⟩, hf, hfw, hqf⟩⟩ :=
    isPlot_generateFromOpens_iff.mp hp' z
  · obtain ⟨i, u, hu⟩ := hcov x
    exact ⟨v, hv, hzv, i, fun _ ↦ u, dSmooth_const, fun y hy ↦ hu.trans (hx hy).symm⟩
  · cases hi
    refine ⟨v, hv, hzv, i, fun y ↦ ⟨f y.1, hfw y.2⟩,
      ((dSmooth_open_iff_contDiffOn hv).mpr hf).subtype_mk fun y ↦ hfw y.2,
      fun y hy ↦ hqf y hy⟩

/-- If `α` is a generating family, then the coproduct evaluation map
`Σ i, (α i).domain → X` is a subduction. -/
theorem isSubduction_sigma_of_isGeneratingFamily {ι : Type*} (α : ι → OpenPlot X)
    (hgen : IsGeneratingFamily α) :
    IsSubduction (fun s : Σ i, (α i).domain ↦ (α s.1).toFun s.2) where
  surjective x := let ⟨i, u, hu⟩ := hgen.surjective_iUnion x; ⟨⟨i, u⟩, hu⟩
  dSmooth := dSmooth_sigma_iff.mpr fun i ↦ (α i).dSmooth_toFun
  locallyLifts {m p} hp := locallyLifts_iff.mpr fun z _ ↦ by
    classical
    obtain ⟨w, hw, hzw, i, h, hh, hfac⟩ := hgen p hp z
    let lift : EuclideanSpace ℝ (Fin m) → Σ j, (α j).domain :=
      fun y ↦ if hy : y ∈ w then ⟨i, h ⟨y, hy⟩⟩ else ⟨i, h ⟨z, hzw⟩⟩
    refine ⟨w, hw, hzw, subset_univ w, lift, isPlotOn_iff.mpr fun {k} f hfw hf ↦ ?_,
      fun y hy ↦ ?_⟩
    · refine isPlot_sigma_iff.mpr ⟨i, fun t ↦ h ⟨f t, hfw (mem_univ t)⟩,
        hh k (fun t ↦ ⟨f t, hfw (mem_univ t)⟩) (isPlot_subtype_iff.mpr hf.isPlot),
        funext fun t ↦ by simp only [Function.comp_apply, lift, hfw (mem_univ t), ↓reduceDIte]⟩
    · have hl : lift y = ⟨i, h ⟨y, hy⟩⟩ := by simp only [lift, hy, ↓reduceDIte]
      exact (congrArg (fun s : Σ j, (α j).domain ↦ (α s.1).toFun s.2) hl).trans (hfac y hy)

/-- If every plot of `X` locally lifts through the coproduct evaluation map
`Σ i, (α i).domain → X`, then `α` is a generating family. -/
theorem isGeneratingFamily_of_locallyLifts_sigma {ι : Type*} (α : ι → OpenPlot X)
    (hlift : ∀ {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → X), IsPlot p →
      LocallyLifts (fun s : Σ i, (α i).domain ↦ (α s.1).toFun s.2) univ p) :
    IsGeneratingFamily α := by
  intro m p hp z
  obtain ⟨r, hr, g, hg, hEq⟩ := exists_univBall_plot_lift (hlift p hp) z
  obtain ⟨i, q, hq, rfl⟩ := isPlot_sigma_iff.mp hg
  have hEq' : (α i).toFun ∘ q = p ∘ OpenPartialHomeomorph.univBall z r := hEq
  obtain ⟨w, hw, hzw, h, hh, hfac⟩ := exists_ball_dSmooth_factor hr hq hEq'
  exact ⟨w, hw, hzw, i, h, hh, hfac⟩

/-- If the coproduct evaluation map `Σ i, (α i).domain → X` is a subduction, then `α` is a
generating family. -/
theorem isGeneratingFamily_of_isSubduction_sigma {ι : Type*} (α : ι → OpenPlot X)
    (hsub : IsSubduction (fun s : Σ i, (α i).domain ↦ (α s.1).toFun s.2)) :
    IsGeneratingFamily α :=
  isGeneratingFamily_of_locallyLifts_sigma α fun _ hp ↦ hsub.locallyLifts hp

/-- A family of open-domain plots generates the diffeology of `X` if and only if its coproduct
evaluation map `Σ i, (α i).domain → X` is a subduction. -/
theorem isGeneratingFamily_iff_isSubduction_sigma {ι : Type*} (α : ι → OpenPlot X) :
    IsGeneratingFamily α ↔ IsSubduction (fun s : Σ i, (α i).domain ↦ (α s.1).toFun s.2) :=
  ⟨isSubduction_sigma_of_isGeneratingFamily α, isGeneratingFamily_of_isSubduction_sigma α⟩

/-- If every plot of `X` locally lifts through the binary coproduct map
`Sum.elim (α 0).toFun (α 1).toFun`, then `α : Fin 2 → OpenPlot X` is a generating family. -/
theorem isGeneratingFamily_of_locallyLifts_sum (α : Fin 2 → OpenPlot X)
    (hlift : ∀ {m : ℕ} (p : EuclideanSpace ℝ (Fin m) → X), IsPlot p →
      LocallyLifts (Sum.elim (α 0).toFun (α 1).toFun) univ p) :
    IsGeneratingFamily α := by
  intro m p hp z
  obtain ⟨r, hr, g, hg, hEq⟩ := exists_univBall_plot_lift (hlift p hp) z
  rcases isPlot_sum_iff.mp hg with ⟨q, hq, rfl⟩ | ⟨q, hq, rfl⟩
  · have hEq' : (α 0).toFun ∘ q = p ∘ OpenPartialHomeomorph.univBall z r := hEq
    obtain ⟨w, hw, hzw, h, hh, hfac⟩ := exists_ball_dSmooth_factor hr hq hEq'
    exact ⟨w, hw, hzw, 0, h, hh, hfac⟩
  · have hEq' : (α 1).toFun ∘ q = p ∘ OpenPartialHomeomorph.univBall z r := hEq
    obtain ⟨w, hw, hzw, h, hh, hfac⟩ := exists_ball_dSmooth_factor hr hq hEq'
    exact ⟨w, hw, hzw, 1, h, hh, hfac⟩

/-- A single open-domain plot whose map is a subduction forms a one-element generating family. -/
theorem isGeneratingFamily_of_isSubduction (α : OpenPlot X) (hsub : IsSubduction α.toFun) :
    IsGeneratingFamily (fun _ : Fin 1 ↦ α) := by
  intro m p hp z
  obtain ⟨r, hr, q, hq, hEq⟩ := exists_univBall_plot_lift (hsub.locallyLifts hp) z
  obtain ⟨w, hw, hzw, h, hh, hfac⟩ := exists_ball_dSmooth_factor hr hq hEq
  exact ⟨w, hw, hzw, 0, h, hh, hfac⟩

/-- If `X` is covered by `D`-open sets `V i` on which each `(α i).toFun` admits a smooth section
`s i : V i → (α i).domain`, then `α` is a generating family. -/
theorem isGeneratingFamily_of_open_sections {ι : Type*} (α : ι → OpenPlot X)
    (V : ι → Set X) (hV : ∀ i, IsOpen[dTopology] (V i)) (hcov : ∀ x : X, ∃ i, x ∈ V i)
    (s : ∀ i, V i → (α i).domain) (hs : ∀ i, DSmooth (s i))
    (hsec : ∀ i (y : V i), (α i).toFun (s i y) = y.1) :
    IsGeneratingFamily α := by
  intro m p hp z
  obtain ⟨i, hi⟩ := hcov (p z)
  have hw : IsOpen (p ⁻¹' V i) := isOpen_iff_preimages_plots.mp (hV i) m p hp
  have hlift : DSmooth (fun y : (p ⁻¹' V i : Set _) ↦ (⟨p y.1, y.2⟩ : V i)) := fun _ _ hq ↦
    isPlot_subtype_iff.mpr (isPlot_reparam hp (isPlot_subtype_iff.mp hq).contDiff)
  exact ⟨p ⁻¹' V i, hw, hi, i, fun y ↦ s i ⟨p y.1, y.2⟩, (hs i).comp hlift,
    fun y hy ↦ hsec i ⟨p y, hy⟩⟩

end OpenPlotAndGeneratingFamily

/-! ### 2. Pullback and binary join of two smooth maps -/

section Pullback

variable {U V X : Type*}

/-- The fiber product (pullback) of two maps `α : U → X` and `β : V → X`, equipped with the
subspace diffeology inherited from `U × V`. -/
abbrev Pullback (α : U → X) (β : V → X) : Type _ :=
  { p : U × V // α p.1 = β p.2 }

/-- First projection `Pullback α β → U`. -/
@[expose] def pbFst (α : U → X) (β : V → X) : Pullback α β → U :=
  fun p ↦ p.1.1

/-- Second projection `Pullback α β → V`. -/
@[expose] def pbSnd (α : U → X) (β : V → X) : Pullback α β → V :=
  fun p ↦ p.1.2

/-- Canonical composite map `Pullback α β → X`, agreeing with both `α ∘ pbFst` and `β ∘ pbSnd`. -/
@[expose] def pbMap (α : U → X) (β : V → X) : Pullback α β → X :=
  fun p ↦ α p.1.1

/-- Universal pairing into `Pullback α β` from maps `f : Z → U` and `g : Z → V` with
`α ∘ f = β ∘ g`. -/
@[expose] def pullbackMk {Z : Type*} {α : U → X} {β : V → X} (f : Z → U) (g : Z → V)
    (hfg : ∀ z, α (f z) = β (g z)) : Z → Pullback α β :=
  fun z ↦ ⟨(f z, g z), hfg z⟩

/-- Definitional formula for `pbFst`. -/
theorem pbFst_def (α : U → X) (β : V → X) (p : Pullback α β) : pbFst α β p = p.1.1 := rfl

/-- Definitional formula for `pbSnd`. -/
theorem pbSnd_def (α : U → X) (β : V → X) (p : Pullback α β) : pbSnd α β p = p.1.2 := rfl

/-- Definitional formula for `pbMap`. -/
theorem pbMap_def (α : U → X) (β : V → X) (p : Pullback α β) : pbMap α β p = α p.1.1 := rfl

/-- Definitional formula for `pullbackMk`. -/
theorem pullbackMk_def {Z : Type*} {α : U → X} {β : V → X} (f : Z → U) (g : Z → V)
    (hfg : ∀ z, α (f z) = β (g z)) (z : Z) :
    pullbackMk f g hfg z = ⟨(f z, g z), hfg z⟩ := rfl

@[simp] theorem pbFst_mk {α : U → X} {β : V → X} {u : U} {v : V} (h : α u = β v) :
    pbFst α β ⟨(u, v), h⟩ = u := rfl

@[simp] theorem pbSnd_mk {α : U → X} {β : V → X} {u : U} {v : V} (h : α u = β v) :
    pbSnd α β ⟨(u, v), h⟩ = v := rfl

@[simp] theorem pbMap_mk {α : U → X} {β : V → X} {u : U} {v : V} (h : α u = β v) :
    pbMap α β ⟨(u, v), h⟩ = α u := rfl

@[simp] theorem pbFst_pullbackMk {Z : Type*} {α : U → X} {β : V → X} (f : Z → U) (g : Z → V)
    (hfg : ∀ z, α (f z) = β (g z)) (z : Z) :
    pbFst α β (pullbackMk f g hfg z) = f z := rfl

@[simp] theorem pbSnd_pullbackMk {Z : Type*} {α : U → X} {β : V → X} (f : Z → U) (g : Z → V)
    (hfg : ∀ z, α (f z) = β (g z)) (z : Z) :
    pbSnd α β (pullbackMk f g hfg z) = g z := rfl

@[simp] theorem pbMap_pullbackMk {Z : Type*} {α : U → X} {β : V → X} (f : Z → U) (g : Z → V)
    (hfg : ∀ z, α (f z) = β (g z)) (z : Z) :
    pbMap α β (pullbackMk f g hfg z) = α (f z) := rfl

/-- `pbMap α β` factors through `α` via `pbFst α β`. -/
theorem pbMap_eq_left {α : U → X} {β : V → X} : pbMap α β = α ∘ pbFst α β := rfl

/-- `pbMap α β` factors through `β` via `pbSnd α β`. -/
theorem pbMap_eq_right {α : U → X} {β : V → X} : pbMap α β = β ∘ pbSnd α β :=
  funext fun p ↦ p.2

/-- Pointwise right-hand formula for `pbMap α β`. -/
theorem pbMap_apply_eq_right {α : U → X} {β : V → X} (p : Pullback α β) :
    pbMap α β p = β (pbSnd α β p) := p.2

variable [DiffeologicalSpace U] [DiffeologicalSpace V]

/-- The first pullback projection `pbFst α β` is smooth. -/
@[fun_prop] theorem dSmooth_pbFst {α : U → X} {β : V → X} : DSmooth (pbFst α β) :=
  dSmooth_fst.comp dSmooth_subtype_val

/-- The second pullback projection `pbSnd α β` is smooth. -/
@[fun_prop] theorem dSmooth_pbSnd {α : U → X} {β : V → X} : DSmooth (pbSnd α β) :=
  dSmooth_snd.comp dSmooth_subtype_val

/-- The composite pullback map `pbMap α β` is smooth whenever `α` is smooth. -/
@[fun_prop] theorem dSmooth_pbMap [DiffeologicalSpace X] {α : U → X} {β : V → X}
    (hα : DSmooth α) : DSmooth (pbMap α β) :=
  hα.comp dSmooth_pbFst

/-- Universal smoothness property of `Pullback α β`: a pairing `pullbackMk f g hfg` is smooth
whenever `f` and `g` are smooth. -/
@[fun_prop] theorem dSmooth_pullbackMk {Z : Type*} [DiffeologicalSpace Z]
    {α : U → X} {β : V → X} {f : Z → U} {g : Z → V}
    (hf : DSmooth f) (hg : DSmooth g) (hfg : ∀ z, α (f z) = β (g z)) :
    DSmooth (pullbackMk f g hfg) :=
  (hf.prodMk hg).subtype_mk hfg

/-- Universal smoothness characterization of `pullbackMk f g hfg`. -/
theorem dSmooth_pullbackMk_iff {Z : Type*} [DiffeologicalSpace Z]
    {α : U → X} {β : V → X} {f : Z → U} {g : Z → V} (hfg : ∀ z, α (f z) = β (g z)) :
    DSmooth (pullbackMk f g hfg) ↔ DSmooth f ∧ DSmooth g :=
  ⟨fun h ↦ ⟨dSmooth_pbFst.comp h, dSmooth_pbSnd.comp h⟩,
    fun ⟨hf, hg⟩ ↦ dSmooth_pullbackMk hf hg hfg⟩

end Pullback

section BinaryJoin

variable {U V X : Type*}

/-- Generating relation for the binary join of `α : U → X` and `β : V → X` on `U ⊕ V`:
identifies `Sum.inl u` with `Sum.inr v` whenever `α u = β v`. -/
@[expose] def joinRel (α : U → X) (β : V → X) : U ⊕ V → U ⊕ V → Prop :=
  fun x y ↦ ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ α u = β v

/-- Equivalence form of `joinRel`. -/
theorem joinRel_iff (α : U → X) (β : V → X) (x y : U ⊕ V) :
    joinRel α β x y ↔ ∃ u v, x = Sum.inl u ∧ y = Sum.inr v ∧ α u = β v := Iff.rfl

/-- Setoid on `U ⊕ V` generated by `joinRel α β`. -/
@[expose] def joinSetoid (α : U → X) (β : V → X) : Setoid (U ⊕ V) :=
  Relation.EqvGen.setoid (joinRel α β)

/-- The binary join `U * V` of two maps `α : U → X` and `β : V → X`, realized as the quotient of
`U ⊕ V` identifying points with equal image in `X`. -/
@[expose] def Join (α : U → X) (β : V → X) : Type _ :=
  Quotient (joinSetoid α β)

/-- Quotient diffeology on `Join α β` coinduced by the quotient projection from `U ⊕ V`. -/
instance instDiffeologicalSpaceJoin [DiffeologicalSpace U] [DiffeologicalSpace V]
    {α : U → X} {β : V → X} : DiffeologicalSpace (Join α β) :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient (joinSetoid α β)

/-- Canonical quotient projection `U ⊕ V → Join α β`. -/
@[expose] def joinProj (α : U → X) (β : V → X) : U ⊕ V → Join α β :=
  Quotient.mk (joinSetoid α β)

/-- Left canonical map `U → Join α β` factoring through `Sum.inl`. -/
@[expose] def joinInl (α : U → X) (β : V → X) : U → Join α β :=
  joinProj α β ∘ Sum.inl

/-- Right canonical map `V → Join α β` factoring through `Sum.inr`. -/
@[expose] def joinInr (α : U → X) (β : V → X) : V → Join α β :=
  joinProj α β ∘ Sum.inr

/-- Universal pushout descent out of `Join α β`: maps `f : U → Z` and `g : V → Z` agreeing on
`Pullback α β` descend to a map `Join α β → Z`. -/
@[expose] def joinDesc {Z : Type*} {α : U → X} {β : V → X} (f : U → Z) (g : V → Z)
    (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) : Join α β → Z :=
  Quotient.lift (Sum.elim f g) fun a b hab ↦ by
    induction hab with
    | rel x y h =>
      obtain ⟨u, v, rfl, rfl, huv⟩ := h
      exact hfg ⟨(u, v), huv⟩
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical map `α * β : Join α β → X` obtained from `α` and `β` via the pushout universal
property. -/
@[expose] def joinMap (α : U → X) (β : V → X) : Join α β → X :=
  joinDesc α β (fun p ↦ p.2)

@[elab_as_elim]
private lemma join_elim {α : U → X} {β : V → X} {motive : Join α β → Prop}
    (q : Join α β) (hl : ∀ u, motive (joinInl α β u)) (hr : ∀ v, motive (joinInr α β v)) :
    motive q :=
  Quotient.inductionOn q fun s ↦ match s with
    | Sum.inl u => hl u
    | Sum.inr v => hr v

/-- Induction principle for `Join α β` in terms of `joinInl` and `joinInr`. -/
theorem join_induction {α : U → X} {β : V → X} {motive : Join α β → Prop}
    (q : Join α β) (hl : ∀ u, motive (joinInl α β u)) (hr : ∀ v, motive (joinInr α β v)) :
    motive q :=
  join_elim q hl hr

/-- Definitional formula for `joinInl`. -/
theorem joinInl_def (α : U → X) (β : V → X) (u : U) :
    joinInl α β u = joinProj α β (Sum.inl u) := rfl

/-- Definitional formula for `joinInr`. -/
theorem joinInr_def (α : U → X) (β : V → X) (v : V) :
    joinInr α β v = joinProj α β (Sum.inr v) := rfl

/-- `joinMap α β` equals the pushout descent `joinDesc α β (fun p ↦ p.2)`. -/
theorem joinMap_eq_joinDesc (α : U → X) (β : V → X) :
    joinMap α β = joinDesc α β (fun p ↦ p.2) := rfl

/-- The quotient projection `joinProj α β : U ⊕ V → Join α β` is surjective. -/
theorem joinProj_surjective (α : U → X) (β : V → X) : Surjective (joinProj α β) :=
  Quotient.mk_surjective

/-- Points `u : U` and `v : V` with `α u = β v` become equal in `Join α β`. -/
theorem joinInl_eq_joinInr {α : U → X} {β : V → X} {u : U} {v : V} (h : α u = β v) :
    joinInl α β u = joinInr α β v :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨u, v, rfl, rfl, h⟩)

/-- Commutativity of the pushout square `joinInl α β ∘ pbFst α β = joinInr α β ∘ pbSnd α β`. -/
theorem joinInl_pbFst_eq_joinInr_pbSnd {α : U → X} {β : V → X} :
    joinInl α β ∘ pbFst α β = joinInr α β ∘ pbSnd α β :=
  funext fun p ↦ joinInl_eq_joinInr p.2

@[simp] theorem joinDesc_joinProj {Z : Type*} {α : U → X} {β : V → X}
    (f : U → Z) (g : V → Z) (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) (s : U ⊕ V) :
    joinDesc f g hfg (joinProj α β s) = Sum.elim f g s := rfl

@[simp] theorem joinDesc_joinInl {Z : Type*} {α : U → X} {β : V → X}
    (f : U → Z) (g : V → Z) (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) (u : U) :
    joinDesc f g hfg (joinInl α β u) = f u := rfl

@[simp] theorem joinDesc_joinInr {Z : Type*} {α : U → X} {β : V → X}
    (f : U → Z) (g : V → Z) (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) (v : V) :
    joinDesc f g hfg (joinInr α β v) = g v := rfl

/-- Uniqueness part of the universal pushout property of `Join α β`. -/
theorem joinDesc_unique {Z : Type*} {α : U → X} {β : V → X}
    {f : U → Z} {g : V → Z} (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2)
    {φ : Join α β → Z} (hl : ∀ u, φ (joinInl α β u) = f u)
    (hr : ∀ v, φ (joinInr α β v) = g v) : φ = joinDesc f g hfg :=
  funext fun q ↦ join_elim q hl hr

@[simp] theorem joinMap_joinProj {α : U → X} {β : V → X} (s : U ⊕ V) :
    joinMap α β (joinProj α β s) = Sum.elim α β s := rfl

@[simp] theorem joinMap_joinInl {α : U → X} {β : V → X} (u : U) :
    joinMap α β (joinInl α β u) = α u := rfl

@[simp] theorem joinMap_joinInr {α : U → X} {β : V → X} (v : V) :
    joinMap α β (joinInr α β v) = β v := rfl

/-- Left triangle of the join diagram: `joinMap α β ∘ joinInl α β = α`. -/
theorem joinMap_comp_joinInl {α : U → X} {β : V → X} :
    joinMap α β ∘ joinInl α β = α := rfl

/-- Right triangle of the join diagram: `joinMap α β ∘ joinInr α β = β`. -/
theorem joinMap_comp_joinInr {α : U → X} {β : V → X} :
    joinMap α β ∘ joinInr α β = β := rfl

variable [DiffeologicalSpace U] [DiffeologicalSpace V]

/-- The quotient projection `joinProj α β : U ⊕ V → Join α β` is a subduction. -/
theorem isSubduction_joinProj {α : U → X} {β : V → X} :
    IsSubduction (joinProj α β) :=
  isSubduction_quotient_mk (joinSetoid α β)

/-- The quotient projection `joinProj α β` is smooth. -/
@[fun_prop] theorem dSmooth_joinProj {α : U → X} {β : V → X} :
    DSmooth (joinProj α β) :=
  dSmooth_quotient_mk (joinSetoid α β)

/-- The left map `joinInl α β : U → Join α β` is smooth. -/
@[fun_prop] theorem dSmooth_joinInl {α : U → X} {β : V → X} :
    DSmooth (joinInl α β) :=
  dSmooth_joinProj.comp dSmooth_inl

/-- The right map `joinInr α β : V → Join α β` is smooth. -/
@[fun_prop] theorem dSmooth_joinInr {α : U → X} {β : V → X} :
    DSmooth (joinInr α β) :=
  dSmooth_joinProj.comp dSmooth_inr

/-- Diffeological pushout universal property of `Join α β`: `joinDesc f g hfg` is smooth if and
only if both `f` and `g` are smooth. -/
@[simp] theorem dSmooth_joinDesc_iff {Z : Type*} [DiffeologicalSpace Z]
    {α : U → X} {β : V → X} {f : U → Z} {g : V → Z}
    (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) :
    DSmooth (joinDesc f g hfg) ↔ DSmooth f ∧ DSmooth g :=
  (dSmooth_quotient_lift_iff _).trans dSmooth_sumElim_iff

/-- `joinDesc f g hfg` is smooth whenever `f` and `g` are smooth. -/
@[fun_prop] theorem dSmooth_joinDesc {Z : Type*} [DiffeologicalSpace Z]
    {α : U → X} {β : V → X} {f : U → Z} {g : V → Z}
    (hf : DSmooth f) (hg : DSmooth g) (hfg : ∀ p : Pullback α β, f p.1.1 = g p.1.2) :
    DSmooth (joinDesc f g hfg) :=
  (dSmooth_joinDesc_iff hfg).mpr ⟨hf, hg⟩

/-- A map out of `Join α β` is smooth if and only if its compositions with `joinInl` and `joinInr`
are smooth. -/
theorem dSmooth_join_iff {Z : Type*} [DiffeologicalSpace Z]
    {α : U → X} {β : V → X} {φ : Join α β → Z} :
    DSmooth φ ↔ DSmooth (φ ∘ joinInl α β) ∧ DSmooth (φ ∘ joinInr α β) := by
  have heq : φ ∘ joinProj α β = Sum.elim (φ ∘ joinInl α β) (φ ∘ joinInr α β) :=
    funext fun s ↦ by cases s <;> rfl
  rw [isSubduction_joinProj.dSmooth_iff φ, heq, dSmooth_sumElim_iff]

/-- The canonical map `joinMap α β : Join α β → X` is smooth whenever `α` and `β` are smooth. -/
@[fun_prop] theorem dSmooth_joinMap [DiffeologicalSpace X] {α : U → X} {β : V → X}
    (hα : DSmooth α) (hβ : DSmooth β) : DSmooth (joinMap α β) :=
  dSmooth_joinDesc hα hβ (fun p ↦ p.2)

/-- Symmetry diffeomorphism `Join α β ≃ᵈ Join β α` exchanging the two summands. -/
@[expose] def joinSwap (α : U → X) (β : V → X) : Join α β ≃ᵈ Join β α where
  toFun := joinDesc (joinInr β α) (joinInl β α) fun p ↦ (joinInl_eq_joinInr p.2.symm).symm
  invFun := joinDesc (joinInr α β) (joinInl α β) fun p ↦ (joinInl_eq_joinInr p.2.symm).symm
  left_inv q := by exact join_elim q (fun _ ↦ rfl) (fun _ ↦ rfl)
  right_inv q := by exact join_elim q (fun _ ↦ rfl) (fun _ ↦ rfl)
  dSmooth_toFun := dSmooth_joinDesc dSmooth_joinInr dSmooth_joinInl _
  dSmooth_invFun := dSmooth_joinDesc dSmooth_joinInr dSmooth_joinInl _

@[simp] theorem joinSwap_joinInl {α : U → X} {β : V → X} (u : U) :
    joinSwap α β (joinInl α β u) = joinInr β α u := rfl

@[simp] theorem joinSwap_joinInr {α : U → X} {β : V → X} (v : V) :
    joinSwap α β (joinInr α β v) = joinInl β α v := rfl

@[simp] theorem joinSwap_symm (α : U → X) (β : V → X) :
    (joinSwap α β).symm = joinSwap β α := rfl

/-- `joinSwap α β` intertwines `joinInl α β` with `joinInr β α`. -/
theorem joinSwap_comp_joinInl (α : U → X) (β : V → X) :
    ⇑(joinSwap α β) ∘ joinInl α β = joinInr β α := rfl

/-- `joinSwap α β` intertwines `joinInr α β` with `joinInl β α`. -/
theorem joinSwap_comp_joinInr (α : U → X) (β : V → X) :
    ⇑(joinSwap α β) ∘ joinInr α β = joinInl β α := rfl

@[simp] theorem joinMap_joinSwap {α : U → X} {β : V → X} (q : Join α β) :
    joinMap β α (joinSwap α β q) = joinMap α β q :=
  join_elim q (fun _ ↦ rfl) (fun _ ↦ rfl)

/-- The symmetry diffeomorphism `joinSwap α β` commutes with the canonical maps to `X`. -/
theorem joinMap_comp_joinSwap (α : U → X) (β : V → X) :
    joinMap β α ∘ joinSwap α β = joinMap α β :=
  funext joinMap_joinSwap

/-- Every plot `γ : EuclideanSpace ℝ (Fin m) → Join α β` locally factors on a Euclidean ball
parametrized by `OpenPartialHomeomorph.univBall z r` through either `joinInl α β` or
`joinInr α β`. -/
theorem locally_factor_join {α : U → X} {β : V → X} {m : ℕ}
    {γ : EuclideanSpace ℝ (Fin m) → Join α β} (hγ : IsPlot γ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ (r : ℝ) (_ : 0 < r),
      (∃ (h : EuclideanSpace ℝ (Fin m) → U), IsPlot h ∧
        joinInl α β ∘ h = γ ∘ OpenPartialHomeomorph.univBall z r) ∨
      (∃ (h : EuclideanSpace ℝ (Fin m) → V), IsPlot h ∧
        joinInr α β ∘ h = γ ∘ OpenPartialHomeomorph.univBall z r) := by
  obtain ⟨r, hr, g, hg, hEq⟩ :=
    exists_univBall_plot_lift (isSubduction_joinProj.locallyLifts hγ) z
  rcases isPlot_sum_iff.mp hg with ⟨h, hh, rfl⟩ | ⟨h, hh, rfl⟩
  · exact ⟨r, hr, Or.inl ⟨h, hh, hEq⟩⟩
  · exact ⟨r, hr, Or.inr ⟨h, hh, hEq⟩⟩

end BinaryJoin

/-! ### 3. Indexed multi-join and iterated binary join -/

section MultiJoin

variable {ι : Type*} {U : ι → Type*} {X : Type*}

/-- Generating relation for the indexed multi-join of a family `α : ∀ i, U i → X` on `Σ i, U i`:
identifies points in distinct summands that map to the same point of `X`. -/
@[expose] def multiJoinRel (α : ∀ i, U i → X) : (Σ i, U i) → (Σ i, U i) → Prop :=
  fun a b ↦ a.1 ≠ b.1 ∧ α a.1 a.2 = α b.1 b.2

/-- Equivalence form of `multiJoinRel`. -/
theorem multiJoinRel_iff (α : ∀ i, U i → X) (a b : Σ i, U i) :
    multiJoinRel α a b ↔ a.1 ≠ b.1 ∧ α a.1 a.2 = α b.1 b.2 := Iff.rfl

/-- Setoid on `Σ i, U i` generated by `multiJoinRel α`. -/
@[expose] def multiJoinSetoid (α : ∀ i, U i → X) : Setoid (Σ i, U i) :=
  Relation.EqvGen.setoid (multiJoinRel α)

/-- Indexed multi-join of a family of maps `α : ∀ i, U i → X`, defined as the quotient of
`Σ i, U i` by `multiJoinSetoid α`. -/
@[expose] def MultiJoin (α : ∀ i, U i → X) : Type _ :=
  Quotient (multiJoinSetoid α)

/-- Quotient diffeology on `MultiJoin α` coinduced by the projection from `Σ i, U i`. -/
instance instDiffeologicalSpaceMultiJoin [∀ i, DiffeologicalSpace (U i)]
    {α : ∀ i, U i → X} : DiffeologicalSpace (MultiJoin α) :=
  TauCeti.Diffeology.instDiffeologicalSpaceQuotient (multiJoinSetoid α)

/-- Canonical quotient projection `(Σ i, U i) → MultiJoin α`. -/
@[expose] def multiJoinProj (α : ∀ i, U i → X) : (Σ i, U i) → MultiJoin α :=
  Quotient.mk (multiJoinSetoid α)

/-- Canonical map `U i → MultiJoin α` from the `i`-th summand. -/
@[expose] def multiJoinIn (α : ∀ i, U i → X) (i : ι) : U i → MultiJoin α :=
  fun u ↦ multiJoinProj α ⟨i, u⟩

/-- Universal descent out of `MultiJoin α`: a family of maps `f : ∀ i, U i → Z` agreeing on pairs
of points from distinct summands with equal image under `α` descends to `MultiJoin α → Z`. -/
@[expose] def multiJoinDesc {Z : Type*} {α : ∀ i, U i → X} (f : ∀ i, U i → Z)
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v) :
    MultiJoin α → Z :=
  Quotient.lift (fun s ↦ f s.1 s.2) fun a b hab ↦ by
    induction hab with
    | rel x y h => exact hf x.2 y.2 h.1 h.2
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih₁ ih₂ => exact ih₁.trans ih₂

/-- Canonical map `MultiJoin α → X` induced by the family `α`. -/
@[expose] def multiJoinMap (α : ∀ i, U i → X) : MultiJoin α → X :=
  multiJoinDesc α fun _ _ _ h ↦ h

@[elab_as_elim]
private lemma multiJoin_elim {α : ∀ i, U i → X} {motive : MultiJoin α → Prop}
    (q : MultiJoin α) (h : ∀ i (u : U i), motive (multiJoinIn α i u)) : motive q :=
  Quotient.inductionOn q fun ⟨i, u⟩ ↦ h i u

/-- Induction principle for `MultiJoin α` in terms of `multiJoinIn`. -/
theorem multiJoin_induction {α : ∀ i, U i → X} {motive : MultiJoin α → Prop}
    (q : MultiJoin α) (h : ∀ i (u : U i), motive (multiJoinIn α i u)) : motive q :=
  multiJoin_elim q h

/-- The quotient projection `multiJoinProj α` is surjective. -/
theorem multiJoinProj_surjective (α : ∀ i, U i → X) : Surjective (multiJoinProj α) :=
  Quotient.mk_surjective

/-- Points `u : U i` and `v : U j` in distinct summands with `α i u = α j v` become equal in
`MultiJoin α`. -/
theorem multiJoinIn_eq {α : ∀ i, U i → X} {i j : ι} {u : U i} {v : U j}
    (hij : i ≠ j) (h : α i u = α j v) :
    multiJoinIn α i u = multiJoinIn α j v :=
  Quotient.sound (Relation.EqvGen.rel _ _ ⟨hij, h⟩)

@[simp] theorem multiJoinDesc_multiJoinProj {Z : Type*} {α : ∀ i, U i → X}
    (f : ∀ i, U i → Z)
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v)
    (s : Σ i, U i) : multiJoinDesc f hf (multiJoinProj α s) = f s.1 s.2 := rfl

@[simp] theorem multiJoinDesc_multiJoinIn {Z : Type*} {α : ∀ i, U i → X}
    (f : ∀ i, U i → Z)
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v)
    (i : ι) (u : U i) : multiJoinDesc f hf (multiJoinIn α i u) = f i u := rfl

/-- Uniqueness of descent out of `MultiJoin α`. -/
theorem multiJoinDesc_unique {Z : Type*} {α : ∀ i, U i → X} {f : ∀ i, U i → Z}
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v)
    {φ : MultiJoin α → Z} (hφ : ∀ i (u : U i), φ (multiJoinIn α i u) = f i u) :
    φ = multiJoinDesc f hf :=
  funext fun q ↦ multiJoin_elim q hφ

@[simp] theorem multiJoinMap_multiJoinProj {α : ∀ i, U i → X} (s : Σ i, U i) :
    multiJoinMap α (multiJoinProj α s) = α s.1 s.2 := rfl

@[simp] theorem multiJoinMap_multiJoinIn {α : ∀ i, U i → X} (i : ι) (u : U i) :
    multiJoinMap α (multiJoinIn α i u) = α i u := rfl

/-- The `i`-th triangle of the multi-join diagram: `multiJoinMap α ∘ multiJoinIn α i = α i`. -/
theorem multiJoinMap_comp_multiJoinIn {α : ∀ i, U i → X} (i : ι) :
    multiJoinMap α ∘ multiJoinIn α i = α i := rfl

variable [∀ i, DiffeologicalSpace (U i)]

/-- The quotient projection `multiJoinProj α : (Σ i, U i) → MultiJoin α` is a subduction. -/
theorem isSubduction_multiJoinProj {α : ∀ i, U i → X} :
    IsSubduction (multiJoinProj α) :=
  isSubduction_quotient_mk (multiJoinSetoid α)

/-- The quotient projection `multiJoinProj α` is smooth. -/
@[fun_prop] theorem dSmooth_multiJoinProj {α : ∀ i, U i → X} :
    DSmooth (multiJoinProj α) :=
  dSmooth_quotient_mk (multiJoinSetoid α)

/-- Each canonical map `multiJoinIn α i : U i → MultiJoin α` is smooth. -/
@[fun_prop] theorem dSmooth_multiJoinIn {α : ∀ i, U i → X} (i : ι) :
    DSmooth (multiJoinIn α i) :=
  dSmooth_multiJoinProj.comp (dSmooth_sigmaMk i)

/-- Universal smoothness characterization of `multiJoinDesc`. -/
@[simp] theorem dSmooth_multiJoinDesc_iff {Z : Type*} [DiffeologicalSpace Z]
    {α : ∀ i, U i → X} {f : ∀ i, U i → Z}
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v) :
    DSmooth (multiJoinDesc f hf) ↔ ∀ i, DSmooth (f i) :=
  (dSmooth_quotient_lift_iff _).trans dSmooth_sigma_iff

/-- `multiJoinDesc f hf` is smooth whenever every `f i` is smooth. -/
@[fun_prop] theorem dSmooth_multiJoinDesc {Z : Type*} [DiffeologicalSpace Z]
    {α : ∀ i, U i → X} {f : ∀ i, U i → Z}
    (hfs : ∀ i, DSmooth (f i))
    (hf : ∀ {i j} (u : U i) (v : U j), i ≠ j → α i u = α j v → f i u = f j v) :
    DSmooth (multiJoinDesc f hf) :=
  (dSmooth_multiJoinDesc_iff hf).mpr hfs

/-- A map out of `MultiJoin α` is smooth if and only if its composition with each `multiJoinIn α i`
is smooth. -/
theorem dSmooth_multiJoin_iff {Z : Type*} [DiffeologicalSpace Z]
    {α : ∀ i, U i → X} {φ : MultiJoin α → Z} :
    DSmooth φ ↔ ∀ i, DSmooth (φ ∘ multiJoinIn α i) :=
  (isSubduction_multiJoinProj.dSmooth_iff φ).trans dSmooth_sigma_iff

/-- The canonical map `multiJoinMap α : MultiJoin α → X` is smooth whenever each `α i` is
smooth. -/
@[fun_prop] theorem dSmooth_multiJoinMap [DiffeologicalSpace X] {α : ∀ i, U i → X}
    (hα : ∀ i, DSmooth (α i)) : DSmooth (multiJoinMap α) :=
  dSmooth_multiJoinDesc hα fun _ _ _ h ↦ h

/-- Every plot `γ : EuclideanSpace ℝ (Fin m) → MultiJoin α` locally factors on a Euclidean ball
parametrized by `OpenPartialHomeomorph.univBall z r` through `multiJoinIn α i` for some `i`. -/
theorem locally_factor_multiJoin {α : ∀ i, U i → X} {m : ℕ}
    {γ : EuclideanSpace ℝ (Fin m) → MultiJoin α} (hγ : IsPlot γ)
    (z : EuclideanSpace ℝ (Fin m)) :
    ∃ (r : ℝ) (_ : 0 < r) (i : ι) (h : EuclideanSpace ℝ (Fin m) → U i),
      IsPlot h ∧ multiJoinIn α i ∘ h = γ ∘ OpenPartialHomeomorph.univBall z r := by
  obtain ⟨r, hr, g, hg, hEq⟩ :=
    exists_univBall_plot_lift (isSubduction_multiJoinProj.locallyLifts hγ) z
  obtain ⟨i, h, hh, rfl⟩ := isPlot_sigma_iff.mp hg
  exact ⟨r, hr, i, h, hh, hEq⟩

/-- If `α : ι → OpenPlot X` is a generating family for the diffeology of `X`, then the universal
multi-join map `multiJoinMap (fun i ↦ (α i).toFun) : MultiJoin _ → X` is a subduction. -/
theorem isSubduction_multiJoinMap_of_isGeneratingFamily [DiffeologicalSpace X]
    (α : ι → OpenPlot X) (hgen : IsGeneratingFamily α) :
    IsSubduction (multiJoinMap (fun i ↦ (α i).toFun)) :=
  isSubduction_of_comp_dSmooth (g := multiJoinProj (fun i ↦ (α i).toFun))
    dSmooth_multiJoinProj
    (dSmooth_multiJoinMap fun i ↦ (α i).dSmooth_toFun)
    (isSubduction_sigma_of_isGeneratingFamily α hgen)

end MultiJoin

section IterJoin

universe u v

/-- Recursive pair `(IterJoin α, iterJoinMap α)` constructing the iterated binary join and its
canonical map to `X` simultaneously by induction on `n`. -/
@[expose] def iterJoinPair {X : Type v} :
    (n : ℕ) → {U : Fin (n + 1) → Type u} → (∀ i, U i → X) → (T : Type u) × (T → X)
  | 0, U, α => ⟨U 0, α 0⟩
  | n + 1, _, α =>
      let prev := iterJoinPair n (fun i : Fin (n + 1) ↦ α i.castSucc)
      ⟨Join prev.2 (α (Fin.last (n + 1))), joinMap prev.2 (α (Fin.last (n + 1)))⟩

/-- Iterated binary join `U 0 * U 1 * ⋯ * U n` of a nonempty finite family of maps
`α : ∀ i : Fin (n + 1), U i → X`, defined recursively by `IterJoin (n := 0) α = U 0` and
`IterJoin (n := n + 1) α = Join (iterJoinMap (α ∘ castSucc)) (α (Fin.last (n + 1)))`. -/
@[expose] def IterJoin {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v} (α : ∀ i, U i → X) :
    Type u :=
  (iterJoinPair n α).1

/-- Canonical map `α 0 * ⋯ * α n : IterJoin α → X` defined simultaneously with `IterJoin α`. -/
@[expose] def iterJoinMap {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v} (α : ∀ i, U i → X) :
    IterJoin α → X :=
  (iterJoinPair n α).2

/-- Recursive diffeology on `IterJoin α`, matching `U 0` at `n = 0` and `instDiffeologicalSpaceJoin`
at `n + 1`. -/
instance instDiffeologicalSpaceIterJoin :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {X : Type v} {α : ∀ i, U i → X}, DiffeologicalSpace (IterJoin α)
  | 0, _, inst, _, _ => inst 0
  | n + 1, _, inst, _, α =>
      @instDiffeologicalSpaceJoin
        (IterJoin (fun i : Fin (n + 1) ↦ α i.castSucc)) _ _
        (instDiffeologicalSpaceIterJoin (n := n) (α := fun i : Fin (n + 1) ↦ α i.castSucc))
        (inst (Fin.last (n + 1)))
        (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc))
        (α (Fin.last (n + 1)))

/-- Base case `n = 0`: `IterJoin α` is definitionally `U 0`. -/
theorem iterJoin_zero {U : Fin 1 → Type u} {X : Type v} (α : ∀ i, U i → X) :
    IterJoin α = U 0 := rfl

/-- Step case `n + 1`: `IterJoin α` is definitionally the binary join of the first `n + 1` maps
with the last map `α (Fin.last (n + 1))`. -/
theorem iterJoin_succ {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v} (α : ∀ i, U i → X) :
    IterJoin α =
      Join (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc)) (α (Fin.last (n + 1))) := rfl

/-- Base case `n = 0`: `iterJoinMap α` is definitionally `α 0`. -/
theorem iterJoinMap_zero {U : Fin 1 → Type u} {X : Type v} (α : ∀ i, U i → X) :
    iterJoinMap α = α 0 := rfl

/-- Step case `n + 1`: `iterJoinMap α` is definitionally `joinMap` of the prefix iterated join map
with `α (Fin.last (n + 1))`. -/
theorem iterJoinMap_succ {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v} (α : ∀ i, U i → X) :
    iterJoinMap α =
      joinMap (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc)) (α (Fin.last (n + 1))) := rfl

/-- Canonical map `U i → IterJoin α` from the `i`-th summand of the iterated binary join. -/
@[expose] def iterJoinIn :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v} (α : ∀ i, U i → X)
      (i : Fin (n + 1)), U i → IterJoin α
  | 0, U, _, _, i =>
      Fin.lastCases (motive := fun j ↦ U j → U 0) id (fun k ↦ k.elim0) i
  | n + 1, U, _, α, i =>
      Fin.lastCases
        (motive := fun j ↦ U j →
          Join (iterJoinMap (fun k : Fin (n + 1) ↦ α k.castSucc)) (α (Fin.last (n + 1))))
        (joinInr (iterJoinMap (fun k : Fin (n + 1) ↦ α k.castSucc)) (α (Fin.last (n + 1))))
        (fun k u ↦ joinInl (iterJoinMap (fun j : Fin (n + 1) ↦ α j.castSucc))
          (α (Fin.last (n + 1))) (iterJoinIn (fun j : Fin (n + 1) ↦ α j.castSucc) k u))
        i

@[simp] theorem iterJoinIn_zero {U : Fin 1 → Type u} {X : Type v} (α : ∀ i, U i → X) (u : U 0) :
    iterJoinIn α 0 u = u := by
  change Fin.lastCases (motive := fun j ↦ U j → U 0) id (fun k ↦ k.elim0) (Fin.last 0) u = u
  rw [Fin.lastCases_last]
  rfl

@[simp] theorem iterJoinIn_last {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v}
    (α : ∀ i, U i → X) (u : U (Fin.last (n + 1))) :
    iterJoinIn α (Fin.last (n + 1)) u =
      joinInr (iterJoinMap (fun k : Fin (n + 1) ↦ α k.castSucc)) (α (Fin.last (n + 1))) u := by
  dsimp only [iterJoinIn]
  rw [Fin.lastCases_last]

@[simp] theorem iterJoinIn_castSucc {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v}
    (α : ∀ i, U i → X) (k : Fin (n + 1)) (u : U k.castSucc) :
    iterJoinIn α k.castSucc u =
      joinInl (iterJoinMap (fun j : Fin (n + 1) ↦ α j.castSucc)) (α (Fin.last (n + 1)))
        (iterJoinIn (fun j : Fin (n + 1) ↦ α j.castSucc) k u) := by
  dsimp only [iterJoinIn]
  rw [Fin.lastCases_castSucc]

/-- Evaluating `iterJoinMap α` on `iterJoinIn α i u` recovers `α i u`. -/
@[simp] theorem iterJoinMap_iterJoinIn :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v} {α : ∀ i, U i → X}
      (i : Fin (n + 1)) (u : U i), iterJoinMap α (iterJoinIn α i u) = α i u
  | 0, _, _, _, i, u => by
      obtain rfl := Fin.eq_zero i
      simp only [iterJoinIn_zero, iterJoinMap_zero]
  | n + 1, _, _, α, i, u => by
      refine Fin.lastCases ?_ (fun k u ↦ ?_) i u
      · intro u
        rw [iterJoinIn_last]
        rfl
      · rw [iterJoinIn_castSucc]
        exact iterJoinMap_iterJoinIn (α := fun j : Fin (n + 1) ↦ α j.castSucc) k u

/-- Points in distinct summands of `IterJoin α` with equal image under `α` are equal. -/
theorem iterJoinIn_eq :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v} {α : ∀ i, U i → X}
      {i j : Fin (n + 1)} {u : U i} {v : U j},
      i ≠ j → α i u = α j v → iterJoinIn α i u = iterJoinIn α j v
  | 0, _, _, _, i, j, _, _, hij, _ =>
      absurd ((Fin.eq_zero i).trans (Fin.eq_zero j).symm) hij
  | n + 1, _, _, α, i, j, u, v, hij, huv => by
      let α' := fun k : Fin (n + 1) ↦ α k.castSucc
      refine Fin.lastCases (fun u ↦ ?_) (fun k u ↦ ?_) i u hij huv
      · refine Fin.lastCases (fun _ hij _ ↦ absurd rfl hij) (fun l v _ huv ↦ ?_) j v
        rw [iterJoinIn_last, iterJoinIn_castSucc]
        exact (joinInl_eq_joinInr (α := iterJoinMap α') (β := α (Fin.last (n + 1)))
          ((iterJoinMap_iterJoinIn (α := α') l v).trans huv.symm)).symm
      · refine Fin.lastCases (fun v _ huv ↦ ?_) (fun l v hij huv ↦ ?_) j v
        · rw [iterJoinIn_castSucc, iterJoinIn_last]
          exact joinInl_eq_joinInr (α := iterJoinMap α') (β := α (Fin.last (n + 1)))
            ((iterJoinMap_iterJoinIn (α := α') k u).trans huv)
        · rw [iterJoinIn_castSucc, iterJoinIn_castSucc]
          have hkl : k ≠ l := fun h ↦ hij (congrArg Fin.castSucc h)
          exact congrArg (joinInl (iterJoinMap α') (α (Fin.last (n + 1))))
            (iterJoinIn_eq (α := α') hkl huv)

/-- The canonical map `iterJoinMap α : IterJoin α → X` is smooth whenever every `α i` is smooth. -/
@[fun_prop] theorem dSmooth_iterJoinMap {X : Type v} [DiffeologicalSpace X] :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X}, (∀ i, DSmooth (α i)) → DSmooth (iterJoinMap α)
  | 0, _, _, _, hα => hα 0
  | n + 1, _, _, α, hα =>
      dSmooth_joinMap (α := iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc))
        (dSmooth_iterJoinMap fun i ↦ hα i.castSucc) (hα (Fin.last (n + 1)))

/-- Each canonical map `iterJoinIn α i : U i → IterJoin α` is smooth. -/
@[fun_prop] theorem dSmooth_iterJoinIn {X : Type v} :
    ∀ {n : ℕ} {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)]
      {α : ∀ i, U i → X} (i : Fin (n + 1)), DSmooth (iterJoinIn α i)
  | 0, _, _, α, i => by
      obtain rfl := Fin.eq_zero i
      have heq : iterJoinIn α 0 = id := funext (iterJoinIn_zero α)
      rw [heq]
      exact dSmooth_id
  | n + 1, _, _, α, i => by
      refine Fin.lastCases ?_ (fun k ↦ ?_) i
      · have heq : iterJoinIn α (Fin.last (n + 1)) =
            joinInr (iterJoinMap (fun j : Fin (n + 1) ↦ α j.castSucc)) (α (Fin.last (n + 1))) :=
          funext (iterJoinIn_last α)
        rw [heq]
        exact dSmooth_joinInr
      · have heq : iterJoinIn α k.castSucc =
            joinInl (iterJoinMap (fun j : Fin (n + 1) ↦ α j.castSucc)) (α (Fin.last (n + 1))) ∘
              iterJoinIn (fun j : Fin (n + 1) ↦ α j.castSucc) k :=
          funext (iterJoinIn_castSucc α k)
        rw [heq]
        exact dSmooth_joinInl.comp (dSmooth_iterJoinIn k)

end IterJoin

end Papers.arxiv_2306_06478

end

end

public section

noncomputable section

open Function Set Diffeology TauCeti.Diffeology
open scoped ContDiff Topology Diffeology

namespace Papers.arxiv_2306_06478

section IterJoinEquiv

universe u v

private def multiJoinCastSucc {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v}
    (α : ∀ i, U i → X) :
    MultiJoin (fun i : Fin (n + 1) ↦ α i.castSucc) → MultiJoin α :=
  multiJoinDesc (fun i ↦ multiJoinIn α i.castSucc) fun _ _ hij h ↦
    multiJoinIn_eq (fun heq ↦ hij (Fin.castSucc_injective (n + 1) heq)) h

private lemma multiJoinMap_multiJoinCastSucc {n : ℕ} {U : Fin (n + 2) → Type u} {X : Type v}
    (α : ∀ i, U i → X) (z : MultiJoin (fun i : Fin (n + 1) ↦ α i.castSucc)) :
    multiJoinMap α (multiJoinCastSucc α z) =
      multiJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc) z :=
  multiJoin_elim z fun _ _ ↦ rfl

private lemma dSmooth_multiJoinCastSucc {n : ℕ} {U : Fin (n + 2) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X) :
    DSmooth (multiJoinCastSucc α) :=
  dSmooth_multiJoinDesc (fun i ↦ dSmooth_multiJoinIn i.castSucc) fun _ _ hij h ↦
    multiJoinIn_eq (fun heq ↦ hij (Fin.castSucc_injective (n + 1) heq)) h

private def multiJoinToIterJoin {n : ℕ} {U : Fin (n + 1) → Type u} {X : Type v}
    (α : ∀ i, U i → X) : MultiJoin α → IterJoin α :=
  multiJoinDesc (iterJoinIn α) fun _ _ hij h ↦ iterJoinIn_eq hij h

private def iterJoinToMultiJoinAux {X : Type v} :
    ∀ (n : ℕ) {U : Fin (n + 1) → Type u} (α : ∀ i, U i → X),
      { f : IterJoin α → MultiJoin α // ∀ x, multiJoinMap α (f x) = iterJoinMap α x }
  | 0, _, α => ⟨multiJoinIn α 0, fun _ ↦ rfl⟩
  | n + 1, _, α =>
      let α' := fun i : Fin (n + 1) ↦ α i.castSucc
      let prev := iterJoinToMultiJoinAux n α'
      let hcompat : ∀ p : Pullback (iterJoinMap α') (α (Fin.last (n + 1))),
          multiJoinCastSucc α (prev.1 p.1.1) = multiJoinIn α (Fin.last (n + 1)) p.1.2 := fun p ↦ by
        obtain ⟨⟨i, u⟩, hiu⟩ := multiJoinProj_surjective α' (prev.1 p.1.1)
        have hmap := prev.2 p.1.1
        rw [← hiu] at hmap ⊢
        exact multiJoinIn_eq (Fin.castSucc_ne_last i) (hmap.trans p.2)
      ⟨joinDesc (multiJoinCastSucc α ∘ prev.1) (multiJoinIn α (Fin.last (n + 1))) hcompat, fun x ↦
        join_elim (α := iterJoinMap α') (β := α (Fin.last (n + 1))) x (fun y ↦ by
          change multiJoinMap α (multiJoinCastSucc α (prev.1 y)) = iterJoinMap α' y
          rw [multiJoinMap_multiJoinCastSucc, prev.2 y]) (fun _ ↦ rfl)⟩

private lemma iterJoinToMultiJoinAux_iterJoinIn {X : Type v} :
    ∀ (n : ℕ) {U : Fin (n + 1) → Type u} (α : ∀ i, U i → X) (i : Fin (n + 1)) (u : U i),
      (iterJoinToMultiJoinAux n α).1 (iterJoinIn α i u) = multiJoinIn α i u
  | 0, _, α, i, u => by
      obtain rfl := Fin.eq_zero i
      rw [iterJoinIn_zero]
      rfl
  | n + 1, _, α, i, u => by
      refine Fin.lastCases ?_ (fun k u ↦ ?_) i u
      · intro u
        rw [iterJoinIn_last]
        rfl
      · rw [iterJoinIn_castSucc]
        change multiJoinCastSucc α ((iterJoinToMultiJoinAux n
            (fun j : Fin (n + 1) ↦ α j.castSucc)).1
            (iterJoinIn (fun j : Fin (n + 1) ↦ α j.castSucc) k u)) =
          multiJoinIn α k.castSucc u
        rw [iterJoinToMultiJoinAux_iterJoinIn n]
        rfl

private lemma multiJoinToIterJoin_multiJoinCastSucc {n : ℕ} {U : Fin (n + 2) → Type u}
    {X : Type v} (α : ∀ i, U i → X)
    (z : MultiJoin (fun i : Fin (n + 1) ↦ α i.castSucc)) :
    multiJoinToIterJoin α (multiJoinCastSucc α z) =
      joinInl (iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc)) (α (Fin.last (n + 1)))
        (multiJoinToIterJoin (fun i : Fin (n + 1) ↦ α i.castSucc) z) :=
  multiJoin_elim z fun k u ↦ by
    change iterJoinIn α k.castSucc u = _
    rw [iterJoinIn_castSucc]
    rfl

private lemma multiJoinToIterJoin_iterJoinToMultiJoinAux {X : Type v} :
    ∀ (n : ℕ) {U : Fin (n + 1) → Type u} (α : ∀ i, U i → X) (x : IterJoin α),
      multiJoinToIterJoin α ((iterJoinToMultiJoinAux n α).1 x) = x
  | 0, _, α, x => iterJoinIn_zero α x
  | n + 1, _, α, x => by
      let α' := fun i : Fin (n + 1) ↦ α i.castSucc
      refine join_elim (α := iterJoinMap α') (β := α (Fin.last (n + 1))) x
        (fun y ↦ ?_) (fun v ↦ iterJoinIn_last α v)
      change multiJoinToIterJoin α (multiJoinCastSucc α ((iterJoinToMultiJoinAux n α').1 y)) = _
      rw [multiJoinToIterJoin_multiJoinCastSucc, multiJoinToIterJoin_iterJoinToMultiJoinAux n]

private lemma dSmooth_iterJoinToMultiJoinAux {X : Type v} :
    ∀ (n : ℕ) {U : Fin (n + 1) → Type u} [∀ i, DiffeologicalSpace (U i)] (α : ∀ i, U i → X),
      DSmooth (iterJoinToMultiJoinAux n α).1
  | 0, _, _, _ => dSmooth_multiJoinIn 0
  | n + 1, _, _, α => by
      dsimp only [iterJoinToMultiJoinAux]
      exact dSmooth_joinDesc (α := iterJoinMap (fun i : Fin (n + 1) ↦ α i.castSucc))
        ((dSmooth_multiJoinCastSucc α).comp (dSmooth_iterJoinToMultiJoinAux n _))
        (dSmooth_multiJoinIn (Fin.last (n + 1))) _

/-- Canonical diffeomorphism `IterJoin α ≃ᵈ MultiJoin α` identifying the recursively iterated
binary join with the indexed multi-join over `Fin (n + 1)`. -/
def iterJoinEquivMultiJoin {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X) :
    IterJoin α ≃ᵈ MultiJoin α where
  toFun := (iterJoinToMultiJoinAux n α).1
  invFun := multiJoinToIterJoin α
  left_inv := multiJoinToIterJoin_iterJoinToMultiJoinAux n α
  right_inv q := by exact multiJoin_elim q (iterJoinToMultiJoinAux_iterJoinIn n α)
  dSmooth_toFun := dSmooth_iterJoinToMultiJoinAux n α
  dSmooth_invFun := dSmooth_multiJoinDesc (fun i ↦ dSmooth_iterJoinIn i) _

@[simp] theorem iterJoinEquivMultiJoin_iterJoinIn {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X)
    (i : Fin (n + 1)) (u : U i) :
    iterJoinEquivMultiJoin α (iterJoinIn α i u) = multiJoinIn α i u :=
  iterJoinToMultiJoinAux_iterJoinIn n α i u

@[simp] theorem iterJoinEquivMultiJoin_symm_multiJoinIn {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X)
    (i : Fin (n + 1)) (u : U i) :
    (iterJoinEquivMultiJoin α).symm (multiJoinIn α i u) = iterJoinIn α i u := by
  rfl

@[simp] theorem multiJoinMap_iterJoinEquivMultiJoin {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X) (x : IterJoin α) :
    multiJoinMap α (iterJoinEquivMultiJoin α x) = iterJoinMap α x :=
  (iterJoinToMultiJoinAux n α).2 x

/-- The diffeomorphism `iterJoinEquivMultiJoin α` commutes with the canonical maps to `X`. -/
theorem multiJoinMap_comp_iterJoinEquivMultiJoin {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X) :
    multiJoinMap α ∘ iterJoinEquivMultiJoin α = iterJoinMap α :=
  funext (multiJoinMap_iterJoinEquivMultiJoin α)

@[simp] theorem iterJoinMap_iterJoinEquivMultiJoin_symm {n : ℕ} {U : Fin (n + 1) → Type u}
    [∀ i, DiffeologicalSpace (U i)] {X : Type v} (α : ∀ i, U i → X) (y : MultiJoin α) :
    iterJoinMap α ((iterJoinEquivMultiJoin α).symm y) = multiJoinMap α y :=
  multiJoin_elim y fun i u ↦ iterJoinMap_iterJoinIn i u

/-- If `α : Fin (n + 1) → OpenPlot X` is a finite generating family for the diffeology of `X`, then
the iterated binary join map `iterJoinMap (fun i ↦ (α i).toFun)` is a subduction. -/
theorem isSubduction_iterJoinMap_of_isGeneratingFamily {X : Type v} [DiffeologicalSpace X]
    {n : ℕ} (α : Fin (n + 1) → OpenPlot X) (hgen : IsGeneratingFamily α) :
    IsSubduction (iterJoinMap (fun i ↦ (α i).toFun)) := by
  rw [← multiJoinMap_comp_iterJoinEquivMultiJoin (fun i ↦ (α i).toFun)]
  exact isSubduction_comp_dDiffeomorph
    (isSubduction_multiJoinMap_of_isGeneratingFamily α hgen)
    (iterJoinEquivMultiJoin (fun i ↦ (α i).toFun))

end IterJoinEquiv

end Papers.arxiv_2306_06478
