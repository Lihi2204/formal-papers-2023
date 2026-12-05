module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yoshito Ishiki, "Uniqueness and homogeneity
   of non-separable Urysohn universal ultrametric spaces", arXiv:2302.00306,
   https://arxiv.org/abs/2302.00306. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_00306.Petaloid

import Mathlib.Data.Finset.Lattice.Fold

/-!
# Cofunction ultrametric spaces $(G(R, \omega_0), \vartriangle)$ (Section 4)

This module formalizes Example (4) in Section 4 of Yoshito Ishiki, *Uniqueness and homogeneity of
non-separable Urysohn universal ultrametric spaces* (`arXiv:2302.00306`): the space
`(G(R, ω₀), △)` of functions `f : R → ℕ` sending `0 ↦ 0` whose support `{0} ∪ {x ∈ R | f x ≠ 0}`
is tenuous, equipped with the maximum-difference ultrametric `△`.

## Main declarations

* `Cofunction`: elements of `G(R, ω₀)`.
* `cofunctionDist_eq_iff` (`clm:sub`): characterization `r = △(f, g) ↔ f(r) ≠ g(r)` and
  `f(x) = g(x)` for all `x > r`.
* `isUrysohnUniversalUltrametric_cofunction` (`thm:univ4` (4)): `(G(R, ω₀), △)` is an
  $R$-Urysohn universal ultrametric space (and separable when `R` is countable).
* `isPetaloid_cofunction` (`thm:petaloidexam` (4)): `(G(R, ω₀), △)` is $R$-petaloid with pieces
  `Π_{G(R, ω₀)}(S) = G(S, ω₀)`.

## Source correspondence

* Section 4 (`Unique.tex`, lines 1653–1667): `Cofunction`, `instMetricSpaceCofunction`.
* Theorem `thm:univ4` (4) (`Unique.tex`, lines 1700–1703):
  `isUrysohnUniversalUltrametric_cofunction`.
* Claim `clm:sub` (`Unique.tex`, lines 1756–1766): `cofunctionDist_eq_iff`.
* Theorem `thm:petaloidexam` (4) (`Unique.tex`, lines 1736–1792): `isPetaloid_cofunction`.

## Formalization Notes

See `README.md#formalization-notes` for a note on the auxiliary element `g` defined in
`Unique.tex`, lines 1777–1785 (`g(r) = f(r) + 1` places `g` outside `G(S, ω₀)` since `r ∉ S`,
repaired here by setting `g(r) = 0`).
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

/-- Helper criterion reducing $\mathscr{N}(R)$-injectivity (`IsFiniteRUltrametricInjective`) to
single-point isometric extensions. -/
theorem isFiniteRUltrametricInjective_of_onePoint
    {R : Set ℝ}
    {X : Type*} [MetricSpace X] (_hX_nonempty : Nonempty X)
    (hone : ∀ (A : Type) [Fintype A] [MetricSpace A] [IsUltrametricDist A],
      IsRValuedDist R A →
      ∀ (r : A → ℝ),
        (∀ a : A, r a ∈ R) →
        (∀ a b : A, r a ≤ max (dist a b) (r b)) →
        (∀ a b : A, dist a b ≤ max (r a) (r b)) →
        ∀ (ψ : A → X), Isometry ψ →
        ∃ x₀ : X, ∀ a : A, dist (ψ a) x₀ = r a) :
    IsFiniteRUltrametricInjective R X := by
  classical
  rw [isFiniteRUltrametricInjective_iff]
  intro A B _ _ _ _ _ _ hA hB φ ψ hφ hψ
  suffices h : ∀ (n : ℕ) (A₀ : Type) [Fintype A₀] [MetricSpace A₀] [IsUltrametricDist A₀],
      IsRValuedDist R A₀ →
      ∀ (φ₀ : A₀ → B) (ψ₀ : A₀ → X), Isometry φ₀ → Isometry ψ₀ →
      Fintype.card { b : B // b ∉ Set.range φ₀ } = n →
      ∃ θ : B → X, Isometry θ ∧ ∀ a : A₀, θ (φ₀ a) = ψ₀ a from
    h (Fintype.card { b : B // b ∉ Set.range φ }) A hA φ ψ hφ hψ rfl
  intro n
  induction n with
  | zero =>
    intro A₀ _ _ _ _ φ₀ ψ₀ hφ₀ hψ₀ hcard
    have hsurj : Function.Surjective φ₀ := by
      intro b
      by_contra hb
      have hpos : 0 < Fintype.card { b : B // b ∉ Set.range φ₀ } :=
        Fintype.card_pos_iff.mpr ⟨⟨b, hb⟩⟩
      omega
    let e : A₀ ≃ B := Equiv.ofBijective φ₀ ⟨hφ₀.injective, hsurj⟩
    refine ⟨ψ₀ ∘ e.symm, Isometry.of_dist_eq fun b₁ b₂ ↦ ?_, fun a ↦ ?_⟩
    · rw [Function.comp_apply, Function.comp_apply, hψ₀.dist_eq]
      have h1 : dist (φ₀ (e.symm b₁)) (φ₀ (e.symm b₂)) = dist (e.symm b₁) (e.symm b₂) :=
        hφ₀.dist_eq _ _
      have he1 : φ₀ (e.symm b₁) = b₁ := e.apply_symm_apply b₁
      have he2 : φ₀ (e.symm b₂) = b₂ := e.apply_symm_apply b₂
      rwa [he1, he2, eq_comm] at h1
    · change ψ₀ (e.symm (e a)) = ψ₀ a
      rw [e.symm_apply_apply]
  | succ k ih =>
    intro A₀ _ _ _ hA₀ φ₀ ψ₀ hφ₀ hψ₀ hcard
    have hpos : 0 < Fintype.card { b : B // b ∉ Set.range φ₀ } := by omega
    obtain ⟨⟨b₀, hb₀⟩⟩ := Fintype.card_pos_iff.mp hpos
    let r : A₀ → ℝ := fun a ↦ dist (φ₀ a) b₀
    have hr_mem : ∀ a : A₀, r a ∈ R := fun a ↦ isRValuedDist_iff.mp hB (φ₀ a) b₀
    have hr_tri₁ : ∀ a c : A₀, r a ≤ max (dist a c) (r c) := fun a c ↦ by
      dsimp [r]
      rw [← hφ₀.dist_eq a c]
      exact dist_triangle_max (φ₀ a) (φ₀ c) b₀
    have hr_tri₂ : ∀ a c : A₀, dist a c ≤ max (r a) (r c) := fun a c ↦ by
      dsimp [r]
      rw [← hφ₀.dist_eq a c]
      exact (dist_triangle_max (φ₀ a) b₀ (φ₀ c)).trans (by rw [dist_comm b₀ (φ₀ c)])
    obtain ⟨x₀, hx₀⟩ := hone A₀ hA₀ r hr_mem hr_tri₁ hr_tri₂ ψ₀ hψ₀
    let φ₁ : A₀ ⊕ Unit → B := Sum.elim φ₀ (fun _ ↦ b₀)
    let ψ₁ : A₀ ⊕ Unit → X := Sum.elim ψ₀ (fun _ ↦ x₀)
    have hφ₁_inj : Function.Injective φ₁ := by
      rintro (a | ⟨⟩) (c | ⟨⟩) h
      · exact congrArg Sum.inl (hφ₀.injective h)
      · exact (hb₀ ⟨a, h⟩).elim
      · exact (hb₀ ⟨c, h.symm⟩).elim
      · rfl
    let mA₁ : MetricSpace (A₀ ⊕ Unit) := MetricSpace.induced φ₁ hφ₁_inj inferInstance
    have huA₁ : @IsUltrametricDist (A₀ ⊕ Unit) mA₁.toDist :=
      ⟨fun u v w ↦ dist_triangle_max (φ₁ u) (φ₁ v) (φ₁ w)⟩
    have hrA₁ : @IsRValuedDist R (A₀ ⊕ Unit) mA₁.toDist :=
      isRValuedDist_iff.mpr fun u v ↦ isRValuedDist_iff.mp hB (φ₁ u) (φ₁ v)
    have hφ₁' : @Isometry (A₀ ⊕ Unit) B mA₁.toPseudoEMetricSpace
        PseudoMetricSpace.toPseudoEMetricSpace φ₁ :=
      Isometry.of_dist_eq fun _ _ ↦ rfl
    have hψ₁' : @Isometry (A₀ ⊕ Unit) X mA₁.toPseudoEMetricSpace
        PseudoMetricSpace.toPseudoEMetricSpace ψ₁ :=
      Isometry.of_dist_eq fun u v ↦ by
        change dist (ψ₁ u) (ψ₁ v) = dist (φ₁ u) (φ₁ v)
        dsimp [ψ₁, φ₁]
        rcases u with a | ⟨⟩ <;> rcases v with c | ⟨⟩
        · simp only [Sum.elim_inl]; exact (hψ₀.dist_eq a c).trans (hφ₀.dist_eq a c).symm
        · simp only [Sum.elim_inl, Sum.elim_inr]; exact hx₀ a
        · simp only [Sum.elim_inl, Sum.elim_inr]
          rw [dist_comm x₀ (ψ₀ c), hx₀ c, dist_comm b₀ (φ₀ c)]
        · simp
    have hrange₁ : Set.range φ₁ = insert b₀ (Set.range φ₀) := by
      ext b
      simp only [Set.mem_range, Sum.exists, φ₁, Sum.elim_inl, Sum.elim_inr, exists_const,
        Set.mem_insert_iff]
      tauto
    have hcard₁ : Fintype.card { b : B // b ∉ Set.range φ₁ } = k := by
      let emb : { b : B // b ∉ Set.range φ₁ } ↪ { b : B // b ∉ Set.range φ₀ } :=
        ⟨fun b ↦ ⟨b.1, fun hb ↦ b.2 (by simp only [hrange₁, Set.mem_insert_iff]; exact Or.inr hb)⟩,
         fun b₁ b₂ h ↦ Subtype.ext (congrArg (fun z : { b : B // b ∉ Set.range φ₀ } ↦ (z : B)) h)⟩
      have hcompl : ∀ y : { b : B // b ∉ Set.range φ₀ },
          y ∉ Set.range emb ↔ y = ⟨b₀, hb₀⟩ := by
        intro y
        simp only [Set.mem_range, emb, Subtype.exists, hrange₁,
          Set.mem_insert_iff, not_or]
        constructor
        · intro h
          apply Subtype.ext
          by_contra hy0
          exact h ⟨y.1, ⟨hy0, y.2⟩, Subtype.ext rfl⟩
        · rintro rfl ⟨z, ⟨hz0, _⟩, hzb⟩
          exact hz0 (congrArg Subtype.val hzb)
      have hcard_sum : Fintype.card { b : B // b ∉ Set.range φ₁ } + 1 =
          Fintype.card { b : B // b ∉ Set.range φ₀ } := by
        have h1 := Fintype.card_subtype_compl (fun y : { b : B // b ∉ Set.range φ₀ } ↦
          y ∈ Set.range emb)
        rw [← Fintype.card_of_bijective (Equiv.ofInjective emb emb.injective).bijective] at h1
        have h2 : Fintype.card { y : { b : B // b ∉ Set.range φ₀ } // y ∉ Set.range emb } = 1 := by
          rw [Fintype.card_eq_one_iff]
          refine ⟨⟨⟨b₀, hb₀⟩, (hcompl ⟨b₀, hb₀⟩).mpr rfl⟩, fun z ↦ ?_⟩
          apply Subtype.ext
          exact (hcompl z.1).mp z.2
        omega
      omega
    obtain ⟨θ, hθ_iso, hθ_ext⟩ :=
      @ih (A₀ ⊕ Unit) inferInstance mA₁ huA₁ hrA₁ φ₁ ψ₁ hφ₁' hψ₁' hcard₁
    exact ⟨θ, hθ_iso, fun a ↦ hθ_ext (Sum.inl a)⟩

/-- **Section 4 (`Unique.tex`, lines 1653–1658)**:
`Cofunction R` is the space $G(R, \omega_0)$ of functions `f : R → ℕ` such that `f(0) = 0` and
`{0} ∪ {x ∈ R | f(x) ≠ 0}` is tenuous. -/
structure Cofunction (R : Set ℝ) where
  /-- Underlying function `R → ℕ`. -/
  toFun : R → ℕ
  /-- Vanishes at `0 ∈ R`. -/
  map_zero : ∀ h0 : (0 : ℝ) ∈ R, toFun ⟨0, h0⟩ = 0
  /-- The support union `{0}` is a tenuous subset of `ℝ`. -/
  isTenuous_support : IsTenuous ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, toFun ⟨x, hx⟩ ≠ 0 })

@[ext]
lemma Cofunction.ext {R : Set ℝ} {f g : Cofunction R}
    (h : ∀ x : R, f.toFun x = g.toFun x) : f = g := by
  cases f
  cases g
  congr
  funext x
  exact h x

/-- The zero element of `Cofunction R`. -/
def Cofunction.zero (R : Set ℝ) : Cofunction R where
  toFun := fun _ ↦ 0
  map_zero := fun _ ↦ rfl
  isTenuous_support := by
    have heq : ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, (0 : ℕ) ≠ 0 }) = {(0 : ℝ)} := by
      ext x; simp
    rw [heq]
    exact isTenuous_iff.mpr (Or.inl (Set.finite_singleton 0))

/-- Support union `{0}` of `f : Cofunction R`. -/
def Cofunction.supportSet {R : Set ℝ} (f : Cofunction R) : Set ℝ :=
  {(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, f.toFun ⟨x, hx⟩ ≠ 0 }

/-- Difference locus `{r ∈ R | f(r) ≠ g(r)}`. -/
def cofunctionDiffSet {R : Set ℝ} (f g : Cofunction R) : Set ℝ :=
  { r : ℝ | ∃ hr : r ∈ R, f.toFun ⟨r, hr⟩ ≠ g.toFun ⟨r, hr⟩ }

lemma cofunctionDiffSet_subset_union {R : Set ℝ} (f g : Cofunction R) :
    cofunctionDiffSet f g ⊆ f.supportSet ∪ g.supportSet := by
  rintro r ⟨hr, hne⟩
  by_cases hf : f.toFun ⟨r, hr⟩ = 0
  · exact Or.inr (Or.inr ⟨hr, fun hg ↦ hne (hf.trans hg.symm)⟩)
  · exact Or.inl (Or.inr ⟨hr, hf⟩)

lemma isTenuous_insert_zero_cofunctionDiffSet {R : Set ℝ} (hR : IsRangeSet R) (f g : Cofunction R) :
    IsTenuous (insert (0 : ℝ) (cofunctionDiffSet f g)) := by
  have hunion : IsTenuous (f.supportSet ∪ g.supportSet) :=
    isTenuous_union f.isTenuous_support (by
      rintro x (rfl | ⟨hx, _⟩)
      · exact le_rfl
      · exact hR.nonneg hx) g.isTenuous_support (by
      rintro x (rfl | ⟨hx, _⟩)
      · exact le_rfl
      · exact hR.nonneg hx)
  have hunion_nonneg : f.supportSet ∪ g.supportSet ⊆ Set.Ici 0 := by
    rintro x ((rfl | ⟨hx, _⟩) | (rfl | ⟨hx, _⟩))
    · exact le_rfl
    · exact hR.nonneg hx
    · exact le_rfl
    · exact hR.nonneg hx
  refine hunion.rangeSubset hunion_nonneg ?_ (Set.mem_insert 0 _)
  rintro x (rfl | hx)
  · exact Or.inl (Or.inl rfl)
  · exact cofunctionDiffSet_subset_union f g hx

/-- The ultrametric `△(f, g)` on `Cofunction R`: `0` if `f = g`, otherwise the maximum element of
`{r ∈ R | f(r) ≠ g(r)}`. -/
noncomputable def cofunctionDist {R : Set ℝ} (f g : Cofunction R) : ℝ := by
  classical
  exact if f = g then 0 else sSup (cofunctionDiffSet f g)

lemma cofunctionDist_isGreatest {R : Set ℝ} (hR : IsRangeSet R) {f g : Cofunction R}
    (hne : f ≠ g) : IsGreatest (cofunctionDiffSet f g) (cofunctionDist f g) := by
  classical
  have hne_set : (cofunctionDiffSet f g).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    apply hne
    ext ⟨r, hr⟩
    by_contra hval
    have hmem : r ∈ cofunctionDiffSet f g := ⟨hr, hval⟩
    rw [hemp] at hmem
    exact hmem
  obtain ⟨r₀, hr₀⟩ := hne_set
  have hr₀_pos : 0 < r₀ := by
    rcases hr₀ with ⟨hr₀R, hval₀⟩
    have hne0 : r₀ ≠ 0 := by
      intro h0
      subst h0
      rw [f.map_zero hr₀R, g.map_zero hr₀R] at hval₀
      exact hval₀ rfl
    exact lt_of_le_of_ne (hR.nonneg hr₀R) hne0.symm
  have hins_nonneg : insert (0 : ℝ) (cofunctionDiffSet f g) ⊆ Set.Ici 0 := by
    rintro x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  obtain ⟨m, _, hm⟩ := exists_isGreatest_of_isTenuous
    (isTenuous_insert_zero_cofunctionDiffSet hR f g) hins_nonneg Set.Subset.rfl
    (Set.insert_nonempty 0 _)
  have hm_pos : 0 < m := lt_of_lt_of_le hr₀_pos (hm.2 (Set.mem_insert_of_mem 0 hr₀))
  have hm_mem : m ∈ cofunctionDiffSet f g := by
    rcases hm.1 with rfl | hm'
    · exact (lt_irrefl (0 : ℝ) hm_pos).elim
    · exact hm'
  have hm_gr : IsGreatest (cofunctionDiffSet f g) m :=
    ⟨hm_mem, fun y hy ↦ hm.2 (Set.mem_insert_of_mem 0 hy)⟩
  have hsup : sSup (cofunctionDiffSet f g) = m := hm_gr.csSup_eq
  dsimp [cofunctionDist]
  rw [ite_eq_right hne, hsup]
  exact hm_gr

lemma cofunctionDist_pos {R : Set ℝ} (hR : IsRangeSet R) {f g : Cofunction R} (hne : f ≠ g) :
    0 < cofunctionDist f g := by
  have hm := (cofunctionDist_isGreatest hR hne).1
  rcases hm with ⟨hr, hval⟩
  have hne0 : cofunctionDist f g ≠ 0 := by
    intro h0
    have hr0 : (⟨cofunctionDist f g, hr⟩ : R) = ⟨0, h0 ▸ hr⟩ := Subtype.ext h0
    rw [hr0, f.map_zero (h0 ▸ hr), g.map_zero (h0 ▸ hr)] at hval
    exact hval rfl
  exact lt_of_le_of_ne (hR.nonneg hr) hne0.symm

lemma cofunctionDist_mem_R {R : Set ℝ} (hR : IsRangeSet R) (f g : Cofunction R) :
    cofunctionDist f g ∈ R := by
  classical
  by_cases hfg : f = g
  · dsimp [cofunctionDist]; rw [ite_eq_left hfg]; exact hR.zero_mem
  · exact (cofunctionDist_isGreatest hR hfg).1.1

lemma cofunctionDist_triangle_max {R : Set ℝ} (hR : IsRangeSet R) (f g h : Cofunction R) :
    cofunctionDist f h ≤ max (cofunctionDist f g) (cofunctionDist g h) := by
  classical
  by_cases hfh : f = h
  · dsimp [cofunctionDist]
    rw [ite_eq_left hfh]
    by_cases hfg : f = g
    · rw [ite_eq_left hfg]; positivity
    · exact le_max_of_le_left (cofunctionDist_pos hR hfg).le
  · have hm := (cofunctionDist_isGreatest hR hfh).1
    rcases hm with ⟨hr, hval⟩
    by_cases hfg_val : f.toFun ⟨cofunctionDist f h, hr⟩ = g.toFun ⟨cofunctionDist f h, hr⟩
    · have hgh_val : g.toFun ⟨cofunctionDist f h, hr⟩ ≠ h.toFun ⟨cofunctionDist f h, hr⟩ :=
        fun h1 ↦ hval (hfg_val.trans h1)
      have hgh_ne : g ≠ h := fun h1 ↦ hgh_val (by subst h1; rfl)
      exact le_max_of_le_right ((cofunctionDist_isGreatest hR hgh_ne).2 ⟨hr, hgh_val⟩)
    · have hfg_ne : f ≠ g := fun h1 ↦ hfg_val (by subst h1; rfl)
      exact le_max_of_le_left ((cofunctionDist_isGreatest hR hfg_ne).2 ⟨hr, hfg_val⟩)

/-- Construct the `MetricSpace (Cofunction R)` instance for any range set `R`. -/
@[instance_reducible]
noncomputable def metricSpaceCofunction {R : Set ℝ} (hR : IsRangeSet R) :
    MetricSpace (Cofunction R) where
  dist := cofunctionDist
  dist_self f := by classical dsimp [cofunctionDist]; rw [ite_eq_left rfl]
  dist_comm f g := by
    classical
    by_cases hfg : f = g
    · subst hfg; rfl
    · have hgf : g ≠ f := Ne.symm hfg
      dsimp [cofunctionDist]
      rw [ite_eq_right hfg, ite_eq_right hgf]
      congr 1
      ext r
      simp only [cofunctionDiffSet, Set.mem_ofPred_eq, ne_comm]
  dist_triangle f g h :=
    (cofunctionDist_triangle_max hR f g h).trans
      (max_le_add_of_nonneg
        (by classical by_cases hfg : f = g
            · dsimp [cofunctionDist]; rw [ite_eq_left hfg]
            · exact (cofunctionDist_pos hR hfg).le)
        (by classical by_cases hgh : g = h
            · dsimp [cofunctionDist]; rw [ite_eq_left hgh]
            · exact (cofunctionDist_pos hR hgh).le))
  eq_of_dist_eq_zero {f g} h := by
    by_contra hfg
    exact (cofunctionDist_pos hR hfg).ne' h

lemma isUltrametricDist_cofunction {R : Set ℝ} (hR : IsRangeSet R) :
    @IsUltrametricDist (Cofunction R) (metricSpaceCofunction hR).toDist :=
  @IsUltrametricDist.mk (Cofunction R) (metricSpaceCofunction hR).toDist
    (cofunctionDist_triangle_max hR)

lemma isRValuedDist_cofunction {R : Set ℝ} (hR : IsRangeSet R) :
    @IsRValuedDist R (Cofunction R) (metricSpaceCofunction hR).toDist :=
  (@isRValuedDist_iff R (Cofunction R) (metricSpaceCofunction hR).toDist).mpr
    fun f g ↦ cofunctionDist_mem_R hR f g

/-- **Claim `clm:sub` (`Unique.tex`, lines 1756–1766)**:
For `r ∈ R \ {0}` and `f, g : Cofunction R`, `r = △(f, g)` if and only if `f(r) ≠ g(r)` and
`f(x) = g(x)` whenever `r < x`. -/
theorem cofunctionDist_eq_iff {R : Set ℝ} (hR : IsRangeSet R)
    {r : ℝ} (hr : r ∈ R \ {(0 : ℝ)}) (f g : Cofunction R) :
    r = @dist (Cofunction R) (metricSpaceCofunction hR).toDist f g ↔
      f.toFun ⟨r, hr.1⟩ ≠ g.toFun ⟨r, hr.1⟩ ∧
        ∀ (x : ℝ) (hx : x ∈ R), r < x → f.toFun ⟨x, hx⟩ = g.toFun ⟨x, hx⟩ := by
  classical
  let _ := metricSpaceCofunction hR
  change r = cofunctionDist f g ↔ _
  constructor
  · intro heq
    have hfg : f ≠ g := by
      intro hfg
      dsimp [cofunctionDist] at heq
      rw [ite_eq_left hfg] at heq
      exact hr.2 heq
    have hgr := cofunctionDist_isGreatest hR hfg
    rw [← heq] at hgr
    refine ⟨hgr.1.2, fun x hx hrx ↦ ?_⟩
    by_contra hval
    exact not_lt_of_ge (hgr.2 ⟨hx, hval⟩) hrx
  · rintro ⟨hfr, hgt⟩
    have hfg : f ≠ g := fun h ↦ hfr (by subst h; rfl)
    have hgr := cofunctionDist_isGreatest hR hfg
    apply le_antisymm
    · exact hgr.2 ⟨hr.1, hfr⟩
    · by_contra hlt
      push Not at hlt
      exact hgr.1.2 (hgt _ hgr.1.1 hlt)

/-- `(G(R, ω₀), △)` is separable whenever `R` is countable (`thm:univ4` (4)). -/
theorem separableSpace_cofunction_of_countable {R : Set ℝ} (hR : IsRangeSet R)
    (hR_cnt : R.Countable) :
    @TopologicalSpace.SeparableSpace (Cofunction R)
      (metricSpaceCofunction hR).toUniformSpace.toTopologicalSpace := by
  classical
  let _ := metricSpaceCofunction hR
  have _ : Countable R := hR_cnt.to_subtype
  let FinCofun := { f : Cofunction R // { x : R | f.toFun x ≠ 0 }.Finite }
  let embedFin : FinCofun → Finset (R × ℕ) := fun f ↦
    f.2.toFinset.image fun r ↦ (r, f.1.toFun r)
  have hembed_inj : Function.Injective embedFin := by
    intro f₁ f₂ h
    apply Subtype.ext
    ext r
    by_cases h1 : f₁.1.toFun r = 0
    · by_cases h2 : f₂.1.toFun r = 0
      · exact h1.trans h2.symm
      · have hmem2 : (r, f₂.1.toFun r) ∈ embedFin f₂ :=
          Finset.mem_image.mpr ⟨r, f₂.2.mem_toFinset.mpr h2, rfl⟩
        rw [← h, Finset.mem_image] at hmem2
        obtain ⟨r', _, hr'⟩ := hmem2
        have hrr' : r' = r := (Prod.mk.inj hr').1
        have hval : f₁.1.toFun r' = f₂.1.toFun r := (Prod.mk.inj hr').2
        rw [hrr', h1] at hval
        exact (h2 hval.symm).elim
    · have hmem1 : (r, f₁.1.toFun r) ∈ embedFin f₁ :=
        Finset.mem_image.mpr ⟨r, f₁.2.mem_toFinset.mpr h1, rfl⟩
      rw [h, Finset.mem_image] at hmem1
      obtain ⟨r', _, hr'⟩ := hmem1
      have hrr' : r' = r := (Prod.mk.inj hr').1
      have hval : f₂.1.toFun r' = f₁.1.toFun r := (Prod.mk.inj hr').2
      rw [hrr'] at hval
      exact hval.symm
  have _ : Countable (Finset (R × ℕ)) := inferInstance
  have _ : Countable FinCofun := hembed_inj.countable
  let D : Set (Cofunction R) := Set.range (Subtype.val : FinCofun → Cofunction R)
  have hD_cnt : D.Countable := Set.countable_range _
  refine ⟨⟨D, hD_cnt, ?_⟩⟩
  rw [Metric.dense_iff]
  intro f ε hε
  have hsupp_nonneg : ∀ (h : Cofunction R), h.supportSet ⊆ Set.Ici 0 := by
    rintro h x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  let A : Set ℝ := f.supportSet ∩ Set.Ici (ε / 2)
  have hA_fin : A.Finite :=
    ((isTenuous_iff_isClosed_and_finite_inter_Ici (hsupp_nonneg f)).mp f.isTenuous_support).2
      (ε / 2) (by positivity)
  let g_fun : R → ℕ := fun x ↦ if x.1 ∈ A then f.toFun x else 0
  have hg_zero : ∀ h0 : (0 : ℝ) ∈ R, g_fun ⟨0, h0⟩ = 0 := by
    intro h0
    dsimp [g_fun]
    rw [ite_eq_right]
    intro h0A
    have hle : ε / 2 ≤ 0 := h0A.2
    linarith
  have hg_supp_fin : { x : R | g_fun x ≠ 0 }.Finite := by
    refine (hA_fin.preimage Subtype.val_injective.injOn).subset ?_
    intro x hx
    rw [Set.mem_ofPred_eq] at hx
    dsimp [g_fun] at hx
    split_ifs at hx with hxA
    · exact hxA
    · exact (hx rfl).elim
  have hg_ten : IsTenuous ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, g_fun ⟨x, hx⟩ ≠ 0 }) := by
    refine isTenuous_iff.mpr (Or.inl ?_)
    refine (Set.finite_singleton 0).union ?_
    refine (hg_supp_fin.image Subtype.val).subset ?_
    rintro x ⟨hx, hne⟩
    exact ⟨⟨x, hx⟩, hne, rfl⟩
  let g : Cofunction R := ⟨g_fun, hg_zero, hg_ten⟩
  have hg_mem_D : g ∈ D := ⟨⟨g, hg_supp_fin⟩, rfl⟩
  refine ⟨g, ?_, hg_mem_D⟩
  rw [Metric.mem_ball]
  by_cases hfg : f = g
  · rw [hfg, dist_self]; exact hε
  · have hgr := (cofunctionDist_isGreatest hR hfg).1
    rw [dist_comm]
    change cofunctionDist f g < ε
    by_contra hge
    push Not at hge
    rcases hgr with ⟨hr, hval⟩
    have hrA : cofunctionDist f g ∈ A := by
      refine ⟨Or.inr ⟨hr, ?_⟩, Set.mem_Ici.mpr (by linarith)⟩
      intro hf0
      have hg0 : g.toFun ⟨cofunctionDist f g, hr⟩ = 0 := by
        dsimp [g, g_fun]
        split_ifs
        · exact hf0
        · rfl
      exact hval (hf0.trans hg0.symm)
    have hgeq : g.toFun ⟨cofunctionDist f g, hr⟩ = f.toFun ⟨cofunctionDist f g, hr⟩ := by
      dsimp [g, g_fun]
      exact ite_eq_left hrA
    exact hval hgeq.symm

/-- `(G(R, ω₀), △)` is complete (`thm:univ4` (4)). -/
theorem completeSpace_cofunction {R : Set ℝ} (hR : IsRangeSet R) :
    @CompleteSpace (Cofunction R) (metricSpaceCofunction hR).toUniformSpace := by
  let _ := metricSpaceCofunction hR
  have _ := isUltrametricDist_cofunction hR
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hsupp_nonneg : ∀ (h : Cofunction R), h.supportSet ⊆ Set.Ici 0 := by
    rintro h x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  have hstab : ∀ r : R, r.1 ≠ 0 → ∃ N : ℕ, ∀ n ≥ N, (u n).toFun r = (u N).toFun r := by
    intro r hr0
    have hr_pos : 0 < r.1 := lt_of_le_of_ne (hR.nonneg r.2) hr0.symm
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu r.1 hr_pos
    refine ⟨N, fun n hn ↦ ?_⟩
    have hdist : dist (u n) (u N) < r.1 := hN n hn N le_rfl
    by_cases hun : u n = u N
    · rw [hun]
    · have hlt : cofunctionDist (u n) (u N) < r.1 := hdist
      have hgr := cofunctionDist_isGreatest hR hun
      by_contra hval
      exact not_lt_of_ge (hgr.2 ⟨r.2, hval⟩) hlt
  let f_fun : R → ℕ := fun r ↦
    if h0 : r.1 = 0 then 0 else (u (hstab r h0).choose).toFun r
  have hf_ev : ∀ r : R, ∀ᶠ n in atTop, (u n).toFun r = f_fun r := by
    intro r
    by_cases h0 : r.1 = 0
    · refine Filter.eventually_atTop.mpr ⟨0, fun n _ ↦ ?_⟩
      have hr0 : r = ⟨0, h0 ▸ r.2⟩ := Subtype.ext h0
      rw [hr0, (u n).map_zero (h0 ▸ r.2)]
      simp [f_fun]
    · refine Filter.eventually_atTop.mpr ⟨(hstab r h0).choose, fun n hn ↦ ?_⟩
      dsimp [f_fun]
      rw [dite_eq_right h0]
      exact (hstab r h0).choose_spec n hn
  have hf_zero : ∀ h0 : (0 : ℝ) ∈ R, f_fun ⟨0, h0⟩ = 0 := by
    intro h0; dsimp [f_fun]; rw [dite_eq_left rfl]
  have hf_nonneg : ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, f_fun ⟨x, hx⟩ ≠ 0 }) ⊆ Set.Ici 0 := by
    rintro x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  have hf_ten : IsTenuous ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, f_fun ⟨x, hx⟩ ≠ 0 }) := by
    rw [isTenuous_iff_isClosed_and_finite_inter_Ici hf_nonneg]
    refine ⟨?_, ?_⟩
    · rw [← closure_subset_iff_isClosed]
      intro x hx
      by_contra hx0
      have hx_ne0 : x ≠ 0 := fun h ↦ hx0 (Or.inl h)
      have hx_nonneg : 0 ≤ x :=
        Set.mem_Ici.mp (isClosed_Ici.closure_subset (closure_mono hf_nonneg hx))
      have hx_pos : 0 < x := lt_of_le_of_ne hx_nonneg hx_ne0.symm
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (x / 2) (by positivity)
      have hsub : ({(0 : ℝ)} ∪ { y : ℝ | ∃ hy : y ∈ R, f_fun ⟨y, hy⟩ ≠ 0 }) ∩ Set.Ioi (x / 2) ⊆
          (u N).supportSet := by
        rintro y ⟨hy_supp, hy_gt⟩
        rcases hy_supp with rfl | ⟨hyR, hy_ne⟩
        · linarith [Set.mem_Ioi.mp hy_gt]
        · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf_ev ⟨y, hyR⟩)
          let K := max N M
          have hK_eq : (u K).toFun ⟨y, hyR⟩ = f_fun ⟨y, hyR⟩ := hM K (le_max_right _ _)
          have hNK : (u K).toFun ⟨y, hyR⟩ = (u N).toFun ⟨y, hyR⟩ := by
            by_cases huNK : u K = u N
            · rw [huNK]
            · have hdist : cofunctionDist (u K) (u N) < x / 2 := hN K (le_max_left _ _) N le_rfl
              by_contra hval
              have hle := (cofunctionDist_isGreatest hR huNK).2 ⟨hyR, hval⟩
              linarith [Set.mem_Ioi.mp hy_gt]
          exact Or.inr ⟨hyR, by rw [← hNK, hK_eq]; exact hy_ne⟩
      have hx_cl : x ∈ closure ((u N).supportSet) := by
        rw [_root_.mem_closure_iff] at hx ⊢
        intro U hU hxU
        obtain ⟨y, hy_inter, hy_supp⟩ := hx (U ∩ Set.Ioi (x / 2)) (hU.inter isOpen_Ioi)
          ⟨hxU, by simp [hx_pos]⟩
        exact ⟨y, hy_inter.1, hsub ⟨hy_supp, hy_inter.2⟩⟩
      have hclosed := ((isTenuous_iff_isClosed_and_finite_inter_Ici (hsupp_nonneg (u N))).mp
        (u N).isTenuous_support).1
      rcases hclosed.closure_subset hx_cl with rfl | ⟨hxR, hx_ne⟩
      · exact hx_ne0 rfl
      · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf_ev ⟨x, hxR⟩)
        let K := max N M
        have hK_eq : (u K).toFun ⟨x, hxR⟩ = f_fun ⟨x, hxR⟩ := hM K (le_max_right _ _)
        have hNK : (u K).toFun ⟨x, hxR⟩ = (u N).toFun ⟨x, hxR⟩ := by
          by_cases huNK : u K = u N
          · rw [huNK]
          · have hdist : cofunctionDist (u K) (u N) < x / 2 := hN K (le_max_left _ _) N le_rfl
            by_contra hval
            have hle := (cofunctionDist_isGreatest hR huNK).2 ⟨hxR, hval⟩
            linarith
        have hx_f_ne : f_fun ⟨x, hxR⟩ ≠ 0 := by rw [← hK_eq, hNK]; exact hx_ne
        exact hx0 (Or.inr ⟨hxR, hx_f_ne⟩)
    · intro c hc
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu c hc
      refine (((isTenuous_iff_isClosed_and_finite_inter_Ici (hsupp_nonneg (u N))).mp
        (u N).isTenuous_support).2 c hc).subset ?_
      intro y hy
      obtain ⟨hy_supp, hy_ge⟩ := hy
      change y ∈ ({(0 : ℝ)} ∪ { z : ℝ | ∃ hz : z ∈ R, (u N).toFun ⟨z, hz⟩ ≠ 0 }) ∧ y ∈ Set.Ici c
      refine ⟨?_, hy_ge⟩
      rcases hy_supp with rfl | ⟨hyR, hy_ne⟩
      · linarith [Set.mem_Ici.mp hy_ge]
      · obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf_ev ⟨y, hyR⟩)
        let K := max N M
        have hK_eq : (u K).toFun ⟨y, hyR⟩ = f_fun ⟨y, hyR⟩ := hM K (le_max_right _ _)
        have hNK : (u K).toFun ⟨y, hyR⟩ = (u N).toFun ⟨y, hyR⟩ := by
          by_cases huNK : u K = u N
          · rw [huNK]
          · have hdist : cofunctionDist (u K) (u N) < c := hN K (le_max_left _ _) N le_rfl
            by_contra hval
            have hle := (cofunctionDist_isGreatest hR huNK).2 ⟨hyR, hval⟩
            linarith [Set.mem_Ici.mp hy_ge]
        exact Or.inr ⟨hyR, by rw [← hNK, hK_eq]; exact hy_ne⟩
  let f : Cofunction R := ⟨f_fun, hf_zero, hf_ten⟩
  refine ⟨f, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (by positivity)
  refine ⟨N, fun n hn ↦ ?_⟩
  by_cases huf : u n = f
  · rw [huf, dist_self]; exact hε
  · have hgr := (cofunctionDist_isGreatest hR huf).1
    rcases hgr with ⟨hr, hval⟩
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp (hf_ev ⟨cofunctionDist (u n) f, hr⟩)
    let K := max (max n N) M
    have hK_eq : (u K).toFun ⟨cofunctionDist (u n) f, hr⟩ = f.toFun ⟨cofunctionDist (u n) f, hr⟩ :=
      hM K (le_max_right _ _)
    have hne_nK : (u n).toFun ⟨cofunctionDist (u n) f, hr⟩ ≠
        (u K).toFun ⟨cofunctionDist (u n) f, hr⟩ := hK_eq ▸ hval
    have hunK : u n ≠ u K := fun h ↦
      hne_nK (congrArg (fun g : Cofunction R ↦ g.toFun ⟨cofunctionDist (u n) f, hr⟩) h)
    have hle : cofunctionDist (u n) f ≤ cofunctionDist (u n) (u K) :=
      (cofunctionDist_isGreatest hR hunK).2 ⟨hr, hne_nK⟩
    have hdist_nK : dist (u n) (u K) < ε / 2 :=
      hN n hn K ((le_max_right n N).trans (le_max_left _ _))
    change cofunctionDist (u n) f < ε
    linarith [show cofunctionDist (u n) (u K) < ε / 2 from hdist_nK]

/-- `(G(R, ω₀), △)` is $\mathscr{N}(R)$-injective (`thm:univ4` (4)). -/
theorem isFiniteRUltrametricInjective_cofunction {R : Set ℝ} (hR : IsRangeSet R) :
    @IsFiniteRUltrametricInjective R (Cofunction R) (metricSpaceCofunction hR) := by
  let _ := metricSpaceCofunction hR
  have _ := isUltrametricDist_cofunction hR
  refine isFiniteRUltrametricInjective_of_onePoint ⟨Cofunction.zero R⟩ ?_
  intro A _ _ _ hA r hr_mem hr_tri₁ hr_tri₂ ψ hψ
  classical
  by_cases hA_emp : IsEmpty A
  · exact ⟨Cofunction.zero R, fun a ↦ hA_emp.elim a⟩
  have _ : Nonempty A := not_isEmpty_iff.mp hA_emp
  by_cases h0 : ∃ a : A, r a = 0
  · obtain ⟨a₀, ha₀⟩ := h0
    refine ⟨ψ a₀, fun a ↦ ?_⟩
    have hle1 : r a ≤ dist a a₀ := by
      have := hr_tri₁ a a₀
      rwa [ha₀, max_eq_left dist_nonneg] at this
    have hle2 : dist a a₀ ≤ r a := by
      have := hr_tri₂ a a₀
      rwa [ha₀, max_eq_left (hR.nonneg (hr_mem a))] at this
    rw [hψ.dist_eq, le_antisymm hle1 hle2]
  push Not at h0
  have hr_pos : ∀ a : A, 0 < r a := fun a ↦ lt_of_le_of_ne (hR.nonneg (hr_mem a)) (Ne.symm (h0 a))
  obtain ⟨a₀, _, ha₀_min⟩ := Finset.exists_min_image Finset.univ r Finset.univ_nonempty
  set r_min : ℝ := r a₀
  have hr_min_pos : 0 < r_min := hr_pos a₀
  have hr_min_le : ∀ a : A, r_min ≤ r a := fun a ↦ ha₀_min a (Finset.mem_univ a)
  let g_fun : R → ℕ := fun x ↦
    if r_min < x.1 then (ψ a₀).toFun x
    else if x.1 = r_min then
      (Finset.univ.sup fun a : A ↦ (ψ a).toFun ⟨r_min, hr_mem a₀⟩) + 1
    else 0
  have hg_zero : ∀ h0R : (0 : ℝ) ∈ R, g_fun ⟨0, h0R⟩ = 0 := by
    intro h0R
    dsimp [g_fun]
    rw [ite_eq_right (not_lt_of_ge hr_min_pos.le), ite_eq_right hr_min_pos.ne'.symm]
  have hg_ten : IsTenuous ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, g_fun ⟨x, hx⟩ ≠ 0 }) := by
    have hunion_ten : IsTenuous ((ψ a₀).supportSet ∪ {r_min}) :=
      isTenuous_union (ψ a₀).isTenuous_support (by
        rintro x (rfl | ⟨hxR, _⟩)
        · exact le_rfl
        · exact hR.nonneg hxR)
        (isTenuous_iff.mpr (Or.inl (Set.finite_singleton r_min)))
        (Set.singleton_subset_iff.mpr (hR.nonneg (hr_mem a₀)))
    have hunion_nonneg : (ψ a₀).supportSet ∪ {r_min} ⊆ Set.Ici 0 := by
      rintro x ((rfl | ⟨hxR, _⟩) | rfl)
      · exact le_rfl
      · exact hR.nonneg hxR
      · exact hR.nonneg (hr_mem a₀)
    refine hunion_ten.rangeSubset hunion_nonneg ?_ (Or.inl rfl)
    rintro x (rfl | ⟨hxR, hne⟩)
    · exact Or.inl (Or.inl rfl)
    · dsimp [g_fun] at hne
      split_ifs at hne with hgt heq
      · exact Or.inl (Or.inr ⟨hxR, hne⟩)
      · exact Or.inr heq
      · exact (hne rfl).elim
  let g : Cofunction R := ⟨g_fun, hg_zero, hg_ten⟩
  refine ⟨g, fun a ↦ ?_⟩
  have hdist_aa₀ : dist (ψ a) (ψ a₀) = dist a a₀ := hψ.dist_eq a a₀
  have ha_a₀_le : dist a a₀ ≤ r a := by
    have := hr_tri₂ a a₀
    rwa [max_eq_left (hr_min_le a)] at this
  by_cases ha_eq : r a = r_min
  · refine ((cofunctionDist_eq_iff hR ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · have hsub : (⟨r a, hr_mem a⟩ : R) = ⟨r_min, hr_mem a₀⟩ := Subtype.ext ha_eq
      rw [hsub]
      dsimp [g, g_fun]
      rw [ite_eq_right (lt_irrefl r_min), ite_eq_left rfl]
      have hle_sup : (ψ a).toFun ⟨r_min, hr_mem a₀⟩ ≤
          Finset.univ.sup (fun b : A ↦ (ψ b).toFun ⟨r_min, hr_mem a₀⟩) :=
        Finset.le_sup (f := fun b : A ↦ (ψ b).toFun ⟨r_min, hr_mem a₀⟩) (Finset.mem_univ a)
      omega
    · intro x hx hrx
      have hx_gt_min : r_min < x := ha_eq ▸ hrx
      have hg_x : g.toFun ⟨x, hx⟩ = (ψ a₀).toFun ⟨x, hx⟩ := by
        dsimp [g, g_fun]; exact ite_eq_left hx_gt_min
      rw [hg_x]
      by_cases haa₀ : ψ a = ψ a₀
      · rw [haa₀]
      · have hgr := cofunctionDist_isGreatest hR haa₀
        have hd_le : cofunctionDist (ψ a) (ψ a₀) ≤ r_min := by
          change dist (ψ a) (ψ a₀) ≤ r_min
          rw [hdist_aa₀, ← ha_eq]
          exact ha_a₀_le
        by_contra hval
        have := (hgr.2 ⟨hx, hval⟩).trans hd_le
        linarith
  · have ha_gt_min : r_min < r a := lt_of_le_of_ne (hr_min_le a) (Ne.symm ha_eq)
    have hra_le : r a ≤ dist a a₀ := by
      have htri := hr_tri₁ a a₀
      rcases le_max_iff.mp htri with h1 | h2
      · exact h1
      · exfalso; linarith
    have hd_aa₀ : dist (ψ a) (ψ a₀) = r a :=
      hdist_aa₀.trans (le_antisymm ha_a₀_le hra_le)
    obtain ⟨hneq_ra, heq_gt⟩ :=
      (cofunctionDist_eq_iff hR ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) (ψ a₀)).mp hd_aa₀.symm
    have hg_ra : g.toFun ⟨r a, hr_mem a⟩ = (ψ a₀).toFun ⟨r a, hr_mem a⟩ := by
      dsimp [g, g_fun]; exact ite_eq_left ha_gt_min
    refine ((cofunctionDist_eq_iff hR ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · rw [hg_ra]; exact hneq_ra
    · intro x hx hrx
      have hg_x : g.toFun ⟨x, hx⟩ = (ψ a₀).toFun ⟨x, hx⟩ := by
        dsimp [g, g_fun]; exact ite_eq_left (lt_trans ha_gt_min hrx)
      rw [hg_x]
      exact heq_gt x hx hrx

/-- Transfer `IsUrysohnUniversalUltrametric` across an `IsometryEquiv`. -/
theorem IsUrysohnUniversalUltrametric.of_isometryEquiv
    {S : Set ℝ} {U V : Type*} [MetricSpace U] [MetricSpace V]
    (e : U ≃ᵢ V) (hV : IsUrysohnUniversalUltrametric S V) :
    IsUrysohnUniversalUltrametric S U := by
  obtain ⟨hV_ultra, hV_rval, hV_sep, hV_comp, hV_inj⟩ := isUrysohnUniversalUltrametric_iff.mp hV
  have _ : IsUltrametricDist V := hV_ultra
  have _ : TopologicalSpace.SeparableSpace V := hV_sep
  have _ : CompleteSpace V := hV_comp
  have hU_sep : TopologicalSpace.SeparableSpace U :=
    e.symm.toHomeomorph.isQuotientMap.separableSpace
  have hU_comp : CompleteSpace U := by
    refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete (e.isometry.uniformContinuous.comp_cauchySeq hu)
    refine ⟨e.symm y, ?_⟩
    rw [Metric.tendsto_atTop] at hy ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hy ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    have h1 : dist (u n) (e.symm y) = dist (e (u n)) y := by
      rw [← e.dist_eq (u n) (e.symm y), e.apply_symm_apply]
    rw [h1]
    exact hN n hn
  rw [isUrysohnUniversalUltrametric_iff]
  refine ⟨⟨fun x y z ↦ ?_⟩, isRValuedDist_iff.mpr fun x y ↦ ?_, hU_sep, hU_comp, ?_⟩
  · rw [← e.dist_eq x z, ← e.dist_eq x y, ← e.dist_eq y z]
    exact dist_triangle_max (e x) (e y) (e z)
  · rw [← e.dist_eq x y]
    exact isRValuedDist_iff.mp hV_rval (e x) (e y)
  · rw [isFiniteRUltrametricInjective_iff]
    intro A B _ _ _ _ _ _ hA hB φ ψ hφ hψ
    have hV_inj' := isFiniteRUltrametricInjective_iff.mp hV_inj
    obtain ⟨θ, hθ_iso, hθ_ext⟩ := @hV_inj' A B _ _ _ _ _ _ hA hB φ (e ∘ ψ) hφ
      (e.isometry.comp hψ)
    refine ⟨e.symm ∘ θ, e.symm.isometry.comp hθ_iso, fun a ↦ ?_⟩
    change e.symm (θ (φ a)) = ψ a
    rw [hθ_ext a]
    simp

/-- **Theorem `thm:univ4` (4) (`Unique.tex`, lines 1700–1703)**:
For every range set `R`, `(G(R, ω₀), △)` is complete and $\mathscr{N}(R)$-injective, and when `R`
is countable, `(G(R, ω₀), △)` is an $R$-Urysohn universal ultrametric space. -/
theorem isUrysohnUniversalUltrametric_cofunction
    {R : Set ℝ} (hR : IsRangeSet R) (hR_cnt : R.Countable) :
    @IsUrysohnUniversalUltrametric R (Cofunction R) (metricSpaceCofunction hR) :=
  @isUrysohnUniversalUltrametric_iff R (Cofunction R) (metricSpaceCofunction hR) |>.mpr
    ⟨isUltrametricDist_cofunction hR, isRValuedDist_cofunction hR,
      separableSpace_cofunction_of_countable hR hR_cnt,
      completeSpace_cofunction hR,
      isFiniteRUltrametricInjective_cofunction hR⟩

/-- The $S$-piece `Π_{G(R, ω₀)}(S) = G(S, ω₀)` inside `Cofunction R` for `S ∈ TEN(R)`. -/
def cofunctionSubspace {R : Set ℝ} (S : tenuousRangeSubsets R) : Set (Cofunction R) :=
  { f : Cofunction R | ∀ (r : ℝ) (hr : r ∈ R), f.toFun ⟨r, hr⟩ ≠ 0 → r ∈ S.1 }

/-- Canonical isometric bijection between `cofunctionSubspace S` and `Cofunction S.1`. -/
noncomputable def cofunctionSubspaceEquiv {R : Set ℝ} (hR : IsRangeSet R)
    (S : tenuousRangeSubsets R) :
    @IsometryEquiv ↑(cofunctionSubspace S) (Cofunction S.1)
      (@Subtype.metricSpace (Cofunction R) (fun f ↦ f ∈ cofunctionSubspace S)
        (metricSpaceCofunction hR)).toPseudoEMetricSpace
      (metricSpaceCofunction (mem_tenuousRangeSubsets_iff.mp S.2).2.1).toPseudoEMetricSpace := by
  classical
  have hSR : S.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp S.2).1
  let _ := metricSpaceCofunction hR
  let mS := metricSpaceCofunction (mem_tenuousRangeSubsets_iff.mp S.2).2.1
  have hsupp_nonneg : ∀ (h : Cofunction R), h.supportSet ⊆ Set.Ici 0 := by
    rintro h x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  let toF : ↑(cofunctionSubspace S) → Cofunction S.1 := fun f ↦
    { toFun := fun s ↦ f.1.toFun ⟨s.1, hSR s.2⟩
      map_zero := fun h0S ↦ f.1.map_zero (hSR h0S)
      isTenuous_support := by
        refine f.1.isTenuous_support.rangeSubset (hsupp_nonneg f.1) ?_ (Or.inl rfl)
        rintro x (rfl | ⟨hxS, hne⟩)
        · exact Or.inl rfl
        · exact Or.inr ⟨hSR hxS, hne⟩ }
  let invF : Cofunction S.1 → ↑(cofunctionSubspace S) := fun g ↦
    ⟨{ toFun := fun r ↦ if hrS : r.1 ∈ S.1 then g.toFun ⟨r.1, hrS⟩ else 0
       map_zero := fun h0R ↦ by
         have h0S : (0 : ℝ) ∈ S.1 := (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem
         rw [dite_eq_left h0S, g.map_zero h0S]
       isTenuous_support := by
         have hg_nonneg : g.supportSet ⊆ Set.Ici 0 := by
           rintro x (rfl | ⟨hxS, _⟩)
           · exact le_rfl
           · exact (mem_tenuousRangeSubsets_iff.mp S.2).2.1.nonneg hxS
         refine g.isTenuous_support.rangeSubset hg_nonneg ?_ (Or.inl rfl)
         rintro x (rfl | ⟨hxR, hne⟩)
         · exact Or.inl rfl
         · dsimp at hne
           split_ifs at hne with hxS
           · exact Or.inr ⟨hxS, hne⟩
           · exact (hne rfl).elim },
     fun r hr hne ↦ by
       dsimp at hne
       split_ifs at hne with hrS
       · exact hrS
       · exact (hne rfl).elim⟩
  have hleft : Function.LeftInverse invF toF := by
    intro f
    apply Subtype.ext
    ext ⟨r, hrR⟩
    dsimp [invF, toF]
    split_ifs with hrS
    · rfl
    · by_contra hne
      exact hrS (f.2 r hrR (Ne.symm hne))
  have hright : Function.RightInverse invF toF := by
    intro g
    ext ⟨s, hsS⟩
    dsimp [invF, toF]
    rw [dite_eq_left hsS]
  have hiso : Isometry toF := by
    refine Isometry.of_dist_eq fun f₁ f₂ ↦ ?_
    change @dist (Cofunction S.1) mS.toDist (toF f₁) (toF f₂) = cofunctionDist f₁.1 f₂.1
    by_cases hf12 : f₁ = f₂
    · subst hf12
      change cofunctionDist (toF f₁) (toF f₁) = cofunctionDist f₁.1 f₁.1
      dsimp [cofunctionDist]
      rw [ite_eq_left rfl, ite_eq_left rfl]
    · have hto_ne : toF f₁ ≠ toF f₂ := fun h ↦ hf12 (hleft f₁ ▸ hleft f₂ ▸ congrArg invF h)
      have hf12_val : f₁.1 ≠ f₂.1 := fun h ↦ hf12 (Subtype.ext h)
      change cofunctionDist (toF f₁) (toF f₂) = cofunctionDist f₁.1 f₂.1
      dsimp [cofunctionDist]
      rw [ite_eq_right hto_ne, ite_eq_right hf12_val]
      congr 1
      ext r
      simp only [cofunctionDiffSet, Set.mem_ofPred_eq, toF]
      refine ⟨fun ⟨hrS, hne⟩ ↦ ⟨hSR hrS, hne⟩, fun ⟨hrR, hne⟩ ↦ ?_⟩
      have hrS : r ∈ S.1 := by
        by_contra hrS
        have h1 : f₁.1.toFun ⟨r, hrR⟩ = 0 :=
          Classical.not_not.mp fun h0 ↦ hrS (f₁.2 r hrR h0)
        have h2 : f₂.1.toFun ⟨r, hrR⟩ = 0 :=
          Classical.not_not.mp fun h0 ↦ hrS (f₂.2 r hrR h0)
        exact hne (h1.trans h2.symm)
      exact ⟨hrS, hne⟩
  exact ⟨⟨toF, invF, hleft, hright⟩, hiso⟩

/-- Property `(P4)` for `Cofunction R` (`Unique.tex`, lines 1767–1791): for `S, T ∈ TEN(R)` and
`f ∈ G(T, ω₀)`, `infDist f G(S, ω₀) ∈ (T \ S) ∪ {0}`. -/
theorem cofunctionInfDist_mem {R : Set ℝ} (hR : IsRangeSet R)
    (S T : tenuousRangeSubsets R) (f : Cofunction R) (hfT : f ∈ cofunctionSubspace T) :
    @Metric.infDist (Cofunction R) (metricSpaceCofunction hR).toPseudoMetricSpace
      f (cofunctionSubspace S) ∈ insert (0 : ℝ) (T.1 \ S.1) := by
  let _ := metricSpaceCofunction hR
  have _ := isUltrametricDist_cofunction hR
  have hsupp_nonneg : f.supportSet ⊆ Set.Ici 0 := by
    rintro x (rfl | ⟨hxR, _⟩)
    · exact le_rfl
    · exact hR.nonneg hxR
  let suppF : Set ℝ := {(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, f.toFun ⟨x, hx⟩ ≠ 0 }
  have hsupp_sub_T : suppF ⊆ T.1 := by
    rintro x (rfl | ⟨hxR, hne⟩)
    · exact (mem_tenuousRangeSubsets_iff.mp T.2).2.1.zero_mem
    · exact hfT x hxR hne
  by_cases hsub : suppF ⊆ S.1
  · have hfS : f ∈ cofunctionSubspace S := fun r hr hne ↦ hsub (Or.inr ⟨hr, hne⟩)
    rw [Metric.infDist_zero_of_mem hfS]
    exact Or.inl rfl
  · have hdiff_ne : (suppF \ S.1).Nonempty := Set.sdiff_nonempty.mpr hsub
    have hins_nonneg : insert (0 : ℝ) (suppF \ S.1) ⊆ Set.Ici 0 :=
      Set.insert_subset le_rfl (Set.sdiff_subset.trans hsupp_nonneg)
    have hins_ten : IsTenuous (insert (0 : ℝ) (suppF \ S.1)) :=
      f.isTenuous_support.rangeSubset hsupp_nonneg
        (Set.insert_subset (Or.inl rfl) Set.sdiff_subset) (Or.inl rfl)
    obtain ⟨r, _, hr_ins_max⟩ :=
      exists_isGreatest_of_isTenuous hins_ten hins_nonneg Set.Subset.rfl ⟨0, Or.inl rfl⟩
    obtain ⟨y₀, hy₀_diff⟩ := hdiff_ne
    have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦
      hy₀_diff.2 (h0 ▸ (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem)
    have hy₀_pos : 0 < y₀ := lt_of_le_of_ne (hsupp_nonneg hy₀_diff.1) hy₀_ne0.symm
    have hr_pos : 0 < r := lt_of_lt_of_le hy₀_pos (hr_ins_max.2 (Or.inr hy₀_diff))
    have hr_ne0 : r ≠ 0 := hr_pos.ne'
    have hr_diff : r ∈ suppF \ S.1 := by
      rcases hr_ins_max.1 with rfl | hr_d
      · exact (hr_ne0 rfl).elim
      · exact hr_d
    rcases hr_diff with ⟨hr_supp, hr_notS⟩
    rcases hr_supp with rfl | ⟨hrR, hfr_ne⟩
    · exact (hr_ne0 rfl).elim
    let g_fun : R → ℕ := fun x ↦ if r < x.1 then f.toFun x else 0
    have hg_zero : ∀ h0 : (0 : ℝ) ∈ R, g_fun ⟨0, h0⟩ = 0 := by
      intro h0; dsimp [g_fun]; exact ite_eq_right (not_lt_of_ge hr_pos.le)
    have hg_ten : IsTenuous ({(0 : ℝ)} ∪ { x : ℝ | ∃ hx : x ∈ R, g_fun ⟨x, hx⟩ ≠ 0 }) := by
      refine f.isTenuous_support.rangeSubset hsupp_nonneg ?_ (Or.inl rfl)
      rintro x (rfl | ⟨hxR, hne⟩)
      · exact Or.inl rfl
      · dsimp [g_fun] at hne
        split_ifs at hne with hgt
        · exact Or.inr ⟨hxR, hne⟩
        · exact (hne rfl).elim
    let g : Cofunction R := ⟨g_fun, hg_zero, hg_ten⟩
    have hgS : g ∈ cofunctionSubspace S := by
      intro x hxR hne
      dsimp [g, g_fun] at hne
      split_ifs at hne with hgt
      · by_contra hxS
        exact not_lt_of_ge (hr_ins_max.2 (Or.inr ⟨Or.inr ⟨hxR, hne⟩, hxS⟩)) hgt
      · exact (hne rfl).elim
    have hfg_dist : dist f g = r := by
      refine ((cofunctionDist_eq_iff hR ⟨hrR, hr_ne0⟩ f g).mpr ⟨?_, ?_⟩).symm
      · dsimp [g, g_fun]
        rw [ite_eq_right (lt_irrefl r)]
        exact hfr_ne
      · intro x hxR hrx
        dsimp [g, g_fun]
        exact (ite_eq_left hrx).symm
    have hinf_eq : Metric.infDist f (cofunctionSubspace S) = r := by
      apply le_antisymm
      · exact (Metric.infDist_le_dist_of_mem hgS).trans hfg_dist.le
      · refine (Metric.le_infDist ⟨g, hgS⟩).mpr fun h hhS ↦ ?_
        have hhr0 : h.toFun ⟨r, hrR⟩ = 0 := by
          by_contra hne
          exact hr_notS (hhS r hrR hne)
        have hfh_ne : f ≠ h := fun heq ↦ hfr_ne (by rw [heq, hhr0])
        exact (cofunctionDist_isGreatest hR hfh_ne).2 ⟨hrR, by rw [hhr0]; exact hfr_ne⟩
    rw [hinf_eq]
    exact Or.inr ⟨hsupp_sub_T (Or.inr ⟨hrR, hfr_ne⟩), hr_notS⟩

/-- **Theorem `thm:petaloidexam` (4) (`Unique.tex`, lines 1736–1792)**:
For every range set `R` (in particular, every uncountable range set), `(G(R, ω₀), △)` is
$R$-petaloid. -/
theorem isPetaloid_cofunction {R : Set ℝ} (hR : IsRangeSet R) :
    @IsPetaloid R (Cofunction R) (metricSpaceCofunction hR) := by
  let _ := metricSpaceCofunction hR
  rw [isPetaloid_iff]
  refine ⟨isUltrametricDist_cofunction hR, isRValuedDist_cofunction hR, ⟨?_⟩⟩
  refine
    { piece := cofunctionSubspace
      urysohn := fun S ↦
        @IsUrysohnUniversalUltrametric.of_isometryEquiv S.1 ↑(cofunctionSubspace S)
          (Cofunction S.1) _ (metricSpaceCofunction (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
          (cofunctionSubspaceEquiv hR S)
          (isUrysohnUniversalUltrametric_cofunction (mem_tenuousRangeSubsets_iff.mp S.2).2.1
            (mem_tenuousRangeSubsets_iff.mp S.2).2.2.countable)
      iUnion_eq := by
        ext f
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        let S_f : tenuousRangeSubsets R := ⟨f.supportSet, by
          rw [mem_tenuousRangeSubsets_iff]
          have hsubR : f.supportSet ⊆ R := by
            rintro x (rfl | ⟨hxR, _⟩)
            · exact hR.zero_mem
            · exact hxR
          refine ⟨hsubR, isRangeSet_iff.mpr ⟨hsubR.trans (isRangeSet_iff.mp hR).1, Or.inl rfl⟩,
            f.isTenuous_support⟩⟩
        exact ⟨S_f, fun r hr hne ↦ Or.inr ⟨hr, hne⟩⟩
      inter_eq := fun S T ↦ by
        ext f
        simp only [cofunctionSubspace, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hS, hT⟩ r hr hne ↦ ⟨hS r hr hne, hT r hr hne⟩,
          fun hST ↦ ⟨fun r hr hne ↦ (hST r hr hne).1, fun r hr hne ↦ (hST r hr hne).2⟩⟩
      infDist_mem := fun S T f hfT ↦ cofunctionInfDist_mem hR S T f hfT }

end Papers.arxiv_2302_00306
