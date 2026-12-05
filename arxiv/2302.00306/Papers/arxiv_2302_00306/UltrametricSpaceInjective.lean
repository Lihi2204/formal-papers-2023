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

public import Papers.arxiv_2302_00306.UltrametricSpace

/-!
# $\mathscr{N}(R)$-injectivity and petaloid structure of $(Cpu(X, R), UD_X^R)$
(Section 4, Example (2))

This module completes the formalization of Example (2) in Section 4 of Yoshito Ishiki,
*Uniqueness and homogeneity of non-separable Urysohn universal ultrametric spaces*
(`arXiv:2302.00306`), proving $\mathscr{N}(R)$-injectivity (`thm:univ4` (2)) and the
$R$-petaloid structure (`thm:petaloidexam` (2)) of `(Cpu(X, R), UD_X^R)` when `X` is a compact
ultrametrizable space with an accumulation point.

## Main declarations

* `isFiniteRUltrametricInjective_continuousPseudoUltrametric`: `(Cpu(X, R), UD_X^R)` is
  $\mathscr{N}(R)$-injective (`thm:univ4` (2), `[Ishiki2023const, Thm. 4.2]`).
* `isUrysohnUniversalUltrametric_continuousPseudoUltrametric`: `(Cpu(X, R), UD_X^R)` is an
  $R$-Urysohn universal ultrametric space when `R` is countable (`thm:univ4` (2)).
* `continuousPseudoUltrametricSubspace`, `continuousPseudoUltrametricSubspaceEquiv`: the
  $S$-piece `Π_{Cpu(X, R)}(S) = Cpu(X, S)` for `S ∈ TEN(R)`.
* `continuousPseudoUltrametricInfDist_mem`: `infDist d Cpu(X, S) ∈ (T \ S) ∪ {0}` for
  `d ∈ Cpu(X, T)`.
* `isPetaloid_continuousPseudoUltrametric` (`thm:petaloidexam` (2)): `(Cpu(X, R), UD_X^R)` is
  $R$-petaloid.

## Source correspondence

* Theorem `thm:univ4` (2) (`Unique.tex`, lines 1685–1692):
  `isFiniteRUltrametricInjective_continuousPseudoUltrametric`,
  `isUrysohnUniversalUltrametric_continuousPseudoUltrametric`.
* Theorem `thm:petaloidexam` (2) (`Unique.tex`, lines 1733, 1793–1805):
  `isPetaloid_continuousPseudoUltrametric`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2302_00306

open Filter Metric Set Topology

private lemma isClopen_fiber_of_isTenuous {Z : Type*} [TopologicalSpace Z] {R : Set ℝ}
    (hR : IsRangeSet R) {f : Z → R} (hf_cont : Continuous f)
    (hf_ten : IsTenuous (Set.range (fun z ↦ (f z).1))) (v : R) (hv0 : v.1 ≠ 0) :
    IsClopen { z : Z | f z = v } := by
  refine ⟨?_, ?_⟩
  · have hpre : { z : Z | f z = v } = f ⁻¹' {v} := rfl
    rw [hpre]
    exact isClosed_singleton.preimage hf_cont
  · let ImF : Set ℝ := Set.range (fun z ↦ (f z).1)
    have hIm_nonneg : ImF ⊆ Set.Ici 0 := by rintro _ ⟨z, rfl⟩; exact hR.nonneg (f z).2
    have hv_pos : 0 < v.1 := lt_of_le_of_ne (hR.nonneg v.2) hv0.symm
    have hfin : (ImF ∩ Set.Ici (v.1 / 2)).Finite :=
      ((isTenuous_iff_isClosed_and_finite_inter_Ici hIm_nonneg).mp hf_ten).2
        (v.1 / 2) (by positivity)
    let F_other : Finset ℝ := hfin.toFinset.erase v.1
    let diffs : Finset ℝ := F_other.image (fun s ↦ |s - v.1|)
    have hdiffs_pos : ∀ z ∈ diffs, 0 < z := by
      intro z hz
      rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
      exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
    let δ : ℝ := if h : diffs.Nonempty then min (v.1 / 2) (diffs.min' h) else v.1 / 2
    have hδ_pos : 0 < δ := by
      dsimp [δ]; split_ifs with h
      · exact lt_min (by positivity) (hdiffs_pos _ (Finset.min'_mem diffs h))
      · positivity
    have hpre_open : { z : Z | f z = v } = (fun z : Z ↦ (f z).1) ⁻¹' Metric.ball v.1 δ := by
      ext z
      simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
      constructor
      · rintro rfl; simpa using hδ_pos
      · intro hlt
        apply Subtype.ext
        by_contra hne
        have hgt_half : v.1 / 2 ≤ (f z).1 := by
          have hδ_le : δ ≤ v.1 / 2 := by
            dsimp [δ]; split_ifs
            · exact min_le_left _ _
            · exact le_rfl
          linarith [(abs_lt.mp hlt).1]
        have hmem_F : (f z).1 ∈ F_other :=
          Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨⟨z, rfl⟩, hgt_half⟩⟩
        have hmem_diffs : |(f z).1 - v.1| ∈ diffs :=
          Finset.mem_image.mpr ⟨(f z).1, hmem_F, rfl⟩
        have hne_diffs : diffs.Nonempty := ⟨_, hmem_diffs⟩
        have hle_min : diffs.min' hne_diffs ≤ |(f z).1 - v.1| :=
          Finset.min'_le diffs _ hmem_diffs
        have hδ_le_min : δ ≤ diffs.min' hne_diffs := by
          dsimp [δ]; rw [dite_eq_left hne_diffs]; exact min_le_right _ _
        linarith
    rw [hpre_open]
    exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp hf_cont)

private lemma exists_ne_dist_lt_of_accPt {X : Type*} [MetricSpace X] {x₀ : X}
    (hacc : AccPt x₀ (𝓝 x₀)) {δ : ℝ} (hδ : 0 < δ) :
    ∃ y : X, y ≠ x₀ ∧ dist y x₀ < δ := by
  have hfreq : ∃ᶠ y in 𝓝 x₀, y ≠ x₀ := by
    rw [frequently_iff_neBot]
    exact Filter.NeBot.mono hacc inf_le_left
  obtain ⟨y, hy_ball, hy_ne⟩ := (Metric.nhds_basis_ball.frequently_iff.mp hfreq) δ hδ
  exact ⟨y, hy_ne, hy_ball⟩

/-- `(Cpu(X, R), UD_X^R)` is $\mathscr{N}(R)$-injective whenever `X` is compact ultrametrizable
with an accumulation point (`thm:univ4` (2), `[Ishiki2023const, Thm. 4.2]`). -/
theorem isFiniteRUltrametricInjective_continuousPseudoUltrametric
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X)
    {R : Set ℝ} (hR : IsRangeSet R) :
    @IsFiniteRUltrametricInjective R (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) := by
  classical
  rcases hX with ⟨hX_comp, ⟨m, hm_top, hm_ultra⟩, ⟨x₀, hacc⟩⟩
  let instMX : MetricSpace X := m
  have instUX : IsUltrametricDist X := hm_ultra
  have instCompX : @CompactSpace X m.toUniformSpace.toTopologicalSpace := hm_top ▸ hX_comp
  let _ := @metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX_comp R hR
  have _ := @isUltrametricDist_continuousPseudoUltrametric X ‹TopologicalSpace X› hX_comp R hR
  refine @isFiniteRUltrametricInjective_of_onePoint R (ContinuousPseudoUltrametric X hR)
    (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX_comp R hR)
    ⟨ContinuousPseudoUltrametric.zero X hR⟩ ?_
  intro A _ _ _ hA r hr_mem hr_tri₁ hr_tri₂ ψ hψ
  by_cases hA_emp : IsEmpty A
  · exact ⟨ContinuousPseudoUltrametric.zero X hR, fun a ↦ hA_emp.elim a⟩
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
  have hδ_ex : ∀ a : A, ∃ δ > 0, ∀ x y : X,
      dist x x₀ < δ → dist y x₀ < δ → ((ψ a).toFun x y).1 < r a := by
    intro a
    have hcont_a : @Continuous (X × X) R
        (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
          m.toUniformSpace.toTopologicalSpace) inferInstance
        (fun p : X × X ↦ (ψ a).toFun p.1 p.2) := by
      rw [hm_top]; exact (ψ a).continuous_toFun
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuous_iff.mp hcont_a (x₀, x₀) (r a) (hr_pos a)
    refine ⟨δ, hδ_pos, fun x y hx hy ↦ ?_⟩
    have h1 := hδ (x, y) (by rw [Prod.dist_eq]; exact max_lt hx hy)
    rw [Subtype.dist_eq, Real.dist_eq, (ψ a).dist_self x₀, sub_zero,
      abs_of_nonneg (hR.nonneg ((ψ a).toFun x y).2)] at h1
    exact h1
  let δ : ℝ := Finset.univ.inf' Finset.univ_nonempty (fun a : A ↦ (hδ_ex a).choose)
  have hδ_pos : 0 < δ :=
    (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun a _ ↦ (hδ_ex a).choose_spec.1
  have hU_lt : ∀ (a : A) (x y : X),
      dist x x₀ < δ → dist y x₀ < δ → ((ψ a).toFun x y).1 < r a := by
    intro a x y hx hy
    have hle : δ ≤ (hδ_ex a).choose := Finset.inf'_le _ (Finset.mem_univ a)
    exact (hδ_ex a).choose_spec.2 x y (lt_of_lt_of_le hx hle) (lt_of_lt_of_le hy hle)
  let U : Set X := Metric.ball x₀ δ
  have hU_clopen : IsClopen U := by
    rw [← hm_top]
    refine ⟨?_, Metric.isOpen_ball⟩
    rw [← @isOpen_compl_iff X U m.toUniformSpace.toTopologicalSpace, Metric.isOpen_iff]
    intro y hy
    simp only [U, Set.mem_compl_iff, Metric.mem_ball, not_lt] at hy
    refine ⟨δ, hδ_pos, fun z hz ↦ ?_⟩
    simp only [Set.mem_compl_iff]
    by_contra hlt
    have htri := dist_triangle_max y z x₀
    rw [dist_comm y z] at htri
    linarith [max_lt (Metric.mem_ball.mp hz) hlt]
  have hacc_m : @AccPt X m.toUniformSpace.toTopologicalSpace x₀
      (@nhds X m.toUniformSpace.toTopologicalSpace x₀) := by
    rw [hm_top]; exact hacc
  let k : ℕ := Fintype.card A
  let eA : A ≃ Fin k := Fintype.equivFin A
  have hpts_ex : ∀ m_idx : ℕ, ∃ (w : Fin m_idx → X) (η : ℝ),
      0 < η ∧ η < δ ∧
      (∀ i : Fin m_idx, dist (w i) x₀ < δ) ∧
      (∀ i : Fin m_idx, 2 * η ≤ dist (w i) x₀) ∧
      (∀ i j : Fin m_idx, i ≠ j → 2 * η ≤ dist (w i) (w j)) := by
    intro m_idx
    induction m_idx with
    | zero =>
      refine ⟨Fin.elim0, δ / 2, by positivity, by linarith,
        fun i ↦ i.elim0, fun i ↦ i.elim0, fun i ↦ i.elim0⟩
    | succ n ih =>
      obtain ⟨w, η, hη_pos, hη_lt, hw_δ, hw_x₀, hw_sep⟩ := ih
      obtain ⟨wn, hwn_ne, hwn_lt⟩ := @exists_ne_dist_lt_of_accPt X m x₀ hacc_m η hη_pos
      have hwn_pos : 0 < dist wn x₀ := dist_pos.mpr hwn_ne
      let η' : ℝ := dist wn x₀ / 2
      have hη'_pos : 0 < η' := by dsimp [η']; positivity
      have hη'_lt_η : η' < η := by dsimp [η']; linarith
      refine ⟨Fin.snoc w wn, η', hη'_pos, lt_trans hη'_lt_η hη_lt, ?_, ?_, ?_⟩
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]; exact lt_trans hwn_lt hη_lt
        · rw [Fin.snoc_castSucc]; exact hw_δ j
      · intro i
        refine Fin.lastCases ?_ (fun j ↦ ?_) i
        · rw [Fin.snoc_last]; dsimp [η']; linarith
        · rw [Fin.snoc_castSucc]; linarith [hw_x₀ j]
      · intro i j
        refine Fin.lastCases ?_ (fun i' ↦ ?_) i
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro h; exact (h rfl).elim
          · intro _
            rw [Fin.snoc_last, Fin.snoc_castSucc]
            have hne_d : dist wn x₀ ≠ dist x₀ (w j') := by
              rw [dist_comm x₀ (w j')]
              linarith [hw_x₀ j']
            have hultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist wn x₀ (w j') hne_d
            rw [dist_comm x₀ (w j')] at hultra
            rw [hultra]
            linarith [hw_x₀ j', le_max_right (dist wn x₀) (dist (w j') x₀)]
        · refine Fin.lastCases ?_ (fun j' ↦ ?_) j
          · intro _
            rw [Fin.snoc_castSucc, Fin.snoc_last]
            have hne_d : dist (w i') x₀ ≠ dist x₀ wn := by
              rw [dist_comm x₀ wn]
              linarith [hw_x₀ i']
            have hultra := IsUltrametricDist.dist_eq_max_of_dist_ne_dist (w i') x₀ wn hne_d
            rw [dist_comm x₀ wn] at hultra
            rw [hultra]
            linarith [hw_x₀ i', le_max_left (dist (w i') x₀) (dist wn x₀)]
          · intro hne'
            rw [Fin.snoc_castSucc, Fin.snoc_castSucc]
            have hij' : i' ≠ j' := fun h ↦ hne' (by rw [h])
            linarith [hw_sep i' j' hij']
  obtain ⟨wPos, η₀, hη₀_pos, _, hwPos_U, hwPos_x₀, hwPos_sep⟩ := hpts_ex k
  let ballPos : Fin k → Set X := fun i ↦ Metric.ball (wPos i) η₀
  have hball_clopen : ∀ i : Fin k, IsClopen (ballPos i) := by
    intro i
    rw [← hm_top]
    refine ⟨?_, Metric.isOpen_ball⟩
    rw [← @isOpen_compl_iff X (ballPos i) m.toUniformSpace.toTopologicalSpace, Metric.isOpen_iff]
    intro y hy
    simp only [ballPos, Set.mem_compl_iff, Metric.mem_ball, not_lt] at hy
    refine ⟨η₀, hη₀_pos, fun z hz ↦ ?_⟩
    simp only [Set.mem_compl_iff]
    by_contra hlt
    have htri := dist_triangle_max y z (wPos i)
    rw [dist_comm y z] at htri
    linarith [max_lt (Metric.mem_ball.mp hz) hlt]
  have hball_sub_U : ∀ i : Fin k, ballPos i ⊆ U := by
    intro i x hx
    simp only [U, Metric.mem_ball]
    have h1 : dist x (wPos i) < η₀ := hx
    have h2 : dist (wPos i) x₀ < δ := hwPos_U i
    have h3 : η₀ ≤ dist (wPos i) x₀ := by linarith [hwPos_x₀ i]
    exact lt_of_le_of_lt (dist_triangle_max x (wPos i) x₀)
      (max_lt (lt_trans (lt_of_lt_of_le h1 h3) h2) h2)
  have hball_disj : Pairwise (fun i j ↦ Disjoint (ballPos i) (ballPos j)) := by
    intro i j hij
    rw [Set.disjoint_left]
    intro x hxi hxj
    have htri := dist_triangle_max (wPos i) x (wPos j)
    rw [dist_comm (wPos i) x] at htri
    linarith [hwPos_sep i j hij, max_lt (Metric.mem_ball.mp hxi) (Metric.mem_ball.mp hxj)]
  have hx₀_not_ball : ∀ i : Fin k, x₀ ∉ ballPos i := by
    intro i hx
    have h1 : dist x₀ (wPos i) < η₀ := hx
    rw [dist_comm] at h1
    linarith [hwPos_x₀ i]
  let valPos : Fin k → R := fun i ↦
    if ((ψ (eA.symm i)).toFun (wPos i) x₀).1 = r_min then ⟨0, hR.zero_mem⟩
    else ⟨r_min, hr_mem a₀⟩
  let tagU : X → R := fun x ↦
    if h : ∃ i : Fin k, x ∈ ballPos i then valPos h.choose else ⟨0, hR.zero_mem⟩
  have htag_clopen : ∀ v : R, IsClopen { x : X | tagU x = v } := by
    intro v
    let UnionBalls : Set X := ⋃ i : Fin k, ballPos i
    have hUnion_clopen : IsClopen UnionBalls :=
      isClopen_iUnion_of_finite hball_clopen
    by_cases hv0 : v = ⟨0, hR.zero_mem⟩
    · subst hv0
      have heq : { x : X | tagU x = ⟨0, hR.zero_mem⟩ } =
          UnionBallsᶜ ∪ ⋃ (i : Fin k) (_ : valPos i = ⟨0, hR.zero_mem⟩), ballPos i := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_compl_iff, UnionBalls,
          Set.mem_iUnion, exists_prop]
        dsimp [tagU]
        split_ifs with h
        · refine ⟨fun hval ↦ Or.inr ⟨h.choose, hval, h.choose_spec⟩, ?_⟩
          rintro (hnot | ⟨i, hval, hxi⟩)
          · exact (hnot h).elim
          · have hi_eq : i = h.choose := by
              by_contra hne
              exact Set.disjoint_left.mp (hball_disj hne) hxi h.choose_spec
            exact hi_eq ▸ hval
        · exact ⟨fun _ ↦ Or.inl h, fun _ ↦ rfl⟩
      rw [heq]
      exact hUnion_clopen.compl.union
        (isClopen_iUnion_of_finite fun i ↦ isClopen_iUnion_of_finite fun _ ↦ hball_clopen i)
    · have heq : { x : X | tagU x = v } =
          ⋃ (i : Fin k) (_ : valPos i = v), ballPos i := by
        ext x
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop]
        dsimp [tagU]
        split_ifs with h
        · refine ⟨fun hval ↦ ⟨h.choose, hval, h.choose_spec⟩, ?_⟩
          rintro ⟨i, hval, hxi⟩
          have hi_eq : i = h.choose := by
            by_contra hne
            exact Set.disjoint_left.mp (hball_disj hne) hxi h.choose_spec
          exact hi_eq ▸ hval
        · exact ⟨fun h0 ↦ (hv0 h0.symm).elim, fun ⟨i, _, hxi⟩ ↦ (h ⟨i, hxi⟩).elim⟩
      rw [heq]
      exact isClopen_iUnion_of_finite fun i ↦ isClopen_iUnion_of_finite fun _ ↦ hball_clopen i
  let g_fun : X → X → R := fun x y ↦
    if x ∈ U ∧ y ∈ U then
      if tagU x = tagU y then ⟨0, hR.zero_mem⟩ else ⟨max (tagU x).1 (tagU y).1, by
        rcases le_total (tagU x).1 (tagU y).1 with hle | hle
        · rw [max_eq_right hle]; exact (tagU y).2
        · rw [max_eq_left hle]; exact (tagU x).2⟩
    else if x ∉ U ∧ y ∉ U then
      if r_min < ((ψ a₀).toFun x y).1 then (ψ a₀).toFun x y else ⟨0, hR.zero_mem⟩
    else if r_min < ((ψ a₀).toFun x y).1 then (ψ a₀).toFun x y
    else ⟨r_min, hr_mem a₀⟩
  have hg_self : ∀ x : X, (g_fun x x).1 = 0 := by
    intro x
    by_cases hxU : x ∈ U
    · dsimp [g_fun]
      rw [ite_eq_left ⟨hxU, hxU⟩, ite_eq_left rfl]
    · dsimp [g_fun]
      rw [ite_eq_right (fun h ↦ hxU h.1), ite_eq_left ⟨hxU, hxU⟩,
        ite_eq_right (by rw [(ψ a₀).dist_self x]; exact not_lt_of_ge hr_min_pos.le)]
  have hg_comm : ∀ x y : X, g_fun x y = g_fun y x := by
    intro x y
    dsimp [g_fun]
    by_cases hxy : x ∈ U ∧ y ∈ U
    · have hyx : y ∈ U ∧ x ∈ U := ⟨hxy.2, hxy.1⟩
      rw [ite_eq_left hxy, ite_eq_left hyx]
      by_cases ht : tagU x = tagU y
      · rw [ite_eq_left ht, ite_eq_left ht.symm]
      · rw [ite_eq_right ht, ite_eq_right (Ne.symm ht)]
        exact Subtype.ext (max_comm _ _)
    · have hyx : ¬ (y ∈ U ∧ x ∈ U) := fun h ↦ hxy ⟨h.2, h.1⟩
      rw [ite_eq_right hxy, ite_eq_right hyx]
      by_cases hnot : x ∉ U ∧ y ∉ U
      · have hnot' : y ∉ U ∧ x ∉ U := ⟨hnot.2, hnot.1⟩
        rw [ite_eq_left hnot, ite_eq_left hnot', (ψ a₀).dist_comm x y]
      · have hnot' : ¬ (y ∉ U ∧ x ∉ U) := fun h ↦ hnot ⟨h.2, h.1⟩
        rw [ite_eq_right hnot, ite_eq_right hnot', (ψ a₀).dist_comm x y]
  have htag_le : ∀ x : X, (tagU x).1 ≤ r_min := by
    intro x
    dsimp [tagU]
    split_ifs with h
    · dsimp [valPos]; split_ifs
      · exact hr_min_pos.le
      · exact le_rfl
    · exact hr_min_pos.le
  have hg_U_le : ∀ x y : X, x ∈ U → y ∈ U → (g_fun x y).1 ≤ r_min := by
    intro x y hx hy
    dsimp [g_fun]
    rw [ite_eq_left ⟨hx, hy⟩]
    split_ifs
    · exact hr_min_pos.le
    · exact max_le (htag_le x) (htag_le y)
  have hg_cross_ge : ∀ x y : X, ¬ (x ∈ U ∧ y ∈ U) → ¬ (x ∉ U ∧ y ∉ U) →
      r_min ≤ (g_fun x y).1 := by
    intro x y h1 h2
    dsimp [g_fun]
    rw [ite_eq_right h1, ite_eq_right h2]
    split_ifs with hgt
    · exact hgt.le
    · exact le_rfl
  have hg_out_gt : ∀ x y : X, r_min < ((ψ a₀).toFun x y).1 →
      (g_fun x y).1 = ((ψ a₀).toFun x y).1 := by
    intro x y hgt
    have hnotU : ¬ (x ∈ U ∧ y ∈ U) := fun ⟨hx, hy⟩ ↦
      not_lt_of_ge (hU_lt a₀ x y hx hy).le hgt
    dsimp [g_fun]
    rw [ite_eq_right hnotU]
    split_ifs <;> rfl
  have hg_tri : ∀ x y z : X, (g_fun x z).1 ≤ max (g_fun x y).1 (g_fun y z).1 := by
    intro x y z
    by_cases hxz_in : x ∈ U ∧ z ∈ U
    · by_cases hy : y ∈ U
      · by_cases htxz : tagU x = tagU z
        · have h0 : (g_fun x z).1 = 0 := by
            dsimp [g_fun]; rw [ite_eq_left hxz_in, ite_eq_left htxz]
          rw [h0]
          exact le_max_of_le_left (hR.nonneg (g_fun x y).2)
        · dsimp [g_fun]
          rw [ite_eq_left hxz_in, ite_eq_left (And.intro hxz_in.1 hy),
            ite_eq_left (And.intro hy hxz_in.2), ite_eq_right htxz]
          by_cases htxy : tagU x = tagU y
          · have htyz : tagU y ≠ tagU z := htxy ▸ htxz
            rw [ite_eq_left htxy, ite_eq_right htyz, htxy]
            exact le_max_of_le_right le_rfl
          · by_cases htyz : tagU y = tagU z
            · rw [ite_eq_right htxy, ite_eq_left htyz, ← htyz]
              exact le_max_of_le_left le_rfl
            · rw [ite_eq_right htxy, ite_eq_right htyz]
              exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
                (le_trans (le_max_right _ _) (le_max_right _ _))
      · exact (hg_U_le x z hxz_in.1 hxz_in.2).trans
          (le_max_of_le_left (hg_cross_ge x y (fun h ↦ hy h.2) (fun h ↦ h.1 hxz_in.1)))
    · by_cases hxz_out : x ∉ U ∧ z ∉ U
      · by_cases hgt_xz : r_min < ((ψ a₀).toFun x z).1
        · rw [hg_out_gt x z hgt_xz]
          rcases le_max_iff.mp ((ψ a₀).dist_triangle_max x y z) with h1 | h2
          · have hgt_xy := lt_of_lt_of_le hgt_xz h1
            rw [hg_out_gt x y hgt_xy]
            exact le_max_of_le_left h1
          · have hgt_yz := lt_of_lt_of_le hgt_xz h2
            rw [hg_out_gt y z hgt_yz]
            exact le_max_of_le_right h2
        · have h0 : (g_fun x z).1 = 0 := by
            dsimp [g_fun]
            rw [ite_eq_right hxz_in, ite_eq_left hxz_out, ite_eq_right hgt_xz]
          rw [h0]
          exact le_max_of_le_left (hR.nonneg (g_fun x y).2)
      · have hor_cross : (¬ (x ∈ U ∧ y ∈ U) ∧ ¬ (x ∉ U ∧ y ∉ U)) ∨
            (¬ (y ∈ U ∧ z ∈ U) ∧ ¬ (y ∉ U ∧ z ∉ U)) := by
          by_cases hy : y ∈ U
          · by_cases hx : x ∈ U
            · exact Or.inr ⟨fun h ↦ hxz_in ⟨hx, h.2⟩, fun h ↦ h.1 hy⟩
            · exact Or.inl ⟨fun h ↦ hx h.1, fun h ↦ h.2 hy⟩
          · by_cases hx : x ∈ U
            · exact Or.inl ⟨fun h ↦ hy h.2, fun h ↦ h.1 hx⟩
            · exact Or.inr ⟨fun h ↦ hy h.1, fun h ↦ hxz_out ⟨hx, h.2⟩⟩
        have hmax_ge : r_min ≤ max (g_fun x y).1 (g_fun y z).1 := by
          rcases hor_cross with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact le_max_of_le_left (hg_cross_ge x y h1 h2)
          · exact le_max_of_le_right (hg_cross_ge y z h1 h2)
        by_cases hgt_xz : r_min < ((ψ a₀).toFun x z).1
        · rw [hg_out_gt x z hgt_xz]
          rcases le_max_iff.mp ((ψ a₀).dist_triangle_max x y z) with h1 | h2
          · rw [hg_out_gt x y (lt_of_lt_of_le hgt_xz h1)]
            exact le_max_of_le_left h1
          · rw [hg_out_gt y z (lt_of_lt_of_le hgt_xz h2)]
            exact le_max_of_le_right h2
        · dsimp [g_fun]
          rw [ite_eq_right hxz_in, ite_eq_right hxz_out, ite_eq_right hgt_xz]
          exact hmax_ge
  let Imψ₀ : Set ℝ := Set.range (fun p : X × X ↦ ((ψ a₀).toFun p.1 p.2).1)
  have hImψ₀_nonneg : Imψ₀ ⊆ Set.Ici 0 := by
    rintro _ ⟨p, rfl⟩; exact hR.nonneg ((ψ a₀).toFun p.1 p.2).2
  have hg_ten : IsTenuous (Set.range (fun p : X × X ↦ (g_fun p.1 p.2).1)) := by
    have hunion_ten : IsTenuous (Imψ₀ ∪ {0, r_min}) :=
      isTenuous_union (ψ a₀).isTenuous_range hImψ₀_nonneg
        (isTenuous_iff.mpr (Or.inl ((Set.finite_singleton r_min).insert 0)))
        (by rintro _ (rfl | rfl)
            · exact le_rfl
            · exact hr_min_pos.le)
    have hunion_nonneg : Imψ₀ ∪ {0, r_min} ⊆ Set.Ici 0 := by
      rintro _ (⟨p, rfl⟩ | rfl | rfl)
      · exact hR.nonneg ((ψ a₀).toFun p.1 p.2).2
      · exact le_rfl
      · exact hr_min_pos.le
    refine hunion_ten.rangeSubset hunion_nonneg ?_ ⟨(x₀, x₀), hg_self x₀⟩
    rintro _ ⟨⟨x, y⟩, rfl⟩
    dsimp [g_fun]
    split_ifs with hxy htag hnot hgt₁ hgt₂
    · exact Or.inr (Or.inl rfl)
    · rcases le_total (tagU x).1 (tagU y).1 with hle | hle
      · simp only [max_eq_right hle]
        dsimp [tagU]; split_ifs
        · dsimp [valPos]; split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
      · simp only [max_eq_left hle]
        dsimp [tagU]; split_ifs
        · dsimp [valPos]; split_ifs
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr rfl)
        · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨(x, y), rfl⟩
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl ⟨(x, y), rfl⟩
    · exact Or.inr (Or.inr rfl)
  have hg_clopen : ∀ v : R, v.1 ≠ 0 →
      @IsClopen (X × X) (@instTopologicalSpaceProd X X m.toUniformSpace.toTopologicalSpace
        m.toUniformSpace.toTopologicalSpace) { p : X × X | g_fun p.1 p.2 = v } := by
    intro v hv0
    have hUU_clopen : IsClopen (U ×ˢ U) := hU_clopen.prod hU_clopen
    have hUcUc_clopen : IsClopen (Uᶜ ×ˢ Uᶜ) := hU_clopen.compl.prod hU_clopen.compl
    have hCross_clopen : IsClopen ((U ×ˢ Uᶜ) ∪ (Uᶜ ×ˢ U)) :=
      (hU_clopen.prod hU_clopen.compl).union (hU_clopen.compl.prod hU_clopen)
    let above : Set (X × X) :=
      ⋃ (s : ℝ) (_ : s ∈ Imψ₀ ∩ Set.Ioi r_min),
        { p : X × X | ((ψ a₀).toFun p.1 p.2).1 = s }
    have habove_fin : (Imψ₀ ∩ Set.Ioi r_min).Finite :=
      (((isTenuous_iff_isClosed_and_finite_inter_Ici hImψ₀_nonneg).mp
        (ψ a₀).isTenuous_range).2 r_min hr_min_pos).subset
        (Set.inter_subset_inter_right _ Set.Ioi_subset_Ici_self)
    have hcont_ψ₀ : Continuous (fun p : X × X ↦ (ψ a₀).toFun p.1 p.2) :=
      (ψ a₀).continuous_toFun
    have habove_clopen : IsClopen above := by
      refine habove_fin.isClopen_biUnion fun s hs ↦ ?_
      rcases hs with ⟨⟨q, rfl⟩, hs_gt⟩
      have hq_ne : ((ψ a₀).toFun q.1 q.2).1 ≠ 0 :=
        ne_of_gt (lt_of_le_of_lt hr_min_pos.le hs_gt)
      have heq : { p : X × X | ((ψ a₀).toFun p.1 p.2).1 = ((ψ a₀).toFun q.1 q.2).1 } =
          { p : X × X | (ψ a₀).toFun p.1 p.2 = (ψ a₀).toFun q.1 q.2 } := by
        ext p; simp [Subtype.ext_iff]
      rw [heq]
      exact isClopen_fiber_of_isTenuous hR hcont_ψ₀ (ψ a₀).isTenuous_range
        ((ψ a₀).toFun q.1 q.2) hq_ne
    have habove_iff : ∀ p : X × X, p ∈ above ↔ r_min < ((ψ a₀).toFun p.1 p.2).1 := by
      intro p
      simp only [above, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_Ioi,
        Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun ⟨_, ⟨_, hgt⟩, heq⟩ ↦ heq ▸ hgt,
        fun hgt ↦ ⟨((ψ a₀).toFun p.1 p.2).1, ⟨⟨p, rfl⟩, hgt⟩, rfl⟩⟩
    have hfiber_eq : { p : X × X | g_fun p.1 p.2 = v } =
        ((U ×ˢ U) ∩ { p : X × X | tagU p.1 ≠ tagU p.2 ∧
          max (tagU p.1).1 (tagU p.2).1 = v.1 }) ∪
        ((Uᶜ ×ˢ Uᶜ) ∩ (above ∩ { p : X × X | (ψ a₀).toFun p.1 p.2 = v })) ∪
        (((U ×ˢ Uᶜ) ∪ (Uᶜ ×ˢ U)) ∩
          ((above ∩ { p : X × X | (ψ a₀).toFun p.1 p.2 = v }) ∪
           (aboveᶜ ∩ { p : X × X | r_min = v.1 }))) := by
      ext ⟨x, y⟩
      simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_prod,
        Set.mem_compl_iff, habove_iff]
      dsimp [g_fun]
      by_cases hxU : x ∈ U <;> by_cases hyU : y ∈ U
      · rw [ite_eq_left ⟨hxU, hyU⟩]
        split_ifs with htag
        · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, ?_⟩
          rintro ((⟨_, hne, _⟩ | ⟨⟨hx', _⟩, _⟩) | ⟨(⟨_, hy'⟩ | ⟨hx', _⟩), _⟩)
          · exact (hne htag).elim
          · exact (hx' hxU).elim
          · exact (hy' hyU).elim
          · exact (hx' hxU).elim
        · refine ⟨fun hmax ↦ Or.inl (Or.inl ⟨⟨hxU, hyU⟩, htag, congrArg Subtype.val hmax⟩), ?_⟩
          rintro ((⟨_, _, hmax⟩ | ⟨⟨hx', _⟩, _⟩) | ⟨(⟨_, hy'⟩ | ⟨hx', _⟩), _⟩)
          · exact Subtype.ext hmax
          · exact (hx' hxU).elim
          · exact (hy' hyU).elim
          · exact (hx' hxU).elim
      · have hnot1 : ¬ (x ∈ U ∧ y ∈ U) := fun h ↦ hyU h.2
        have hnot2 : ¬ (x ∉ U ∧ y ∉ U) := fun h ↦ h.1 hxU
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
        split_ifs with hgt
        · refine ⟨fun hψv ↦ Or.inr ⟨Or.inl ⟨hxU, hyU⟩, Or.inl ⟨hgt, hψv⟩⟩, ?_⟩
          rintro ((⟨⟨_, hy'⟩, _⟩ | ⟨⟨hx', _⟩, _⟩) | ⟨_, ⟨_, hψv⟩ | ⟨hnot_gt, _⟩⟩)
          · exact (hyU hy').elim
          · exact (hx' hxU).elim
          · exact hψv
          · exact (hnot_gt hgt).elim
        · refine ⟨fun hrv ↦ Or.inr ⟨Or.inl ⟨hxU, hyU⟩,
              Or.inr ⟨hgt, congrArg Subtype.val hrv⟩⟩, ?_⟩
          rintro ((⟨⟨_, hy'⟩, _⟩ | ⟨⟨hx', _⟩, _⟩) | ⟨_, ⟨hgt', _⟩ | ⟨_, hrv⟩⟩)
          · exact (hyU hy').elim
          · exact (hx' hxU).elim
          · exact (hgt hgt').elim
          · exact Subtype.ext hrv
      · have hnot1 : ¬ (x ∈ U ∧ y ∈ U) := fun h ↦ hxU h.1
        have hnot2 : ¬ (x ∉ U ∧ y ∉ U) := fun h ↦ h.2 hyU
        rw [ite_eq_right hnot1, ite_eq_right hnot2]
        split_ifs with hgt
        · refine ⟨fun hψv ↦ Or.inr ⟨Or.inr ⟨hxU, hyU⟩, Or.inl ⟨hgt, hψv⟩⟩, ?_⟩
          rintro ((⟨⟨hx', _⟩, _⟩ | ⟨⟨_, hy'⟩, _⟩) | ⟨_, ⟨_, hψv⟩ | ⟨hnot_gt, _⟩⟩)
          · exact (hxU hx').elim
          · exact (hy' hyU).elim
          · exact hψv
          · exact (hnot_gt hgt).elim
        · refine ⟨fun hrv ↦ Or.inr ⟨Or.inr ⟨hxU, hyU⟩,
              Or.inr ⟨hgt, congrArg Subtype.val hrv⟩⟩, ?_⟩
          rintro ((⟨⟨hx', _⟩, _⟩ | ⟨⟨_, hy'⟩, _⟩) | ⟨_, ⟨hgt', _⟩ | ⟨_, hrv⟩⟩)
          · exact (hxU hx').elim
          · exact (hy' hyU).elim
          · exact (hgt hgt').elim
          · exact Subtype.ext hrv
      · have hnot1 : ¬ (x ∈ U ∧ y ∈ U) := fun h ↦ hxU h.1
        rw [ite_eq_right hnot1, ite_eq_left ⟨hxU, hyU⟩]
        split_ifs with hgt
        · refine ⟨fun hψv ↦ Or.inl (Or.inr ⟨⟨hxU, hyU⟩, hgt, hψv⟩), ?_⟩
          rintro ((⟨⟨hx', _⟩, _⟩ | ⟨_, _, hψv⟩) | ⟨(⟨hx', _⟩ | ⟨_, hy'⟩), _⟩)
          · exact (hxU hx').elim
          · exact hψv
          · exact (hxU hx').elim
          · exact (hyU hy').elim
        · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, ?_⟩
          rintro ((⟨⟨hx', _⟩, _⟩ | ⟨_, hgt', _⟩) | ⟨(⟨hx', _⟩ | ⟨_, hy'⟩), _⟩)
          · exact (hxU hx').elim
          · exact (hgt hgt').elim
          · exact (hxU hx').elim
          · exact (hyU hy').elim
    have htag_pair_clopen : IsClopen { p : X × X | tagU p.1 ≠ tagU p.2 ∧
        max (tagU p.1).1 (tagU p.2).1 = v.1 } := by
      have heq_tag' : { p : X × X | tagU p.1 ≠ tagU p.2 ∧
          max (tagU p.1).1 (tagU p.2).1 = v.1 } =
          ((Prod.fst ⁻¹' { x : X | tagU x = ⟨0, hR.zero_mem⟩ }) ∩
           (Prod.snd ⁻¹' { y : X | tagU y = v })) ∪
          ((Prod.fst ⁻¹' { x : X | tagU x = v }) ∩
           (Prod.snd ⁻¹' { y : X | tagU y = ⟨0, hR.zero_mem⟩ })) := by
        ext ⟨x, y⟩
        simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_inter_iff, Set.mem_preimage]
        constructor
        · rintro ⟨hne, hmax⟩
          have hx_cases : tagU x = ⟨0, hR.zero_mem⟩ ∨ tagU x = ⟨r_min, hr_mem a₀⟩ := by
            dsimp [tagU]; split_ifs
            · dsimp [valPos]; split_ifs
              · exact Or.inl rfl
              · exact Or.inr rfl
            · exact Or.inl rfl
          have hy_cases : tagU y = ⟨0, hR.zero_mem⟩ ∨ tagU y = ⟨r_min, hr_mem a₀⟩ := by
            dsimp [tagU]; split_ifs
            · dsimp [valPos]; split_ifs
              · exact Or.inl rfl
              · exact Or.inr rfl
            · exact Or.inl rfl
          rcases hx_cases with hx0 | hxr <;> rcases hy_cases with hy0 | hyr
          · exact (hne (hx0.trans hy0.symm)).elim
          · rw [hx0, hyr, max_eq_right hr_min_pos.le] at hmax
            exact Or.inl ⟨hx0, hyr.trans (Subtype.ext hmax)⟩
          · rw [hxr, hy0, max_eq_left hr_min_pos.le] at hmax
            exact Or.inr ⟨hxr.trans (Subtype.ext hmax), hy0⟩
          · exact (hne (hxr.trans hyr.symm)).elim
        · rintro (⟨hx0, hyv⟩ | ⟨hxv, hy0⟩)
          · rw [hx0, hyv]
            exact ⟨fun h ↦ hv0 (congrArg Subtype.val h).symm, max_eq_right (hR.nonneg v.2)⟩
          · rw [hxv, hy0]
            exact ⟨fun h ↦ hv0 (congrArg Subtype.val h), max_eq_left (hR.nonneg v.2)⟩
      rw [heq_tag']
      exact (((htag_clopen _).preimage continuous_fst).inter
          ((htag_clopen _).preimage continuous_snd)).union
        (((htag_clopen _).preimage continuous_fst).inter
          ((htag_clopen _).preimage continuous_snd))
    have hψ_v_clopen : IsClopen { p : X × X | (ψ a₀).toFun p.1 p.2 = v } :=
      isClopen_fiber_of_isTenuous hR hcont_ψ₀ (ψ a₀).isTenuous_range v hv0
    have hconst_clopen : IsClopen { p : X × X | r_min = v.1 } := by
      by_cases hrv : r_min = v.1
      · have : { p : X × X | r_min = v.1 } = Set.univ := by ext; simp [hrv]
        rw [this]; exact isClopen_univ
      · have : { p : X × X | r_min = v.1 } = ∅ := by ext; simp [hrv]
        rw [this]; exact isClopen_empty
    have hres : IsClopen (((U ×ˢ U) ∩ { p : X × X | tagU p.1 ≠ tagU p.2 ∧
          max (tagU p.1).1 (tagU p.2).1 = v.1 }) ∪
        ((Uᶜ ×ˢ Uᶜ) ∩ (above ∩ { p : X × X | (ψ a₀).toFun p.1 p.2 = v })) ∪
        (((U ×ˢ Uᶜ) ∪ (Uᶜ ×ˢ U)) ∩
          ((above ∩ { p : X × X | (ψ a₀).toFun p.1 p.2 = v }) ∪
           (aboveᶜ ∩ { p : X × X | r_min = v.1 })))) :=
      ((hUU_clopen.inter htag_pair_clopen).union
        (hUcUc_clopen.inter (habove_clopen.inter hψ_v_clopen))).union
        (hCross_clopen.inter ((habove_clopen.inter hψ_v_clopen).union
          (habove_clopen.compl.inter hconst_clopen)))
    rw [hfiber_eq]
    convert hres
  have hg_cont : Continuous (fun p : X × X ↦ g_fun p.1 p.2) := by
    have hcont_inst := (ContinuousPseudoUltrametric.ofClopenTenuous (X := X) hR g_fun
      hg_self hg_comm hg_tri hg_ten (fun v hv ↦ by
        have h1 := hg_clopen v hv
        convert h1 <;> exact hm_top.symm)).continuous_toFun
    rwa [ContinuousPseudoUltrametric.ofClopenTenuous_toFun] at hcont_inst
  let g : ContinuousPseudoUltrametric X hR := ⟨g_fun, hg_cont, hg_self, hg_comm, hg_tri⟩
  have hpoint_aa₀ : ∀ (a' : A) (x y : X),
      ((ψ a').toFun x y).1 ≤ max ((ψ a₀).toFun x y).1 (r a') ∧
        ((ψ a₀).toFun x y).1 ≤ max ((ψ a').toFun x y).1 (r a') := by
    intro a' x y
    have hdist_a'a₀ : dist (ψ a') (ψ a₀) = dist a' a₀ := hψ.dist_eq a' a₀
    have ha'_a₀_le : dist a' a₀ ≤ r a' := by
      have := hr_tri₂ a' a₀
      rwa [max_eq_left (hr_min_le a')] at this
    by_cases heq : (ψ a').toFun x y = (ψ a₀).toFun x y
    · rw [heq]; exact ⟨le_max_left _ _, le_max_left _ _⟩
    · have hle : max ((ψ a').toFun x y).1 ((ψ a₀).toFun x y).1 ≤ r a' := by
        have h1 : dist (ψ a') (ψ a₀) ≤ r a' := hdist_a'a₀.trans_le ha'_a₀_le
        have h2 := (pseudoUltrametricDist_isGreatest (fun h ↦
          heq (congrArg (fun k : ContinuousPseudoUltrametric X hR ↦ k.toFun x y) h))).2
          ⟨x, y, heq, rfl⟩
        exact h2.trans h1
      exact ⟨(le_max_left _ _).trans (hle.trans (le_max_right _ _)),
        (le_max_right _ _).trans (hle.trans (le_max_right _ _))⟩
  have hg_bound : ∀ (a' : A) (x y : X),
      ((ψ a').toFun x y).1 ≤ max (g.toFun x y).1 (r a') ∧
        (g.toFun x y).1 ≤ max ((ψ a').toFun x y).1 (r a') := by
    intro a' x y
    obtain ⟨h1, h2⟩ := hpoint_aa₀ a' x y
    have hmin_le : r_min ≤ r a' := hr_min_le a'
    change ((ψ a').toFun x y).1 ≤ max (g_fun x y).1 (r a') ∧
      (g_fun x y).1 ≤ max ((ψ a').toFun x y).1 (r a')
    by_cases hxy : x ∈ U ∧ y ∈ U
    · have hψa'_lt : ((ψ a').toFun x y).1 < r a' := hU_lt a' x y hxy.1 hxy.2
      have hg_le : (g_fun x y).1 ≤ r_min := hg_U_le x y hxy.1 hxy.2
      exact ⟨le_max_of_le_right hψa'_lt.le, le_max_of_le_right (hg_le.trans hmin_le)⟩
    · dsimp [g_fun]
      rw [ite_eq_right hxy]
      split_ifs with hnot hgt₁ hgt₂
      · exact ⟨h1, h2⟩
      · push Not at hgt₁
        have hψa'_le : ((ψ a').toFun x y).1 ≤ r a' := by
          rcases le_max_iff.mp h1 with h | h <;> linarith
        exact ⟨le_max_of_le_right hψa'_le, le_max_of_le_right (hr_pos a').le⟩
      · exact ⟨h1, h2⟩
      · push Not at hgt₂
        have hψa'_le : ((ψ a').toFun x y).1 ≤ r a' := by
          rcases le_max_iff.mp h1 with h | h <;> linarith
        exact ⟨le_max_of_le_right hψa'_le, le_max_of_le_right hmin_le⟩
  refine ⟨g, fun a ↦ ?_⟩
  have hdist_aa₀ : dist (ψ a) (ψ a₀) = dist a a₀ := hψ.dist_eq a a₀
  have ha_a₀_le : dist a a₀ ≤ r a := by
    have := hr_tri₂ a a₀
    rwa [max_eq_left (hr_min_le a)] at this
  by_cases ha_eq : r a = r_min
  · refine ((pseudoUltrametricDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · let i := eA a
      let wi := wPos i
      have hwi_mem : ∃ j : Fin k, wi ∈ ballPos j := ⟨i, Metric.mem_ball_self hη₀_pos⟩
      have hchoose_eq : hwi_mem.choose = i := by
        by_contra hne
        exact Set.disjoint_left.mp (hball_disj hne)
          hwi_mem.choose_spec (Metric.mem_ball_self hη₀_pos)
      have hx₀_not : ¬ ∃ j : Fin k, x₀ ∈ ballPos j := fun ⟨j, hj⟩ ↦ hx₀_not_ball j hj
      have hwi_U : wi ∈ U := hball_sub_U i (Metric.mem_ball_self hη₀_pos)
      have hx₀_U : x₀ ∈ U := Metric.mem_ball_self hδ_pos
      have htag_wi : tagU wi = valPos i := by
        dsimp [tagU]; rw [dite_eq_left hwi_mem, hchoose_eq]
      have htag_x₀ : tagU x₀ = ⟨0, hR.zero_mem⟩ := by
        dsimp [tagU]; rw [dite_eq_right hx₀_not]
      have hg_wix₀ : g.toFun wi x₀ = valPos i := by
        change g_fun wi x₀ = valPos i
        dsimp [g_fun]
        rw [ite_eq_left ⟨hwi_U, hx₀_U⟩, htag_wi, htag_x₀]
        dsimp [valPos]
        by_cases heq : ((ψ (eA.symm i)).toFun (wPos i) x₀).1 = r_min
        · simp only [heq, ↓reduceIte]
        · have hne0 : (⟨r_min, hr_mem a₀⟩ : R) ≠ ⟨0, hR.zero_mem⟩ :=
            fun h ↦ hr_min_pos.ne' (congrArg Subtype.val h)
          simp only [heq, hne0, ↓reduceIte]
          apply Subtype.ext
          exact max_eq_left hr_min_pos.le
      have hψ_wix₀ : (ψ a).toFun wi x₀ = (ψ (eA.symm i)).toFun (wPos i) x₀ := by
        have ha_i : eA.symm i = a := eA.symm_apply_apply a
        rw [ha_i]
      refine ⟨wi, x₀, ?_, ?_⟩
      · rw [hg_wix₀, hψ_wix₀]
        dsimp [valPos]
        split_ifs with heq_r
        · intro hsub
          exact hr_min_pos.ne' (heq_r.symm.trans (congrArg Subtype.val hsub))
        · intro hsub
          exact heq_r (congrArg Subtype.val hsub)
      · rw [hg_wix₀, hψ_wix₀, ha_eq]
        dsimp [valPos]
        split_ifs with heq_r
        · rw [heq_r, max_eq_left hr_min_pos.le]
        · have hlt_rmin : ((ψ (eA.symm i)).toFun (wPos i) x₀).1 < r_min := by
            rw [← hψ_wix₀, ← ha_eq]
            exact hU_lt a wi x₀ hwi_U hx₀_U
          exact max_eq_right hlt_rmin.le
    · intro x y hgt
      by_contra hne
      obtain ⟨b1, b2⟩ := hg_bound a x y
      have hx_val_ne : ((ψ a).toFun x y).1 ≠ (g.toFun x y).1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy ((ψ a).toFun x y).1 (g.toFun x y).1 with hlt | heq | hgt'
      · rw [max_eq_right hlt.le] at hgt
        rcases le_max_iff.mp b2 with h | h <;> linarith
      · exact (hx_val_ne heq).elim
      · rw [max_eq_left hgt'.le] at hgt
        rcases le_max_iff.mp b1 with h | h <;> linarith
  · have ha_gt_min : r_min < r a := lt_of_le_of_ne (hr_min_le a) (Ne.symm ha_eq)
    have hra_le : r a ≤ dist a a₀ := by
      have htri := hr_tri₁ a a₀
      rcases le_max_iff.mp htri with h1 | h2
      · exact h1
      · exfalso; linarith
    have hd_aa₀ : dist (ψ a) (ψ a₀) = r a :=
      hdist_aa₀.trans (le_antisymm ha_a₀_le hra_le)
    obtain ⟨⟨xr, yr, hxr_ne, hxr_max⟩, _⟩ :=
      (pseudoUltrametricDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) (ψ a₀)).mp hd_aa₀.symm
    have hxr_not_UU : ¬ (xr ∈ U ∧ yr ∈ U) := by
      rintro ⟨hxrU, hyrU⟩
      have h1 := hU_lt a xr yr hxrU hyrU
      have h2 := lt_trans (hU_lt a₀ xr yr hxrU hyrU) ha_gt_min
      linarith [max_lt h1 h2]
    refine ((pseudoUltrametricDist_eq_iff ⟨hr_mem a, (hr_pos a).ne'⟩ (ψ a) g).mpr ⟨?_, ?_⟩).symm
    · by_cases hgt₀ : r_min < ((ψ a₀).toFun xr yr).1
      · have hg_eq_ψ₀ : g.toFun xr yr = (ψ a₀).toFun xr yr :=
          Subtype.ext (hg_out_gt xr yr hgt₀)
        refine ⟨xr, yr, ?_, ?_⟩
        · rw [hg_eq_ψ₀]; exact hxr_ne
        · rw [hg_eq_ψ₀]; exact hxr_max
      · have hg_xryr : (g.toFun xr yr).1 ≤ r_min := by
          change (g_fun xr yr).1 ≤ r_min
          dsimp [g_fun]
          rw [ite_eq_right hxr_not_UU]
          split_ifs with hnot
          · exact hr_min_pos.le
          · exact le_rfl
        have hψa_xryr : ((ψ a).toFun xr yr).1 = r a := by
          rcases le_max_iff.mp hxr_max.ge with h1 | h2
          · exact le_antisymm ((le_max_left _ _).trans hxr_max.le) h1
          · exfalso; linarith
        have hg_lt : (g.toFun xr yr).1 < ((ψ a).toFun xr yr).1 := by linarith
        refine ⟨xr, yr, fun h ↦ hg_lt.ne (congrArg Subtype.val h.symm), ?_⟩
        rw [max_eq_left hg_lt.le, hψa_xryr]
    · intro x y hgt
      by_contra hne
      obtain ⟨b1, b2⟩ := hg_bound a x y
      have hx_val_ne : ((ψ a).toFun x y).1 ≠ (g.toFun x y).1 := fun h ↦ hne (Subtype.ext h)
      rcases lt_trichotomy ((ψ a).toFun x y).1 (g.toFun x y).1 with hlt | heq | hgt'
      · rw [max_eq_right hlt.le] at hgt
        rcases le_max_iff.mp b2 with h | h <;> linarith
      · exact (hx_val_ne heq).elim
      · rw [max_eq_left hgt'.le] at hgt
        rcases le_max_iff.mp b1 with h | h <;> linarith

/-- **Theorem `thm:univ4` (2) (`Unique.tex`, lines 1685–1692)**:
For every compact ultrametrizable space `X` with an accumulation point and every countable range
set `R`, `(Cpu(X, R), UD_X^R)` is an $R$-Urysohn universal ultrametric space. -/
theorem isUrysohnUniversalUltrametric_continuousPseudoUltrametric
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X)
    {R : Set ℝ} (hR : IsRangeSet R) (hR_cnt : R.Countable) :
    @IsUrysohnUniversalUltrametric R (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) := by
  exact @isUrysohnUniversalUltrametric_iff R (ContinuousPseudoUltrametric X hR)
    (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) |>.mpr
    ⟨@isUltrametricDist_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR,
      @isRValuedDist_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR,
      separableSpace_continuousPseudoUltrametric_of_countable X hX hR hR_cnt,
      @completeSpace_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR,
      isFiniteRUltrametricInjective_continuousPseudoUltrametric X hX hR⟩

/-- The $S$-piece `Π_{Cpu(X, R)}(S) = Cpu(X, S)` inside `Cpu(X, R)` for `S ∈ TEN(R)`. -/
def continuousPseudoUltrametricSubspace (X : Type*) [TopologicalSpace X]
    {R : Set ℝ} (hR : IsRangeSet R) (S : tenuousRangeSubsets R) :
    Set (ContinuousPseudoUltrametric X hR) :=
  { d : ContinuousPseudoUltrametric X hR | ∀ x y : X, (d.toFun x y).1 ∈ S.1 }

/-- Canonical isometric bijection between `continuousPseudoUltrametricSubspace X hR S` and
`Cpu(X, S)`. -/
noncomputable def continuousPseudoUltrametricSubspaceEquiv (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R) (S : tenuousRangeSubsets R) :
    @IsometryEquiv ↑(continuousPseudoUltrametricSubspace X hR S)
      (ContinuousPseudoUltrametric X (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
      (@Subtype.metricSpace (ContinuousPseudoUltrametric X hR)
        (fun d ↦ d ∈ continuousPseudoUltrametricSubspace X hR S)
        (metricSpaceContinuousPseudoUltrametric X hR)).toPseudoEMetricSpace
      (metricSpaceContinuousPseudoUltrametric X
        (mem_tenuousRangeSubsets_iff.mp S.2).2.1).toPseudoEMetricSpace := by
  classical
  have hSR : S.1 ⊆ R := (mem_tenuousRangeSubsets_iff.mp S.2).1
  have hS_rng : IsRangeSet S.1 := (mem_tenuousRangeSubsets_iff.mp S.2).2.1
  let instM := metricSpaceContinuousPseudoUltrametric X hR
  let mS := metricSpaceContinuousPseudoUltrametric X hS_rng
  let toF : ↑(continuousPseudoUltrametricSubspace X hR S) →
      ContinuousPseudoUltrametric X hS_rng := fun d ↦
    { toFun := fun x y ↦ ⟨(d.1.toFun x y).1, d.2 x y⟩
      continuous_toFun :=
        Continuous.subtype_mk (continuous_subtype_val.comp d.1.continuous_toFun) _
      dist_self := d.1.dist_self
      dist_comm := fun x y ↦ Subtype.ext (congrArg (fun q : R ↦ q.1) (d.1.dist_comm x y))
      dist_triangle_max := d.1.dist_triangle_max }
  let invF : ContinuousPseudoUltrametric X hS_rng →
      ↑(continuousPseudoUltrametricSubspace X hR S) := fun e ↦
    ⟨{ toFun := fun x y ↦ ⟨(e.toFun x y).1, hSR (e.toFun x y).2⟩
       continuous_toFun :=
         Continuous.subtype_mk (continuous_subtype_val.comp e.continuous_toFun) _
       dist_self := e.dist_self
       dist_comm := fun x y ↦ Subtype.ext (congrArg (fun q : S.1 ↦ q.1) (e.dist_comm x y))
       dist_triangle_max := e.dist_triangle_max },
     fun x y ↦ (e.toFun x y).2⟩
  have hleft : Function.LeftInverse invF toF := fun d ↦ by
    apply Subtype.ext; ext x y; rfl
  have hright : Function.RightInverse invF toF := fun e ↦ by
    ext x y; rfl
  have hiso : Isometry toF := by
    refine Isometry.of_dist_eq fun d₁ d₂ ↦ ?_
    change pseudoUltrametricDist (toF d₁) (toF d₂) = pseudoUltrametricDist d₁.1 d₂.1
    by_cases hd12 : d₁ = d₂
    · subst hd12
      rw [pseudoUltrametricDist_eq_zero_of_eq, pseudoUltrametricDist_eq_zero_of_eq]
    · have hto_ne : toF d₁ ≠ toF d₂ := fun h ↦ hd12 (hleft d₁ ▸ hleft d₂ ▸ congrArg invF h)
      have hd12_val : d₁.1 ≠ d₂.1 := fun h ↦ hd12 (Subtype.ext h)
      have h1 := @pseudoUltrametricDist_isGreatest X _ _ S.1 hS_rng (toF d₁) (toF d₂) hto_ne
      have h2 := @pseudoUltrametricDist_isGreatest X _ _ R hR d₁.1 d₂.1 hd12_val
      have hset : pseudoUltrametricDiffSet (toF d₁) (toF d₂) =
          pseudoUltrametricDiffSet d₁.1 d₂.1 := by
        ext r
        simp only [mem_pseudoUltrametricDiffSet_iff, toF, ne_eq, Subtype.ext_iff]
      rw [hset] at h1
      exact h1.unique h2
  exact ⟨⟨toF, invF, hleft, hright⟩, hiso⟩

/-- Property `(P4)` for `Cpu(X, R)` (`Unique.tex`, lines 1793–1805): for `S, T ∈ TEN(R)` and
`d ∈ Cpu(X, T)`, `infDist d Cpu(X, S) ∈ (T \ S) ∪ {0}`. -/
theorem continuousPseudoUltrametricInfDist_mem (X : Type*) [TopologicalSpace X]
    [CompactSpace X] {R : Set ℝ} (hR : IsRangeSet R)
    (S T : tenuousRangeSubsets R) (d : ContinuousPseudoUltrametric X hR)
    (hdT : d ∈ continuousPseudoUltrametricSubspace X hR T) :
    @Metric.infDist (ContinuousPseudoUltrametric X hR)
      (metricSpaceContinuousPseudoUltrametric X hR).toPseudoMetricSpace
      d (continuousPseudoUltrametricSubspace X hR S) ∈ insert (0 : ℝ) (T.1 \ S.1) := by
  let _ := metricSpaceContinuousPseudoUltrametric X hR
  have _ := isUltrametricDist_continuousPseudoUltrametric X hR
  let ImD : Set ℝ := Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1)
  have hIm_nonneg : ImD ⊆ Set.Ici 0 := by
    rintro _ ⟨p, rfl⟩; exact hR.nonneg (d.toFun p.1 p.2).2
  have hIm_sub_T : ImD ⊆ T.1 := by
    rintro _ ⟨p, rfl⟩; exact hdT p.1 p.2
  by_cases hsub : ImD ⊆ S.1
  · have hdS : d ∈ continuousPseudoUltrametricSubspace X hR S := fun x y ↦ hsub ⟨(x, y), rfl⟩
    rw [Metric.infDist_zero_of_mem hdS]
    exact Or.inl rfl
  · have hdiff_ne : (ImD \ S.1).Nonempty := Set.sdiff_nonempty.mpr hsub
    have hX_ne : Nonempty X := by
      by_contra hemp
      rw [not_nonempty_iff] at hemp
      exact hsub (by rintro _ ⟨p, _⟩; exact hemp.elim p.1)
    obtain ⟨x₀⟩ := hX_ne
    have h0_ImD : (0 : ℝ) ∈ ImD := ⟨(x₀, x₀), d.dist_self x₀⟩
    have hins_nonneg : insert (0 : ℝ) (ImD \ S.1) ⊆ Set.Ici 0 :=
      Set.insert_subset le_rfl (Set.sdiff_subset.trans hIm_nonneg)
    have hins_ten : IsTenuous (insert (0 : ℝ) (ImD \ S.1)) :=
      d.isTenuous_range.rangeSubset hIm_nonneg
        (Set.insert_subset h0_ImD Set.sdiff_subset) (Or.inl rfl)
    obtain ⟨r, _, hr_ins_max⟩ :=
      exists_isGreatest_of_isTenuous hins_ten hins_nonneg Set.Subset.rfl ⟨0, Or.inl rfl⟩
    obtain ⟨y₀, hy₀_diff⟩ := hdiff_ne
    have hy₀_ne0 : y₀ ≠ 0 := fun h0 ↦
      hy₀_diff.2 (h0 ▸ (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem)
    have hy₀_pos : 0 < y₀ := lt_of_le_of_ne (hIm_nonneg hy₀_diff.1) hy₀_ne0.symm
    have hr_pos : 0 < r := lt_of_lt_of_le hy₀_pos (hr_ins_max.2 (Or.inr hy₀_diff))
    have hr_ne0 : r ≠ 0 := hr_pos.ne'
    have hr_diff : r ∈ ImD \ S.1 := by
      rcases hr_ins_max.1 with rfl | hr_d
      · exact (hr_ne0 rfl).elim
      · exact hr_d
    rcases hr_diff with ⟨⟨⟨xr, yr⟩, hxr_eq⟩, hr_notS⟩
    have hxr_eq' : (d.toFun xr yr).1 = r := hxr_eq
    let g_fun : X → X → R := fun x y ↦
      if r < (d.toFun x y).1 then d.toFun x y else ⟨0, hR.zero_mem⟩
    have hg_self : ∀ x : X, (g_fun x x).1 = 0 := by
      intro x; dsimp [g_fun]; rw [ite_eq_right (by linarith [d.dist_self x])]
    have hg_comm : ∀ x y : X, g_fun x y = g_fun y x := by
      intro x y; dsimp [g_fun]; rw [d.dist_comm x y]
    have hg_tri : ∀ x y z : X, (g_fun x z).1 ≤ max (g_fun x y).1 (g_fun y z).1 := by
      intro x y z
      dsimp [g_fun]
      by_cases hxz : r < (d.toFun x z).1
      · rw [ite_eq_left hxz]
        by_cases hxy : r < (d.toFun x y).1
        · rw [ite_eq_left hxy]
          by_cases hyz : r < (d.toFun y z).1
          · rw [ite_eq_left hyz]; exact d.dist_triangle_max x y z
          · rw [ite_eq_right hyz]
            have htri := d.dist_triangle_max x y z
            have hyz_le : (d.toFun y z).1 ≤ r := not_lt.mp hyz
            have hle : (d.toFun x z).1 ≤ (d.toFun x y).1 := by
              rcases le_max_iff.mp htri with h1 | h2
              · exact h1
              · linarith
            exact le_max_of_le_left hle
        · rw [ite_eq_right hxy]
          by_cases hyz : r < (d.toFun y z).1
          · rw [ite_eq_left hyz]
            have htri := d.dist_triangle_max x y z
            have hxy_le : (d.toFun x y).1 ≤ r := not_lt.mp hxy
            have hle : (d.toFun x z).1 ≤ (d.toFun y z).1 := by
              rcases le_max_iff.mp htri with h1 | h2
              · linarith
              · exact h2
            exact le_max_of_le_right hle
          · rw [ite_eq_right hyz]
            have htri := d.dist_triangle_max x y z
            have hxy_le : (d.toFun x y).1 ≤ r := not_lt.mp hxy
            have hyz_le : (d.toFun y z).1 ≤ r := not_lt.mp hyz
            linarith [max_le hxy_le hyz_le]
      · rw [ite_eq_right hxz]
        by_cases hxy : r < (d.toFun x y).1
        · rw [ite_eq_left hxy]; exact le_max_of_le_left (hR.nonneg (d.toFun x y).2)
        · rw [ite_eq_right hxy]; exact le_max_of_le_left le_rfl
    have hg_ten : IsTenuous (Set.range (fun p : X × X ↦ (g_fun p.1 p.2).1)) := by
      refine d.isTenuous_range.rangeSubset hIm_nonneg ?_
        ⟨(xr, xr), by dsimp [g_fun]; rw [ite_eq_right (by linarith [d.dist_self xr])]⟩
      rintro _ ⟨⟨x, y⟩, rfl⟩
      dsimp [g_fun]; split_ifs
      · exact ⟨(x, y), rfl⟩
      · exact ⟨(xr, xr), d.dist_self xr⟩
    have hg_clopen : ∀ v : R, v.1 ≠ 0 → IsClopen { p : X × X | g_fun p.1 p.2 = v } := by
      intro v hv0
      by_cases hvr : r < v.1
      · have heq : { p : X × X | g_fun p.1 p.2 = v } = { p : X × X | d.toFun p.1 p.2 = v } := by
          ext ⟨x, y⟩
          simp only [Set.mem_ofPred_eq, g_fun]
          split_ifs with hgt
          · rfl
          · refine ⟨fun h0 ↦ (hv0 (congrArg Subtype.val h0).symm).elim, fun hdv ↦ ?_⟩
            rw [hdv] at hgt; exact (hgt hvr).elim
        rw [heq]
        refine ⟨?_, ?_⟩
        · have hpre : { p : X × X | d.toFun p.1 p.2 = v } =
              (fun p : X × X ↦ d.toFun p.1 p.2) ⁻¹' {v} := rfl
          rw [hpre]
          exact isClosed_singleton.preimage d.continuous_toFun
        · have hv_pos : 0 < v.1 := lt_of_le_of_ne (hR.nonneg v.2) hv0.symm
          have hfin : (ImD ∩ Set.Ici (v.1 / 2)).Finite :=
            ((isTenuous_iff_isClosed_and_finite_inter_Ici hIm_nonneg).mp d.isTenuous_range).2
              (v.1 / 2) (by positivity)
          let F_other : Finset ℝ := hfin.toFinset.erase v.1
          let diffs : Finset ℝ := F_other.image (fun s ↦ |s - v.1|)
          have hdiffs_pos : ∀ z ∈ diffs, 0 < z := by
            intro z hz
            rcases Finset.mem_image.mp hz with ⟨s, hs, rfl⟩
            exact abs_pos.mpr (sub_ne_zero.mpr (Finset.ne_of_mem_erase hs))
          let δ : ℝ := if h : diffs.Nonempty then min (v.1 / 2) (diffs.min' h) else v.1 / 2
          have hδ_pos : 0 < δ := by
            dsimp [δ]; split_ifs with h
            · exact lt_min (by positivity) (hdiffs_pos _ (Finset.min'_mem diffs h))
            · positivity
          have hpre_open : { p : X × X | d.toFun p.1 p.2 = v } =
              (fun p : X × X ↦ (d.toFun p.1 p.2).1) ⁻¹' Metric.ball v.1 δ := by
            ext p
            simp only [Set.mem_ofPred_eq, Set.mem_preimage, Metric.mem_ball, Real.dist_eq]
            constructor
            · rintro rfl; simpa using hδ_pos
            · intro hlt
              apply Subtype.ext
              by_contra hne
              have hgt_half : v.1 / 2 ≤ (d.toFun p.1 p.2).1 := by
                have hδ_le : δ ≤ v.1 / 2 := by
                  dsimp [δ]; split_ifs
                  · exact min_le_left _ _
                  · exact le_rfl
                linarith [(abs_lt.mp hlt).1]
              have hmem_F : (d.toFun p.1 p.2).1 ∈ F_other :=
                Finset.mem_erase.mpr ⟨hne, hfin.mem_toFinset.mpr ⟨⟨p, rfl⟩, hgt_half⟩⟩
              have hmem_diffs : |(d.toFun p.1 p.2).1 - v.1| ∈ diffs :=
                Finset.mem_image.mpr ⟨(d.toFun p.1 p.2).1, hmem_F, rfl⟩
              have hne_diffs : diffs.Nonempty := ⟨_, hmem_diffs⟩
              have hle_min : diffs.min' hne_diffs ≤ |(d.toFun p.1 p.2).1 - v.1| :=
                Finset.min'_le diffs _ hmem_diffs
              have hδ_le_min : δ ≤ diffs.min' hne_diffs := by
                dsimp [δ]; rw [dite_eq_left hne_diffs]; exact min_le_right _ _
              linarith
          rw [hpre_open]
          exact Metric.isOpen_ball.preimage (continuous_subtype_val.comp d.continuous_toFun)
      · have heq : { p : X × X | g_fun p.1 p.2 = v } = ∅ := by
          ext ⟨x, y⟩
          simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, g_fun]
          split_ifs with hgt
          · intro hdv; rw [hdv] at hgt; exact hvr hgt
          · intro h0; exact hv0 (congrArg Subtype.val h0).symm
        rw [heq]; exact isClopen_empty
    let g : ContinuousPseudoUltrametric X hR :=
      ContinuousPseudoUltrametric.ofClopenTenuous hR g_fun hg_self hg_comm hg_tri hg_ten hg_clopen
    have hgS : g ∈ continuousPseudoUltrametricSubspace X hR S := by
      intro x y
      dsimp [g]
      rw [ContinuousPseudoUltrametric.ofClopenTenuous_toFun]
      dsimp [g_fun]
      split_ifs with hgt
      · by_contra hxS
        exact not_lt_of_ge (hr_ins_max.2 (Or.inr ⟨⟨(x, y), rfl⟩, hxS⟩)) hgt
      · exact (mem_tenuousRangeSubsets_iff.mp S.2).2.1.zero_mem
    have hdg_dist : dist d g = r := by
      have hr_mem_R0 : r ∈ R \ {0} := ⟨by rw [← hxr_eq']; exact (d.toFun xr yr).2, hr_ne0⟩
      refine ((pseudoUltrametricDist_eq_iff hr_mem_R0 d g).mpr ⟨?_, ?_⟩).symm
      · have hg_xr : (g.toFun xr yr).1 = 0 := by
          dsimp [g]
          rw [ContinuousPseudoUltrametric.ofClopenTenuous_toFun]
          dsimp [g_fun]; rw [ite_eq_right (by linarith [hxr_eq'])]
        refine ⟨xr, yr,
          fun h ↦ hr_ne0 (hxr_eq'.symm.trans ((congrArg Subtype.val h).trans hg_xr)), ?_⟩
        rw [hg_xr, hxr_eq', max_eq_left hr_pos.le]
      · intro x y hgt
        have hdx_gt : r < (d.toFun x y).1 := by
          rcases lt_max_iff.mp hgt with h | h
          · exact h
          · dsimp [g] at h
            rw [ContinuousPseudoUltrametric.ofClopenTenuous_toFun] at h
            dsimp [g_fun] at h
            split_ifs at h with hgt'
            · exact hgt'
            · linarith
        apply Subtype.ext
        dsimp [g]
        rw [ContinuousPseudoUltrametric.ofClopenTenuous_toFun]
        dsimp [g_fun]; rw [ite_eq_left hdx_gt]
    have hinf_eq : Metric.infDist d (continuousPseudoUltrametricSubspace X hR S) = r := by
      apply le_antisymm
      · exact (Metric.infDist_le_dist_of_mem hgS).trans hdg_dist.le
      · refine (Metric.le_infDist ⟨g, hgS⟩).mpr fun h hhS ↦ ?_
        have hdh_ne : d ≠ h := fun heq ↦ hr_notS (by rw [← hxr_eq', heq]; exact hhS xr yr)
        have hdh_ne_xy : d.toFun xr yr ≠ h.toFun xr yr := fun heq ↦
          hr_notS (by rw [← hxr_eq', congrArg Subtype.val heq]; exact hhS xr yr)
        have hle := (pseudoUltrametricDist_isGreatest hdh_ne).2 ⟨xr, yr, hdh_ne_xy, rfl⟩
        rw [← hxr_eq']
        exact (le_max_left _ _).trans hle
    rw [hinf_eq]
    exact Or.inr ⟨hIm_sub_T ⟨(xr, yr), hxr_eq⟩, hr_notS⟩

/-- **Theorem `thm:petaloidexam` (2) (`Unique.tex`, lines 1733, 1793–1805)**:
For every compact ultrametrizable space `X` with an accumulation point and every range set `R`
(in particular, every uncountable range set), `(Cpu(X, R), UD_X^R)` is $R$-petaloid. -/
theorem isPetaloid_continuousPseudoUltrametric
    (X : Type*) [TopologicalSpace X] (hX : IsCompactUltrametrizableWithAccPt X)
    {R : Set ℝ} (hR : IsRangeSet R) :
    @IsPetaloid R (ContinuousPseudoUltrametric X hR)
      (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR) := by
  let _ := @metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR
  rw [isPetaloid_iff]
  refine ⟨@isUltrametricDist_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR,
    @isRValuedDist_continuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 R hR, ⟨?_⟩⟩
  refine
    { piece := continuousPseudoUltrametricSubspace X hR
      urysohn := fun S ↦
        @IsUrysohnUniversalUltrametric.of_isometryEquiv S.1
          ↑(continuousPseudoUltrametricSubspace X hR S)
          (ContinuousPseudoUltrametric X (mem_tenuousRangeSubsets_iff.mp S.2).2.1) _
          (@metricSpaceContinuousPseudoUltrametric X ‹TopologicalSpace X› hX.1 S.1
            (mem_tenuousRangeSubsets_iff.mp S.2).2.1)
          (@continuousPseudoUltrametricSubspaceEquiv X ‹TopologicalSpace X› hX.1 R hR S)
          (isUrysohnUniversalUltrametric_continuousPseudoUltrametric X hX
            (mem_tenuousRangeSubsets_iff.mp S.2).2.1
            (mem_tenuousRangeSubsets_iff.mp S.2).2.2.countable)
      iUnion_eq := by
        ext d
        simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
        rcases hX with ⟨hX_comp, _, ⟨x₀, _⟩⟩
        let S_d : tenuousRangeSubsets R :=
          ⟨Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1), by
            rw [mem_tenuousRangeSubsets_iff]
            have hsubR : Set.range (fun p : X × X ↦ (d.toFun p.1 p.2).1) ⊆ R := by
              rintro _ ⟨p, rfl⟩; exact (d.toFun p.1 p.2).2
            refine ⟨hsubR, isRangeSet_iff.mpr ⟨hsubR.trans (isRangeSet_iff.mp hR).1,
              ⟨(x₀, x₀), d.dist_self x₀⟩⟩, @ContinuousPseudoUltrametric.isTenuous_range X
              ‹TopologicalSpace X› hX_comp R hR d⟩⟩
        exact ⟨S_d, fun x y ↦ ⟨(x, y), rfl⟩⟩
      inter_eq := fun S T ↦ by
        ext d
        simp only [continuousPseudoUltrametricSubspace, Set.mem_inter_iff, Set.mem_ofPred_eq]
        exact ⟨fun ⟨hS, hT⟩ x y ↦ ⟨hS x y, hT x y⟩,
          fun hST ↦ ⟨fun x y ↦ (hST x y).1, fun x y ↦ (hST x y).2⟩⟩
      infDist_mem := fun S T d hdT ↦
        @continuousPseudoUltrametricInfDist_mem X ‹TopologicalSpace X› hX.1 R hR S T d hdT }

end Papers.arxiv_2302_00306
