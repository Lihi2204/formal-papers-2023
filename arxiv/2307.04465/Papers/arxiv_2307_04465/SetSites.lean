module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Comăneci, "Tropical convexity in
   location problems", arXiv:2307.04465, https://arxiv.org/abs/2307.04465, DOI:
   https://doi.org/10.1007/s00186-024-00869-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_04465.TropicalProjection

/-!
# Location Problems with Tropically Convex Sites (`arXiv:2307.04465v1`, Section 6)

Formalization of Section 6 of Andrei Comăneci,
*Tropical convexity in location problems* (`arXiv:2307.04465v1`,
`main.tex`, lines 1083–1182):

1. **Uniform orthant set dissimilarities and tropical projection**:
   The uniform orthant dissimilarity $d_\gamma(x, y) = \widehat{\gamma}(y - x)$, set-valued
   dissimilarity $d_\gamma(A, x) = \inf_{y \in A} d_\gamma(y, x)$, tropical projection
   $\pi_A(x)$, explicit coordinate formula Eq. (4), closest-point optimality, and uniqueness for
   strictly increasing $\gamma$ (Lemma 29, lines 1113–1121) are formalized in
   `Papers.arxiv_2307_04465.TropicalProjection` (bridging to
   `PaperLib.Geometry.Convex.TropicalConvexity.Projection`:
   `Papers.arxiv_2307_04465.orthantDissim`, `Papers.arxiv_2307_04465.orthantSetDissim`,
   `Papers.arxiv_2307_04465.tropProj`, `Papers.arxiv_2307_04465.liftedTropProj_eq_sSup_coord`,
   `Papers.arxiv_2307_04465.isGreatest_liftedTropProj_coord_val`,
   `Papers.arxiv_2307_04465.orthantSetDissim_eq_tropProj`,
   `Papers.arxiv_2307_04465.eq_tropProj_iff_orthantDissim_eq`,
   `Papers.arxiv_2307_04465.existsUnique_mem_orthantDissim_eq`).
2. **Location problems with closed `max`-tropically convex sites (Theorem 31, lines 1158–1181)**:
   - `Papers.arxiv_2307_04465.setSiteObj`: the aggregated objective
     $h(x) = g(d_\gamma(A_1, x), \dots, d_\gamma(A_m, x))$.
   - `Papers.arxiv_2307_04465.exists_mem_maxTropHull_setSiteObj_le` and
     `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_setSiteObj`: when each $A_i$ is
     nonempty, closed, and $\max$-tropically convex, $\gamma$ is monotone on
     $\mathbb{R}^\iota_{\ge 0}$ with $0 \le \gamma(0)$, and $g$ is monotone on
     $\mathbb{R}^m_{\ge 0}$, every point $x$ admits
     $x^\star \in \mathrm{tconv}^{\max}(\bigcup_i A_i)$ with
     $h(x^\star) \le h(x)$ (in particular, every global minimizer yields a global minimizer
     inside the $\max$-tropical convex hull).
   - `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_setSiteObj`: when $\gamma$ and $g$ are
     strictly monotone on the nonnegative orthants, every global minimizer of $h$ lies inside
     $\mathrm{tconv}^{\max}(\bigcup_i A_i)$.
3. **Concrete intended-domain witness**:
   `Papers.arxiv_2307_04465.exists_setSites_location_fin_three_witnesses` instantiates Theorem 31
   on `ProjTorus (Fin 3)` with two disjoint closed `max`-tropically convex box polytrope sites,
   exhibiting an external point outside the hull and explicitly constructing a strictly better
   point inside the hull.

## Source correspondence

Anchored to `main.tex` (`arXiv:2307.04465v1`, Section 6, lines 1083–1182):
* Uniform set dissimilarity & projection (lines 1089–1121):
  `Papers.arxiv_2307_04465.orthantDissim`, `Papers.arxiv_2307_04465.orthantSetDissim`,
  `Papers.arxiv_2307_04465.tropProj`, `Papers.arxiv_2307_04465.liftedTropProj_eq_sSup_coord`,
  `Papers.arxiv_2307_04465.liftedTropProj_eq_sSup_mem`,
  `Papers.arxiv_2307_04465.isGreatest_liftedTropProj_coord_val`,
  `Papers.arxiv_2307_04465.isGreatest_liftedTropProj_mem_coord_val`,
  `Papers.arxiv_2307_04465.orthantSetDissim_eq_tropProj`,
  `Papers.arxiv_2307_04465.eq_tropProj_iff_orthantDissim_eq`,
  `Papers.arxiv_2307_04465.existsUnique_mem_orthantDissim_eq`.
* Objective function (line 1156): `Papers.arxiv_2307_04465.setSiteObj`.
* Theorem 31 (lines 1158–1181):
  `Papers.arxiv_2307_04465.exists_mem_maxTropHull_setSiteObj_le`,
  `Papers.arxiv_2307_04465.exists_mem_maxTropHull_isMinOn_setSiteObj`,
  `Papers.arxiv_2307_04465.mem_maxTropHull_of_isMinOn_setSiteObj`.

## Formalization Notes

* **Implicit nonemptiness in Section 6 (`arXiv:2307.04465v1`, lines 1155–1161)**:
  Sites $A_1, \dots, A_m$ are nonempty ($m \ge 1$, `[NeZero m]`, `∀ i, (A i).Nonempty`) and
  $\gamma(0) \ge 0$ (`0 ≤ γ 0`, matching $g : \mathbb{R}^m_{\ge 0} \to \mathbb{R}_{\ge 0}$ and
  line 820), so $\mathrm{tconv}^{\max}(\bigcup_i A_i)$ is nonempty and
  $(d_\gamma(A_1, x), \dots, d_\gamma(A_m, x)) \in \mathbb{R}^m_{\ge 0}$.
-/

public section

namespace Papers.arxiv_2307_04465

open PaperLib.Tropical

section SetSiteLocation

variable {ι : Type*} [Fintype ι] [Nonempty ι]

/-- The aggregated location objective `h(x) = g (d_γ(A_1, x), ..., d_γ(A_m, x))` for set-valued
sites `A : Fin m → Set (ProjTorus ι)`. -/
noncomputable def setSiteObj {m : ℕ} (γ : (ι → ℝ) → ℝ) (A : Fin m → Set (ProjTorus ι))
    (g : (Fin m → ℝ) → ℝ) (x : ProjTorus ι) : ℝ :=
  g fun i ↦ orthantSetDissim γ (A i) x

/-- Definitional expansion of `setSiteObj`. -/
theorem setSiteObj_def {m : ℕ} (γ : (ι → ℝ) → ℝ) (A : Fin m → Set (ProjTorus ι))
    (g : (Fin m → ℝ) → ℝ) (x : ProjTorus ι) :
    setSiteObj γ A g x = g fun i ↦ orthantSetDissim γ (A i) x := by rfl

/-- The vector of set dissimilarities `(orthantSetDissim γ (A i) x)_i` lies in `orthantNonneg`
whenever `γ` is monotone on `orthantNonneg ι` and `0 ≤ γ 0`. -/
theorem orthantSetDissim_vec_mem_orthantNonneg {m : ℕ} {γ : (ι → ℝ) → ℝ}
    (hγ : MonotoneOn γ (orthantNonneg ι)) (hγ0 : 0 ≤ γ 0)
    (A : Fin m → Set (ProjTorus ι)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_conv : ∀ i, IsMaxTropConvex (A i))
    (x : ProjTorus ι) :
    (fun i ↦ orthantSetDissim γ (A i) x) ∈ orthantNonneg (Fin m) := by
  rw [mem_orthantNonneg_iff]
  intro i
  rw [orthantSetDissim_eq_tropProj (hA_ne i) (hA_closed i) (hA_conv i) hγ x]
  exact hγ0.trans (apply_zero_le_orthantDissim hγ (tropProj (A i) x) x)

private def badCoordSet {m : ℕ} (A : Fin m → Set (ProjTorus ι)) (x : ProjTorus ι) : Set ι :=
  {k | ∀ a ∈ ⋃ i, A i, canonCoord (x - a) k ≠ 0}

private lemma mem_badCoordSet_iff {m : ℕ} {A : Fin m → Set (ProjTorus ι)} {x : ProjTorus ι}
    {k : ι} :
    k ∈ badCoordSet A x ↔ ∀ a ∈ ⋃ i, A i, canonCoord (x - a) k ≠ 0 := Iff.rfl

private lemma mem_maxTropHull_iUnion_iff_badCoordSet_eq_empty {m : ℕ}
    (A : Fin m → Set (ProjTorus ι)) (x : ProjTorus ι) :
    x ∈ maxTropHull (⋃ i, A i) ↔ badCoordSet A x = ∅ := by
  rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero, Set.eq_empty_iff_forall_notMem]
  refine forall_congr' fun k ↦ ?_
  rw [mem_badCoordSet_iff]
  push Not
  exact Iff.rfl

private lemma tropProj_invariant_under_coord_drop [DecidableEq ι] {A : Set (ProjTorus ι)}
    (hA_ne : A.Nonempty) (hA_closed : IsClosed A) (hA_conv : IsMaxTropConvex A)
    {x_rep : ι → ℝ} {ℓ : ι} {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ_le : δ ≤ canonCoord (projTorusMk x_rep - tropProj A (projTorusMk x_rep)) ℓ) :
    tropProj A (projTorusMk (x_rep - Pi.single ℓ δ)) = tropProj A (projTorusMk x_rep) ∧
      canonCoord (projTorusMk (x_rep - Pi.single ℓ δ) -
        tropProj A (projTorusMk (x_rep - Pi.single ℓ δ))) =
        canonCoord (projTorusMk x_rep - tropProj A (projTorusMk x_rep)) - Pi.single ℓ δ := by
  set p_rep : ι → ℝ := liftedTropProj A x_rep
  set y_rep : ι → ℝ := x_rep - Pi.single ℓ δ
  have hp_canon : canonCoord (projTorusMk x_rep - tropProj A (projTorusMk x_rep)) =
      x_rep - p_rep :=
    canonCoord_sub_tropProj hA_ne hA_closed hA_conv x_rep
  rw [hp_canon] at hδ_le
  have hp_le_y : p_rep ≤ y_rep := by
    intro j
    by_cases hj : j = ℓ
    · subst hj
      have hℓ : δ ≤ x_rep j - p_rep j := hδ_le
      simp only [y_rep, Pi.sub_apply, Pi.single_eq_same]
      linarith
    · have hpj : p_rep j ≤ x_rep j := liftedTropProj_le_self hA_ne x_rep j
      simp only [y_rep, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
      exact hpj
  have hy_le_x : y_rep ≤ x_rep := by
    intro j
    by_cases hj : j = ℓ
    · subst hj
      simp only [y_rep, Pi.sub_apply, Pi.single_eq_same]
      linarith
    · simp only [y_rep, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
      exact le_rfl
  have hlifted_eq : liftedTropProj A y_rep = p_rep := by
    refine le_antisymm ?_ (le_liftedTropProj_of_mem_of_le
      (liftedTropProj_mem_preimage hA_ne hA_closed hA_conv x_rep) hp_le_y)
    exact (isGreatest_liftedTropProj hA_ne hA_closed hA_conv x_rep).2
      ⟨liftedTropProj_mem_preimage hA_ne hA_closed hA_conv y_rep,
        (liftedTropProj_le_self hA_ne y_rep).trans hy_le_x⟩
  have hproj_eq : tropProj A (projTorusMk y_rep) = tropProj A (projTorusMk x_rep) := by
    rw [tropProj_projTorusMk, tropProj_projTorusMk, hlifted_eq]
  refine ⟨hproj_eq, ?_⟩
  rw [canonCoord_sub_tropProj hA_ne hA_closed hA_conv y_rep, hlifted_eq, hp_canon]
  ext j
  simp only [y_rep, Pi.sub_apply]
  ring

private lemma exists_descent_step_outside_hull {m : ℕ} [NeZero m]
    (A : Fin m → Set (ProjTorus ι)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_conv : ∀ i, IsMaxTropConvex (A i))
    {x : ProjTorus ι} (hx : x ∉ maxTropHull (⋃ i, A i)) :
    ∃ y : ProjTorus ι,
      (badCoordSet A y).ncard < (badCoordSet A x).ncard ∧
      ∀ i : Fin m,
        canonCoord (y - tropProj (A i) y) < canonCoord (x - tropProj (A i) x) := by
  classical
  have hbad_ne : (badCoordSet A x).Nonempty := by
    rw [Set.nonempty_iff_ne_empty]
    intro hemp
    exact hx ((mem_maxTropHull_iUnion_iff_badCoordSet_eq_empty A x).mpr hemp)
  obtain ⟨ℓ, hℓ_bad⟩ := hbad_ne
  obtain ⟨x_rep, rfl⟩ := projTorusMk_surjective x
  set δ_vec : Fin m → ℝ := fun i ↦
    canonCoord (projTorusMk x_rep - tropProj (A i) (projTorusMk x_rep)) ℓ
  have hδ_pos : ∀ i : Fin m, 0 < δ_vec i := by
    intro i
    have hp_mem : tropProj (A i) (projTorusMk x_rep) ∈ ⋃ j, A j :=
      Set.mem_iUnion.mpr ⟨i, tropProj_mem (hA_ne i) (hA_closed i) (hA_conv i) _⟩
    have hne : δ_vec i ≠ 0 := mem_badCoordSet_iff.mp hℓ_bad _ hp_mem
    exact (canonCoord_nonneg _ ℓ).lt_of_ne' hne
  obtain ⟨i₀, _, hi₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty δ_vec
  set δ : ℝ := Finset.univ.inf' Finset.univ_nonempty δ_vec
  have hδ_gt : 0 < δ := hi₀.symm ▸ hδ_pos i₀
  set y_rep : ι → ℝ := x_rep - Pi.single ℓ δ
  set y : ProjTorus ι := projTorusMk y_rep
  have hstep : ∀ i : Fin m,
      tropProj (A i) y = tropProj (A i) (projTorusMk x_rep) ∧
      canonCoord (y - tropProj (A i) y) =
        canonCoord (projTorusMk x_rep - tropProj (A i) (projTorusMk x_rep)) - Pi.single ℓ δ :=
    fun i ↦ tropProj_invariant_under_coord_drop (hA_ne i) (hA_closed i) (hA_conv i)
      hδ_gt.le (Finset.inf'_le δ_vec (Finset.mem_univ i))
  have hlt_coord : ∀ i : Fin m,
      canonCoord (y - tropProj (A i) y) <
        canonCoord (projTorusMk x_rep - tropProj (A i) (projTorusMk x_rep)) := by
    intro i
    rw [(hstep i).2, Pi.lt_def]
    refine ⟨fun j ↦ ?_, ℓ, ?_⟩
    · by_cases hj : j = ℓ
      · subst hj
        simp only [Pi.sub_apply, Pi.single_eq_same]
        linarith
      · simp only [Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
        exact le_rfl
    · simp only [Pi.sub_apply, Pi.single_eq_same]
      linarith
  have hℓ_not_bad_y : ℓ ∉ badCoordSet A y := by
    rw [mem_badCoordSet_iff]
    push Not
    refine ⟨tropProj (A i₀) (projTorusMk x_rep),
      Set.mem_iUnion.mpr ⟨i₀, tropProj_mem (hA_ne i₀) (hA_closed i₀) (hA_conv i₀) _⟩, ?_⟩
    rw [← (hstep i₀).1, (hstep i₀).2]
    simp only [Pi.sub_apply, Pi.single_eq_same]
    have hδ_eq : δ = δ_vec i₀ := hi₀
    dsimp [δ_vec] at hδ_eq
    linarith
  have hsub : badCoordSet A y ⊂ badCoordSet A (projTorusMk x_rep) := by
    refine Set.ssubset_iff_subset_ne.mpr ⟨fun k hk ↦ ?_, fun hEq ↦ hℓ_not_bad_y (hEq ▸ hℓ_bad)⟩
    rw [mem_badCoordSet_iff] at hk ⊢
    rintro a ha hxa_k
    obtain ⟨i, ha_i⟩ := Set.mem_iUnion.mp ha
    have hk_ne_ℓ : k ≠ ℓ := fun hkℓ ↦ mem_badCoordSet_iff.mp hℓ_bad a ha (hkℓ ▸ hxa_k)
    set a_rep : ι → ℝ := x_rep - canonCoord (projTorusMk x_rep - a)
    have ha_proj : projTorusMk a_rep = a := by
      simp [a_rep, map_sub, projTorusMk_canonCoord]
    have ha_pre : a_rep ∈ projTorusMk ⁻¹' (A i) := by
      change projTorusMk a_rep ∈ A i
      rwa [ha_proj]
    have ha_le_x : a_rep ≤ x_rep := by
      intro j
      have hj : 0 ≤ canonCoord (projTorusMk x_rep - a) j := canonCoord_nonneg _ j
      simp only [a_rep, Pi.sub_apply]
      linarith
    have ha_le_p : a_rep ≤ liftedTropProj (A i) x_rep :=
      (isGreatest_liftedTropProj (hA_ne i) (hA_closed i) (hA_conv i) x_rep).2 ⟨ha_pre, ha_le_x⟩
    have ha_le_y : a_rep ≤ y_rep := by
      intro j
      by_cases hj : j = ℓ
      · subst hj
        have hδ_le_i : δ ≤ δ_vec i := Finset.inf'_le δ_vec (Finset.mem_univ i)
        have hp_canon := canonCoord_sub_tropProj (hA_ne i) (hA_closed i) (hA_conv i) x_rep
        have hp_ℓ : δ_vec i = x_rep j - liftedTropProj (A i) x_rep j := by
          dsimp [δ_vec]
          rw [hp_canon]
          rfl
        have ha_p_j : a_rep j ≤ liftedTropProj (A i) x_rep j := ha_le_p j
        simp only [y_rep, Pi.sub_apply, Pi.single_eq_same]
        linarith
      · have ha_x_j : a_rep j ≤ x_rep j := ha_le_x j
        simp only [y_rep, Pi.sub_apply, Pi.single_eq_of_ne hj, sub_zero]
        exact ha_x_j
    have hya_k : (y_rep - a_rep) k = 0 := by
      simp only [y_rep, a_rep, Pi.sub_apply, Pi.single_eq_of_ne hk_ne_ℓ, sub_zero]
      linarith
    have hya_bound : y_rep - a_rep ∈ orthantBoundary ι :=
      mem_orthantBoundary_iff.mpr ⟨fun j ↦ sub_nonneg.mpr (ha_le_y j), k, hya_k⟩
    have hya_canon : canonCoord (y - a) = y_rep - a_rep := by
      rw [← ha_proj]
      change canonCoord (projTorusMk y_rep - projTorusMk a_rep) = y_rep - a_rep
      rw [← map_sub, canonCoord_projTorusMk_eq_self hya_bound]
    exact hk a ha (by rw [hya_canon, hya_k])
  exact ⟨y, Set.ncard_lt_ncard hsub (Set.toFinite _), hlt_coord⟩

/-- **Theorem 31 (part 1 — existence in the hull)**:
Let `A : Fin m → Set (ProjTorus ι)` (`[NeZero m]`) be nonempty, closed, and `max`-tropically
convex sites, let `γ : (ι → ℝ) → ℝ` be monotone on `orthantNonneg ι` with `0 ≤ γ 0`, and let
`g : (Fin m → ℝ) → ℝ` be monotone on `orthantNonneg (Fin m)`. Then for every `x : ProjTorus ι`
there exists `xOpt ∈ maxTropHull (⋃ i, A i)` with `setSiteObj γ A g xOpt ≤ setSiteObj γ A g x`. -/
theorem exists_mem_maxTropHull_setSiteObj_le {m : ℕ} [NeZero m]
    {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι)) (hγ0 : 0 ≤ γ 0)
    (A : Fin m → Set (ProjTorus ι)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_conv : ∀ i, IsMaxTropConvex (A i))
    {g : (Fin m → ℝ) → ℝ} (hg : MonotoneOn g (orthantNonneg (Fin m)))
    (x : ProjTorus ι) :
    ∃ xOpt ∈ maxTropHull (⋃ i, A i), setSiteObj γ A g xOpt ≤ setSiteObj γ A g x := by
  have hrec : ∀ (k : ℕ) (z : ProjTorus ι), (badCoordSet A z).ncard ≤ k →
      ∃ xOpt ∈ maxTropHull (⋃ i, A i), setSiteObj γ A g xOpt ≤ setSiteObj γ A g z := by
    intro k
    induction k with
    | zero =>
      intro z hz
      have hemp : badCoordSet A z = ∅ :=
        (Set.ncard_eq_zero (Set.toFinite _)).mp (Nat.eq_zero_of_le_zero hz)
      exact ⟨z, (mem_maxTropHull_iUnion_iff_badCoordSet_eq_empty A z).mpr hemp, le_rfl⟩
    | succ k ih =>
      intro z hz
      by_cases hz_hull : z ∈ maxTropHull (⋃ i, A i)
      · exact ⟨z, hz_hull, le_rfl⟩
      · obtain ⟨y, hy_card, hy_coord⟩ :=
          exists_descent_step_outside_hull A hA_ne hA_closed hA_conv hz_hull
        have hy_le : setSiteObj γ A g y ≤ setSiteObj γ A g z := by
          rw [setSiteObj_def, setSiteObj_def]
          refine hg
            (orthantSetDissim_vec_mem_orthantNonneg hγ hγ0 A hA_ne hA_closed hA_conv y)
            (orthantSetDissim_vec_mem_orthantNonneg hγ hγ0 A hA_ne hA_closed hA_conv z)
            fun i ↦ ?_
          dsimp only
          rw [orthantSetDissim_eq_tropProj (hA_ne i) (hA_closed i) (hA_conv i) hγ y,
            orthantSetDissim_eq_tropProj (hA_ne i) (hA_closed i) (hA_conv i) hγ z,
            orthantDissim_def, orthantDissim_def]
          exact hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _)
            (hy_coord i).le
        obtain ⟨xOpt, hxOpt_hull, hxOpt_le⟩ := ih y (by omega)
        exact ⟨xOpt, hxOpt_hull, hxOpt_le.trans hy_le⟩
  exact hrec (badCoordSet A x).ncard x le_rfl

/-- **Theorem 31 (part 1 — global minimizer in the hull)**:
Under the hypotheses of `exists_mem_maxTropHull_setSiteObj_le`, if `x` is a global minimizer of
`setSiteObj γ A g`, then there exists a global minimizer `xOpt ∈ maxTropHull (⋃ i, A i)`. -/
theorem exists_mem_maxTropHull_isMinOn_setSiteObj {m : ℕ} [NeZero m]
    {γ : (ι → ℝ) → ℝ} (hγ : MonotoneOn γ (orthantNonneg ι)) (hγ0 : 0 ≤ γ 0)
    (A : Fin m → Set (ProjTorus ι)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_conv : ∀ i, IsMaxTropConvex (A i))
    {g : (Fin m → ℝ) → ℝ} (hg : MonotoneOn g (orthantNonneg (Fin m)))
    {x : ProjTorus ι} (hx : IsMinOn (setSiteObj γ A g) Set.univ x) :
    ∃ xOpt ∈ maxTropHull (⋃ i, A i), IsMinOn (setSiteObj γ A g) Set.univ xOpt := by
  obtain ⟨xOpt, hxOpt_hull, hxOpt_le⟩ :=
    exists_mem_maxTropHull_setSiteObj_le hγ hγ0 A hA_ne hA_closed hA_conv hg x
  exact ⟨xOpt, hxOpt_hull, fun z hz ↦ hxOpt_le.trans (hx hz)⟩

/-- **Theorem 31 (part 2 — all minimizers lie in the hull)**:
When `γ` is strictly monotone on `orthantNonneg ι` (`0 ≤ γ 0`) and `g` is strictly monotone on
`orthantNonneg (Fin m)`, every global minimizer of `setSiteObj γ A g` lies inside
`maxTropHull (⋃ i, A i)`. -/
theorem mem_maxTropHull_of_isMinOn_setSiteObj {m : ℕ} [NeZero m]
    {γ : (ι → ℝ) → ℝ} (hγ : StrictMonoOn γ (orthantNonneg ι)) (hγ0 : 0 ≤ γ 0)
    (A : Fin m → Set (ProjTorus ι)) (hA_ne : ∀ i, (A i).Nonempty)
    (hA_closed : ∀ i, IsClosed (A i)) (hA_conv : ∀ i, IsMaxTropConvex (A i))
    {g : (Fin m → ℝ) → ℝ} (hg : StrictMonoOn g (orthantNonneg (Fin m)))
    {x : ProjTorus ι} (hx : IsMinOn (setSiteObj γ A g) Set.univ x) :
    x ∈ maxTropHull (⋃ i, A i) := by
  by_contra hx_not
  obtain ⟨y, _, hy_coord⟩ :=
    exists_descent_step_outside_hull A hA_ne hA_closed hA_conv hx_not
  have hy_lt : setSiteObj γ A g y < setSiteObj γ A g x := by
    rw [setSiteObj_def, setSiteObj_def]
    refine hg
      (orthantSetDissim_vec_mem_orthantNonneg hγ.monotoneOn hγ0 A hA_ne hA_closed hA_conv y)
      (orthantSetDissim_vec_mem_orthantNonneg hγ.monotoneOn hγ0 A hA_ne hA_closed hA_conv x)
      (Pi.lt_def.mpr ⟨fun i ↦ ?_, ⟨0, NeZero.pos m⟩, ?_⟩)
    · dsimp only
      rw [orthantSetDissim_eq_tropProj (hA_ne i) (hA_closed i) (hA_conv i) hγ.monotoneOn y,
        orthantSetDissim_eq_tropProj (hA_ne i) (hA_closed i) (hA_conv i) hγ.monotoneOn x,
        orthantDissim_def, orthantDissim_def]
      exact hγ.monotoneOn (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _)
        (hy_coord i).le
    · set i₀ : Fin m := ⟨0, NeZero.pos m⟩
      rw [orthantSetDissim_eq_tropProj (hA_ne i₀) (hA_closed i₀) (hA_conv i₀) hγ.monotoneOn y,
        orthantSetDissim_eq_tropProj (hA_ne i₀) (hA_closed i₀) (hA_conv i₀) hγ.monotoneOn x,
        orthantDissim_def, orthantDissim_def]
      exact hγ (canonCoord_mem_orthantNonneg _) (canonCoord_mem_orthantNonneg _) (hy_coord i₀)
  exact not_lt_of_ge (hx (Set.mem_univ y)) hy_lt

end SetSiteLocation

/-! ### Concrete Intended-Domain Witness on `ProjTorus (Fin 3)` -/

section Witnesses

private lemma canonCoord_fin3 {x : Fin 3 → ℝ} (h0 : ∀ i, 0 ≤ x i) {i₀ : Fin 3} (hi₀ : x i₀ = 0) :
    canonCoord (projTorusMk x) = x :=
  canonCoord_projTorusMk_eq_self (mem_orthantBoundary_iff.mpr ⟨h0, i₀, hi₀⟩)

/-- Concrete witness on `ProjTorus (Fin 3)` constructing two disjoint nonempty closed
`max`-tropically convex box polytrope sites `A 0`, `A 1`, verifying Theorem 31 for
`γ z = ∑ i, z i` (`asymDist`) and `g y = ∑ i, y i`, and exhibiting an external point
`x ∉ maxTropHull (A 0 ∪ A 1)` together with a strictly better point
`xOpt ∈ maxTropHull (A 0 ∪ A 1)`. -/
theorem exists_setSites_location_fin_three_witnesses :
    ∃ (A : Fin 2 → Set (ProjTorus (Fin 3))) (x xOpt : ProjTorus (Fin 3)),
      (∀ i, (A i).Nonempty) ∧ (∀ i, IsClosed (A i)) ∧ (∀ i, IsMaxTropConvex (A i)) ∧
      Disjoint (A 0) (A 1) ∧
      x ∉ maxTropHull (⋃ i, A i) ∧
      xOpt ∈ maxTropHull (⋃ i, A i) ∧
      setSiteObj (fun z ↦ ∑ j, z j) A (fun y ↦ ∑ i, y i) x = 5 ∧
      setSiteObj (fun z ↦ ∑ j, z j) A (fun y ↦ ∑ i, y i) xOpt ≤ 3 ∧
      setSiteObj (fun z ↦ ∑ j, z j) A (fun y ↦ ∑ i, y i) xOpt <
        setSiteObj (fun z ↦ ∑ j, z j) A (fun y ↦ ∑ i, y i) x ∧
      ¬IsMinOn (setSiteObj (fun z ↦ ∑ j, z j) A (fun y ↦ ∑ i, y i)) Set.univ x := by
  set lo₀ : Fin 3 → ℝ := ![0, 0, 0]
  set hi₀ : Fin 3 → ℝ := ![0, 1, 0]
  set lo₁ : Fin 3 → ℝ := ![0, 0, 2]
  set hi₁ : Fin 3 → ℝ := ![1, 0, 2]
  set A : Fin 2 → Set (ProjTorus (Fin 3)) := ![boxPolytrope lo₀ hi₀, boxPolytrope lo₁ hi₁]
  set p₀ : ProjTorus (Fin 3) := projTorusMk hi₀
  set p₁ : ProjTorus (Fin 3) := projTorusMk hi₁
  set x : ProjTorus (Fin 3) := projTorusMk ![0, 2, 1]
  set xOpt : ProjTorus (Fin 3) := projTorusMk ![0, 1, 1]
  have hp₀_mem : p₀ ∈ A 0 := by
    simp only [A, Matrix.cons_val_zero, boxPolytrope_def]
    exact ⟨hi₀, ⟨fun i ↦ by dsimp [lo₀, hi₀]; fin_cases i <;> norm_num, fun _ ↦ le_rfl⟩, rfl⟩
  have hp₁_mem : p₁ ∈ A 1 := by
    simp only [A, Matrix.cons_val_one, Matrix.cons_val_fin_one, boxPolytrope_def]
    exact ⟨hi₁, ⟨fun i ↦ by dsimp [lo₁, hi₁]; fin_cases i <;> norm_num, fun _ ↦ le_rfl⟩, rfl⟩
  have hA_ne : ∀ i, (A i).Nonempty := fun i ↦ by
    fin_cases i
    · exact ⟨p₀, hp₀_mem⟩
    · exact ⟨p₁, hp₁_mem⟩
  have hA_closed : ∀ i, IsClosed (A i) := fun i ↦ by
    fin_cases i
    · exact isClosed_boxPolytrope lo₀ hi₀
    · exact isClosed_boxPolytrope lo₁ hi₁
  have hA_conv : ∀ i, IsMaxTropConvex (A i) := fun i ↦ by
    fin_cases i
    · exact isMaxTropConvex_boxPolytrope lo₀ hi₀
    · exact isMaxTropConvex_boxPolytrope lo₁ hi₁
  have hdisj : Disjoint (A 0) (A 1) := by
    rw [Set.disjoint_left]
    intro u hu₀ hu₁
    simp only [A, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      boxPolytrope_def, Set.mem_image] at hu₀ hu₁
    obtain ⟨a, ha, rfl⟩ := hu₀
    obtain ⟨b, hb, hba⟩ := hu₁
    obtain ⟨c, hc⟩ := projTorusMk_eq_iff.mp hba
    have hc0 : b 0 = a 0 + c := by simpa using congrFun hc 0
    have hc2 : b 2 = a 2 + c := by simpa using congrFun hc 2
    have ha0 : (0 : ℝ) ≤ a 0 := by simpa [lo₀] using ha.1 0
    have ha2 : a 2 ≤ (0 : ℝ) := by simpa [hi₀] using ha.2 2
    have hb0 : b 0 ≤ (1 : ℝ) := by simpa [hi₁] using hb.2 0
    have hb2 : (2 : ℝ) ≤ b 2 := by simpa [lo₁] using hb.1 2
    linarith
  have hx_not_hull : x ∉ maxTropHull (⋃ i, A i) := by
    rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]
    push Not
    refine ⟨1, fun a ha ↦ ?_⟩
    obtain ⟨i, hi⟩ := Set.mem_iUnion.mp ha
    fin_cases i
    · change a ∈ boxPolytrope lo₀ hi₀ at hi
      rw [boxPolytrope_def] at hi
      obtain ⟨y, hy, rfl⟩ := hi
      have hsub : x - projTorusMk y = projTorusMk ![0 - y 0, 2 - y 1, 1 - y 2] := by
        rw [← map_sub]
        congr 1
        ext j
        fin_cases j <;> rfl
      have hy0 : y 0 = 0 := le_antisymm (by simpa [hi₀] using hy.2 0) (by simpa [lo₀] using hy.1 0)
      have hy1 : y 1 ≤ 1 := by simpa [hi₀] using hy.2 1
      have hy2 : y 2 = 0 := le_antisymm (by simpa [hi₀] using hy.2 2) (by simpa [lo₀] using hy.1 2)
      have hc : canonCoord (x - projTorusMk y) = ![0, 2 - y 1, 1] := by
        have hvec : (![0 - y 0, 2 - y 1, 1 - y 2] : Fin 3 → ℝ) = ![0, 2 - y 1, 1] := by
          ext j
          fin_cases j <;> simp [hy0, hy2]
        rw [hsub, hvec]
        exact canonCoord_fin3 (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 0) rfl
      rw [hc]
      dsimp
      linarith
    · change a ∈ boxPolytrope lo₁ hi₁ at hi
      rw [boxPolytrope_def] at hi
      obtain ⟨y, hy, rfl⟩ := hi
      have hy0 : y 0 ≤ 1 := by simpa [hi₁] using hy.2 0
      have hy1 : y 1 = 0 := le_antisymm (by simpa [hi₁] using hy.2 1) (by simpa [lo₁] using hy.1 1)
      have hy2 : y 2 = 2 := le_antisymm (by simpa [hi₁] using hy.2 2) (by simpa [lo₁] using hy.1 2)
      have hsub : x - projTorusMk y = projTorusMk ![1 - y 0, 3, 0] := by
        rw [← map_sub]
        refine projTorusMk_eq_iff.mpr ⟨-1, ?_⟩
        ext j
        fin_cases j <;> simp [hy1, hy2] <;> ring
      have hc : canonCoord (x - projTorusMk y) = ![1 - y 0, 3, 0] := by
        rw [hsub]
        exact canonCoord_fin3 (fun j ↦ by fin_cases j <;> dsimp <;> linarith) (i₀ := 2) rfl
      rw [hc]
      norm_num
  have hxOpt_hull : xOpt ∈ maxTropHull (⋃ i, A i) := by
    rw [mem_maxTropHull_iff_forall_exists_canonCoord_eq_zero]
    intro j
    fin_cases j
    · refine ⟨p₀, Set.mem_iUnion.mpr ⟨0, hp₀_mem⟩, ?_⟩
      have hsub : xOpt - p₀ = projTorusMk ![0, 0, 1] := by
        rw [← map_sub]
        congr 1
        ext k
        dsimp [hi₀]
        fin_cases k <;> norm_num
      dsimp
      rw [hsub, canonCoord_fin3 (fun k ↦ by fin_cases k <;> norm_num) (i₀ := 0) rfl]
      rfl
    · refine ⟨p₀, Set.mem_iUnion.mpr ⟨0, hp₀_mem⟩, ?_⟩
      have hsub : xOpt - p₀ = projTorusMk ![0, 0, 1] := by
        rw [← map_sub]
        congr 1
        ext k
        dsimp [hi₀]
        fin_cases k <;> norm_num
      dsimp
      rw [hsub, canonCoord_fin3 (fun k ↦ by fin_cases k <;> norm_num) (i₀ := 0) rfl]
      rfl
    · refine ⟨p₁, Set.mem_iUnion.mpr ⟨1, hp₁_mem⟩, ?_⟩
      have hsub : xOpt - p₁ = projTorusMk ![0, 2, 0] := by
        rw [← map_sub]
        refine projTorusMk_eq_iff.mpr ⟨-1, ?_⟩
        ext k
        dsimp [hi₁]
        fin_cases k <;> norm_num
      dsimp
      rw [hsub, canonCoord_fin3 (fun k ↦ by fin_cases k <;> norm_num) (i₀ := 0) rfl]
      rfl
  set γ : (Fin 3 → ℝ) → ℝ := fun z ↦ ∑ j, z j
  set g : (Fin 2 → ℝ) → ℝ := fun y ↦ ∑ i, y i
  have hγ_mono : MonotoneOn γ (orthantNonneg (Fin 3)) := strictMonoOn_sum_orthantNonneg.monotoneOn
  have hd₀_x : orthantSetDissim γ (A 0) x = 2 := by
    refine le_antisymm ?_ (le_orthantSetDissim (hA_ne 0) fun a ha ↦ ?_)
    · refine (orthantSetDissim_le_of_mem hγ_mono hp₀_mem).trans_eq ?_
      rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
      have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 2, 1] : Fin 3 → ℝ) - hi₀) = 0 := by
        refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [hi₀]))
          (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
        fin_cases k <;> simp [hi₀]
      rw [hinf]
      simp [hi₀, Fin.sum_univ_three]
    · rw [show A 0 = boxPolytrope lo₀ hi₀ from rfl, boxPolytrope_def] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
      have hy0 : y 0 = 0 := le_antisymm (by simpa [hi₀] using hy.2 0) (by simpa [lo₀] using hy.1 0)
      have hy1 : y 1 ≤ 1 := by simpa [hi₀] using hy.2 1
      have hy2 : y 2 = 0 := le_antisymm (by simpa [hi₀] using hy.2 2) (by simpa [lo₀] using hy.1 2)
      have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 2, 1] : Fin 3 → ℝ) - y) = 0 := by
        refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [hy0]))
          (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
        fin_cases k <;> simp [hy0, hy2]; linarith
      rw [hinf]
      simp [Fin.sum_univ_three, hy0, hy2]
      linarith
  have hd₁_x : orthantSetDissim γ (A 1) x = 3 := by
    refine le_antisymm ?_ (le_orthantSetDissim (hA_ne 1) fun a ha ↦ ?_)
    · refine (orthantSetDissim_le_of_mem hγ_mono hp₁_mem).trans_eq ?_
      rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
      have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 2, 1] : Fin 3 → ℝ) - hi₁) = -1 := by
        refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [hi₁]))
          (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
        fin_cases k <;> simp [hi₁] <;> norm_num
      rw [hinf]
      simp [hi₁, Fin.sum_univ_three]
      norm_num
    · rw [show A 1 = boxPolytrope lo₁ hi₁ from rfl, boxPolytrope_def] at ha
      obtain ⟨y, hy, rfl⟩ := ha
      rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
      have hy0 : y 0 ≤ 1 := by simpa [hi₁] using hy.2 0
      have hy1 : y 1 = 0 := le_antisymm (by simpa [hi₁] using hy.2 1) (by simpa [lo₁] using hy.1 1)
      have hy2 : y 2 = 2 := le_antisymm (by simpa [hi₁] using hy.2 2) (by simpa [lo₁] using hy.1 2)
      have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 2, 1] : Fin 3 → ℝ) - y) = -1 := by
        refine le_antisymm
          ((Finset.inf'_le _ (Finset.mem_univ 2)).trans_eq (by simp [hy2]; norm_num))
          (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
        fin_cases k <;> simp [hy1, hy2] <;> linarith
      rw [hinf]
      simp [Fin.sum_univ_three, hy1, hy2]
      linarith
  have hobj_x : setSiteObj γ A g x = 5 := by
    rw [setSiteObj_def]
    dsimp [g]
    rw [Fin.sum_univ_two, hd₀_x, hd₁_x]
    norm_num
  have hd₀_xOpt : orthantSetDissim γ (A 0) xOpt ≤ 1 := by
    refine (orthantSetDissim_le_of_mem hγ_mono hp₀_mem).trans_eq ?_
    rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
    have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 1, 1] : Fin 3 → ℝ) - hi₀) = 0 := by
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [hi₀]))
        (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
      fin_cases k <;> simp [hi₀]
    rw [hinf]
    simp [hi₀, Fin.sum_univ_three]
  have hd₁_xOpt : orthantSetDissim γ (A 1) xOpt ≤ 2 := by
    refine (orthantSetDissim_le_of_mem hγ_mono hp₁_mem).trans_eq ?_
    rw [orthantDissim_sum_eq_asymDist, asymDist_projTorusMk]
    have hinf : Finset.univ.inf' Finset.univ_nonempty ((![0, 1, 1] : Fin 3 → ℝ) - hi₁) = -1 := by
      refine le_antisymm ((Finset.inf'_le _ (Finset.mem_univ 0)).trans_eq (by simp [hi₁]))
        (Finset.le_inf' Finset.univ_nonempty _ fun k _ ↦ ?_)
      fin_cases k <;> simp [hi₁]; norm_num
    rw [hinf]
    simp [hi₁, Fin.sum_univ_three]
    norm_num
  have hobj_xOpt : setSiteObj γ A g xOpt ≤ 3 := by
    rw [setSiteObj_def]
    dsimp [g]
    rw [Fin.sum_univ_two]
    linarith
  refine ⟨A, x, xOpt, hA_ne, hA_closed, hA_conv, hdisj, hx_not_hull, hxOpt_hull,
    hobj_x, hobj_xOpt, by linarith, fun hmin ↦ ?_⟩
  have hle : setSiteObj γ A g x ≤ setSiteObj γ A g xOpt := hmin (Set.mem_univ xOpt)
  linarith

end Witnesses

end Papers.arxiv_2307_04465
