module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniel McGinnis,
"A complex analogue of the Goodman-Pollack-Wenger theorem",
arXiv:2303.16467 (arXiv:2303.16467v1), https://arxiv.org/abs/2303.16467.
Original paper copyright (c) 2023 Daniel McGinnis, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2303_16467.Errata

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Two-Dimensional Compactness Counterexample for Complex Line Transversals

This module lifts the one-dimensional counterexample from `Papers.arxiv_2303_16467.Errata` to
`ℂ^2` (`EuclideanSpace ℂ (Fin 2)`), showing that the compactness hypothesis in `\label{thm:main}`
of Daniel McGinnis, *A complex analogue of the Goodman-Pollack-Wenger theorem*
(`arXiv:2303.16467v1`) is also indispensable for complex `1`-transversals (`d = 2`, `d - 1 = 1`)
with a nontrivial target space `P ⊆ ℂ^1`.

Specifically, we embed `errataSet₁`, `errataSet₂`, `errataSet₃` into the first coordinate axis
`ℂ × {0} ⊆ ℂ^2` via `errataLiftFirst` and adjoin a fourth compact ball
`errataDimTwoBall := closedBall (0, 1) (1 / 4)` off that axis. The resulting four-element family
`errataDimTwoFamily` consists of nonempty, bounded, `ℝ`-convex subsets of `ℂ^2`, is
dependency-consistent with `errataDimTwoTarget := {0, (1 : ℂ^1)} ⊆ ℂ^1`, yet admits no complex
`1`-transversal because any complex line meeting `errataDimTwoBall` cannot lie in `ℂ × {0}` and
therefore intersects `ℂ × {0}` in at most one point, whereas `errataSet₁`, `errataSet₂`, and
`errataSet₃` have empty triple intersection.

## Main declarations

- `Papers.arxiv_2303_16467.errataLiftFirst`: linear embedding `ℂ^1 →ₗ[ℂ] ℂ^2` into the first
  coordinate.
- `Papers.arxiv_2303_16467.errataDimTwoBall`, `Papers.arxiv_2303_16467.errataDimTwoFamily`,
  `Papers.arxiv_2303_16467.errataDimTwoTarget`: the fourth closed ball in `ℂ^2`, the four-set
  counterexample family in `ℂ^2`, and the two-point target set in `ℂ^1`.
- `Papers.arxiv_2303_16467.errataDimTwoBall_def`,
  `Papers.arxiv_2303_16467.errataDimTwoFamily_def`,
  `Papers.arxiv_2303_16467.mem_errataDimTwoFamily`,
  `Papers.arxiv_2303_16467.errataDimTwoTarget_def`: unfolding and membership API lemmas.
- `Papers.arxiv_2303_16467.errataDimTwoFamily_card`,
  `Papers.arxiv_2303_16467.errataDimTwoFamily_nonempty`,
  `Papers.arxiv_2303_16467.errataDimTwoFamily_convex`,
  `Papers.arxiv_2303_16467.errataDimTwoFamily_isBounded`: structural properties of the family.
- `Papers.arxiv_2303_16467.errataDimTwoFamily_isDependencyConsistent`,
  `Papers.arxiv_2303_16467.errataDimTwoFamily_not_hasTransversal`,
  `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness_dim_two`:
  dependency-consistency, absence of a complex `1`-transversal, and packaged counterexample.

## Source correspondence

- `\label{thm:main}` (`main.tex`, lines 196–199,
  `arXiv:2303.16467v1`):
  `Papers.arxiv_2303_16467.counterexample_thm_main_without_compactness_dim_two`.
-/

public section

namespace Papers.arxiv_2303_16467

/-- Linear embedding `ℂ^1 →ₗ[ℂ] ℂ^2` sending `z` to `(z 0, 0)`. -/
noncomputable def errataLiftFirst :
    EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] EuclideanSpace ℂ (Fin 2) where
  toFun z := EuclideanSpace.single 0 (z 0)
  map_add' x y := by ext i; fin_cases i <;> simp
  map_smul' c x := by ext i; fin_cases i <;> simp

/-- Unfolding lemma for `errataLiftFirst`. -/
@[simp]
theorem errataLiftFirst_apply (z : EuclideanSpace ℂ (Fin 1)) :
    errataLiftFirst z = EuclideanSpace.single 0 (z 0) := by rfl

private lemma errataLiftFirst_injective : Function.Injective errataLiftFirst := fun x y hxy ↦ by
  ext i; fin_cases i
  have h0 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 0) hxy
  simpa [errataLiftFirst_apply, PiLp.single_eq_same] using h0

private lemma norm_errataLiftFirst (z : EuclideanSpace ℂ (Fin 1)) :
    ‖errataLiftFirst z‖ = ‖z‖ := by
  rw [errataLiftFirst_apply, PiLp.norm_single, EuclideanSpace.norm_eq]
  simp [Real.sqrt_sq (norm_nonneg (z 0))]

/-- Closed ball of radius `1 / 4` centered at `(0, 1)` in `ℂ^2`. -/
noncomputable def errataDimTwoBall : Set (EuclideanSpace ℂ (Fin 2)) :=
  Metric.closedBall (EuclideanSpace.single 1 (1 : ℂ)) (1 / 4 : ℝ)

/-- Unfolding lemma for `errataDimTwoBall`. -/
theorem errataDimTwoBall_def :
    errataDimTwoBall = Metric.closedBall (EuclideanSpace.single 1 (1 : ℂ)) (1 / 4 : ℝ) := by rfl

/-- Four-set non-compact counterexample family in `ℂ^2`. -/
noncomputable def errataDimTwoFamily : Finset (Set (EuclideanSpace ℂ (Fin 2))) :=
  {errataDimTwoBall, errataLiftFirst '' errataSet₁,
   errataLiftFirst '' errataSet₂, errataLiftFirst '' errataSet₃}

/-- Unfolding lemma for `errataDimTwoFamily`. -/
theorem errataDimTwoFamily_def :
    errataDimTwoFamily =
      ({errataDimTwoBall, errataLiftFirst '' errataSet₁,
        errataLiftFirst '' errataSet₂, errataLiftFirst '' errataSet₃} : Finset _) := by
  rfl

/-- Membership characterization for `errataDimTwoFamily`. -/
@[simp, grind =]
theorem mem_errataDimTwoFamily {G : Set (EuclideanSpace ℂ (Fin 2))} :
    G ∈ errataDimTwoFamily ↔
      G = errataDimTwoBall ∨ G = errataLiftFirst '' errataSet₁ ∨
        G = errataLiftFirst '' errataSet₂ ∨ G = errataLiftFirst '' errataSet₃ := by
  simp [errataDimTwoFamily_def]

/-- Two-point target set `{0, (1)} ⊆ ℂ^1` for `errataDimTwoFamily`. -/
noncomputable def errataDimTwoTarget : Set (EuclideanSpace ℂ (Fin 1)) :=
  {0, EuclideanSpace.single 0 (1 : ℂ)}

/-- Unfolding lemma for `errataDimTwoTarget`. -/
theorem errataDimTwoTarget_def :
    errataDimTwoTarget = {0, EuclideanSpace.single 0 (1 : ℂ)} := by rfl

private lemma errataDimTwoBall_coord_one_ne_zero {w : EuclideanSpace ℂ (Fin 2)}
    (hw : w ∈ errataDimTwoBall) : w 1 ≠ 0 := fun h0 ↦ by
  have hle := PiLp.norm_apply_le (w - EuclideanSpace.single 1 (1 : ℂ)) 1
  rw [errataDimTwoBall_def, Metric.mem_closedBall, dist_eq_norm] at hw
  have hnorm : ‖(0 : ℂ) - 1‖ ≤ 1 / 4 := by
    simpa [h0, PiLp.single_eq_same] using hle.trans hw
  norm_num at hnorm

private lemma errataDimTwoBall_ne_lift (F : Set (EuclideanSpace ℂ (Fin 1))) :
    errataDimTwoBall ≠ errataLiftFirst '' F := by
  intro hFS
  have hcenter : EuclideanSpace.single 1 (1 : ℂ) ∈ errataDimTwoBall :=
    errataDimTwoBall_def ▸ Metric.mem_closedBall_self (by norm_num)
  rcases hFS ▸ hcenter with ⟨z, -, hz⟩
  have h1 := congrArg (fun v : EuclideanSpace ℂ (Fin 2) ↦ v 1) hz
  simp [errataLiftFirst_apply] at h1

private lemma lift_ne_of_ne {A B : Set (EuclideanSpace ℂ (Fin 1))} (hAB : A ≠ B) :
    errataLiftFirst '' A ≠ errataLiftFirst '' B :=
  fun h ↦ hAB (Set.image_injective.mpr errataLiftFirst_injective h)

/-- `errataDimTwoFamily` consists of exactly four distinct sets in `ℂ^2`. -/
theorem errataDimTwoFamily_card : errataDimTwoFamily.card = 4 := by
  rw [errataDimTwoFamily_def, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
    Finset.card_pair (lift_ne_of_ne errataSet₂_ne_errataSet₃)]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨lift_ne_of_ne errataSet₁_ne_errataSet₂, lift_ne_of_ne errataSet₁_ne_errataSet₃⟩
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨errataDimTwoBall_ne_lift _, errataDimTwoBall_ne_lift _, errataDimTwoBall_ne_lift _⟩

/-- Every set in `errataDimTwoFamily` is nonempty. -/
theorem errataDimTwoFamily_nonempty : ∀ G ∈ errataDimTwoFamily, G.Nonempty := by
  intro G hG
  rcases mem_errataDimTwoFamily.mp hG with rfl | rfl | rfl | rfl
  · rw [errataDimTwoBall_def]
    exact Metric.nonempty_closedBall.mpr (by norm_num)
  · exact (errataFamily_nonempty errataSet₁ (by simp [errataFamily_def])).image errataLiftFirst
  · exact (errataFamily_nonempty errataSet₂ (by simp [errataFamily_def])).image errataLiftFirst
  · exact (errataFamily_nonempty errataSet₃ (by simp [errataFamily_def])).image errataLiftFirst

/-- Every set in `errataDimTwoFamily` is `ℝ`-convex. -/
theorem errataDimTwoFamily_convex : ∀ G ∈ errataDimTwoFamily, Convex ℝ G := by
  intro G hG
  rcases mem_errataDimTwoFamily.mp hG with rfl | rfl | rfl | rfl
  · rw [errataDimTwoBall_def]
    exact convex_closedBall _ _
  · exact (errataFamily_convex errataSet₁ (by simp [errataFamily_def])).linear_image
      (errataLiftFirst.restrictScalars ℝ)
  · exact (errataFamily_convex errataSet₂ (by simp [errataFamily_def])).linear_image
      (errataLiftFirst.restrictScalars ℝ)
  · exact (errataFamily_convex errataSet₃ (by simp [errataFamily_def])).linear_image
      (errataLiftFirst.restrictScalars ℝ)

/-- Every set in `errataDimTwoFamily` is bounded in `ℂ^2`. -/
theorem errataDimTwoFamily_isBounded : ∀ G ∈ errataDimTwoFamily, Bornology.IsBounded G := by
  intro G hG
  rcases mem_errataDimTwoFamily.mp hG with rfl | rfl | rfl | rfl
  · rw [errataDimTwoBall_def]
    exact Metric.isBounded_closedBall
  · obtain ⟨R, hFR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      (errataFamily_isBounded errataSet₁ (by simp [errataFamily_def]))
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := R)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzn := hFR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzn ⊢
    rwa [norm_errataLiftFirst]
  · obtain ⟨R, hFR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      (errataFamily_isBounded errataSet₂ (by simp [errataFamily_def]))
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := R)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzn := hFR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzn ⊢
    rwa [norm_errataLiftFirst]
  · obtain ⟨R, hFR⟩ := (Metric.isBounded_iff_subset_closedBall 0).mp
      (errataFamily_isBounded errataSet₃ (by simp [errataFamily_def]))
    refine (Metric.isBounded_closedBall (x := (0 : EuclideanSpace ℂ (Fin 2))) (r := R)).subset ?_
    rintro _ ⟨z, hz, rfl⟩
    have hzn := hFR hz
    rw [Metric.mem_closedBall, dist_zero_right] at hzn ⊢
    rwa [norm_errataLiftFirst]

/-- `errataDimTwoFamily` is dependency-consistent with `errataDimTwoTarget ⊆ ℂ^1`. -/
theorem errataDimTwoFamily_isDependencyConsistent :
    IsDependencyConsistent errataDimTwoFamily errataDimTwoTarget := by
  classical
  rw [isDependencyConsistent_iff]
  have hmem₄ : errataDimTwoBall ∈ errataDimTwoFamily := by simp
  have hmem_im : ∀ F ∈ errataFamily, errataLiftFirst '' F ∈ errataDimTwoFamily := fun F hF ↦ by
    rcases mem_errataFamily.mp hF with rfl | rfl | rfl <;> simp
  let G₄ : ↥errataDimTwoFamily := ⟨errataDimTwoBall, hmem₄⟩
  let emb : ↥errataFamily ↪ ↥errataDimTwoFamily :=
    { toFun := fun F ↦ ⟨errataLiftFirst '' F.1, hmem_im F.1 F.2⟩
      inj' := fun F₁ F₂ h ↦ Subtype.ext
        ((Set.image_injective.mpr errataLiftFirst_injective) (congrArg Subtype.val h)) }
  have hemb_ne : ∀ F, emb F ≠ G₄ := fun F h ↦
    errataDimTwoBall_ne_lift F.1 (congrArg Subtype.val h).symm
  let φ : ↥errataDimTwoFamily → EuclideanSpace ℂ (Fin 1) :=
    fun G ↦ if G = G₄ then EuclideanSpace.single 0 (1 : ℂ) else 0
  refine ⟨φ, fun G ↦ by by_cases h : G = G₄ <;> simp [φ, errataDimTwoTarget_def, h],
    fun 𝓕' a ha_ne ha_sum ha_comb ↦ ?_⟩
  have haG₄ : G₄ ∈ 𝓕' → a G₄ = 0 := fun hG₄ ↦ by
    let proj₀ : EuclideanSpace ℂ (Fin 1) →ₗ[ℂ] ℂ :=
      { toFun := fun v ↦ v 0, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
    have h0 : proj₀ (∑ G ∈ 𝓕', a G • φ G) = 0 := by rw [ha_comb, map_zero]
    rw [map_sum, Finset.sum_eq_single G₄] at h0
    · simp only [map_smul, φ, ↓reduceIte] at h0
      change a G₄ • (EuclideanSpace.single (0 : Fin 1) (1 : ℂ) 0) = 0 at h0
      simpa [PiLp.single_eq_same] using h0
    · intro G _ hne; simp [φ, hne]
    · exact fun h ↦ absurd hG₄ h
  let 𝓖' : Finset ↥errataFamily := Finset.univ.filter fun F ↦ emb F ∈ 𝓕'
  have hmap_eq : 𝓖'.map emb = 𝓕'.erase G₄ := by
    ext G
    simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, 𝓖', Finset.mem_erase]
    refine ⟨by rintro ⟨F, hF, rfl⟩; exact ⟨hemb_ne F, hF⟩, fun ⟨hne, hG⟩ ↦ ?_⟩
    rcases mem_errataDimTwoFamily.mp G.2 with hval | hval | hval | hval
    · exact absurd (Subtype.ext hval) hne
    · have h1 : errataSet₁ ∈ errataFamily := by simp [errataFamily_def]
      have heq : emb ⟨errataSet₁, h1⟩ = G := Subtype.ext hval.symm
      exact ⟨⟨errataSet₁, h1⟩, heq.symm ▸ hG, heq⟩
    · have h2 : errataSet₂ ∈ errataFamily := by simp [errataFamily_def]
      have heq : emb ⟨errataSet₂, h2⟩ = G := Subtype.ext hval.symm
      exact ⟨⟨errataSet₂, h2⟩, heq.symm ▸ hG, heq⟩
    · have h3 : errataSet₃ ∈ errataFamily := by simp [errataFamily_def]
      have heq : emb ⟨errataSet₃, h3⟩ = G := Subtype.ext hval.symm
      exact ⟨⟨errataSet₃, h3⟩, heq.symm ▸ hG, heq⟩
  have hb_ne : ∃ F ∈ 𝓖', a (emb F) ≠ 0 := by
    rcases ha_ne with ⟨G, hG_mem, hG_ne⟩
    have hG_er : G ∈ 𝓖'.map emb := hmap_eq.symm ▸
      Finset.mem_erase.mpr ⟨fun h ↦ hG_ne (h ▸ haG₄ (h ▸ hG_mem)), hG_mem⟩
    rcases Finset.mem_map.mp hG_er with ⟨F, hF, rfl⟩
    exact ⟨F, hF, hG_ne⟩
  have hb_sum : ∑ F ∈ 𝓖', a (emb F) = 0 := by
    have hs : ∑ F ∈ 𝓖', a (emb F) = ∑ G ∈ 𝓕'.erase G₄, a G := by rw [← hmap_eq, Finset.sum_map]
    rw [hs]
    by_cases hG₄ : G₄ ∈ 𝓕'
    · rw [Finset.sum_erase_eq_sub hG₄, ha_sum, haG₄ hG₄, sub_zero]
    · rw [Finset.erase_eq_of_notMem hG₄, ha_sum]
  obtain ⟨φ₀, -, hφ₀⟩ := isDependencyConsistent_iff.mp errataFamily_isDependencyConsistent
  obtain ⟨r₀, p₀, hr₀_nn, hp₀_mem, hr₀_ne, hr₀_sum, hr₀_comb⟩ :=
    hφ₀ 𝓖' (fun F ↦ a (emb F)) hb_ne hb_sum (Subsingleton.elim _ _)
  let r : ↥errataDimTwoFamily → ℝ := fun G ↦
    if G = G₄ then 0
    else if h : errataLiftFirst ⁻¹' G.1 ∈ errataFamily then r₀ ⟨_, h⟩ else 0
  let p : ↥errataDimTwoFamily → EuclideanSpace ℂ (Fin 2) := fun G ↦
    if G = G₄ then EuclideanSpace.single 1 (1 : ℂ)
    else if h : errataLiftFirst ⁻¹' G.1 ∈ errataFamily then errataLiftFirst (p₀ ⟨_, h⟩) else 0
  have hpre : ∀ F : ↥errataFamily, errataLiftFirst ⁻¹' (emb F).1 = F.1 :=
    fun F ↦ Set.preimage_image_eq F.1 errataLiftFirst_injective
  have hr_emb : ∀ F, r (emb F) = r₀ F := fun F ↦ by
    have hmem : errataLiftFirst ⁻¹' (emb F).1 ∈ errataFamily := (hpre F).symm ▸ F.2
    simp only [r, ite_eq_right (hemb_ne F), dite_eq_left_of_eq_true (eq_true hmem)]
    exact congrArg r₀ (Subtype.ext (hpre F))
  have hp_emb : ∀ F, p (emb F) = errataLiftFirst (p₀ F) := fun F ↦ by
    have hmem : errataLiftFirst ⁻¹' (emb F).1 ∈ errataFamily := (hpre F).symm ▸ F.2
    simp only [p, ite_eq_right (hemb_ne F), dite_eq_left_of_eq_true (eq_true hmem)]
    exact congrArg (fun x ↦ errataLiftFirst (p₀ x)) (Subtype.ext (hpre F))
  have hr_G₄ : r G₄ = 0 := by simp [r]
  have hp_G₄ : p G₄ ∈ errataDimTwoBall := by
    simp only [p, ↓reduceIte, errataDimTwoBall_def]
    exact Metric.mem_closedBall_self (by norm_num : (0 : ℝ) ≤ 1 / 4)
  refine ⟨r, p, fun G hG ↦ ?_, fun G hG ↦ ?_, ?_, ?_, ?_⟩
  · by_cases h4 : G = G₄
    · simp [h4, hr_G₄]
    · rcases Finset.mem_map.mp (hmap_eq.symm ▸ Finset.mem_erase.mpr ⟨h4, hG⟩) with ⟨F, hF, rfl⟩
      rw [hr_emb]; exact hr₀_nn F hF
  · by_cases h4 : G = G₄
    · subst h4; exact hp_G₄
    · rcases Finset.mem_map.mp (hmap_eq.symm ▸ Finset.mem_erase.mpr ⟨h4, hG⟩) with ⟨F, hF, rfl⟩
      rw [hp_emb]; exact Set.mem_image_of_mem _ (hp₀_mem F hF)
  · rcases hr₀_ne with ⟨F, hF_mem, hF_ne⟩
    exact ⟨emb F, (Finset.mem_filter.mp hF_mem).2, by rwa [hr_emb]⟩
  · have hs : ∑ G ∈ 𝓕', (r G : ℂ) * a G = ∑ G ∈ 𝓕'.erase G₄, (r G : ℂ) * a G := by
      by_cases hG₄ : G₄ ∈ 𝓕'
      · rw [Finset.sum_erase_eq_sub hG₄, hr_G₄, Complex.ofReal_zero, zero_mul, sub_zero]
      · rw [Finset.erase_eq_of_notMem hG₄]
    rw [hs, ← hmap_eq, Finset.sum_map]; simpa [hr_emb] using hr₀_sum
  · have hc : ∑ G ∈ 𝓕', ((r G : ℂ) * a G) • p G =
        ∑ G ∈ 𝓕'.erase G₄, ((r G : ℂ) * a G) • p G := by
      by_cases hG₄ : G₄ ∈ 𝓕'
      · rw [Finset.sum_erase_eq_sub hG₄, hr_G₄, Complex.ofReal_zero, zero_mul, zero_smul, sub_zero]
      · rw [Finset.erase_eq_of_notMem hG₄]
    rw [hc, ← hmap_eq, Finset.sum_map]
    have hlin : (∑ x ∈ 𝓖', ((r (emb x) : ℂ) * a (emb x)) • p (emb x)) =
        errataLiftFirst (∑ x ∈ 𝓖', ((r₀ x : ℂ) * a (emb x)) • p₀ x) := by
      rw [map_sum]; exact Finset.sum_congr rfl fun x _ ↦ by rw [hr_emb, hp_emb, map_smul]
    rw [hlin, hr₀_comb, map_zero]

/-- `errataDimTwoFamily` admits no complex `1`-transversal in `ℂ^2`. -/
theorem errataDimTwoFamily_not_hasTransversal :
    ¬ AffineSubspace.HasTransversal ℂ 1
      (errataDimTwoFamily : Set (Set (EuclideanSpace ℂ (Fin 2)))) := by
  rw [AffineSubspace.hasTransversal_iff]
  rintro ⟨T, hT⟩
  rw [AffineSubspace.isTransversal_iff] at hT
  rcases hT with ⟨-, -, hdim, hinter⟩
  obtain ⟨_, hw₁T, z₁, hz₁, rfl⟩ := hinter _ (by simp : errataLiftFirst '' errataSet₁ ∈ _)
  obtain ⟨_, hw₂T, z₂, hz₂, rfl⟩ := hinter _ (by simp : errataLiftFirst '' errataSet₂ ∈ _)
  obtain ⟨_, hw₃T, z₃, hz₃, rfl⟩ := hinter _ (by simp : errataLiftFirst '' errataSet₃ ∈ _)
  obtain ⟨w₄, hw₄T, hw₄S⟩ := hinter errataDimTwoBall (by simp)
  have hw₄_1 : w₄ 1 ≠ 0 := errataDimTwoBall_coord_one_ne_zero hw₄S
  let π₁ : T.direction →ₗ[ℂ] ℂ :=
    { toFun := fun u ↦ u.1 1, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl }
  let v : T.direction := ⟨w₄ - errataLiftFirst z₁, T.vsub_mem_direction hw₄T hw₁T⟩
  have hπv : π₁ v = w₄ 1 := by
    change (w₄ - errataLiftFirst z₁) 1 = w₄ 1
    simp [errataLiftFirst_apply]
  have hsurj : Function.Surjective π₁ := fun c ↦
    ⟨(c / w₄ 1) • v, by simp [map_smul, hπv, div_mul_cancel₀ c hw₄_1]⟩
  have hker_bot : LinearMap.ker π₁ = ⊥ := by
    have hrn := LinearMap.finrank_range_add_finrank_ker π₁
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdim] at hrn
    exact Submodule.finrank_eq_zero.mp (by omega)
  have heq_z₁ : ∀ {z : EuclideanSpace ℂ (Fin 1)}, errataLiftFirst z ∈ T → z = z₁ :=
    fun {z} hzT ↦ by
      let u : T.direction :=
        ⟨errataLiftFirst z - errataLiftFirst z₁, T.vsub_mem_direction hzT hw₁T⟩
      have hu_ker : u ∈ LinearMap.ker π₁ := by
        change (errataLiftFirst z - errataLiftFirst z₁) 1 = 0
        simp [errataLiftFirst_apply]
      rw [hker_bot, Submodule.mem_bot] at hu_ker
      exact errataLiftFirst_injective (sub_eq_zero.mp (congrArg Subtype.val hu_ker))
  have hz₂₁ : z₂ = z₁ := heq_z₁ hw₂T
  have hz₃₁ : z₃ = z₁ := heq_z₁ hw₃T
  subst hz₂₁; subst hz₃₁
  exact not_mem_errataSet_inter hz₁ hz₂ hz₃

/-- Two-dimensional counterexample showing that the complex Goodman-Pollack-Wenger theorem also
fails without compactness for `1`-transversals in `ℂ^2`: there exist a finite family `𝓕` of
nonempty, bounded, `ℝ`-convex subsets of `ℂ^2` and a subset `P ⊆ ℂ^1` such that `𝓕` is
dependency-consistent with `P`, yet `𝓕` admits no complex `1`-transversal. -/
theorem counterexample_thm_main_without_compactness_dim_two :
    ∃ (𝓕 : Finset (Set (EuclideanSpace ℂ (Fin 2))))
      (P : Set (EuclideanSpace ℂ (Fin 1))),
      (∀ F ∈ 𝓕, F.Nonempty) ∧
      (∀ F ∈ 𝓕, Convex ℝ F) ∧
      (∀ F ∈ 𝓕, Bornology.IsBounded F) ∧
      IsDependencyConsistent 𝓕 P ∧
      ¬ AffineSubspace.HasTransversal ℂ 1 (𝓕 : Set (Set (EuclideanSpace ℂ (Fin 2)))) :=
  ⟨errataDimTwoFamily, errataDimTwoTarget, errataDimTwoFamily_nonempty, errataDimTwoFamily_convex,
    errataDimTwoFamily_isBounded, errataDimTwoFamily_isDependencyConsistent,
    errataDimTwoFamily_not_hasTransversal⟩

end Papers.arxiv_2303_16467
