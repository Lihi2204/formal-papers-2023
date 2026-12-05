
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ralph Howard, "Shur type comparison
   theorems for affine curves with application to lattice point estimates", arXiv:2302.03809,
   https://arxiv.org/abs/2302.03809. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_03809.LatticeBounds

/-!
# Lattice Point Upper Bounds and Sublattice Invariance (Section 6.5–7.2 of `arXiv:2302.03809v1`)

This module formalizes the lattice point counting bounds from Section 6 (`\label{sec:lattice}`,
lines 1523–1735) and Introduction Theorem B (lines 288–299) of Ralph Howard, *"Shur type
comparison theorems for affine curves with application to lattice point estimates"*,
`arXiv:2302.03809v1`:

- **Theorem 6.5 (`\label{thm:2pts1}`):** `card_lattice_inter_le_two_of_sectorAreaModel_le`,
  proving $\#(\Lambda \cap \mathcal{C}) \le 2$ when
  $\overline{A}_{k_0}(\Lambda(\mathcal{C})) \le \frac{\mathfrak{m} A_\Lambda}{2}$.
- **Theorem 6.6 (`\label{thm:low_aff_bd}`):** `card_lattice_inter_le_two_mul_ceil` and
  `card_lattice_inter_le_two_mul_ceil_of_convex`, proving
  $\#(\Lambda \cap \mathcal{C}) \le 2\lceil \Lambda(\mathcal{C}) /
  \overline{F}_{k_0}(\mathfrak{m} A_\Lambda / 2) \rceil$.
- **Theorem 6.7 (`\label{thm:2pts2}`):** `card_lattice_inter_le_three_of_modelHomotheticArea_le`,
  proving $\#(\Lambda \cap \mathcal{C}) \le 3$ when
  $\overline{x}_{k_0}(L)\overline{y}_{k_0}(L) \le \frac{\mathfrak{m} A_\Lambda}{2}$, together
  with the equality characterization.
- **Theorem 6.10 (`\label{thm:sharp_lat}`) & Intro Theorem B (lines 288–299):**
  `totalInvModelHomotheticArea`, `introThmBLength`,
  `card_lattice_inter_le_two_mul_floor_add_two`,
  `card_lattice_inter_le_two_mul_floor_add_two_total`, `introThmB`, and `introThmB_exists`,
  proving $\#(\Lambda \cap \mathcal{C}) \le 2\lfloor \Lambda(\mathcal{C}) / (2L) \rfloor + 2$
  unconditionally across all curvature regimes $k_0 \le k_1$.
- **Theorem 6.11 (`\label{thm:rigid_lat}`):** `card_lattice_inter_le_two_mul_add_one_of_open`,
  proving $\#(\Lambda \cap \mathcal{C}) \le 2m + 1$ when $\Lambda(\mathcal{C}) = 2mL$ on an open
  simple arc, with equality characterization.
-/

namespace Papers.arxiv_2302_03809

open Set Filter MeasureTheory
open scoped Topology

public section

noncomputable section

section SubarcHelpers

private lemma derivWithin_comp_add_right_of_diff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {f : ℝ → E} {I : Set ℝ} {a t : ℝ} (hf : DifferentiableOn ℝ f I)
    (hu_pre : UniqueDiffOn ℝ ((· + a) ⁻¹' I)) (ht : t ∈ (· + a) ⁻¹' I) :
    derivWithin (fun u ↦ f (u + a)) ((· + a) ⁻¹' I) t = derivWithin f I (t + a) := by
  have h1 : HasDerivWithinAt (fun u : ℝ ↦ u + a) 1 ((· + a) ⁻¹' I) t :=
    ((hasDerivAt_id' t).add_const a).hasDerivWithinAt
  have hcomp := (hf (t + a) ht).hasDerivWithinAt.scomp t h1 (fun _ hu ↦ hu)
  rw [one_smul] at hcomp
  exact hcomp.derivWithin (hu_pre t ht)

private lemma iteratedDerivWithin_comp_add_right_of_contDiff {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {n k : ℕ} {f : ℝ → E} {I : Set ℝ} {a : ℝ}
    (hf : ContDiffOn ℝ n f I) (hu_I : UniqueDiffOn ℝ I)
    (hu_pre : UniqueDiffOn ℝ ((· + a) ⁻¹' I)) (hk : k ≤ n) {t : ℝ}
    (ht : t ∈ (· + a) ⁻¹' I) :
    iteratedDerivWithin k (fun u ↦ f (u + a)) ((· + a) ⁻¹' I) t =
      iteratedDerivWithin k f I (t + a) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDerivWithin_succ, iteratedDerivWithin_succ]
    have hlt : (k : WithTop ℕ∞) < n := by exact_mod_cast Nat.lt_of_succ_le hk
    have hdiff : DifferentiableOn ℝ (iteratedDerivWithin k f I) I :=
      hf.differentiableOn_iteratedDerivWithin hlt hu_I
    have hfun : EqOn (iteratedDerivWithin k (fun u ↦ f (u + a)) ((· + a) ⁻¹' I))
        (fun u ↦ iteratedDerivWithin k f I (u + a)) ((· + a) ⁻¹' I) :=
      fun u hu ↦ ih (Nat.le_of_succ_le hk) hu
    rw [derivWithin_congr hfun (ih (Nat.le_of_succ_le hk) ht)]
    exact derivWithin_comp_add_right_of_diff hdiff hu_pre ht

private lemma affineCurvatureOn_mono_Icc
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b u v : ℝ} (hab : a < b) (huv : u < v)
    (hsub : Icc u v ⊆ Icc a b) (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    {s : ℝ} (hs : s ∈ Icc u v) :
    affineCurvatureOn c (Icc u v) s = affineCurvatureOn c (Icc a b) s := by
  have hud1 := uniqueDiffOn_Icc huv
  have hud2 := uniqueDiffOn_Icc hab
  simp only [affineCurvatureOn_apply, iteratedDerivWithin_eq_iteratedFDerivWithin]
  rw [iteratedFDerivWithin_subset hsub hud1 hud2 (hc4.of_le (by norm_num)) hs,
    iteratedFDerivWithin_subset hsub hud1 hud2 (hc4.of_le (by norm_num)) hs]

private lemma isAffineUnitSpeedOn_mono_Icc
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b u v : ℝ} (hab : a < b) (huv : u < v)
    (hsub : Icc u v ⊆ Icc a b) (hunit : IsAffineUnitSpeedOn c (Icc a b)) :
    IsAffineUnitSpeedOn c (Icc u v) :=
  hunit.mono hsub (uniqueDiffOn_Icc huv) (uniqueDiffOn_Icc hab)

private lemma ncard_le_two_of_union_singleton_eq
    {α : Type*} {S : Set α} {x : α} (hxS : x ∈ S)
    (hfin : S.Finite) (hcard3 : S.ncard ≤ 3) :
    (S \ {x}).Finite ∧ (S \ {x}).ncard ≤ 2 := by
  refine ⟨hfin.sdiff, ?_⟩
  rw [Set.ncard_sdiff_singleton_of_mem hxS]
  omega

private lemma set_eq_of_subset_of_finite_ncard_eq
    {α : Type*} {S T : Set α} (hsub : S ⊆ T) (hfinT : T.Finite)
    (heq : S.ncard = T.ncard) : S = T :=
  Set.eq_of_subset_of_ncard_le hsub (ge_of_eq heq) hfinT

private lemma finite_ncard_biUnion_fin_le
    {α : Type*} {N : ℕ} (f : Fin N → Set α) (M : ℕ)
    (h : ∀ j : Fin N, (f j).Finite ∧ (f j).ncard ≤ M) :
    (⋃ j : Fin N, f j).Finite ∧ (⋃ j : Fin N, f j).ncard ≤ N * M := by
  classical
  have hfin : (⋃ j : Fin N, f j).Finite := Set.finite_iUnion fun j ↦ (h j).1
  refine ⟨hfin, ?_⟩
  rw [Set.ncard_eq_toFinset_card _ hfin]
  have hsub : hfin.toFinset ⊆ Finset.univ.biUnion fun j ↦ (h j).1.toFinset := by
    intro x hx
    rw [Set.Finite.mem_toFinset, Set.mem_iUnion] at hx
    obtain ⟨j, hj⟩ := hx
    exact Finset.mem_biUnion.2 ⟨j, Finset.mem_univ j, (h j).1.mem_toFinset.2 hj⟩
  calc hfin.toFinset.card
      ≤ (Finset.univ.biUnion fun j ↦ (h j).1.toFinset).card := Finset.card_le_card hsub
    _ ≤ ∑ j : Fin N, ((h j).1.toFinset).card := Finset.card_biUnion_le
    _ ≤ ∑ _ : Fin N, M := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        rw [← Set.ncard_eq_toFinset_card _ (h j).1]
        exact (h j).2
    _ = N * M := by simp

private lemma exists_ordered_three_of_not_finite_ncard_le_two
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {I : Set ℝ} {Λ : PlaneLattice}
    (hnot : ¬ ((c '' I ∩ Λ.carrier).Finite ∧ (c '' I ∩ Λ.carrier).ncard ≤ 2)) :
    ∃ s₁ s₂ s₃ : ℝ, s₁ ∈ I ∧ s₂ ∈ I ∧ s₃ ∈ I ∧ s₁ < s₂ ∧ s₂ < s₃ ∧
      c s₁ ∈ Λ ∧ c s₂ ∈ Λ ∧ c s₃ ∈ Λ := by
  obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
    exists_three_of_not_finite_ncard_le_two hnot
  obtain ⟨⟨t₁, ht₁, rfl⟩, hp₁Λ⟩ := hp₁
  obtain ⟨⟨t₂, ht₂, rfl⟩, hp₂Λ⟩ := hp₂
  obtain ⟨⟨t₃, ht₃, rfl⟩, hp₃Λ⟩ := hp₃
  obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset⟩ := sort_three_reals
    (fun h0 ↦ h12 (congrArg c h0)) (fun h0 ↦ h13 (congrArg c h0)) (fun h0 ↦ h23 (congrArg c h0))
  have hs_mem : ∀ s ∈ ({s₁, s₂, s₃} : Set ℝ), s ∈ I ∧ c s ∈ Λ := by
    intro s hs; rw [hset] at hs; rcases hs with rfl | rfl | rfl
    · exact ⟨ht₁, hp₁Λ⟩
    · exact ⟨ht₂, hp₂Λ⟩
    · exact ⟨ht₃, hp₃Λ⟩
  exact ⟨s₁, s₂, s₃, (hs_mem s₁ (by simp)).1, (hs_mem s₂ (by simp)).1, (hs_mem s₃ (by simp)).1,
    hs₁₂, hs₂₃, (hs_mem s₁ (by simp)).2, (hs_mem s₂ (by simp)).2, (hs_mem s₃ (by simp)).2⟩

end SubarcHelpers

section LatticeCountingTheorems

/-- **Theorem 6.5 (`\label{thm:2pts1}`, lines 1523–1543):**
Let $c : [a, b] \to \mathbb{R}^2$ ($a < b$) be a $C^4$ affine unit speed positively oriented
boundary arc of an open convex set $D$, injective on $[a, b]$, with $\varkappa(s) \ge k_0$ on
$[a, b]$. If $\overline{A}_{k_0}(b - a) \le \frac{\mathfrak{m} A_\Lambda}{2}$, then
$\#(\Lambda \cap c([a, b])) \le 2$. -/
theorem card_lattice_inter_le_two_of_sectorAreaModel_le
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b k₀ : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : InjOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (Λ : PlaneLattice)
    (harea : sectorAreaModel k₀ (b - a) ≤
      (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2) :
    (c '' Icc a b ∩ Λ.carrier).Finite ∧ (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 := by
  by_contra hnot
  obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hs₁₂, hs₂₃, hcs₁Λ, hcs₂Λ, hcs₃Λ⟩ :=
    exists_ordered_three_of_not_finite_ncard_le_two hnot
  have hnc_all : ∀ q₁ ∈ c '' Icc a b, q₁ ∈ Λ → ∀ q₂ ∈ c '' Icc a b, q₂ ∈ Λ →
      ∀ q₃ ∈ c '' Icc a b, q₃ ∈ Λ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      triangleArea q₁ q₂ q₃ ≠ 0 := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ _ ⟨u₂, hu₂, rfl⟩ _ _ ⟨u₃, hu₃, rfl⟩ _ hq12 hq13 hq23
    obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hvset⟩ := sort_three_reals
      (fun h ↦ hq12 (congrArg c h)) (fun h ↦ hq13 (congrArg c h)) (fun h ↦ hq23 (congrArg c h))
    have hv_in : ∀ v ∈ ({v₁, v₂, v₃} : Set ℝ), v ∈ Icc a b := by
      intro v hv; rw [hvset] at hv; rcases hv with rfl | rfl | rfl <;> assumption
    have hne_v := triangleArea_ne_zero_of_convexBoundary hab hD hunit hinj
      (hv_in v₁ (by simp)) (hv_in v₂ (by simp)) (hv_in v₃ (by simp)) hv₁₂ hv₂₃
    intro h0
    apply hne_v
    have hmem_v : ∀ i ∈ ({1, 2, 3} : Finset ℕ), True := fun _ _ ↦ trivial
    have h1 : v₁ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    have h2 : v₂ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    have h3 : v₃ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl <;>
      simp only [triangleArea_def, Affine.planarDetForm_apply, PiLp.sub_apply] at h0 ⊢ <;>
      first | exact h0
            | (rw [div_eq_zero_iff, abs_eq_zero] at h0 ⊢; left;
                have h0' := h0.resolve_right (by norm_num); linear_combination h0')
            | (rw [div_eq_zero_iff, abs_eq_zero] at h0 ⊢; left;
                have h0' := h0.resolve_right (by norm_num); linear_combination -h0')
            | linarith [hv₁₂, hv₂₃]
  have hm_le := latticeTriangleMultiplicity_spec hnc_all
    (mem_image_of_mem c hs₁) hcs₁Λ (mem_image_of_mem c hs₂) hcs₂Λ
    (mem_image_of_mem c hs₃) hcs₃Λ
    (fun h ↦ hs₁₂.ne (hinj hs₁ hs₂ h)) (fun h ↦ (hs₁₂.trans hs₂₃).ne (hinj hs₁ hs₃ h))
    (fun h ↦ hs₂₃.ne (hinj hs₂ hs₃ h))
  have hlt := triangleArea_inscribed_lt_sectorAreaModel hab hD hunit hc4 hinj hk₀
    hs₁ hs₂ hs₃ hs₁₂ hs₂₃
  linarith

private lemma latticeTriangleMultiplicity_sub_Icc_le
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b u v : ℝ} (hsub_uv : Icc u v ⊆ Icc a b)
    (hinj_uv : InjOn c (Icc u v)) (Λ : PlaneLattice)
    {s₁ s₂ s₃ : ℝ} (hs₁ : s₁ ∈ Icc u v) (hs₂ : s₂ ∈ Icc u v) (hs₃ : s₃ ∈ Icc u v)
    (hs₁₂ : s₁ < s₂) (hs₂₃ : s₂ < s₃)
    (hcs₁ : c s₁ ∈ Λ) (hcs₂ : c s₂ ∈ Λ) (hcs₃ : c s₃ ∈ Λ) :
    latticeTriangleMultiplicity (c '' Icc a b) Λ ≤
      latticeTriangleMultiplicity (c '' Icc u v) Λ :=
  latticeTriangleMultiplicity_le_of_subset (image_mono hsub_uv) Λ
    (mem_image_of_mem c hs₁) hcs₁ (mem_image_of_mem c hs₂) hcs₂
    (mem_image_of_mem c hs₃) hcs₃
    (fun h0 ↦ hs₁₂.ne (hinj_uv hs₁ hs₂ h0))
    (fun h0 ↦ (hs₁₂.trans hs₂₃).ne (hinj_uv hs₁ hs₃ h0))
    (fun h0 ↦ hs₂₃.ne (hinj_uv hs₂ hs₃ h0))

/-- **Theorem 6.6 (`\label{thm:low_aff_bd}`, lines 1546–1570):**
Let $\Lambda$ be a planar lattice and $c : [a, b] \to \mathbb{R}^2$ ($a < b$) a $C^4$ affine unit
speed curve with $\varkappa(s) \ge k_0$ on $[a, b]$ and $\mathfrak{m} = \mathfrak{m}(\mathcal{C},
\Lambda)$. Assume every sub-arc of affine length at most $W = \overline{F}_{k_0}(\mathfrak{m}
A_\Lambda / 2)$ is an embedded convex boundary arc (correcting line 1552's $F_{k_0}(A_\Lambda / 2)$;
see `README.md#formalization-notes` #6). Then
$$\#(\Lambda \cap c([a, b])) \le 2\left\lceil \frac{b - a}{\overline{F}_{k_0}(\mathfrak{m}
A_\Lambda / 2)} \right\rceil.$$ -/
theorem card_lattice_inter_le_two_mul_ceil
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ : ℝ} (hab : a < b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (Λ : PlaneLattice)
    (hsub_conv : ∀ {u v : ℝ}, a ≤ u → u < v → v ≤ b →
      v - u ≤ invSectorAreaModel k₀
        ((latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2) →
      InjOn c (Icc u v) ∧ ∃ D, IsPositivelyOrientedConvexBoundaryArc D c u v) :
    let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
    let W := invSectorAreaModel k₀ ((m : ℝ) * Λ.fundamentalArea / 2)
    (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * ⌈(b - a) / W⌉₊ := by
  let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
  let W := invSectorAreaModel k₀ ((m : ℝ) * Λ.fundamentalArea / 2)
  have hm_ge : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast one_le_latticeTriangleMultiplicity _ _
  have hw_pos : 0 < (m : ℝ) * Λ.fundamentalArea / 2 := by nlinarith [Λ.fundamentalArea_pos]
  have hW_pos : 0 < W := by
    have h0 : invSectorAreaModel k₀ 0 = 0 := by
      simpa using invSectorAreaModel_sectorAreaModel k₀ 0
    rw [← h0]
    exact (strictMono_sectorAreaModel k₀).lt_iff_lt.1 (by
      rw [sectorAreaModel_invSectorAreaModel, sectorAreaModel_invSectorAreaModel]; exact hw_pos)
  let N := ⌈(b - a) / W⌉₊
  have hN_pos : 0 < N := Nat.ceil_pos.2 (div_pos (sub_pos.2 hab) hW_pos)
  have hN_real : 0 < (N : ℝ) := Nat.cast_pos.2 hN_pos
  let h := (b - a) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.2 hab) hN_real
  have hh_le_W : h ≤ W := by
    rw [div_le_iff₀ hN_real]
    have hceil : (b - a) / W ≤ (N : ℝ) := Nat.le_ceil _
    nlinarith [(div_le_iff₀ hW_pos).1 hceil]
  let subI : Fin N → Set ℝ := fun j ↦ Icc (a + (j : ℝ) * h) (a + ((j : ℝ) + 1) * h)
  have hsubI_sub : ∀ j : Fin N, subI j ⊆ Icc a b := by
    intro j s hs
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val
    have hj_le : ((j : ℝ) + 1) ≤ (N : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hNh : (N : ℝ) * h = b - a := mul_div_cancel₀ _ hN_real.ne'
    refine ⟨by nlinarith [hs.1], ?_⟩
    have : ((j : ℝ) + 1) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hj_le hh_pos.le
    linarith [hs.2]
  have hcover : Icc a b ⊆ ⋃ j : Fin N, subI j := by
    intro s hs
    rw [mem_iUnion]
    let k := min (⌊(s - a) / h⌋₊) (N - 1)
    have hk_lt : k < N := lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hN_pos zero_lt_one)
    refine ⟨⟨k, hk_lt⟩, ?_⟩
    have hk_le_floor : (k : ℝ) ≤ (s - a) / h :=
      (Nat.cast_le.2 (Nat.min_le_left _ _)).trans
        (Nat.floor_le (div_nonneg (sub_nonneg.2 hs.1) hh_pos.le))
    have hlow : a + (k : ℝ) * h ≤ s := by
      have := (le_div_iff₀ hh_pos).1 hk_le_floor
      linarith
    have hhigh : s ≤ a + ((k : ℝ) + 1) * h := by
      rcases le_or_gt (⌊(s - a) / h⌋₊) (N - 1) with hle | hgt
      · have hk_eq : k = ⌊(s - a) / h⌋₊ := Nat.min_eq_left hle
        rw [hk_eq]
        have hlt := Nat.lt_floor_add_one ((s - a) / h)
        have := (div_lt_iff₀ hh_pos).1 hlt
        linarith
      · have hk_eq : k = N - 1 := Nat.min_eq_right hgt.le
        have hk1 : ((k : ℝ) + 1) = (N : ℝ) := by
          rw [hk_eq, Nat.cast_sub (Nat.succ_le_of_lt hN_pos), Nat.cast_one]; ring
        rw [hk1, mul_div_cancel₀ _ hN_real.ne']
        linarith [hs.2]
    exact ⟨hlow, hhigh⟩
  have hsub_card : ∀ j : Fin N,
      (c '' subI j ∩ Λ.carrier).Finite ∧ (c '' subI j ∩ Λ.carrier).ncard ≤ 2 := by
    intro j
    by_cases hnot : ¬ ((c '' subI j ∩ Λ.carrier).Finite ∧ (c '' subI j ∩ Λ.carrier).ncard ≤ 2)
    · exfalso
      let u := a + (j : ℝ) * h
      let v := a + ((j : ℝ) + 1) * h
      have huv : u < v := by dsimp [u, v]; linarith
      have hvu_W : v - u ≤ W := by
        have : v - u = h := by dsimp [u, v]; ring
        rw [this]; exact hh_le_W
      obtain ⟨hinj_uv, D, hD_uv⟩ := hsub_conv (hsubI_sub j (left_mem_Icc.2 huv.le)).1 huv
        (hsubI_sub j (right_mem_Icc.2 huv.le)).2 hvu_W
      obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hs₁₂, hs₂₃, hcs₁, hcs₂, hcs₃⟩ :=
        exists_ordered_three_of_not_finite_ncard_le_two hnot
      have hm_le_sub := latticeTriangleMultiplicity_sub_Icc_le
        (hsubI_sub j) hinj_uv Λ hs₁ hs₂ hs₃ hs₁₂ hs₂₃ hcs₁ hcs₂ hcs₃
      have hsec_le : sectorAreaModel k₀ (v - u) ≤
          (latticeTriangleMultiplicity (c '' subI j) Λ : ℝ) * Λ.fundamentalArea / 2 := by
        calc sectorAreaModel k₀ (v - u)
            ≤ sectorAreaModel k₀ W := (strictMono_sectorAreaModel k₀).monotone hvu_W
          _ = (m : ℝ) * Λ.fundamentalArea / 2 := sectorAreaModel_invSectorAreaModel k₀ _
          _ ≤ (latticeTriangleMultiplicity (c '' subI j) Λ : ℝ) * Λ.fundamentalArea / 2 := by
              have hm_cast : (m : ℝ) ≤ (latticeTriangleMultiplicity (c '' subI j) Λ : ℝ) :=
                Nat.cast_le.2 hm_le_sub
              nlinarith [Λ.fundamentalArea_pos]
      exact hnot (card_lattice_inter_le_two_of_sectorAreaModel_le huv hD_uv
        (isAffineUnitSpeedOn_mono_Icc hab huv (hsubI_sub j) hunit)
        (hc4.mono (hsubI_sub j)) hinj_uv
        (fun s hs ↦ by
          rw [affineCurvatureOn_mono_Icc hab huv (hsubI_sub j) hc4 hs]
          exact hk₀ s (hsubI_sub j hs))
        Λ hsec_le)
    · push Not at hnot; exact hnot
  have hunion_sub : c '' Icc a b ∩ Λ.carrier ⊆ ⋃ j : Fin N, (c '' subI j ∩ Λ.carrier) := by
    rintro p ⟨⟨s, hs, rfl⟩, hpΛ⟩
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hcover hs)
    exact mem_iUnion.2 ⟨j, ⟨⟨s, hj, rfl⟩, hpΛ⟩⟩
  obtain ⟨hfinU, hcardU⟩ := finite_ncard_biUnion_fin_le (fun j : Fin N ↦ c '' subI j ∩ Λ.carrier)
    2 hsub_card
  refine ⟨hfinU.subset hunion_sub, (Set.ncard_le_ncard hunion_sub hfinU).trans ?_⟩
  linarith [mul_comm N 2]

/-- Convex special case of **Theorem 6.6 (`\label{thm:low_aff_bd}`)** when the entire curve
$c([a, b])$ is an embedded convex boundary arc. -/
theorem card_lattice_inter_le_two_mul_ceil_of_convex
    {D : Set (EuclideanSpace ℝ (Fin 2))} {c : ℝ → EuclideanSpace ℝ (Fin 2)}
    {a b k₀ : ℝ} (hab : a < b)
    (hD : IsPositivelyOrientedConvexBoundaryArc D c a b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : InjOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (Λ : PlaneLattice) :
    let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
    let W := invSectorAreaModel k₀ ((m : ℝ) * Λ.fundamentalArea / 2)
    (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * ⌈(b - a) / W⌉₊ :=
  card_lattice_inter_le_two_mul_ceil hab hunit hc4 hk₀ Λ fun {u v} hau huv hvb _ ↦
    ⟨hinj.mono (Icc_subset_Icc hau hvb),
      ⟨D, hD.mono huv (Icc_subset_Icc hau hvb) (hc4.of_le (by norm_num))⟩⟩

/-- **Theorem 6.7 (`\label{thm:2pts2}`, lines 1574–1607):**
Let $c : [a, b] \to \mathbb{R}^2$ ($a < b$) be $C^4$ affine unit speed with
$k_0 \le \varkappa(s) \le k_1$ on $[a, b]$ and $k_1 \le (\pi/(b - a))^2$. Let $L = (b - a)/2$
and $\mathfrak{m} = \mathfrak{m}(\mathcal{C}, \Lambda)$. If
$\overline{x}_{k_0}(L)\,\overline{y}_{k_0}(L) \le \frac{\mathfrak{m} A_\Lambda}{2}$, then
$\#(\Lambda \cap \mathcal{C}) \le 3$, with equality if and only if $\varkappa \equiv k_0$,
$\overline{x}_{k_0}(L)\,\overline{y}_{k_0}(L) = \frac{\mathfrak{m} A_\Lambda}{2}$, and
$\Lambda \cap \mathcal{C} = \{c(a), c((a + b)/2), c(b)\}$. -/
theorem card_lattice_inter_le_three_of_modelHomotheticArea_le
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ k₁ : ℝ} (hab : a < b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (hk₁_len : k₁ ≤ (Real.pi / (b - a)) ^ 2)
    (Λ : PlaneLattice)
    (harea : modelHomotheticArea k₀ ((b - a) / 2) ≤
      (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2) :
    let L := (b - a) / 2
    let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
    ((c '' Icc a b ∩ Λ.carrier).Finite ∧ (c '' Icc a b ∩ Λ.carrier).ncard ≤ 3) ∧
      ((c '' Icc a b ∩ Λ.carrier).ncard = 3 ↔
        (∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s = k₀) ∧
        modelHomotheticArea k₀ L = (m : ℝ) * Λ.fundamentalArea / 2 ∧
        c '' Icc a b ∩ Λ.carrier = {c a, c ((a + b) / 2), c b}) := by
  let L := (b - a) / 2
  let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
  have hL : 0 < L := by dsimp [L]; linarith
  have hlen : b - a = 2 * L := by dsimp [L]; ring
  have hk₁_2L : k₁ ≤ (Real.pi / (2 * L)) ^ 2 := by rwa [← hlen]
  obtain ⟨hinj, htri_ne⟩ := strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
    hab hL (le_of_eq hlen) hc4 hunit hk₀ hk₁ hk₁_2L
  have hnc_all : ∀ q₁ ∈ c '' Icc a b, q₁ ∈ Λ → ∀ q₂ ∈ c '' Icc a b, q₂ ∈ Λ →
      ∀ q₃ ∈ c '' Icc a b, q₃ ∈ Λ → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
      triangleArea q₁ q₂ q₃ ≠ 0 := by
    rintro _ ⟨u₁, hu₁, rfl⟩ _ _ ⟨u₂, hu₂, rfl⟩ _ _ ⟨u₃, hu₃, rfl⟩ _ hq12 hq13 hq23
    obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hvset⟩ := sort_three_reals
      (fun h ↦ hq12 (congrArg c h)) (fun h ↦ hq13 (congrArg c h)) (fun h ↦ hq23 (congrArg c h))
    have hv_in : ∀ v ∈ ({v₁, v₂, v₃} : Set ℝ), v ∈ Icc a b := by
      intro v hv; rw [hvset] at hv; rcases hv with rfl | rfl | rfl <;> assumption
    have hne_v := htri_ne (hv_in v₁ (by simp)) (hv_in v₂ (by simp)) (hv_in v₃ (by simp)) hv₁₂ hv₂₃
    intro h0; apply hne_v
    have h1 : v₁ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    have h2 : v₂ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    have h3 : v₃ ∈ ({u₁, u₂, u₃} : Set ℝ) := by rw [← hvset]; simp
    simp only [mem_insert_iff, mem_singleton_iff] at h1 h2 h3
    rcases h1 with rfl | rfl | rfl <;> rcases h2 with rfl | rfl | rfl <;>
      rcases h3 with rfl | rfl | rfl <;>
      simp only [triangleArea_def, Affine.planarDetForm_apply, PiLp.sub_apply] at h0 ⊢ <;>
      first | exact h0
            | (rw [div_eq_zero_iff, abs_eq_zero] at h0 ⊢; left;
                have h0' := h0.resolve_right (by norm_num); linear_combination h0')
            | (rw [div_eq_zero_iff, abs_eq_zero] at h0 ⊢; left;
                have h0' := h0.resolve_right (by norm_num); linear_combination -h0')
            | linarith [hv₁₂, hv₂₃]
  -- Shift c from [a, b] to [0, 2L] to invoke Theorem 5.8 (triangleArea_le_modelHomotheticArea_half)
  let cShift : ℝ → EuclideanSpace ℝ (Fin 2) := fun t ↦ c (t + a)
  have hmaps : MapsTo (fun t ↦ t + a) (Icc 0 (2 * L)) (Icc a b) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2, hlen]⟩
  have hmaps_inv : MapsTo (fun s ↦ s + -a) (Icc a b) (Icc 0 (2 * L)) := fun s hs ↦
    ⟨by linarith [hs.1], by linarith [hs.2, hlen]⟩
  have hpre_eq : ((· + a) ⁻¹' Icc a b) = Icc 0 (2 * L) := by
    ext t; simp only [mem_preimage, mem_Icc]; constructor <;> intro h <;>
      exact ⟨by linarith [h.1], by linarith [h.2, hlen]⟩
  have hcShift4 : ContDiffOn ℝ 4 cShift (Icc 0 (2 * L)) :=
    hc4.comp (contDiff_id.add contDiff_const).contDiffOn hmaps
  have huShift : IsAffineUnitSpeedOn cShift (Icc 0 (2 * L)) := by
    rw [isAffineUnitSpeedOn_iff] at hunit ⊢
    refine ⟨hcShift4.of_le (by norm_num), fun t ht ↦ ?_⟩
    have ht_pre : t ∈ (· + a) ⁻¹' Icc a b := by rwa [hpre_eq]
    have h1 : affineWronskianOn cShift (Icc 0 (2 * L)) t =
        affineWronskianOn (fun u ↦ c (u + a)) ((· + a) ⁻¹' Icc a b) t := by
      rw [hpre_eq]
    rw [h1, affineWronskianOn_comp_shift]
    exact hunit.2 (t + a) ht_pre
  have hκShift_eq : ∀ t ∈ Icc 0 (2 * L),
      affineCurvatureOn cShift (Icc 0 (2 * L)) t = affineCurvatureOn c (Icc a b) (t + a) := by
    intro t ht
    have ht_pre : t ∈ (· + a) ⁻¹' Icc a b := by rwa [hpre_eq]
    have hud_ab := uniqueDiffOn_Icc hab
    have hud_pre : UniqueDiffOn ℝ ((· + a) ⁻¹' Icc a b) := by
      rw [hpre_eq]; exact uniqueDiffOn_Icc (by linarith)
    simp only [affineCurvatureOn_apply]
    have h2 : iteratedDerivWithin 2 cShift (Icc 0 (2 * L)) t =
        iteratedDerivWithin 2 c (Icc a b) (t + a) := by
      rw [← hpre_eq]
      exact iteratedDerivWithin_comp_add_right_of_contDiff hc4 hud_ab hud_pre (by norm_num) ht_pre
    have h3 : iteratedDerivWithin 3 cShift (Icc 0 (2 * L)) t =
        iteratedDerivWithin 3 c (Icc a b) (t + a) := by
      rw [← hpre_eq]
      exact iteratedDerivWithin_comp_add_right_of_contDiff hc4 hud_ab hud_pre (by norm_num) ht_pre
    rw [h2, h3]
  have htriple_rigidity : ∀ {s₁ s₂ s₃ : ℝ},
      s₁ ∈ Icc a b → s₂ ∈ Icc a b → s₃ ∈ Icc a b → s₁ < s₂ → s₂ < s₃ →
      c s₁ ∈ Λ → c s₂ ∈ Λ → c s₃ ∈ Λ →
      (∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s = k₀) ∧
      modelHomotheticArea k₀ L = (m : ℝ) * Λ.fundamentalArea / 2 ∧
      s₁ = a ∧ s₂ = (a + b) / 2 ∧ s₃ = b := by
    intro s₁ s₂ s₃ hs₁ hs₂ hs₃ hs₁₂ hs₂₃ hcs₁ hcs₂ hcs₃
    have hm_le := latticeTriangleMultiplicity_spec hnc_all
      (mem_image_of_mem c hs₁) hcs₁ (mem_image_of_mem c hs₂) hcs₂
      (mem_image_of_mem c hs₃) hcs₃
      (fun h ↦ hs₁₂.ne (hinj hs₁ hs₂ h)) (fun h ↦ (hs₁₂.trans hs₂₃).ne (hinj hs₁ hs₃ h))
      (fun h ↦ hs₂₃.ne (hinj hs₂ hs₃ h))
    have htri58 := triangleArea_le_modelHomotheticArea_half (c := cShift) hL hcShift4 huShift
      (fun t ht ↦ by rw [hκShift_eq t ht]; exact hk₀ _ (hmaps ht))
      (fun t ht ↦ by rw [hκShift_eq t ht]; exact hk₁ _ (hmaps ht))
      hk₁_2L (s₁ := s₁ - a) (s₂ := s₂ - a) (s₃ := s₃ - a)
      (hmaps_inv hs₁) (hmaps_inv hs₃) (by linarith) (by linarith)
    have hc_eq1 : cShift (s₁ - a) = c s₁ := by dsimp [cShift]; rw [sub_add_cancel]
    have hc_eq2 : cShift (s₂ - a) = c s₂ := by dsimp [cShift]; rw [sub_add_cancel]
    have hc_eq3 : cShift (s₃ - a) = c s₃ := by dsimp [cShift]; rw [sub_add_cancel]
    rw [hc_eq1, hc_eq2, hc_eq3] at htri58
    have hlow : modelHomotheticArea k₀ L ≤ triangleArea (c s₁) (c s₂) (c s₃) := by
      have h1 : modelHomotheticArea k₀ L ≤ (m : ℝ) * Λ.fundamentalArea / 2 := harea
      have h2 : (m : ℝ) * Λ.fundamentalArea / 2 ≤ triangleArea (c s₁) (c s₂) (c s₃) := by
        linarith [hm_le]
      exact h1.trans h2
    have htri_eq : triangleArea (c s₁) (c s₂) (c s₃) = modelHomotheticArea k₀ L :=
      le_antisymm htri58.1 hlow
    have harea_eq : modelHomotheticArea k₀ L = (m : ℝ) * Λ.fundamentalArea / 2 := by
      have h1 : modelHomotheticArea k₀ L ≤ (m : ℝ) * Λ.fundamentalArea / 2 := harea
      linarith [htri58.1, h1]
    obtain ⟨hκ_s, ht1, ht2, ht3⟩ := htri58.2.1 htri_eq
    refine ⟨fun s hs ↦ ?_, harea_eq, by linarith, by dsimp [L] at ht2; linarith,
      by dsimp [L] at ht3; linarith⟩
    have h1 := hκ_s (s - a) (hmaps_inv hs)
    rw [hκShift_eq (s - a) (hmaps_inv hs), sub_add_cancel] at h1
    exact h1
  have hle3 : (c '' Icc a b ∩ Λ.carrier).Finite ∧ (c '' Icc a b ∩ Λ.carrier).ncard ≤ 3 := by
    by_contra hnot
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, p₄, hp₄, h12, h13, h14, h23, h24, h34⟩ :=
      exists_four_of_not_finite_ncard_le_three hnot
    have hsub3 : ∀ {q₁ q₂ q₃ : EuclideanSpace ℝ (Fin 2)},
        q₁ ∈ c '' Icc a b ∩ Λ.carrier → q₂ ∈ c '' Icc a b ∩ Λ.carrier →
        q₃ ∈ c '' Icc a b ∩ Λ.carrier → q₁ ≠ q₂ → q₁ ≠ q₃ → q₂ ≠ q₃ →
        q₁ ∈ ({c a, c ((a + b) / 2), c b} : Set _) := by
      rintro _ _ _ ⟨⟨u₁, hu₁, rfl⟩, hq₁Λ⟩ ⟨⟨u₂, hu₂, rfl⟩, hq₂Λ⟩ ⟨⟨u₃, hu₃, rfl⟩, hq₃Λ⟩
        hq12 hq13 hq23
      obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hvset⟩ := sort_three_reals
        (fun h ↦ hq12 (congrArg c h)) (fun h ↦ hq13 (congrArg c h)) (fun h ↦ hq23 (congrArg c h))
      have hv_in : ∀ v ∈ ({v₁, v₂, v₃} : Set ℝ), v ∈ Icc a b ∧ c v ∈ Λ := by
        intro v hv; rw [hvset] at hv; rcases hv with rfl | rfl | rfl
        · exact ⟨hu₁, hq₁Λ⟩
        · exact ⟨hu₂, hq₂Λ⟩
        · exact ⟨hu₃, hq₃Λ⟩
      obtain ⟨_, _, hv1_eq, hv2_eq, hv3_eq⟩ := htriple_rigidity
        (hv_in v₁ (by simp)).1 (hv_in v₂ (by simp)).1 (hv_in v₃ (by simp)).1 hv₁₂ hv₂₃
        (hv_in v₁ (by simp)).2 (hv_in v₂ (by simp)).2 (hv_in v₃ (by simp)).2
      have hu1_mem : u₁ ∈ ({v₁, v₂, v₃} : Set ℝ) := by rw [hvset]; simp
      simp only [mem_insert_iff, mem_singleton_iff] at hu1_mem ⊢
      rcases hu1_mem with rfl | rfl | rfl
      · left; exact congrArg c hv1_eq
      · right; left; exact congrArg c hv2_eq
      · right; right; exact congrArg c hv3_eq
    have hp1_in := hsub3 hp₁ hp₂ hp₃ h12 h13 h23
    have hp2_in := hsub3 hp₂ hp₁ hp₃ h12.symm h23 h13
    have hp3_in := hsub3 hp₃ hp₁ hp₂ h13.symm h23.symm h12
    have hp4_in := hsub3 hp₄ hp₁ hp₂ h14.symm h24.symm h12
    have hfin4 : ({p₁, p₂, p₃, p₄} : Set _).Finite := by simp
    have hfin3 : ({c a, c ((a + b) / 2), c b} : Set _).Finite := by simp
    have hsub43 : ({p₁, p₂, p₃, p₄} : Set _) ⊆ {c a, c ((a + b) / 2), c b} := by
      intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl | rfl <;> assumption
    have hcard4 : ({p₁, p₂, p₃, p₄} : Set _).ncard = 4 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12, h13, h14]),
        Set.ncard_insert_of_notMem (by simp [h23, h24]),
        Set.ncard_pair h34]
    have hcard3 : ({c a, c ((a + b) / 2), c b} : Set _).ncard ≤ 3 :=
      (Set.ncard_insert_le _ _).trans (Nat.succ_le_succ ((Set.ncard_insert_le _ _).trans
        (Nat.succ_le_succ (Set.ncard_singleton _).le)))
    have := Set.ncard_le_ncard hsub43 hfin3
    omega
  refine ⟨hle3, ⟨fun hcard3 ↦ ?_, ?_⟩⟩
  · have hnot2 : ¬ ((c '' Icc a b ∩ Λ.carrier).Finite ∧ (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2) :=
      fun ⟨_, hle2⟩ ↦ by omega
    obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
      exists_three_of_not_finite_ncard_le_two hnot2
    obtain ⟨⟨u₁, hu₁, rfl⟩, hp₁Λ⟩ := hp₁
    obtain ⟨⟨u₂, hu₂, rfl⟩, hp₂Λ⟩ := hp₂
    obtain ⟨⟨u₃, hu₃, rfl⟩, hp₃Λ⟩ := hp₃
    obtain ⟨v₁, v₂, v₃, hv₁₂, hv₂₃, hvset⟩ := sort_three_reals
      (fun h ↦ h12 (congrArg c h)) (fun h ↦ h13 (congrArg c h)) (fun h ↦ h23 (congrArg c h))
    have hv_in : ∀ v ∈ ({v₁, v₂, v₃} : Set ℝ), v ∈ Icc a b ∧ c v ∈ Λ := by
      intro v hv; rw [hvset] at hv; rcases hv with rfl | rfl | rfl
      · exact ⟨hu₁, hp₁Λ⟩
      · exact ⟨hu₂, hp₂Λ⟩
      · exact ⟨hu₃, hp₃Λ⟩
    obtain ⟨hκ_eq, harea_eq, hv1_eq, hv2_eq, hv3_eq⟩ := htriple_rigidity
      (hv_in v₁ (by simp)).1 (hv_in v₂ (by simp)).1 (hv_in v₃ (by simp)).1 hv₁₂ hv₂₃
      (hv_in v₁ (by simp)).2 (hv_in v₂ (by simp)).2 (hv_in v₃ (by simp)).2
    have hsub3 : ({c a, c ((a + b) / 2), c b} : Set _) ⊆ c '' Icc a b ∩ Λ.carrier := by
      intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
      rcases hq with rfl | rfl | rfl
      · have hm : c v₁ ∈ c '' Icc a b ∩ Λ.carrier :=
          ⟨mem_image_of_mem c (hv_in v₁ (by simp)).1, (hv_in v₁ (by simp)).2⟩
        rwa [hv1_eq] at hm
      · have hm : c v₂ ∈ c '' Icc a b ∩ Λ.carrier :=
          ⟨mem_image_of_mem c (hv_in v₂ (by simp)).1, (hv_in v₂ (by simp)).2⟩
        rwa [hv2_eq] at hm
      · have hm : c v₃ ∈ c '' Icc a b ∩ Λ.carrier :=
          ⟨mem_image_of_mem c (hv_in v₃ (by simp)).1, (hv_in v₃ (by simp)).2⟩
        rwa [hv3_eq] at hm
    have hca_ne1 : c a ≠ c ((a + b) / 2) := fun h ↦
      (by linarith : a ≠ (a + b) / 2) (hinj (left_mem_Icc.2 hab.le) ⟨by linarith, by linarith⟩ h)
    have hca_ne2 : c a ≠ c b := fun h ↦
      hab.ne (hinj (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) h)
    have hcm_ne : c ((a + b) / 2) ≠ c b := fun h ↦
      (by linarith : (a + b) / 2 ≠ b) (hinj ⟨by linarith, by linarith⟩ (right_mem_Icc.2 hab.le) h)
    have hcard_rhs : ({c a, c ((a + b) / 2), c b} : Set _).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [hca_ne1, hca_ne2]), Set.ncard_pair hcm_ne]
    exact ⟨hκ_eq, harea_eq, (set_eq_of_subset_of_finite_ncard_eq hsub3 hle3.1
      (hcard_rhs.trans hcard3.symm)).symm⟩
  · rintro ⟨_, _, hset_eq⟩
    rw [hset_eq]
    have hca_ne1 : c a ≠ c ((a + b) / 2) := fun h ↦
      (by linarith : a ≠ (a + b) / 2) (hinj (left_mem_Icc.2 hab.le) ⟨by linarith, by linarith⟩ h)
    have hca_ne2 : c a ≠ c b := fun h ↦
      hab.ne (hinj (left_mem_Icc.2 hab.le) (right_mem_Icc.2 hab.le) h)
    have hcm_ne : c ((a + b) / 2) ≠ c b := fun h ↦
      (by linarith : (a + b) / 2 ≠ b) (hinj ⟨by linarith, by linarith⟩ (right_mem_Icc.2 hab.le) h)
    rw [Set.ncard_insert_of_notMem (by simp [hca_ne1, hca_ne2]), Set.ncard_pair hcm_ne]

/-- Totalized inverse homothetic conic area $G_k^{\mathrm{tot}}(w)$: agrees with
$G_k(w) = H_k^{-1}(w)$ whenever $w \in J_k$, and takes the right-endpoint value
$\pi / (2\sqrt{k}) \in I_k$ when $w \notin J_k$ (in particular when $k > 0$ and
$w > k^{-3/2}$; see `README.md#formalization-notes` #7). -/
@[expose] noncomputable def totalInvModelHomotheticArea (k w : ℝ) : ℝ := by
  classical
  exact if hw : w ∈ modelHomotheticIntervalJ k then
    (invModelHomotheticArea k ⟨w, hw⟩ : ℝ)
  else
    Real.pi / (2 * Real.sqrt k)

/-- Explicit length scale $L_{k_0} > 0$ for **Introduction Theorem B** (`affine_lattice.tex`,
lines 288–299): equals $G_{k_0}(1/2)$ when $1/2 \in J_{k_0}$ (i.e., $k_0 \le 2^{2/3}$), and
$\pi / (2\sqrt{k_0})$ when $k_0 > 2^{2/3}$. -/
@[expose] noncomputable def introThmBLength (k₀ : ℝ) : ℝ :=
  totalInvModelHomotheticArea k₀ ((1 : ℝ) / 2)

theorem totalInvModelHomotheticArea_of_mem {k w : ℝ} (hw : w ∈ modelHomotheticIntervalJ k) :
    totalInvModelHomotheticArea k w = (invModelHomotheticArea k ⟨w, hw⟩ : ℝ) := by
  dsimp only [totalInvModelHomotheticArea]
  exact dite_eq_left hw

theorem totalInvModelHomotheticArea_of_notMem {k w : ℝ} (hw : w ∉ modelHomotheticIntervalJ k) :
    totalInvModelHomotheticArea k w = Real.pi / (2 * Real.sqrt k) := by
  dsimp only [totalInvModelHomotheticArea]
  exact dite_eq_right hw

theorem notMem_modelHomotheticIntervalJ_of_nonneg {k w : ℝ} (hw0 : 0 ≤ w)
    (hw : w ∉ modelHomotheticIntervalJ k) :
    0 < k ∧ k ^ (-(3 / 2 : ℝ)) < w := by
  rw [modelHomotheticIntervalJ_def] at hw
  split_ifs at hw with hk
  · exact False.elim (hw hw0)
  · rw [mem_Icc] at hw
    push Not at hw
    exact ⟨not_le.1 hk, hw hw0⟩

theorem totalInvModelHomotheticArea_spec {k w : ℝ} (hw_pos : 0 < w) :
    0 < totalInvModelHomotheticArea k w ∧
      totalInvModelHomotheticArea k w ∈ modelHomotheticIntervalI k ∧
      modelHomotheticArea k (totalInvModelHomotheticArea k w) ≤ w := by
  by_cases hw : w ∈ modelHomotheticIntervalJ k
  · rw [totalInvModelHomotheticArea_of_mem hw]
    let L : ℝ := invModelHomotheticArea k ⟨w, hw⟩
    have hL_in : L ∈ modelHomotheticIntervalI k :=
      (invModelHomotheticArea k ⟨w, hw⟩).2
    have hHL : modelHomotheticArea k L = w :=
      homeomorph_modelHomotheticArea_symm_apply k ⟨w, hw⟩
    have hL_pos : 0 < L := by
      refine lt_of_le_of_ne (modelHomotheticIntervalI_nonneg hL_in) fun h0 ↦ ?_
      have : modelHomotheticArea k L = 0 := by rw [← h0, modelHomotheticArea_zero_arg]
      linarith [hHL]
    exact ⟨hL_pos, hL_in, hHL.le⟩
  · rw [totalInvModelHomotheticArea_of_notMem hw]
    obtain ⟨hk_pos, hk_lt⟩ := notMem_modelHomotheticIntervalJ_of_nonneg hw_pos.le hw
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk_pos
    have hL_pos : 0 < Real.pi / (2 * Real.sqrt k) := by positivity
    have hL_in : Real.pi / (2 * Real.sqrt k) ∈ modelHomotheticIntervalI k := by
      rw [modelHomotheticIntervalI_def, ite_eq_right (not_le.2 hk_pos)]
      exact ⟨hL_pos.le, le_rfl⟩
    have hHL : modelHomotheticArea k (Real.pi / (2 * Real.sqrt k)) ≤ w := by
      rw [modelHomotheticArea_right_end hk_pos]
      exact hk_lt.le
    exact ⟨hL_pos, hL_in, hHL⟩

theorem le_sq_pi_div_two_mul_totalInvModelHomotheticArea {k w : ℝ} (hw_pos : 0 < w) :
    k ≤ (Real.pi / (2 * totalInvModelHomotheticArea k w)) ^ 2 := by
  obtain ⟨hL_pos, hL_in, _⟩ := totalInvModelHomotheticArea_spec (k := k) hw_pos
  rcases le_or_gt k 0 with hk | hk
  · exact hk.trans (sq_nonneg _)
  · rw [modelHomotheticIntervalI_def, ite_eq_right (not_le.2 hk)] at hL_in
    have hsqrt_pos : 0 < Real.sqrt k := Real.sqrt_pos.2 hk
    have hmul : totalInvModelHomotheticArea k w * (2 * Real.sqrt k) ≤ Real.pi :=
      (le_div_iff₀ (by positivity)).1 hL_in.2
    have hle_div : Real.sqrt k ≤ Real.pi / (2 * totalInvModelHomotheticArea k w) :=
      (le_div_iff₀ (by positivity)).2 (by linarith)
    calc k = Real.sqrt k ^ 2 := (Real.sq_sqrt hk.le).symm
      _ ≤ (Real.pi / (2 * totalInvModelHomotheticArea k w)) ^ 2 :=
          pow_le_pow_left₀ (Real.sqrt_nonneg k) hle_div 2

theorem introThmBLength_def (k₀ : ℝ) :
    introThmBLength k₀ = totalInvModelHomotheticArea k₀ ((1 : ℝ) / 2) := rfl

theorem introThmBLength_of_mem {k₀ : ℝ} (hw₀ : ((1 : ℝ) / 2) ∈ modelHomotheticIntervalJ k₀) :
    introThmBLength k₀ = (invModelHomotheticArea k₀ ⟨(1 : ℝ) / 2, hw₀⟩ : ℝ) :=
  totalInvModelHomotheticArea_of_mem hw₀

theorem half_mem_modelHomotheticIntervalJ_iff {k₀ : ℝ} :
    ((1 : ℝ) / 2) ∈ modelHomotheticIntervalJ k₀ ↔ k₀ ≤ (2 : ℝ) ^ ((2 : ℝ) / 3) := by
  rcases le_or_gt k₀ 0 with hk | hk
  · rw [modelHomotheticIntervalJ_def, ite_eq_left hk, mem_Ici]
    exact ⟨fun _ ↦ hk.trans (by positivity), fun _ ↦ by norm_num⟩
  · rw [modelHomotheticIntervalJ_def, ite_eq_right (not_le.2 hk), mem_Icc]
    constructor
    · rintro ⟨_, hle⟩
      rw [Real.rpow_neg hk.le, one_div] at hle
      have hk32 : k₀ ^ ((3 / 2 : ℝ)) ≤ 2 :=
        (inv_le_inv₀ zero_lt_two (Real.rpow_pos_of_pos hk _)).1 hle
      have hrp := Real.rpow_le_rpow (Real.rpow_nonneg hk.le _) hk32
        (by norm_num : (0 : ℝ) ≤ 2 / 3)
      rw [← Real.rpow_mul hk.le, show (3 / 2 : ℝ) * (2 / 3) = 1 by norm_num,
        Real.rpow_one] at hrp
      exact hrp
    · intro hle
      refine ⟨by norm_num, ?_⟩
      rw [Real.rpow_neg hk.le, one_div]
      refine (inv_le_inv₀ zero_lt_two (Real.rpow_pos_of_pos hk _)).2 ?_
      have hrp := Real.rpow_le_rpow hk.le hle (by norm_num : (0 : ℝ) ≤ 3 / 2)
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        show ((2 : ℝ) / 3) * (3 / 2) = 1 by norm_num, Real.rpow_one] at hrp
      exact hrp

theorem introThmBLength_of_gt {k₀ : ℝ} (hk₀ : (2 : ℝ) ^ ((2 : ℝ) / 3) < k₀) :
    introThmBLength k₀ = Real.pi / (2 * Real.sqrt k₀) :=
  totalInvModelHomotheticArea_of_notMem fun hw ↦
    hk₀.not_ge (half_mem_modelHomotheticIntervalJ_iff.1 hw)

@[simp] theorem introThmBLength_zero : introThmBLength 0 = 1 := by
  have hw0 : ((1 : ℝ) / 2) ∈ modelHomotheticIntervalJ 0 := by
    rw [modelHomotheticIntervalJ_def, ite_eq_left le_rfl, mem_Ici]
    norm_num
  rw [introThmBLength_of_mem hw0, invModelHomotheticArea_zero_coeff hw0]
  norm_num

theorem introThmBLength_pos (k₀ : ℝ) : 0 < introThmBLength k₀ :=
  (totalInvModelHomotheticArea_spec (by norm_num : (0 : ℝ) < 1 / 2)).1

theorem le_sq_pi_div_two_mul_introThmBLength (k₀ : ℝ) :
    k₀ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2 :=
  le_sq_pi_div_two_mul_totalInvModelHomotheticArea (by norm_num : (0 : ℝ) < 1 / 2)

private lemma card_lattice_inter_le_two_mul_floor_add_two_of_modelHomotheticArea_le
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ k₁ L : ℝ} (hab : a ≤ b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (Λ : PlaneLattice)
    (hL_pos : 0 < L)
    (hL_in : L ∈ modelHomotheticIntervalI k₀)
    (hHL_le : modelHomotheticArea k₀ L ≤
      (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2)
    (hk₁_len : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * L)) ^ 2) :
    (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * ⌊(b - a) / (2 * L)⌋₊ + 2 := by
  let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
  have hk₁_ub : ∀ {ℓ : ℝ}, 0 < ℓ → ℓ ≤ L → k₁ ≤ (Real.pi / (2 * ℓ)) ^ 2 := by
    intro ℓ hℓ hℓL
    rcases hk₁_len with hk1_le0 | hk1_le
    · exact hk1_le0.trans (sq_nonneg _)
    · refine hk1_le.trans (pow_le_pow_left₀ (by positivity) ?_ 2)
      exact div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) (by linarith)
  have hshort_le_two : ∀ {u v : ℝ}, a ≤ u → u ≤ v → v ≤ b → v - u < 2 * L →
      (c '' Icc u v ∩ Λ.carrier).Finite ∧ (c '' Icc u v ∩ Λ.carrier).ncard ≤ 2 := by
    intro u v hau huv hvb hvu
    rcases eq_or_lt_of_le huv with rfl | huv_lt
    · have hsub1 : c '' Icc u u ∩ Λ.carrier ⊆ {c u} := by simp
      exact ⟨(Set.finite_singleton _).subset hsub1,
        (Set.ncard_le_ncard hsub1 (Set.finite_singleton _)).trans
          ((Set.ncard_singleton _).le.trans (by decide))⟩
    · by_cases hnot : ¬ ((c '' Icc u v ∩ Λ.carrier).Finite ∧ (c '' Icc u v ∩ Λ.carrier).ncard ≤ 2)
      · exfalso
        let ℓ := (v - u) / 2
        have hℓ_pos : 0 < ℓ := by dsimp [ℓ]; linarith
        have hℓ_lt : ℓ < L := by dsimp [ℓ]; linarith
        have hsub_uv : Icc u v ⊆ Icc a b := Icc_subset_Icc hau hvb
        have hab_lt : a < b := hau.trans_lt (huv_lt.trans_le hvb)
        have hu_uv := isAffineUnitSpeedOn_mono_Icc hab_lt huv_lt hsub_uv hunit
        have hc4_uv := hc4.mono hsub_uv
        have hk₀_uv : ∀ s ∈ Icc u v, k₀ ≤ affineCurvatureOn c (Icc u v) s := fun s hs ↦ by
          rw [affineCurvatureOn_mono_Icc hab_lt huv_lt hsub_uv hc4 hs]; exact hk₀ s (hsub_uv hs)
        have hk₁_uv : ∀ s ∈ Icc u v, affineCurvatureOn c (Icc u v) s ≤ k₁ := fun s hs ↦ by
          rw [affineCurvatureOn_mono_Icc hab_lt huv_lt hsub_uv hc4 hs]; exact hk₁ s (hsub_uv hs)
        have hk₁_ℓ : k₁ ≤ (Real.pi / (v - u)) ^ 2 := by
          have : v - u = 2 * ℓ := by dsimp [ℓ]; ring
          rw [this]; exact hk₁_ub hℓ_pos hℓ_lt.le
        obtain ⟨hinj_uv, _⟩ := strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
          huv_lt hℓ_pos (by dsimp [ℓ]; linarith) hc4_uv hu_uv hk₀_uv hk₁_uv
          (hk₁_ub hℓ_pos hℓ_lt.le)
        obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hs₁₂, hs₂₃, hcs₁, hcs₂, hcs₃⟩ :=
          exists_ordered_three_of_not_finite_ncard_le_two hnot
        have hm_le_sub := latticeTriangleMultiplicity_sub_Icc_le
          hsub_uv hinj_uv Λ hs₁ hs₂ hs₃ hs₁₂ hs₂₃ hcs₁ hcs₂ hcs₃
        have hℓ_in : ℓ ∈ modelHomotheticIntervalI k₀ := by
          have hL_in' := hL_in
          rw [modelHomotheticIntervalI_def] at hL_in' ⊢
          split_ifs at hL_in' ⊢
          · exact hℓ_pos.le
          · exact ⟨hℓ_pos.le, hℓ_lt.le.trans hL_in'.2⟩
        have hH_lt : modelHomotheticArea k₀ ℓ <
            (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) * Λ.fundamentalArea / 2 := by
          have hst : modelHomotheticArea k₀ ℓ < modelHomotheticArea k₀ L :=
            (strictMonoOn_modelHomotheticArea k₀) hℓ_in hL_in hℓ_lt
          have hm_cast : (m : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) := by
            exact_mod_cast hm_le_sub
          have hHL_le' : modelHomotheticArea k₀ L ≤ (m : ℝ) * Λ.fundamentalArea / 2 := hHL_le
          nlinarith [Λ.fundamentalArea_pos]
        have h3 := card_lattice_inter_le_three_of_modelHomotheticArea_le huv_lt hu_uv hc4_uv
          hk₀_uv hk₁_uv hk₁_ℓ Λ hH_lt.le
        have hcard3 : (c '' Icc u v ∩ Λ.carrier).ncard = 3 := by
          have h3_le := h3.1.2
          have : ¬ ((c '' Icc u v ∩ Λ.carrier).ncard ≤ 2) := fun hle2 ↦ hnot ⟨h3.1.1, hle2⟩
          omega
        obtain ⟨_, hH_eq, _⟩ := h3.2.1 hcard3
        linarith
      · push Not at hnot; exact hnot
  let M := ⌊(b - a) / (2 * L)⌋₊
  have hM_le : 2 * (M : ℝ) * L ≤ b - a := by
    have hfl : (M : ℝ) ≤ (b - a) / (2 * L) :=
      Nat.floor_le (div_nonneg (sub_nonneg.2 hab) (mul_pos zero_lt_two hL_pos).le)
    have := (le_div_iff₀ (mul_pos zero_lt_two hL_pos)).1 hfl
    linarith
  have hM_gt : b - a < 2 * ((M : ℝ) + 1) * L := by
    have hlt := Nat.lt_floor_add_one ((b - a) / (2 * L))
    have := (div_lt_iff₀ (mul_pos zero_lt_two hL_pos)).1 hlt
    linarith
  let arcStar : Fin M → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ c '' Icc (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L) ∩ Λ.carrier
  let arcHalf : Fin M → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ c '' Ico (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L) ∩ Λ.carrier
  have harcHalf_le : ∀ j : Fin M, (arcHalf j).Finite ∧ (arcHalf j).ncard ≤ 2 := by
    intro j
    let u := a + 2 * (j : ℝ) * L
    let v := a + 2 * ((j : ℝ) + 1) * L
    have huv : u < v := by dsimp [u, v]; linarith
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val
    have hj1_le : ((j : ℝ) + 1) ≤ (M : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hsub_uv : Icc u v ⊆ Icc a b := by
      intro s hs
      refine ⟨by dsimp [u] at hs; nlinarith [hs.1], ?_⟩
      dsimp [v] at hs
      have : 2 * ((j : ℝ) + 1) * L ≤ 2 * (M : ℝ) * L := by nlinarith
      linarith [hs.2]
    have hab_lt : a < b :=
      (by dsimp [u]; nlinarith : a ≤ u).trans_lt (huv.trans_le (hsub_uv (right_mem_Icc.2 huv.le)).2)
    have hu_uv := isAffineUnitSpeedOn_mono_Icc hab_lt huv hsub_uv hunit
    have hc4_uv := hc4.mono hsub_uv
    have hk₀_uv : ∀ s ∈ Icc u v, k₀ ≤ affineCurvatureOn c (Icc u v) s := fun s hs ↦ by
      rw [affineCurvatureOn_mono_Icc hab_lt huv hsub_uv hc4 hs]; exact hk₀ s (hsub_uv hs)
    have hk₁_uv : ∀ s ∈ Icc u v, affineCurvatureOn c (Icc u v) s ≤ k₁ := fun s hs ↦ by
      rw [affineCurvatureOn_mono_Icc hab_lt huv hsub_uv hc4 hs]; exact hk₁ s (hsub_uv hs)
    have hvu_eq : v - u = 2 * L := by dsimp [u, v]; ring
    have hk₁_uv_len : k₁ ≤ (Real.pi / (v - u)) ^ 2 := by rw [hvu_eq]; exact hk₁_ub hL_pos le_rfl
    obtain ⟨hinj_uv, _⟩ := strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
      huv hL_pos (le_of_eq hvu_eq) hc4_uv hu_uv hk₀_uv hk₁_uv
      (by rw [← hvu_eq]; exact hk₁_uv_len)
    by_cases hnot : ¬ ((arcStar j).Finite ∧ (arcStar j).ncard ≤ 2)
    · obtain ⟨p₁, hp₁, p₂, hp₂, p₃, hp₃, h12, h13, h23⟩ :=
        exists_three_of_not_finite_ncard_le_two hnot
      obtain ⟨⟨t₁, ht₁, rfl⟩, hp₁Λ⟩ := hp₁
      obtain ⟨⟨t₂, ht₂, rfl⟩, hp₂Λ⟩ := hp₂
      obtain ⟨⟨t₃, ht₃, rfl⟩, hp₃Λ⟩ := hp₃
      obtain ⟨s₁, s₂, s₃, hs₁₂, hs₂₃, hset⟩ := sort_three_reals
        (fun h0 ↦ h12 (congrArg c h0)) (fun h0 ↦ h13 (congrArg c h0)) (fun h0 ↦ h23 (congrArg c h0))
      have hs_mem : ∀ s ∈ ({s₁, s₂, s₃} : Set ℝ), s ∈ Icc u v ∧ c s ∈ Λ := by
        intro s hs; rw [hset] at hs; rcases hs with rfl | rfl | rfl
        · exact ⟨ht₁, hp₁Λ⟩
        · exact ⟨ht₂, hp₂Λ⟩
        · exact ⟨ht₃, hp₃Λ⟩
      have hm_le_sub := latticeTriangleMultiplicity_le_of_subset
        (image_mono hsub_uv) Λ
        (mem_image_of_mem c (hs_mem s₁ (by simp)).1) (hs_mem s₁ (by simp)).2
        (mem_image_of_mem c (hs_mem s₂ (by simp)).1) (hs_mem s₂ (by simp)).2
        (mem_image_of_mem c (hs_mem s₃ (by simp)).1) (hs_mem s₃ (by simp)).2
        (fun h0 ↦ hs₁₂.ne (hinj_uv (hs_mem s₁ (by simp)).1 (hs_mem s₂ (by simp)).1 h0))
        (fun h0 ↦ (hs₁₂.trans hs₂₃).ne
          (hinj_uv (hs_mem s₁ (by simp)).1 (hs_mem s₃ (by simp)).1 h0))
        (fun h0 ↦ hs₂₃.ne (hinj_uv (hs_mem s₂ (by simp)).1 (hs_mem s₃ (by simp)).1 h0))
      have hH_le : modelHomotheticArea k₀ ((v - u) / 2) ≤
          (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) * Λ.fundamentalArea / 2 := by
        have hhalf : (v - u) / 2 = L := by linarith
        rw [hhalf]
        have hm_cast : (m : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) := by
          exact_mod_cast hm_le_sub
        have hHL_le' : modelHomotheticArea k₀ L ≤ (m : ℝ) * Λ.fundamentalArea / 2 := hHL_le
        nlinarith [Λ.fundamentalArea_pos]
      have h3 := card_lattice_inter_le_three_of_modelHomotheticArea_le huv hu_uv hc4_uv
        hk₀_uv hk₁_uv hk₁_uv_len Λ hH_le
      have hcard3 : (arcStar j).ncard = 3 := by
        have h3_le : (arcStar j).ncard ≤ 3 := h3.1.2
        have : ¬ ((arcStar j).ncard ≤ 2) := fun hle2 ↦ hnot ⟨h3.1.1, hle2⟩
        omega
      obtain ⟨_, _, hset_eq⟩ := h3.2.1 hcard3
      have hcv_mem : c v ∈ arcStar j := by
        dsimp [arcStar]; rw [hset_eq]; simp
      have hhalf_sub : arcHalf j ⊆ arcStar j \ {c v} := by
        rintro p ⟨⟨s, hs, rfl⟩, hpΛ⟩
        refine ⟨⟨⟨s, Ico_subset_Icc_self hs, rfl⟩, hpΛ⟩, ?_⟩
        rw [mem_singleton_iff]
        intro heq
        exact hs.2.ne (hinj_uv (Ico_subset_Icc_self hs) (right_mem_Icc.2 huv.le) heq)
      obtain ⟨hfin_diff, hcard_diff⟩ := ncard_le_two_of_union_singleton_eq hcv_mem h3.1.1 h3.1.2
      exact ⟨hfin_diff.subset hhalf_sub, (Set.ncard_le_ncard hhalf_sub hfin_diff).trans hcard_diff⟩
    · push Not at hnot
      have hhalf_sub : arcHalf j ⊆ arcStar j := fun p ⟨⟨s, hs, hsp⟩, hpΛ⟩ ↦
        ⟨⟨s, Ico_subset_Icc_self hs, hsp⟩, hpΛ⟩
      exact ⟨hnot.1.subset hhalf_sub, (Set.ncard_le_ncard hhalf_sub hnot.1).trans hnot.2⟩
  let tail := c '' Icc (a + 2 * (M : ℝ) * L) b ∩ Λ.carrier
  have htail : tail.Finite ∧ tail.ncard ≤ 2 :=
    hshort_le_two (by have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith)
      (by linarith) (by have : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M; nlinarith)
      (by linarith)
  have hunion_sub : c '' Icc a b ∩ Λ.carrier ⊆ (⋃ j : Fin M, arcHalf j) ∪ tail := by
    rintro p ⟨⟨s, hs, rfl⟩, hpΛ⟩
    rcases lt_or_ge s (a + 2 * (M : ℝ) * L) with hlt | hge
    · left
      rw [mem_iUnion]
      let k := ⌊(s - a) / (2 * L)⌋₊
      have hk_lt : k < M := by
        rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 hs.1) (mul_pos zero_lt_two hL_pos).le),
          div_lt_iff₀ (mul_pos zero_lt_two hL_pos)]
        linarith
      refine ⟨⟨k, hk_lt⟩, ⟨⟨s, ⟨?_, ?_⟩, rfl⟩, hpΛ⟩⟩
      · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 hs.1) (mul_pos zero_lt_two hL_pos).le)
        have := (le_div_iff₀ (mul_pos zero_lt_two hL_pos)).1 hfl
        dsimp [k]; linarith
      · have hlt1 := Nat.lt_floor_add_one ((s - a) / (2 * L))
        have := (div_lt_iff₀ (mul_pos zero_lt_two hL_pos)).1 hlt1
        dsimp [k]; linarith
    · right
      exact ⟨⟨s, ⟨hge, hs.2⟩, rfl⟩, hpΛ⟩
  obtain ⟨hfinU, hcardU⟩ := finite_ncard_biUnion_fin_le arcHalf 2 harcHalf_le
  refine ⟨(hfinU.union htail.1).subset hunion_sub, ?_⟩
  calc (c '' Icc a b ∩ Λ.carrier).ncard
      ≤ ((⋃ j : Fin M, arcHalf j) ∪ tail).ncard :=
        Set.ncard_le_ncard hunion_sub (hfinU.union htail.1)
    _ ≤ (⋃ j : Fin M, arcHalf j).ncard + tail.ncard := Set.ncard_union_le _ _
    _ ≤ M * 2 + 2 := Nat.add_le_add hcardU htail.2
    _ = 2 * M + 2 := by ring

/-- **Theorem 6.10 (`\label{thm:sharp_lat}`, lines 1639–1670):**
Let $c : [a, b] \to \mathbb{R}^2$ ($a \le b$) be $C^4$ affine unit speed with
$k_0 \le \varkappa(s) \le k_1$ on $[a, b]$. Let $\Lambda$ be a planar lattice and
$\mathfrak{m} = \mathfrak{m}(\mathcal{C}, \Lambda)$. When $\mathfrak{m} A_\Lambda / 2 \in J_{k_0}$
(automatic for $k_0 \le 0$, and equivalent to $k_0 \le (\mathfrak{m} A_\Lambda / 2)^{-2/3}$ for
$k_0 > 0$; see `README.md#formalization-notes` #7 and
`card_lattice_inter_le_two_mul_floor_add_two_total` for the
$k_0 > (\mathfrak{m} A_\Lambda / 2)^{-2/3}$ regime), set
$L = G_{k_0}(\mathfrak{m} A_\Lambda / 2)$ and $m = \lfloor (b - a) / (2L) \rfloor$. If
$k_1 \le (\pi/(2L))^2$ (automatic when $k_1 \le 0$), then
$$\#(\Lambda \cap c([a, b])) \le 2m + 2.$$ -/
theorem card_lattice_inter_le_two_mul_floor_add_two
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ k₁ : ℝ} (hab : a ≤ b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (Λ : PlaneLattice)
    (hw : ((latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2) ∈
      modelHomotheticIntervalJ k₀)
    (hk₁_len : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * (invModelHomotheticArea k₀
        ⟨(latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) *
          Λ.fundamentalArea / 2, hw⟩ : ℝ))) ^ 2) :
    let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
    let L : ℝ := invModelHomotheticArea k₀ ⟨(m : ℝ) * Λ.fundamentalArea / 2, hw⟩
    (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * ⌊(b - a) / (2 * L)⌋₊ + 2 := by
  let w := (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2
  have hm_ge : (1 : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) := by
    exact_mod_cast one_le_latticeTriangleMultiplicity _ _
  have hw_pos : 0 < w := by dsimp [w]; nlinarith [Λ.fundamentalArea_pos]
  obtain ⟨hL_pos, hL_in, hHL_le⟩ := totalInvModelHomotheticArea_spec (k := k₀) hw_pos
  rw [totalInvModelHomotheticArea_of_mem hw] at hL_pos hL_in hHL_le
  exact card_lattice_inter_le_two_mul_floor_add_two_of_modelHomotheticArea_le
    hab hunit hc4 hk₀ hk₁ Λ hL_pos hL_in hHL_le hk₁_len

/-- **Theorem 6.10 totalized across all $k_0 \in \mathbb{R}$ (`\label{thm:sharp_lat}`,
lines 1639–1670; `README.md#formalization-notes` #7):**
With $L = G_{k_0}^{\mathrm{tot}}(\mathfrak{m} A_\Lambda / 2)$ (equal to
$G_{k_0}(\mathfrak{m} A_\Lambda / 2)$ when $\mathfrak{m} A_\Lambda / 2 \in J_{k_0}$ and to
$\pi / (2\sqrt{k_0})$ when $k_0 > (\mathfrak{m} A_\Lambda / 2)^{-2/3}$), the upper bound
$\#(\Lambda \cap c([a, b])) \le 2\lfloor (b - a) / (2L) \rfloor + 2$ holds unconditionally for all
$k_0 \le k_1$ with $k_1 \le (\pi/(2L))^2$. -/
theorem card_lattice_inter_le_two_mul_floor_add_two_total
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ k₁ : ℝ} (hab : a ≤ b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (Λ : PlaneLattice)
    (hk₁_len : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi / (2 * totalInvModelHomotheticArea k₀
        ((latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2))) ^ 2) :
    let m := latticeTriangleMultiplicity (c '' Icc a b) Λ
    let L : ℝ := totalInvModelHomotheticArea k₀ ((m : ℝ) * Λ.fundamentalArea / 2)
    (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * ⌊(b - a) / (2 * L)⌋₊ + 2 := by
  let w := (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2
  have hm_ge : (1 : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) := by
    exact_mod_cast one_le_latticeTriangleMultiplicity _ _
  have hw_pos : 0 < w := by dsimp [w]; nlinarith [Λ.fundamentalArea_pos]
  obtain ⟨hL_pos, hL_in, hHL_le⟩ := totalInvModelHomotheticArea_spec (k := k₀) hw_pos
  exact card_lattice_inter_le_two_mul_floor_add_two_of_modelHomotheticArea_le
    hab hunit hc4 hk₀ hk₁ Λ hL_pos hL_in hHL_le hk₁_len

/-- **Introduction Theorem B (`affine_lattice.tex`, lines 288–299, explicit $L_{k_0}$ form):**
For any constants $k_0 \le k_1$, setting $L_{k_0} = \text{introThmBLength } k_0 > 0$ (equal to
$G_{k_0}(1/2)$ when $k_0 \le 2^{2/3}$ and $\pi / (2\sqrt{k_0})$ when $k_0 > 2^{2/3}$), if
$k_1 \le (\pi / (2 L_{k_0}))^2$ (automatic when $k_1 \le 0$) and
$c : [a, b] \to \mathbb{R}^2$ ($a \le b$) is $C^4$ affine unit speed with
$k_0 \le \varkappa(s) \le k_1$ on $[a, b]$, then with
$m = \lfloor (b - a) / (2 L_{k_0}) \rfloor$,
$$\#(\mathbb{Z}^2 \cap c([a, b])) \le 2m + 2.$$ -/
theorem introThmB
    {k₀ k₁ : ℝ}
    (hk₁_len : k₁ ≤ (Real.pi / (2 * introThmBLength k₀)) ^ 2)
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ} (hab : a ≤ b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁) :
    let L₀ : ℝ := introThmBLength k₀
    (c '' Icc a b ∩ PlaneLattice.std.carrier).Finite ∧
      (c '' Icc a b ∩ PlaneLattice.std.carrier).ncard ≤
        2 * ⌊(b - a) / (2 * L₀)⌋₊ + 2 := by
  obtain ⟨hL₀_pos, hL₀_in, hHL₀_le⟩ :=
    totalInvModelHomotheticArea_spec (k := k₀) (by norm_num : (0 : ℝ) < 1 / 2)
  have hm_ge :
      (1 : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc a b) PlaneLattice.std : ℝ) := by
    exact_mod_cast one_le_latticeTriangleMultiplicity _ _
  have hHL₀_mult : modelHomotheticArea k₀ (introThmBLength k₀) ≤
      (latticeTriangleMultiplicity (c '' Icc a b) PlaneLattice.std : ℝ) *
        PlaneLattice.std.fundamentalArea / 2 := by
    rw [PlaneLattice.std_fundamentalArea]
    dsimp only [introThmBLength]
    linarith
  exact card_lattice_inter_le_two_mul_floor_add_two_of_modelHomotheticArea_le
    hab hunit hc4 hk₀ hk₁ PlaneLattice.std hL₀_pos hL₀_in hHL₀_mult (Or.inr hk₁_len)

/-- **Introduction Theorem B (`affine_lattice.tex`, lines 288–299, literal existential form):**
For every $k_0 \in \mathbb{R}$, there exists $L_{k_0} > 0$ (satisfying
$k_0 \le (\pi / (2 L_{k_0}))^2$, witnessed by `introThmBLength k₀`) such that for every
$k_1 \ge k_0$, the bound $k_1 \le (\pi / (2 L_{k_0}))^2$ holds automatically when $k_1 \le 0$, and
whenever $k_1 \le (\pi / (2 L_{k_0}))^2$, every $C^4$ affine unit speed curve
$c : [a, b] \to \mathbb{R}^2$ ($a \le b$) with $k_0 \le \varkappa(s) \le k_1$ satisfies
$$\#(\mathbb{Z}^2 \cap c([a, b])) \le 2\lfloor (b - a) / (2 L_{k_0}) \rfloor + 2.$$ -/
theorem introThmB_exists (k₀ : ℝ) :
    ∃ L₀ > 0, k₀ ≤ (Real.pi / (2 * L₀)) ^ 2 ∧
      ∀ {k₁ : ℝ}, k₀ ≤ k₁ →
        (k₁ ≤ 0 → k₁ ≤ (Real.pi / (2 * L₀)) ^ 2) ∧
        (k₁ ≤ (Real.pi / (2 * L₀)) ^ 2 →
          ∀ {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b : ℝ},
            a ≤ b →
            IsAffineUnitSpeedOn c (Icc a b) →
            ContDiffOn ℝ 4 c (Icc a b) →
            (∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s) →
            (∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁) →
            (c '' Icc a b ∩ PlaneLattice.std.carrier).Finite ∧
              (c '' Icc a b ∩ PlaneLattice.std.carrier).ncard ≤
                2 * ⌊(b - a) / (2 * L₀)⌋₊ + 2) :=
  ⟨introThmBLength k₀, introThmBLength_pos k₀, le_sq_pi_div_two_mul_introThmBLength k₀,
    fun _ ↦ ⟨fun hk₁_np ↦ hk₁_np.trans (sq_nonneg _),
      fun hk₁_len _ _ _ hab hunit hc4 hk₀ hk₁ ↦
        introThmB hk₁_len hab hunit hc4 hk₀ hk₁⟩⟩

/-- **Theorem 6.11 (`\label{thm:rigid_lat}`, lines 1675–1734):**
Under the hypotheses of Theorem 6.10 (including $\mathfrak{m} A_\Lambda / 2 \in J_{k_0}$; see
`README.md#formalization-notes` #7) on an open simple arc $c : [a, b] \to \mathbb{R}^2$
(`InjOn c (Icc a b)`; see
`README.md#formalization-notes` #8) whose affine length satisfies $b - a = 2 m L$ for a positive
integer $m \ge 1$,
we have
$$\#(\Lambda \cap c([a, b])) \le 2m + 1,$$
with equality if and only if $\varkappa \equiv k_0$ on $[a, b]$ and $\Lambda \cap c([a, b]) =
\{c(a + jL) : 0 \le j \le 2m\}$ (evenly spaced at affine distance $L$). -/
theorem card_lattice_inter_le_two_mul_add_one_of_open
    {c : ℝ → EuclideanSpace ℝ (Fin 2)} {a b k₀ k₁ : ℝ} (hab : a < b)
    (hunit : IsAffineUnitSpeedOn c (Icc a b))
    (hc4 : ContDiffOn ℝ 4 c (Icc a b))
    (hinj : InjOn c (Icc a b))
    (hk₀ : ∀ s ∈ Icc a b, k₀ ≤ affineCurvatureOn c (Icc a b) s)
    (hk₁ : ∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s ≤ k₁)
    (Λ : PlaneLattice)
    (hw : ((latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2) ∈
      modelHomotheticIntervalJ k₀)
    (hk₁_len : k₁ ≤ 0 ∨ k₁ ≤ (Real.pi /
      (2 * (invModelHomotheticArea k₀
        ⟨(latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2, hw⟩ : ℝ))) ^ 2)
    {m : ℕ} (hm_pos : 1 ≤ m)
    (hlen_eq : b - a = 2 * (m : ℝ) *
      (invModelHomotheticArea k₀
        ⟨(latticeTriangleMultiplicity (c '' Icc a b) Λ : ℝ) * Λ.fundamentalArea / 2, hw⟩ : ℝ)) :
    let mult := latticeTriangleMultiplicity (c '' Icc a b) Λ
    let L : ℝ := invModelHomotheticArea k₀ ⟨(mult : ℝ) * Λ.fundamentalArea / 2, hw⟩
    ((c '' Icc a b ∩ Λ.carrier).Finite ∧ (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * m + 1) ∧
      ((c '' Icc a b ∩ Λ.carrier).ncard = 2 * m + 1 ↔
        (∀ s ∈ Icc a b, affineCurvatureOn c (Icc a b) s = k₀) ∧
        c '' Icc a b ∩ Λ.carrier =
          (fun j : ℕ ↦ c (a + (j : ℝ) * L)) '' (Iic (2 * m))) := by
  let mult := latticeTriangleMultiplicity (c '' Icc a b) Λ
  let L : ℝ := invModelHomotheticArea k₀ ⟨(mult : ℝ) * Λ.fundamentalArea / 2, hw⟩
  have hmult_ge : (1 : ℝ) ≤ (mult : ℝ) := by exact_mod_cast one_le_latticeTriangleMultiplicity _ _
  have hw_pos : 0 < (mult : ℝ) * Λ.fundamentalArea / 2 := by nlinarith [Λ.fundamentalArea_pos]
  have hHL_eq : modelHomotheticArea k₀ L = (mult : ℝ) * Λ.fundamentalArea / 2 :=
    homeomorph_modelHomotheticArea_symm_apply k₀ ⟨(mult : ℝ) * Λ.fundamentalArea / 2, hw⟩
  have hL_in : L ∈ modelHomotheticIntervalI k₀ :=
    (invModelHomotheticArea k₀ ⟨(mult : ℝ) * Λ.fundamentalArea / 2, hw⟩).2
  have hL_nn : 0 ≤ L := modelHomotheticIntervalI_nonneg hL_in
  have hL_pos : 0 < L := by
    refine lt_of_le_of_ne hL_nn fun h0 ↦ ?_
    have : modelHomotheticArea k₀ L = 0 := by rw [← h0, modelHomotheticArea_zero_arg]
    linarith [hHL_eq]
  have hk₁_2L : k₁ ≤ (Real.pi / (2 * L)) ^ 2 := by
    rcases hk₁_len with hk1_le0 | hk1_le
    · exact hk1_le0.trans (sq_nonneg _)
    · exact hk1_le
  -- Decompose [a, b] = (⋃_{j < m} [a + 2jL, a + 2(j+1)L)) ∪ {b}
  let arcStar : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ c '' Icc (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L) ∩ Λ.carrier
  let arcHalf : Fin m → Set (EuclideanSpace ℝ (Fin 2)) :=
    fun j ↦ c '' Ico (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L) ∩ Λ.carrier
  have hblock : ∀ j : Fin m,
      ((arcHalf j).Finite ∧ (arcHalf j).ncard ≤ 2) ∧
      (c (a + 2 * ((j : ℝ) + 1) * L) ∈ Λ → (arcHalf j).ncard = 2 →
        (∀ s ∈ Icc (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L),
          affineCurvatureOn c (Icc a b) s = k₀) ∧
        arcHalf j = {c (a + 2 * (j : ℝ) * L), c (a + (2 * (j : ℝ) + 1) * L)}) := by
    intro j
    let u := a + 2 * (j : ℝ) * L
    let v := a + 2 * ((j : ℝ) + 1) * L
    have huv : u < v := by dsimp [u, v]; linarith
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val
    have hj1_le : ((j : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
    have hsub_uv : Icc u v ⊆ Icc a b := by
      intro s hs
      refine ⟨by dsimp [u] at hs; nlinarith [hs.1], ?_⟩
      dsimp [v] at hs
      have : 2 * ((j : ℝ) + 1) * L ≤ 2 * (m : ℝ) * L := by nlinarith
      linarith [hs.2, hlen_eq]
    have hu_uv := isAffineUnitSpeedOn_mono_Icc hab huv hsub_uv hunit
    have hc4_uv := hc4.mono hsub_uv
    have hk₀_uv : ∀ s ∈ Icc u v, k₀ ≤ affineCurvatureOn c (Icc u v) s := fun s hs ↦ by
      rw [affineCurvatureOn_mono_Icc hab huv hsub_uv hc4 hs]; exact hk₀ s (hsub_uv hs)
    have hk₁_uv : ∀ s ∈ Icc u v, affineCurvatureOn c (Icc u v) s ≤ k₁ := fun s hs ↦ by
      rw [affineCurvatureOn_mono_Icc hab huv hsub_uv hc4 hs]; exact hk₁ s (hsub_uv hs)
    have hvu_eq : v - u = 2 * L := by dsimp [u, v]; ring
    have hk₁_uv_len : k₁ ≤ (Real.pi / (v - u)) ^ 2 := by rw [hvu_eq]; exact hk₁_2L
    obtain ⟨hinj_uv, htri_ne⟩ := strictMonoOn_and_triangleArea_ne_zero_of_curvature_bounds
      huv hL_pos (le_of_eq hvu_eq) hc4_uv hu_uv hk₀_uv hk₁_uv
      (by rw [← hvu_eq]; exact hk₁_uv_len)
    by_cases hnot : ¬ ((arcStar j).Finite ∧ (arcStar j).ncard ≤ 2)
    · obtain ⟨s₁, s₂, s₃, hs₁, hs₂, hs₃, hs₁₂, hs₂₃, hcs₁, hcs₂, hcs₃⟩ :=
        exists_ordered_three_of_not_finite_ncard_le_two hnot
      have hm_le_sub := latticeTriangleMultiplicity_sub_Icc_le
        hsub_uv hinj_uv Λ hs₁ hs₂ hs₃ hs₁₂ hs₂₃ hcs₁ hcs₂ hcs₃
      have hH_le : modelHomotheticArea k₀ ((v - u) / 2) ≤
          (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) * Λ.fundamentalArea / 2 := by
        have hhalf : (v - u) / 2 = L := by linarith
        rw [hhalf, hHL_eq]
        have hm_cast : (mult : ℝ) ≤ (latticeTriangleMultiplicity (c '' Icc u v) Λ : ℝ) := by
          exact_mod_cast hm_le_sub
        nlinarith [Λ.fundamentalArea_pos]
      have h3 := card_lattice_inter_le_three_of_modelHomotheticArea_le huv hu_uv hc4_uv
        hk₀_uv hk₁_uv hk₁_uv_len Λ hH_le
      have hcard3 : (arcStar j).ncard = 3 := by
        have h3_le : (arcStar j).ncard ≤ 3 := h3.1.2
        have : ¬ ((arcStar j).ncard ≤ 2) := fun hle2 ↦ hnot ⟨h3.1.1, hle2⟩
        omega
      obtain ⟨hκ_eq, _, hset_eq⟩ := h3.2.1 hcard3
      have hcv_mem : c v ∈ arcStar j := by dsimp [arcStar]; rw [hset_eq]; simp
      have hhalf_sub : arcHalf j ⊆ arcStar j \ {c v} := by
        rintro p ⟨⟨s, hs, rfl⟩, hpΛ⟩
        refine ⟨⟨⟨s, Ico_subset_Icc_self hs, rfl⟩, hpΛ⟩, ?_⟩
        rw [mem_singleton_iff]
        exact fun heq ↦ hs.2.ne (hinj_uv (Ico_subset_Icc_self hs) (right_mem_Icc.2 huv.le) heq)
      obtain ⟨hfin_diff, hcard_diff⟩ := ncard_le_two_of_union_singleton_eq hcv_mem h3.1.1 h3.1.2
      refine ⟨⟨hfin_diff.subset hhalf_sub,
        (Set.ncard_le_ncard hhalf_sub hfin_diff).trans hcard_diff⟩, fun _ _ ↦ ?_⟩
      refine ⟨fun s hs ↦ ?_, ?_⟩
      · have h1 := hκ_eq s hs
        rw [affineCurvatureOn_mono_Icc hab huv hsub_uv hc4 hs] at h1
        exact h1
      · have hmid_eq : (u + v) / 2 = a + (2 * (j : ℝ) + 1) * L := by dsimp [u, v]; ring
        have hsub2 : ({c u, c ((u + v) / 2)} : Set _) ⊆ arcHalf j := by
          intro q hq; simp only [mem_insert_iff, mem_singleton_iff] at hq
          rcases hq with rfl | rfl
          · have hmem : c u ∈ arcStar j := by dsimp [arcStar]; rw [hset_eq]; simp
            exact ⟨⟨u, ⟨le_rfl, huv⟩, rfl⟩, hmem.2⟩
          · have hmem : c ((u + v) / 2) ∈ arcStar j := by dsimp [arcStar]; rw [hset_eq]; simp
            exact ⟨⟨(u + v) / 2, ⟨by linarith, by linarith⟩, rfl⟩, hmem.2⟩
        have hne_um : c u ≠ c ((u + v) / 2) := fun h ↦
          (by linarith : u ≠ (u + v) / 2)
            (hinj_uv (left_mem_Icc.2 huv.le) ⟨by linarith, by linarith⟩ h)
        have heq_set := set_eq_of_subset_of_finite_ncard_eq hsub2 (hfin_diff.subset hhalf_sub)
          (by rw [Set.ncard_pair hne_um]; omega)
        rw [← hmid_eq]; exact heq_set.symm
    · push Not at hnot
      have hhalf_sub : arcHalf j ⊆ arcStar j := fun p ⟨⟨s, hs, hsp⟩, hpΛ⟩ ↦
        ⟨⟨s, Ico_subset_Icc_self hs, hsp⟩, hpΛ⟩
      refine ⟨⟨hnot.1.subset hhalf_sub, (Set.ncard_le_ncard hhalf_sub hnot.1).trans hnot.2⟩,
        fun hcv h2 ↦ ?_⟩
      exfalso
      have hcv_star : c v ∈ arcStar j := ⟨⟨v, right_mem_Icc.2 huv.le, rfl⟩, hcv⟩
      have hcv_not_half : c v ∉ arcHalf j := by
        rintro ⟨⟨s, hs, heq⟩, _⟩
        exact hs.2.ne (hinj_uv (Ico_subset_Icc_self hs) (right_mem_Icc.2 huv.le) heq)
      have hsub_ins : insert (c v) (arcHalf j) ⊆ arcStar j := Set.insert_subset hcv_star hhalf_sub
      have hcard_ins := Set.ncard_le_ncard hsub_ins hnot.1
      rw [Set.ncard_insert_of_notMem hcv_not_half (hnot.1.subset hhalf_sub), h2] at hcard_ins
      omega
  let endSet : Set (EuclideanSpace ℝ (Fin 2)) := {c b} ∩ Λ.carrier
  have hend_fin : endSet.Finite := (Set.finite_singleton (c b)).inter_of_left _
  have hend_le : endSet.ncard ≤ 1 :=
    (Set.ncard_le_ncard Set.inter_subset_left (Set.finite_singleton _)).trans
      (Set.ncard_singleton _).le
  have hunion_eq : c '' Icc a b ∩ Λ.carrier = (⋃ j : Fin m, arcHalf j) ∪ endSet := by
    ext p
    simp only [mem_inter_iff, mem_image, mem_Icc, mem_union, mem_iUnion, mem_singleton_iff,
      arcHalf, endSet, mem_Ico]
    refine ⟨?_, ?_⟩
    · rintro ⟨⟨s, ⟨has, hsb⟩, rfl⟩, hpΛ⟩
      rcases eq_or_lt_of_le hsb with rfl | hslt
      · exact Or.inr ⟨rfl, hpΛ⟩
      · left
        let k := ⌊(s - a) / (2 * L)⌋₊
        have hk_lt : k < m := by
          rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 has) (mul_pos zero_lt_two hL_pos).le),
            div_lt_iff₀ (mul_pos zero_lt_two hL_pos)]
          linarith [hlen_eq]
        refine ⟨⟨k, hk_lt⟩, ⟨s, ⟨?_, ?_⟩, rfl⟩, hpΛ⟩
        · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 has) (mul_pos zero_lt_two hL_pos).le)
          have := (le_div_iff₀ (mul_pos zero_lt_two hL_pos)).1 hfl
          dsimp [k]; linarith
        · have hlt1 := Nat.lt_floor_add_one ((s - a) / (2 * L))
          have := (div_lt_iff₀ (mul_pos zero_lt_two hL_pos)).1 hlt1
          dsimp [k]; linarith
    · rintro (⟨j, ⟨s, ⟨h1, h2⟩, rfl⟩, hpΛ⟩ | ⟨rfl, hpΛ⟩)
      · have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j.val
        have hj1_le : ((j : ℝ) + 1) ≤ (m : ℝ) := by exact_mod_cast Nat.succ_le_of_lt j.isLt
        have : 2 * ((j : ℝ) + 1) * L ≤ 2 * (m : ℝ) * L := by nlinarith
        exact ⟨⟨s, ⟨by nlinarith, by linarith [hlen_eq]⟩, rfl⟩, hpΛ⟩
      · exact ⟨⟨b, right_mem_Icc.2 hab.le, rfl⟩, hpΛ⟩
  obtain ⟨hfinU, hcardU⟩ := finite_ncard_biUnion_fin_le arcHalf 2 fun j ↦ (hblock j).1
  have hle_2m1 : (c '' Icc a b ∩ Λ.carrier).Finite ∧
      (c '' Icc a b ∩ Λ.carrier).ncard ≤ 2 * m + 1 := by
    rw [hunion_eq]
    refine ⟨hfinU.union hend_fin, ?_⟩
    calc ((⋃ j : Fin m, arcHalf j) ∪ endSet).ncard
        ≤ (⋃ j : Fin m, arcHalf j).ncard + endSet.ncard := Set.ncard_union_le _ _
      _ ≤ m * 2 + 1 := Nat.add_le_add hcardU hend_le
      _ = 2 * m + 1 := by ring
  refine ⟨hle_2m1, ⟨fun hcard_eq ↦ ?_, ?_⟩⟩
  · rw [hunion_eq] at hcard_eq
    have hunion_le := Set.ncard_union_le (⋃ j : Fin m, arcHalf j) endSet
    have hU_eq : (⋃ j : Fin m, arcHalf j).ncard = 2 * m := by omega
    have hend_eq : endSet.ncard = 1 := by omega
    have hcb_mem : c b ∈ Λ := by
      by_contra hnot_mem
      have hemp : endSet = ∅ := by
        ext q; simp only [endSet, mem_inter_iff, mem_singleton_iff, mem_empty_iff_false, iff_false]
        rintro ⟨rfl, hqΛ⟩; exact hnot_mem hqΛ
      rw [hemp, Set.ncard_empty] at hend_eq
      omega
    have harcHalf_eq2 : ∀ j : Fin m, (arcHalf j).ncard = 2 := by
      have hfin_eq : hfinU.toFinset =
          Finset.univ.biUnion fun j : Fin m ↦ (hblock j).1.1.toFinset := by
        ext x; simp [Set.Finite.mem_toFinset]
      have hsum_ge : 2 * m ≤ ∑ j : Fin m, (arcHalf j).ncard := by
        rw [← hU_eq, Set.ncard_eq_toFinset_card _ hfinU, hfin_eq]
        calc (Finset.univ.biUnion fun j : Fin m ↦ (hblock j).1.1.toFinset).card
            ≤ ∑ j : Fin m, ((hblock j).1.1.toFinset).card := Finset.card_biUnion_le
          _ = ∑ j : Fin m, (arcHalf j).ncard := by
              refine Finset.sum_congr rfl fun j _ ↦ ?_
              rw [← Set.ncard_eq_toFinset_card _ (hblock j).1.1]
      intro j
      by_contra hne2
      have hlt2 : (arcHalf j).ncard < 2 := lt_of_le_of_ne (hblock j).1.2 hne2
      have hsum_lt : ∑ i : Fin m, (arcHalf i).ncard < ∑ _ : Fin m, 2 :=
        Finset.sum_lt_sum (fun i _ ↦ (hblock i).1.2) ⟨j, Finset.mem_univ j, hlt2⟩
      simp at hsum_lt
      omega
    -- Downward induction: every right endpoint c(a + 2(j+1)L) belongs to Λ
    have hright_mem : ∀ r : ℕ, r < m → c (a + 2 * ((m - r : ℕ) : ℝ) * L) ∈ Λ := by
      intro r
      induction r with
      | zero =>
        intro _
        simp only [Nat.sub_zero]
        have hb_eq : a + 2 * (m : ℝ) * L = b := by linarith [hlen_eq]
        rw [hb_eq]; exact hcb_mem
      | succ r ih =>
        intro hr
        have hr_lt : r < m := Nat.lt_of_succ_lt hr
        have hprev := ih hr_lt
        let idx := m - (r + 1)
        have hidx_lt : idx < m := Nat.sub_lt (by omega) (by omega)
        have hidx_succ : m - r = idx + 1 := by omega
        rw [hidx_succ, Nat.cast_add, Nat.cast_one] at hprev
        obtain ⟨_, heq_half⟩ := (hblock ⟨idx, hidx_lt⟩).2 hprev (harcHalf_eq2 ⟨idx, hidx_lt⟩)
        have hmem_u : c (a + 2 * (idx : ℝ) * L) ∈ arcHalf ⟨idx, hidx_lt⟩ := by
          rw [heq_half]; simp
        exact hmem_u.2
    have hblock_all : ∀ j : Fin m,
        (∀ s ∈ Icc (a + 2 * (j : ℝ) * L) (a + 2 * ((j : ℝ) + 1) * L),
          affineCurvatureOn c (Icc a b) s = k₀) ∧
        arcHalf j = {c (a + 2 * (j : ℝ) * L), c (a + (2 * (j : ℝ) + 1) * L)} := by
      intro j
      let r := m - 1 - j.val
      have hr : r < m := by omega
      have hmr : m - r = j.val + 1 := by omega
      have hcv := hright_mem r hr
      rw [hmr, Nat.cast_add, Nat.cast_one] at hcv
      exact (hblock j).2 hcv (harcHalf_eq2 j)
    refine ⟨fun s hs ↦ ?_, ?_⟩
    · rcases eq_or_lt_of_le hs.2 with rfl | hslt
      · obtain ⟨hκ0, _⟩ := hblock_all ⟨m - 1, by omega⟩
        apply hκ0
        have hm1 : (((m - 1 : ℕ) : ℝ) + 1) = (m : ℝ) := by
          rw [Nat.cast_sub hm_pos, Nat.cast_one]; ring
        have hm1_nn : (0 : ℝ) ≤ ((m - 1 : ℕ) : ℝ) := Nat.cast_nonneg _
        exact ⟨by nlinarith, by rw [hm1]; linarith [hlen_eq]⟩
      · let k := ⌊(s - a) / (2 * L)⌋₊
        have hk_lt : k < m := by
          rw [Nat.floor_lt (div_nonneg (sub_nonneg.2 hs.1) (mul_pos zero_lt_two hL_pos).le),
            div_lt_iff₀ (mul_pos zero_lt_two hL_pos)]
          linarith [hlen_eq]
        obtain ⟨hκk, _⟩ := hblock_all ⟨k, hk_lt⟩
        apply hκk s
        refine ⟨?_, ?_⟩
        · have hfl := Nat.floor_le (div_nonneg (sub_nonneg.2 hs.1) (mul_pos zero_lt_two hL_pos).le)
          have := (le_div_iff₀ (mul_pos zero_lt_two hL_pos)).1 hfl
          dsimp [k]; linarith
        · have hlt1 := Nat.lt_floor_add_one ((s - a) / (2 * L))
          have := (div_lt_iff₀ (mul_pos zero_lt_two hL_pos)).1 hlt1
          dsimp [k]; linarith
    · rw [hunion_eq]
      ext p
      simp only [mem_union, mem_iUnion, mem_image, mem_Iic, endSet, mem_inter_iff,
        mem_singleton_iff]
      refine ⟨?_, ?_⟩
      · rintro (⟨j, hpj⟩ | ⟨rfl, _⟩)
        · rw [(hblock_all j).2, mem_insert_iff, mem_singleton_iff] at hpj
          rcases hpj with rfl | rfl
          · refine ⟨2 * j.val, by omega, ?_⟩
            congr 1; push_cast; ring
          · refine ⟨2 * j.val + 1, by omega, ?_⟩
            congr 1; push_cast; ring
        · refine ⟨2 * m, le_rfl, ?_⟩
          congr 1; push_cast; linarith [hlen_eq]
      · rintro ⟨n, hn_le, rfl⟩
        rcases eq_or_lt_of_le hn_le with rfl | hn_lt
        · right
          refine ⟨?_, ?_⟩
          · congr 1; push_cast; linarith [hlen_eq]
          · have hb_eq : a + ((2 * m : ℕ) : ℝ) * L = b := by push_cast; linarith [hlen_eq]
            rw [hb_eq]; exact hcb_mem
        · left
          refine ⟨⟨n / 2, by omega⟩, ?_⟩
          rw [(hblock_all ⟨n / 2, by omega⟩).2, mem_insert_iff, mem_singleton_iff]
          rcases Nat.even_or_odd n with ⟨k, rfl⟩ | ⟨k, rfl⟩
          · left
            have hk_div : (k + k) / 2 = k := by omega
            congr 1; simp only [hk_div, Nat.cast_add]; ring
          · right
            have hk_div : (2 * k + 1) / 2 = k := by omega
            congr 1; simp only [hk_div, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
            ring
  · rintro ⟨_, hset_eq⟩
    rw [hset_eq]
    have hinj_grid : InjOn (fun j : ℕ ↦ c (a + (j : ℝ) * L)) (Iic (2 * m)) := by
      intro j₁ hj₁ j₂ hj₂ heq
      have hj₁_mem : a + (j₁ : ℝ) * L ∈ Icc a b := by
        have hj₁_le : (j₁ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj₁
        exact ⟨le_add_of_nonneg_right (by positivity), by nlinarith [hlen_eq]⟩
      have hj₂_mem : a + (j₂ : ℝ) * L ∈ Icc a b := by
        have hj₂_le : (j₂ : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast hj₂
        exact ⟨le_add_of_nonneg_right (by positivity), by nlinarith [hlen_eq]⟩
      have harg := hinj hj₁_mem hj₂_mem heq
      have hcast : (j₁ : ℝ) = (j₂ : ℝ) := mul_right_cancel₀ hL_pos.ne' (add_left_cancel harg)
      exact Nat.cast_injective hcast
    have hIic_eq : (Iic (2 * m) : Set ℕ) = (Finset.range (2 * m + 1) : Finset ℕ) := by
      ext j; simp
    rw [hinj_grid.ncard_image, hIic_eq, Set.ncard_coe_finset, Finset.card_range]

end LatticeCountingTheorems

end

end

end Papers.arxiv_2302_03809
