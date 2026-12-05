module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leokadia Bialas-Ciez, Dimitri Jordan Kenne,
   Alvise Sommariva, Marco Vianello, "Chebyshev admissible meshes and Lebesgue constants of
   complex polynomial projections", arXiv:2311.06511 (arXiv:2311.06511v1),
   https://arxiv.org/abs/2311.06511v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_06511.Defs

/-!
# Chebyshev Admissible Polynomial Meshes on Complex Curves and Domains

This module formalizes Chebyshev-like admissible polynomial meshes on univariate intervals,
parametric algebraic and trigonometric complex curves, finite curve unions, and compact planar
domains in `main.tex` (`arXiv:2311.06511v1`) under standard Lean
axioms:

* Structural properties of admissible meshes: `1 ≤ c`, polynomial determination on `ℙ_n(ℂ)`,
  cardinality lower bound `n + 1 ≤ card(Z_n)`, invertible complex affine invariance, and finite
  nonempty union closure.
* Univariate complex algebraic and subperiodic trigonometric Chebyshev norming inequalities on
  `[a, b]` with constant `c_m = 1 / cos(π / (2m))`, proved by unit-circle phase rotation to real
  algebraic and subperiodic trigonometric polynomials.
* Optimal (`O(n)`) admissible meshes on parametric algebraic and trigonometric complex curves,
  piecewise curve unions, compact domains with `∂K_out ⊆ Γ ⊆ K`, and polar trigonometric curves.

## Main declarations

* `Papers.arxiv_2311_06511.card_le_of_degreeLE_norming`,
  `Papers.arxiv_2311_06511.IsAdmissibleMesh.one_le_const`, `.degreeLE_determining`,
  `.card_ge_succ`, `.affine_image`, `.biUnion`.
* `Papers.arxiv_2311_06511.sSup_norm_eval_le_algChebyshevMesh`,
  `Papers.arxiv_2311_06511.sSup_norm_eval_le_algIntervalMesh_nat`,
  `Papers.arxiv_2311_06511.sSup_norm_le_trigChebyshevMesh`,
  `Papers.arxiv_2311_06511.sSup_norm_le_trigIntervalMesh_nat`.
* `Papers.arxiv_2311_06511.supNormOn_algCurveImage_le_algCurveMesh`,
  `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_algCurveMesh`,
  `Papers.arxiv_2311_06511.supNormOn_trigCurveImage_le_trigCurveMesh`,
  `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_trigCurveMesh`,
  `Papers.arxiv_2311_06511.isDegreeLENorming_piecewiseChebyshevMesh`,
  `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_piecewiseChebyshevMesh`,
  `Papers.arxiv_2311_06511.isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve`,
  `Papers.arxiv_2311_06511.isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve`,
  `Papers.arxiv_2311_06511.isTrigPolyDegLE_polarCurve`.

## Source correspondence

`main.tex` (`arXiv:2311.06511v1`):
* `\label{am}` (`main.tex:114-123`): `card_le_of_degreeLE_norming`,
  `IsAdmissibleMesh.one_le_const`, `.degreeLE_determining`, `.card_ge_succ`,
  `.affine_image`, `.biUnion`, `IsOptimalAdmissibleMesh.affine_image`,
  `IsOptimalAdmissibleMesh.biUnion`.
* Lemma 1, `\label{mesh}`--`\label{pmesh}` (`main.tex:128-167`): `algChebyshevMesh_subset_Icc`,
  `trigChebyshevMesh_subset_Icc`, `card_algChebyshevMesh_le`, `card_trigChebyshevMesh_le`,
  `sSup_norm_eval_le_algChebyshevMesh`, `sSup_norm_eval_le_algIntervalMesh_nat`,
  `sSup_norm_le_trigChebyshevMesh`, `sSup_norm_le_trigIntervalMesh_nat`.
* Proposition 1, `\label{pmesh1}` (`main.tex:171-185`): `natDegree_comp_le_mul`,
  `isTrigPolyDegLE_eval_comp`, `algCurveImage_polynomiallyDetermining`,
  `trigCurveImage_polynomiallyDetermining`, `supNormOn_algCurveImage_le_algCurveMesh`,
  `isOptimalAdmissibleMesh_algCurveMesh`, `supNormOn_trigCurveImage_le_trigCurveMesh`,
  `isOptimalAdmissibleMesh_trigCurveMesh`.
* Remark 1, `\label{union}` (`main.tex:189-196`): `isDegreeLENorming_parametricArc`,
  `isDegreeLENorming_piecewiseChebyshevMesh`, `isOptimalAdmissibleMesh_piecewiseChebyshevMesh`,
  `isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve`,
  `isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve`, `isTrigPolyDegLE_polarCurve`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_06511

open Bornology Metric Set Filter Topology Polynomial.Chebyshev
open scoped Polynomial

/-! ### 1. Structural Properties of Admissible Polynomial Meshes -/

/-- Norming-mesh cardinality lower bound `n + 1 ≤ Z.card` on compact polynomially determining
sets. -/
theorem card_le_of_degreeLE_norming {n : ℕ} {K : Set ℂ} (hK : IsCompact K)
    (hdet : IsPolynomiallyDetermining K) {Z : Finset ℂ} {c : ℝ}
    (hZ_mesh : ∀ q ∈ Polynomial.degreeLE ℂ n,
      Set.supNormOn K q.eval ≤ c * Set.supNormOn (Z : Set ℂ) q.eval) :
    n + 1 ≤ Z.card := by
  by_contra hlt; push Not at hlt
  let q : ℂ[X] := ∏ w ∈ Z, (Polynomial.X - Polynomial.C w)
  have hq_monic : q.Monic :=
    Polynomial.monic_prod_of_monic _ _ fun w _ ↦ Polynomial.monic_X_sub_C w
  have hq_deg : q ∈ Polynomial.degreeLE ℂ n := by
    rw [Polynomial.mem_degreeLE, Polynomial.degree_prod_of_monic _ _
      (fun w _ ↦ Polynomial.monic_X_sub_C w)]
    simp only [Polynomial.degree_X_sub_C, Finset.sum_const, nsmul_one]
    exact WithBot.coe_le_coe.mpr (Nat.le_of_lt_succ hlt)
  have hq_Z : Set.supNormOn (Z : Set ℂ) q.eval = 0 := by
    rw [Set.supNormOn_eq_zero_iff Z.finite_toSet.isCompact q.continuous.continuousOn]
    intro z hz; rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_coe.mp hz) (by simp)
  have hq_K : Set.supNormOn K q.eval = 0 :=
    le_antisymm (by simpa [hq_Z] using hZ_mesh q hq_deg) (Set.supNormOn_nonneg K q.eval)
  exact hq_monic.ne_zero (isPolynomiallyDetermining_iff.mp hdet q
    ((Set.supNormOn_eq_zero_iff hK q.continuous.continuousOn).mp hq_K))

/-- Every level `Z n` (`n ≥ 1`) of an admissible mesh has cardinality at least `n + 1`. -/
theorem IsAdmissibleMesh.card_ge_succ {K : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ}
    (h : IsAdmissibleMesh K Z c α) {n : ℕ} (hn : 1 ≤ n) : n + 1 ≤ (Z n).card := by
  rcases isAdmissibleMesh_iff.mp h with ⟨hK, hdet, _, _, hnorm, _⟩
  exact card_le_of_degreeLE_norming hK hdet (isDegreeLENorming_iff.mp (hnorm n hn)).2

/-- The norming constant `c` of any admissible polynomial mesh satisfies `1 ≤ c`. -/
theorem IsAdmissibleMesh.one_le_const {K : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ}
    (h : IsAdmissibleMesh K Z c α) : 1 ≤ c := by
  have hcard := h.card_ge_succ (le_rfl : 1 ≤ 1)
  rcases isAdmissibleMesh_iff.mp h with ⟨_, hdet, _, _, hnorm, _⟩
  have h1 := (isDegreeLENorming_iff.mp (hnorm 1 le_rfl)).2 1 (by simp [Polynomial.mem_degreeLE])
  have hZ : ((Z 1 : Set ℂ)).Nonempty := Finset.coe_nonempty.mpr (Finset.card_pos.mp (by omega))
  rw [show (1 : ℂ[X]).eval = fun _ : ℂ ↦ (1 : ℂ) from funext fun _ ↦ Polynomial.eval_one,
    Set.supNormOn_const hdet.nonempty, Set.supNormOn_const hZ, norm_one, mul_one] at h1
  exact h1

/-- Each level `Z n` (`n ≥ 1`) of an admissible mesh is `ℙ_n(ℂ)`-determining. -/
theorem IsAdmissibleMesh.degreeLE_determining {K : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ}
    (h : IsAdmissibleMesh K Z c α) {n : ℕ} (hn : 1 ≤ n) {p : ℂ[X]}
    (hp : p ∈ Polynomial.degreeLE ℂ n) (hvan : ∀ z ∈ Z n, p.eval z = 0) : p = 0 := by
  rcases isAdmissibleMesh_iff.mp h with ⟨hK, hdet, _, _, hnorm, _⟩
  have hZ0 : Set.supNormOn (Z n : Set ℂ) p.eval = 0 :=
    (Set.supNormOn_eq_zero_iff (Z n).finite_toSet.isCompact p.continuous.continuousOn).mpr
      fun z hz ↦ hvan z (Finset.mem_coe.mp hz)
  have hle := (isDegreeLENorming_iff.mp (hnorm n hn)).2 p hp; rw [hZ0, mul_zero] at hle
  exact isPolynomiallyDetermining_iff.mp hdet p <|
    (Set.supNormOn_eq_zero_iff hK p.continuous.continuousOn).mp <|
      le_antisymm hle (Set.supNormOn_nonneg K p.eval)

/-- Degree-`n` norming subsets are preserved under complex affine maps `z ↦ a * z + b`. -/
theorem IsDegreeLENorming.affine_image {K : Set ℂ} {n : ℕ} {Z : Finset ℂ} {c : ℝ}
    (h : IsDegreeLENorming K n Z c) (a b : ℂ) :
    IsDegreeLENorming ((fun z ↦ a * z + b) '' K) n (Z.image fun z ↦ a * z + b) c := by
  rcases isDegreeLENorming_iff.mp h with ⟨hsub, hnorm⟩
  refine isDegreeLENorming_iff.mpr
    ⟨by rw [Finset.coe_image]; exact Set.image_mono hsub, fun p hp ↦ ?_⟩
  let r : ℂ[X] := Polynomial.C a * Polynomial.X + Polynomial.C b
  have hr : r.natDegree ≤ 1 := (Polynomial.natDegree_add_le _ _).trans
    (max_le ((Polynomial.natDegree_C_mul_le a Polynomial.X).trans (by simp)) (by simp))
  have hpr : p.comp r ∈ Polynomial.degreeLE ℂ n := Polynomial.mem_degreeLE.mpr <|
    Polynomial.degree_le_of_natDegree_le <| Polynomial.natDegree_comp_le.trans <|
      (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp))
        hr).trans (Nat.mul_one n).le
  have himg : ∀ Y : Set ℂ, Set.supNormOn ((fun z ↦ a * z + b) '' Y) p.eval =
      Set.supNormOn Y (p.comp r).eval := fun Y ↦ by
    simp only [Set.supNormOn_def, Set.image_image, r, Polynomial.eval_comp,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X]
  rw [Finset.coe_image, himg K, himg (Z : Set ℂ)]; exact hnorm (p.comp r) hpr

/-- Admissible meshes are invariant under invertible complex affine maps `z ↦ a * z + b`. -/
theorem IsAdmissibleMesh.affine_image {K : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ}
    (h : IsAdmissibleMesh K Z c α) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsAdmissibleMesh ((fun z ↦ a * z + b) '' K)
      (fun n ↦ (Z n).image fun z ↦ a * z + b) c α := by
  rcases isAdmissibleMesh_iff.mp h with ⟨hK, hdet, hc, hα, hnorm, C, hC, hcard⟩
  have hinj : Function.Injective (fun z : ℂ ↦ a * z + b) :=
    fun _ _ heq ↦ mul_left_cancel₀ ha (add_right_cancel heq)
  exact isAdmissibleMesh_iff.mpr ⟨hK.image (by fun_prop),
    isPolynomiallyDetermining_of_infinite (hdet.infinite.image hinj.injOn), hc, hα,
    fun n hn ↦ (hnorm n hn).affine_image a b, C, hC,
    fun n hn ↦ (Nat.cast_le.mpr Finset.card_image_le).trans (hcard n hn)⟩

/-- Optimal admissible meshes are invariant under invertible complex affine maps. -/
theorem IsOptimalAdmissibleMesh.affine_image {K : Set ℂ} {Z : ℕ → Finset ℂ} {c : ℝ}
    (h : IsOptimalAdmissibleMesh K Z c) {a : ℂ} (ha : a ≠ 0) (b : ℂ) :
    IsOptimalAdmissibleMesh ((fun z ↦ a * z + b) '' K)
      (fun n ↦ (Z n).image fun z ↦ a * z + b) c :=
  isOptimalAdmissibleMesh_iff.mpr ((isOptimalAdmissibleMesh_iff.mp h).affine_image ha b)

/-- Finite union property for degree-`n` norming subsets over compact sets `K j`. -/
theorem IsDegreeLENorming.biUnion {ι : Type*} {J : Finset ι} {K : ι → Set ℂ}
    {n : ℕ} {Z : ι → Finset ℂ} {c : ℝ} (hc : 0 ≤ c) (hK : ∀ j ∈ J, IsCompact (K j))
    (hZ : ∀ j ∈ J, IsDegreeLENorming (K j) n (Z j) c) :
    IsDegreeLENorming (⋃ j ∈ J, K j) n (J.biUnion Z) c := by
  refine isDegreeLENorming_iff.mpr ⟨fun w hw ↦ ?_, fun p hp ↦ ?_⟩
  · rw [Finset.coe_biUnion, Set.mem_iUnion₂] at hw; rcases hw with ⟨j, hj, hwj⟩
    exact Set.mem_biUnion hj ((isDegreeLENorming_iff.mp (hZ j hj)).1 hwj)
  · rcases (⋃ j ∈ J, K j).eq_empty_or_nonempty with hemp | hne
    · rw [hemp, Set.supNormOn_empty]; exact mul_nonneg hc (Set.supNormOn_nonneg _ _)
    · refine Set.supNormOn_le hne fun w hw ↦ ?_
      rw [Set.mem_iUnion₂] at hw; rcases hw with ⟨j, hj, hwj⟩
      have hsub_Z : (Z j : Set ℂ) ⊆ ((J.biUnion Z : Finset ℂ) : Set ℂ) := fun z hz ↦
        Finset.mem_coe.mpr (Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_coe.mp hz⟩)
      have h1 := (Set.le_supNormOn (Set.bddAbove_norm_image_of_isCompact (hK j hj)
        p.continuous.continuousOn) hwj).trans ((isDegreeLENorming_iff.mp (hZ j hj)).2 p hp)
      exact h1.trans (mul_le_mul_of_nonneg_left (Set.supNormOn_mono hsub_Z
        (Set.bddAbove_norm_image_of_isCompact (J.biUnion Z).finite_toSet.isCompact
          p.continuous.continuousOn)) hc)

/-- Finite nonempty union of admissible polynomial meshes with common `(c, α)`. -/
theorem IsAdmissibleMesh.biUnion {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    {K : ι → Set ℂ} {Z : ι → ℕ → Finset ℂ} {c α : ℝ}
    (h : ∀ j ∈ J, IsAdmissibleMesh (K j) (Z j) c α) :
    IsAdmissibleMesh (⋃ j ∈ J, K j) (fun n ↦ J.biUnion fun j ↦ Z j n) c α := by
  classical
  rcases hJ with ⟨j₀, hj₀⟩
  rcases isAdmissibleMesh_iff.mp (h j₀ hj₀) with ⟨_, hdet₀, hc, hα, _, _⟩
  refine isAdmissibleMesh_iff.mpr
    ⟨J.finite_toSet.isCompact_biUnion fun j hj ↦ (isAdmissibleMesh_iff.mp (h j hj)).1,
      hdet₀.mono (Set.subset_biUnion_of_mem (u := K) hj₀), hc, hα, fun n hn ↦
        IsDegreeLENorming.biUnion hc.le (fun j hj ↦ (isAdmissibleMesh_iff.mp (h j hj)).1)
          (fun j hj ↦ (isAdmissibleMesh_iff.mp (h j hj)).2.2.2.2.1 n hn), ?_⟩
  let C : ι → ℝ := fun j ↦ if hj : j ∈ J then
    (isAdmissibleMesh_iff.mp (h j hj)).2.2.2.2.2.choose else 1
  have hC_pos : ∀ j ∈ J, 0 < C j := fun j hj ↦ by
    dsimp only [C]; split_ifs; exact (isAdmissibleMesh_iff.mp (h j hj)).2.2.2.2.2.choose_spec.1
  have hC_le : ∀ j ∈ J, ∀ n : ℕ, 1 ≤ n → ((Z j n).card : ℝ) ≤ C j * (n : ℝ) ^ α := by
    intro j hj n hn; dsimp only [C]; split_ifs
    exact (isAdmissibleMesh_iff.mp (h j hj)).2.2.2.2.2.choose_spec.2 n hn
  refine ⟨∑ j ∈ J, C j, Finset.sum_pos hC_pos ⟨j₀, hj₀⟩, fun n hn ↦ ?_⟩
  exact ((Nat.cast_le.mpr Finset.card_biUnion_le).trans
    (by push_cast; exact Finset.sum_le_sum fun j hj ↦ hC_le j hj n hn)).trans_eq
    (Finset.sum_mul J C ((n : ℝ) ^ α)).symm

/-- Finite nonempty union of optimal admissible polynomial meshes with common constant `c`. -/
theorem IsOptimalAdmissibleMesh.biUnion {ι : Type*} {J : Finset ι} (hJ : J.Nonempty)
    {K : ι → Set ℂ} {Z : ι → ℕ → Finset ℂ} {c : ℝ}
    (h : ∀ j ∈ J, IsOptimalAdmissibleMesh (K j) (Z j) c) :
    IsOptimalAdmissibleMesh (⋃ j ∈ J, K j) (fun n ↦ J.biUnion fun j ↦ Z j n) c :=
  isOptimalAdmissibleMesh_iff.mpr <|
    IsAdmissibleMesh.biUnion hJ fun j hj ↦ isOptimalAdmissibleMesh_iff.mp (h j hj)

/-! ### 2. Complex Univariate Algebraic and Subperiodic Trigonometric Chebyshev Norming -/

/-- Every point of `algChebyshevMesh kind a b m ν` lies in `[a, b]` when `a ≤ b`. -/
theorem algChebyshevMesh_subset_Icc (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    (m : ℝ) (ν : ℕ) : (algChebyshevMesh kind a b m ν : Set ℝ) ⊆ Set.Icc a b := by
  intro t ht; rw [algChebyshevMesh_def, Finset.mem_coe, mem_algIntervalMesh_iff] at ht
  rcases ht with ⟨u, hu, rfl⟩
  exact affineChebyshevMap_mem_Icc hab (chebyshevNodes_subset_Icc kind _ hu)

/-- Every point of `trigChebyshevMesh` lies in `[a, b]` when `a ≤ b` and `b - a ≤ 2π`. -/
theorem trigChebyshevMesh_subset_Icc (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) (m : ℝ) (ν : ℕ) :
    (trigChebyshevMesh kind a b m ν : Set ℝ) ⊆ Set.Icc a b := by
  intro t ht; rw [trigChebyshevMesh_def, Finset.mem_coe, mem_trigIntervalMesh_iff] at ht
  rcases ht with ⟨u, hu, rfl⟩
  exact trigChebyshevMap_mem_Icc hab hlen (chebyshevNodes_subset_Icc kind _ hu)

/-- Linear cardinality bound `card(algChebyshevMesh kind a b m ν) ≤ m ν + 2` for `m ≥ 0`. -/
theorem card_algChebyshevMesh_le (kind : ChebyshevNodeKind) (a b : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ν : ℕ) : ((algChebyshevMesh kind a b m ν).card : ℝ) ≤ m * (ν : ℝ) + 2 := by
  rw [algChebyshevMesh_def, algIntervalMesh_def]
  have h1 : (((chebyshevNodes kind ⌈m * (ν : ℝ)⌉₊).image (affineChebyshevMap a b)).card : ℝ) ≤
      (⌈m * (ν : ℝ)⌉₊ : ℝ) + 1 := by
    exact_mod_cast Finset.card_image_le.trans (card_chebyshevNodes_le kind ⌈m * (ν : ℝ)⌉₊)
  linarith [Nat.ceil_lt_add_one (mul_nonneg hm (Nat.cast_nonneg ν))]

/-- Linear cardinality bound `card(trigChebyshevMesh kind a b m ν) ≤ 2 m ν + 2` for `m ≥ 0`. -/
theorem card_trigChebyshevMesh_le (kind : ChebyshevNodeKind) (a b : ℝ) {m : ℝ} (hm : 0 ≤ m)
    (ν : ℕ) : ((trigChebyshevMesh kind a b m ν).card : ℝ) ≤ 2 * m * (ν : ℝ) + 2 := by
  rw [trigChebyshevMesh_def, trigIntervalMesh_def]
  have h1 : (((chebyshevNodes kind ⌈2 * m * (ν : ℝ)⌉₊).image (trigChebyshevMap a b)).card : ℝ) ≤
      (⌈2 * m * (ν : ℝ)⌉₊ : ℝ) + 1 := by
    exact_mod_cast Finset.card_image_le.trans (card_chebyshevNodes_le kind ⌈2 * m * (ν : ℝ)⌉₊)
  linarith [Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * m * (ν : ℝ))]

private noncomputable def phaseFactor (w : ℂ) : ℂ :=
  if w = 0 then 1 else starRingEnd ℂ w / (‖w‖ : ℂ)

private lemma phaseFactor_spec (w : ℂ) :
    ‖phaseFactor w‖ = 1 ∧ phaseFactor w * w = (‖w‖ : ℂ) ∧
      (phaseFactor w * w).im = 0 ∧ (phaseFactor w * w).re = ‖w‖ := by
  dsimp only [phaseFactor]; split_ifs with hw
  · simp [hw]
  · have hpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
    have hnorm : ‖starRingEnd ℂ w / (‖w‖ : ℂ)‖ = 1 := by
      rw [norm_div, Complex.norm_conj, Complex.norm_real, Real.norm_of_nonneg hpos.le,
        div_self hpos.ne']
    have hmul : starRingEnd ℂ w / (‖w‖ : ℂ) * w = (‖w‖ : ℂ) := by
      rw [div_mul_eq_mul_div, mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hpos.ne')]
    exact ⟨hnorm, hmul, by rw [hmul, Complex.ofReal_im], by rw [hmul, Complex.ofReal_re]⟩

private lemma sSup_norm_Icc_le_of_re_sSup_le {a b c : ℝ} (hab : a ≤ b) (hc : 0 ≤ c)
    {S : Finset ℝ} (hS : S.Nonempty) {φ : ℝ → ℂ} (hφ_cont : ContinuousOn φ (Set.Icc a b))
    (hre : ∀ u : ℂ, ‖u‖ = 1 → sSup ((fun t : ℝ ↦ |(u * φ t).re|) '' Set.Icc a b) ≤
      c * sSup ((fun t : ℝ ↦ |(u * φ t).re|) '' (S : Set ℝ))) :
    sSup ((fun t : ℝ ↦ ‖φ t‖) '' Set.Icc a b) ≤
      c * sSup ((fun t : ℝ ↦ ‖φ t‖) '' (S : Set ℝ)) := by
  have hIcc_ne : (Set.Icc a b).Nonempty := ⟨a, le_rfl, hab⟩
  obtain ⟨t_star, ht_mem, ht_max⟩ := isCompact_Icc.exists_isMaxOn hIcc_ne hφ_cont.norm
  have hsSup_eq : sSup ((fun t : ℝ ↦ ‖φ t‖) '' Set.Icc a b) = ‖φ t_star‖ :=
    le_antisymm (csSup_le (hIcc_ne.image _) fun _ ⟨t, ht, hEq⟩ ↦ hEq ▸ ht_max ht)
      (le_csSup (isCompact_Icc.image_of_continuousOn hφ_cont.norm).bddAbove ⟨t_star, ht_mem, rfl⟩)
  let u : ℂ := phaseFactor (φ t_star)
  obtain ⟨hu_norm, _, _, hu_re⟩ := phaseFactor_spec (φ t_star)
  let ψ : ℝ → ℂ := fun t ↦ u * φ t
  have hψ_norm : ∀ t : ℝ, ‖ψ t‖ = ‖φ t‖ := fun t ↦ by rw [norm_mul, hu_norm, one_mul]
  have hψ_cont : ContinuousOn (fun t : ℝ ↦ |(ψ t).re|) (Set.Icc a b) :=
    continuous_abs.comp_continuousOn
      (Complex.continuous_re.comp_continuousOn (continuousOn_const.mul hφ_cont))
  have hS_re : sSup ((fun t : ℝ ↦ |(ψ t).re|) '' (S : Set ℝ)) ≤
      sSup ((fun t : ℝ ↦ ‖ψ t‖) '' (S : Set ℝ)) :=
    csSup_le ((Finset.coe_nonempty.mpr hS).image _) fun _ ⟨y, hy, hEq⟩ ↦ hEq ▸
      (Complex.abs_re_le_norm (ψ y)).trans
        (le_csSup (S.finite_toSet.image _).bddAbove ⟨y, hy, rfl⟩)
  have h1 : ‖φ t_star‖ ≤ sSup ((fun t : ℝ ↦ |(ψ t).re|) '' Set.Icc a b) := hu_re ▸
    (le_abs_self _).trans
      (le_csSup (isCompact_Icc.image_of_continuousOn hψ_cont).bddAbove ⟨t_star, ht_mem, rfl⟩)
  simpa [hψ_norm] using
    (hsSup_eq.trans_le (h1.trans (hre u hu_norm))).trans (mul_le_mul_of_nonneg_left hS_re hc)

private noncomputable def realPartPoly (ν : ℕ) (ψ : ℂ[X]) : ℝ[X] :=
  ∑ j ∈ Finset.range (ν + 1), Polynomial.C (ψ.coeff j).re * Polynomial.X ^ j

private lemma natDegree_realPartPoly_le (ν : ℕ) (ψ : ℂ[X]) :
    (realPartPoly ν ψ).natDegree ≤ ν :=
  Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj ↦
    (Polynomial.natDegree_C_mul_X_pow_le (ψ.coeff j).re j).trans
      (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))

private lemma eval_realPartPoly {ν : ℕ} {ψ : ℂ[X]} (hψ : ψ.natDegree ≤ ν) (t : ℝ) :
    (realPartPoly ν ψ).eval t = (ψ.eval (t : ℂ)).re := by
  rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hψ) (t : ℂ), Complex.re_sum,
    realPartPoly, ← Polynomial.coe_evalRingHom, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Polynomial.coe_evalRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X, ← Complex.ofReal_pow, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, mul_zero, sub_zero]

private lemma continuous_of_isTrigPolyDegLE {ν : ℕ} {φ : ℝ → ℂ}
    (hφ : Complex.IsTrigPolyDegLE ν φ) : Continuous φ := by
  obtain ⟨a, b, hfab⟩ := Complex.isTrigPolyDegLE_iff.mp hφ; rw [funext hfab]; fun_prop

private lemma isTrigPolyDegLE_re {ν : ℕ} {ψ : ℝ → ℂ} (hψ : Complex.IsTrigPolyDegLE ν ψ) :
    Complex.IsTrigPolyDegLE ν (fun θ : ℝ ↦ ((ψ θ).re : ℂ)) := by
  obtain ⟨a, b, hψab⟩ := Complex.isTrigPolyDegLE_iff.mp hψ
  refine Complex.isTrigPolyDegLE_iff.mpr ⟨fun k ↦ ((a k).re : ℂ), fun k ↦ ((b k).re : ℂ), ?_⟩
  intro θ; rw [hψab θ, Complex.re_sum, Complex.ofReal_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [show (k : ℂ) * (θ : ℂ) = ((k * θ : ℝ) : ℂ) by push_cast; rfl,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Complex.add_re, Complex.mul_re, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, Complex.ofReal_re, Complex.ofReal_im]
  push_cast; ring

/-- Complex algebraic Chebyshev norming inequality on `[a, b]` (`ν ≥ 1`, `m > 1`). -/
theorem sSup_norm_eval_le_algChebyshevMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    {ν : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m) {φ : ℂ[X]} (hφ : φ.natDegree ≤ ν) :
    sSup ((fun t : ℝ ↦ ‖φ.eval (t : ℂ)‖) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun t : ℝ ↦ ‖φ.eval (t : ℂ)‖) '' (algChebyshevMesh kind a b m ν : Set ℝ)) := by
  rw [algChebyshevMesh_def]
  have hN := Nat.le_ceil (m * (ν : ℝ))
  have hνr : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.mpr hν
  have hN1 : 1 ≤ ⌈m * (ν : ℝ)⌉₊ := by
    exact_mod_cast (lt_of_lt_of_le (by nlinarith : (1 : ℝ) < m * (ν : ℝ)) hN).le
  have hS_ne : (algIntervalMesh kind a b ⌈m * (ν : ℝ)⌉₊).Nonempty := by
    rw [algIntervalMesh_def]; exact (chebyshevNodes_nonempty kind hN1).image _
  refine sSup_norm_Icc_le_of_re_sSup_le hab (chebyshevMeshConst_pos hm).le hS_ne
    (φ.continuous.comp Complex.continuous_ofReal).continuousOn fun u _ ↦ ?_
  let ψ : ℂ[X] := Polynomial.C u * φ
  have heq : (fun t : ℝ ↦ |(u * φ.eval (t : ℂ)).re|) = fun t ↦ |(realPartPoly ν ψ).eval t| := by
    ext t; rw [eval_realPartPoly ((Polynomial.natDegree_C_mul_le u φ).trans hφ) t]; simp
  rw [heq, algIntervalMesh_def]
  cases kind with
  | zeros =>
    simpa [chebyshevNodes_zeros] using sSup_abs_eval_Icc_le_image_affine_chebyshevZeroPoints
      hab hν hm hN (natDegree_realPartPoly_le ν ψ)
  | extrema =>
    simpa [chebyshevNodes_extrema] using sSup_abs_eval_Icc_le_image_affine_chebyshevExtremaPoints
      hab hν hm hN (natDegree_realPartPoly_le ν ψ)

/-- Integer oversampling specialization (`N = m * ν`) of algebraic Chebyshev norming. -/
theorem sSup_norm_eval_le_algIntervalMesh_nat (kind : ChebyshevNodeKind) {a b : ℝ}
    (hab : a ≤ b) {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m) {φ : ℂ[X]} (hφ : φ.natDegree ≤ ν) :
    sSup ((fun t : ℝ ↦ ‖φ.eval (t : ℂ)‖) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun t : ℝ ↦ ‖φ.eval (t : ℂ)‖) '' (algIntervalMesh kind a b (m * ν) : Set ℝ)) := by
  rw [← algChebyshevMesh_natCast]
  exact sSup_norm_eval_le_algChebyshevMesh kind hab hν (Nat.one_lt_cast.mpr hm) hφ

/-- Complex subperiodic trigonometric Chebyshev norming inequality on `[a, b]`. -/
theorem sSup_norm_le_trigChebyshevMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) {ν : ℕ} {m : ℝ} (hν : 1 ≤ ν) (hm : 1 < m)
    {φ : ℝ → ℂ} (hφ : Complex.IsTrigPolyDegLE ν φ) :
    sSup ((fun t : ℝ ↦ ‖φ t‖) '' Set.Icc a b) ≤ chebyshevMeshConst m *
      sSup ((fun t : ℝ ↦ ‖φ t‖) '' (trigChebyshevMesh kind a b m ν : Set ℝ)) := by
  rw [trigChebyshevMesh_def]
  have hN := Nat.le_ceil (2 * m * (ν : ℝ))
  have hνr : (1 : ℝ) ≤ (ν : ℝ) := Nat.one_le_cast.mpr hν
  have hN1 : 1 ≤ ⌈2 * m * (ν : ℝ)⌉₊ := by
    exact_mod_cast (lt_of_lt_of_le (by nlinarith : (1 : ℝ) < 2 * m * (ν : ℝ)) hN).le
  have hS_ne : (trigIntervalMesh kind a b ⌈2 * m * (ν : ℝ)⌉₊).Nonempty := by
    rw [trigIntervalMesh_def]; exact (chebyshevNodes_nonempty kind hN1).image _
  refine sSup_norm_Icc_le_of_re_sSup_le hab (chebyshevMeshConst_pos hm).le hS_ne
    (continuous_of_isTrigPolyDegLE hφ).continuousOn fun u _ ↦ ?_
  have hre_trig := isTrigPolyDegLE_re (hφ.smul u)
  rw [trigIntervalMesh_def]
  cases kind with
  | zeros =>
    simpa [chebyshevNodes_zeros] using
      sSup_abs_Icc_le_image_subperiodic_trig_chebyshevZeroPoints hab hlen hν hm hN hre_trig
  | extrema =>
    simpa [chebyshevNodes_extrema] using
      sSup_abs_Icc_le_image_subperiodic_trig_chebyshevExtremaPoints hab hlen hν hm hN hre_trig

/-- Integer oversampling specialization (`N = 2 * m * ν`) of subperiodic trigonometric norming. -/
theorem sSup_norm_le_trigIntervalMesh_nat (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) {ν m : ℕ} (hν : 1 ≤ ν) (hm : 1 < m)
    {φ : ℝ → ℂ} (hφ : Complex.IsTrigPolyDegLE ν φ) :
    sSup ((fun t : ℝ ↦ ‖φ t‖) '' Set.Icc a b) ≤ chebyshevMeshConst (m : ℝ) *
      sSup ((fun t : ℝ ↦ ‖φ t‖) '' (trigIntervalMesh kind a b (2 * m * ν) : Set ℝ)) := by
  rw [← trigChebyshevMesh_natCast]
  exact sSup_norm_le_trigChebyshevMesh kind hab hlen hν (Nat.one_lt_cast.mpr hm) hφ

/-! ### 3. Optimal Admissible Meshes on Parametric Algebraic and Trigonometric Curves -/

/-- Degree bound `(p.comp q).natDegree ≤ n * k` for `p ∈ ℙ_n(ℂ)` and `q.natDegree ≤ k`. -/
theorem natDegree_comp_le_mul {n k : ℕ} {p q : ℂ[X]}
    (hp : p ∈ Polynomial.degreeLE ℂ n) (hq : q.natDegree ≤ k) : (p.comp q).natDegree ≤ n * k :=
  Polynomial.natDegree_comp_le.trans
    (Nat.mul_le_mul (Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)) hq)

/-- Composition of `p ∈ ℙ_n(ℂ)` with a trigonometric polynomial of degree `≤ k` has degree
`≤ n * k`. -/
theorem isTrigPolyDegLE_eval_comp {n k : ℕ} {p : ℂ[X]}
    (hp : p ∈ Polynomial.degreeLE ℂ n) {z : ℝ → ℂ} (hz : Complex.IsTrigPolyDegLE k z) :
    Complex.IsTrigPolyDegLE (n * k) (fun t ↦ p.eval (z t)) := by
  have hp_nat := Polynomial.natDegree_le_of_degree_le (Polynomial.mem_degreeLE.mp hp)
  refine (Complex.isTrigPolyDegLE_finsetSum (Finset.range (n + 1))
    (F := fun i t ↦ p.coeff i * z t ^ i) fun i hi ↦ ?_).congr fun t ↦
      (Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp_nat) (z t)).symm
  exact ((hz.pow i).mono (Nat.mul_le_mul_right k
    (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)))).smul (p.coeff i)

/-- The image of `[a, b]` under any continuous map taking two distinct values on `[a, b]` is
polynomially determining. -/
theorem isPolynomiallyDetermining_image_Icc_of_ne {a b : ℝ} {f : ℝ → ℂ}
    (hf : ContinuousOn f (Set.Icc a b))
    (hne : ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, f t₁ ≠ f t₂) :
    IsPolynomiallyDetermining (f '' Set.Icc a b) := by
  rcases hne with ⟨t₁, ht₁, t₂, ht₂, hf12⟩
  let g : ℂ → ℝ := fun w ↦ ((w - f t₁) / (f t₂ - f t₁)).re
  have hpre : IsPreconnected (g '' (f '' Set.Icc a b)) :=
    (isPreconnected_Icc.image f hf).image g (by fun_prop : Continuous g).continuousOn
  have h0 : (0 : ℝ) ∈ g '' (f '' Set.Icc a b) := ⟨f t₁, ⟨t₁, ht₁, rfl⟩, by simp [g]⟩
  have h1 : (1 : ℝ) ∈ g '' (f '' Set.Icc a b) :=
    ⟨f t₂, ⟨t₂, ht₂, rfl⟩, by simp [g, div_self (sub_ne_zero.mpr hf12.symm)]⟩
  exact isPolynomiallyDetermining_of_infinite
    (((Set.Icc_infinite zero_lt_one).mono (hpre.Icc_subset h0 h1)).of_image g)

private lemma exists_ne_eval_Icc_of_pos_natDegree {a b : ℝ} (hab : a < b) {q : ℂ[X]}
    (hq : 1 ≤ q.natDegree) :
    ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, q.eval (t₁ : ℂ) ≠ q.eval (t₂ : ℂ) := by
  by_contra hconst; push Not at hconst
  have hinf := (Set.Icc_infinite hab).image Complex.ofReal_injective.injOn
  have hzero : q - Polynomial.C (q.eval (a : ℂ)) = 0 :=
    isPolynomiallyDetermining_iff.mp (isPolynomiallyDetermining_of_infinite hinf) _
      fun _ ⟨t, ht, hEq⟩ ↦ by
        rw [← hEq]; simp [hconst t ht a ⟨le_rfl, hab.le⟩]
  rw [sub_eq_zero.mp hzero, Polynomial.natDegree_C] at hq; omega

/-- Every complex polynomial `q` of degree `≥ 1` is nonconstant on `[a, b]` when `a < b`. -/
theorem isNonconstantOnInterval_algebraic (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a < b)
    (k : ℕ) {q : ℂ[X]} (hq : 1 ≤ q.natDegree) :
    IsNonconstantOnInterval (.algebraic kind a b k q) := by
  rw [isNonconstantOnInterval_def]; simpa using exists_ne_eval_Icc_of_pos_natDegree hab hq

/-- The trace `algCurveImage a b q` (`a < b`, `q.natDegree ≥ 1`) is polynomially determining. -/
theorem algCurveImage_polynomiallyDetermining {a b : ℝ} (hab : a < b) {q : ℂ[X]}
    (hq : 1 ≤ q.natDegree) : IsPolynomiallyDetermining (algCurveImage a b q) := by
  rw [algCurveImage_def]
  exact isPolynomiallyDetermining_image_Icc_of_ne
    (q.continuous.comp Complex.continuous_ofReal).continuousOn
    (exists_ne_eval_Icc_of_pos_natDegree hab hq)

private lemma exists_ne_trigPoly_Icc {a b : ℝ} (hab : a < b) {k : ℕ} {z : ℝ → ℂ}
    (hz : Complex.IsTrigPolyDegLE k z) (hnc : ¬ Complex.IsTrigPolyDegLE 0 z) :
    ∃ t₁ ∈ Set.Icc a b, ∃ t₂ ∈ Set.Icc a b, z t₁ ≠ z t₂ := by
  by_contra hconst; push Not at hconst
  obtain ⟨α, β, hgab⟩ := Complex.isTrigPolyDegLE_iff.mp
    ((hz.add (Complex.isTrigPolyDegLE_const (-z a) k)).congr fun _ ↦ (sub_eq_add_neg _ _).symm)
  let P : ℂ[X] := ∑ j ∈ Finset.range (k + 1),
    (Polynomial.C (α j / 2) * (Polynomial.X ^ (k + j) + Polynomial.X ^ (k - j)) +
      Polynomial.C (β j * Complex.I / 2) * (Polynomial.X ^ (k - j) - Polynomial.X ^ (k + j)))
  let E : ℝ → ℂ := fun θ ↦ Complex.exp ((θ : ℂ) * Complex.I)
  have hPE : ∀ θ : ℝ, P.eval (E θ) = E θ ^ k * (z θ - z a) := fun θ ↦ by
    rw [hgab θ, Finset.mul_sum, ← Polynomial.coe_evalRingHom, map_sum]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpos : E θ ^ (k + j) = E θ ^ k * Complex.exp ((j : ℂ) * (θ : ℂ) * Complex.I) := by
      simp only [E, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1; push_cast; ring
    have hneg : E θ ^ (k - j) = E θ ^ k * Complex.exp (-((j : ℂ) * (θ : ℂ)) * Complex.I) := by
      simp only [E, ← Complex.exp_nat_mul, ← Complex.exp_add]; congr 1
      rw [Nat.cast_sub hjk]; ring
    simp only [Polynomial.coe_evalRingHom, Polynomial.eval_add, Polynomial.eval_sub,
      Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_C, Polynomial.eval_X,
      hpos, hneg, Complex.cos, Complex.sin]; ring
  have hE_det : IsPolynomiallyDetermining (E '' Set.Icc a b) := by
    let t₂ : ℝ := min b (a + 1)
    refine isPolynomiallyDetermining_image_Icc_of_ne (by fun_prop)
      ⟨a, ⟨le_rfl, hab.le⟩, t₂, ⟨le_min hab.le (by linarith), min_le_left _ _⟩, fun heq ↦ ?_⟩
    have hexp_eq : E a * Complex.exp (((t₂ - a : ℝ) : ℂ) * Complex.I) = E a * 1 := by
      rw [mul_one]; nth_rw 2 [heq]; simp only [E, ← Complex.exp_add]; congr 1; push_cast; ring
    have him := congr_arg Complex.im (mul_left_cancel₀ (Complex.exp_ne_zero _) hexp_eq)
    rw [Complex.exp_ofReal_mul_I_im, Complex.one_im] at him
    exact (Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr (lt_min hab (by linarith)))
      (by linarith [min_le_right b (a + 1), Real.two_le_pi])).ne' him
  have hP0 : P = 0 := isPolynomiallyDetermining_iff.mp hE_det P fun _ ⟨θ, hθ, hEq⟩ ↦ by
    rw [← hEq, hPE θ, hconst θ hθ a ⟨le_rfl, hab.le⟩, sub_self, mul_zero]
  refine hnc (Complex.isTrigPolyDegLE_zero_iff.mpr ⟨z a, fun θ ↦ sub_eq_zero.mp ?_⟩)
  exact (mul_eq_zero.mp (by rw [← hPE θ, hP0, Polynomial.eval_zero])).resolve_left
    (pow_ne_zero k (Complex.exp_ne_zero _))

/-- Every non-constant trigonometric polynomial is nonconstant on `[a, b]` when `a < b`. -/
theorem isNonconstantOnInterval_trigonometric (kind : ChebyshevNodeKind) {a b : ℝ}
    (hab : a < b) {k : ℕ} {z : ℝ → ℂ} (hz : Complex.IsTrigPolyDegLE k z)
    (hnc : ¬ Complex.IsTrigPolyDegLE 0 z) :
    IsNonconstantOnInterval (.trigonometric kind a b k z) := by
  rw [isNonconstantOnInterval_def]; simpa using exists_ne_trigPoly_Icc hab hz hnc

/-- The trace `trigCurveImage a b z` of a non-constant trigonometric polynomial (`a < b`) is
polynomially determining. -/
theorem trigCurveImage_polynomiallyDetermining {a b : ℝ} (hab : a < b) {k : ℕ} {z : ℝ → ℂ}
    (hz : Complex.IsTrigPolyDegLE k z) (hnc : ¬ Complex.IsTrigPolyDegLE 0 z) :
    IsPolynomiallyDetermining (trigCurveImage a b z) := by
  rw [trigCurveImage_def]
  exact isPolynomiallyDetermining_image_Icc_of_ne (continuous_of_isTrigPolyDegLE hz).continuousOn
    (exists_ne_trigPoly_Icc hab hz hnc)

/-- Polynomial norming inequality `‖p‖_Γ ≤ c_m ‖p‖_{q(X_{nk}^m)}` on an algebraic curve. -/
theorem supNormOn_algCurveImage_le_algCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ}
    (hab : a ≤ b) {k : ℕ} (hk : 1 ≤ k) {q : ℂ[X]} (hq : q.natDegree ≤ k)
    {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    Set.supNormOn (algCurveImage a b q) p.eval ≤ chebyshevMeshConst m *
      Set.supNormOn (algCurveMesh kind a b m k q n : Set ℂ) p.eval := by
  rw [algCurveImage_def, algCurveMesh_def, Finset.coe_image, Set.supNormOn_def,
    Set.supNormOn_def, Set.image_image, Set.image_image,
    show (fun x : ℝ ↦ ‖p.eval (q.eval (x : ℂ))‖) = fun x : ℝ ↦ ‖(p.comp q).eval (x : ℂ)‖ from
      funext fun _ ↦ by rw [Polynomial.eval_comp]]
  exact sSup_norm_eval_le_algChebyshevMesh kind hab (Nat.mul_pos hn hk) hm
    (natDegree_comp_le_mul hp hq)

/-- `algCurveMesh` is degree-`n` norming on `algCurveImage` with constant `c_m`. -/
theorem isDegreeLENorming_algCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    {k : ℕ} (hk : 1 ≤ k) {q : ℂ[X]} (hq : q.natDegree ≤ k) {n : ℕ} (hn : 1 ≤ n)
    {m : ℝ} (hm : 1 < m) :
    IsDegreeLENorming (algCurveImage a b q) n (algCurveMesh kind a b m k q n)
      (chebyshevMeshConst m) :=
  isDegreeLENorming_iff.mpr ⟨by
    rw [algCurveMesh_def, algCurveImage_def, Finset.coe_image]
    exact Set.image_mono (algChebyshevMesh_subset_Icc kind hab m (n * k)),
    fun _ hp ↦ supNormOn_algCurveImage_le_algCurveMesh kind hab hk hq hn hm hp⟩

/-- Polynomial norming inequality `‖p‖_Γ ≤ c_m ‖p‖_{z(X_{nk}^m)}` on a trigonometric curve. -/
theorem supNormOn_trigCurveImage_le_trigCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ}
    (hab : a ≤ b) (hlen : b - a ≤ 2 * Real.pi) {k : ℕ} (hk : 1 ≤ k) {z : ℝ → ℂ}
    (hz : Complex.IsTrigPolyDegLE k z) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m)
    {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    Set.supNormOn (trigCurveImage a b z) p.eval ≤ chebyshevMeshConst m *
      Set.supNormOn (trigCurveMesh kind a b m k z n : Set ℂ) p.eval := by
  rw [trigCurveImage_def, trigCurveMesh_def, Finset.coe_image, Set.supNormOn_def,
    Set.supNormOn_def, Set.image_image, Set.image_image]
  exact sSup_norm_le_trigChebyshevMesh kind hab hlen (Nat.mul_pos hn hk) hm
    (isTrigPolyDegLE_eval_comp hp hz)

/-- `trigCurveMesh` is degree-`n` norming on `trigCurveImage` with constant `c_m`. -/
theorem isDegreeLENorming_trigCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a ≤ b)
    (hlen : b - a ≤ 2 * Real.pi) {k : ℕ} (hk : 1 ≤ k) {z : ℝ → ℂ}
    (hz : Complex.IsTrigPolyDegLE k z) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) :
    IsDegreeLENorming (trigCurveImage a b z) n (trigCurveMesh kind a b m k z n)
      (chebyshevMeshConst m) :=
  isDegreeLENorming_iff.mpr ⟨by
    rw [trigCurveMesh_def, trigCurveImage_def, Finset.coe_image]
    exact Set.image_mono (trigChebyshevMesh_subset_Icc kind hab hlen m (n * k)),
    fun _ hp ↦ supNormOn_trigCurveImage_le_trigCurveMesh kind hab hlen hk hz hn hm hp⟩

/-! ### 4. Parametric Arcs, Piecewise Curve Unions, Outer Boundary, and Polar Curves -/

/-- The planar trace of any well-formed `ParametricArc` is compact. -/
theorem isCompact_parametricArc_image {arc : ParametricArc} (harc : IsParametricArc arc) :
    IsCompact arc.image := by
  cases arc with
  | algebraic kind a b k q =>
    rw [ParametricArc.image_algebraic, algCurveImage_def]; exact isCompact_Icc.image (by fun_prop)
  | trigonometric kind a b k z =>
    rw [ParametricArc.image_trigonometric, trigCurveImage_def]
    exact isCompact_Icc.image (continuous_of_isTrigPolyDegLE
      (isParametricArc_trigonometric.mp harc).2.2.2)

/-- `arc.mesh m n` is degree-`n` norming on `arc.image` with constant `chebyshevMeshConst m`. -/
theorem isDegreeLENorming_parametricArc {arc : ParametricArc} (harc : IsParametricArc arc)
    {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) :
    IsDegreeLENorming arc.image n (arc.mesh m n) (chebyshevMeshConst m) := by
  cases arc with
  | algebraic kind a b k q =>
    rcases isParametricArc_algebraic.mp harc with ⟨hab, hk, hq⟩
    simpa using isDegreeLENorming_algCurveMesh kind hab hk hq hn hm
  | trigonometric kind a b k z =>
    rcases isParametricArc_trigonometric.mp harc with ⟨hab, hlen, hk, hz⟩
    simpa using isDegreeLENorming_trigCurveMesh kind hab hlen hk hz hn hm

private lemma card_parametricArc_mesh_le (arc : ParametricArc) {m : ℝ} (hm : 0 ≤ m)
    {n : ℕ} (hn : 1 ≤ n) :
    ((arc.mesh m n).card : ℝ) ≤ (2 * m * (arc.degBound : ℝ) + 2) * (n : ℝ) := by
  have hn_cast : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  cases arc with
  | algebraic kind a b k q =>
    rw [ParametricArc.mesh_algebraic, ParametricArc.degBound_algebraic, algCurveMesh_def]
    have h1 := (Nat.cast_le.mpr (Finset.card_image_le (f := fun t : ℝ ↦ q.eval (t : ℂ)))).trans
      (card_algChebyshevMesh_le kind a b hm (n * k))
    have hnk : (0 : ℝ) ≤ (n : ℝ) * (k : ℝ) := by positivity
    push_cast at h1; ring_nf at h1 ⊢; linarith [mul_nonneg hm hnk]
  | trigonometric kind a b k z =>
    rw [ParametricArc.mesh_trigonometric, ParametricArc.degBound_trigonometric, trigCurveMesh_def]
    have h1 := (Nat.cast_le.mpr (Finset.card_image_le (f := z))).trans
      (card_trigChebyshevMesh_le kind a b hm (n * k))
    push_cast at h1; ring_nf at h1 ⊢; linarith

/-- Optimal admissible Chebyshev mesh on any well-formed nonconstant `ParametricArc`. -/
theorem isOptimalAdmissibleMesh_parametricArc {arc : ParametricArc}
    (harc : IsParametricArc arc) (hnc : IsNonconstantOnInterval arc) {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh arc.image (arc.mesh m) (chebyshevMeshConst m) := by
  have hdet : IsPolynomiallyDetermining arc.image := by
    rw [isNonconstantOnInterval_def] at hnc
    cases arc with
    | algebraic kind a b k q =>
      simpa [algCurveImage_def] using
        isPolynomiallyDetermining_image_Icc_of_ne (by fun_prop) (by simpa using hnc)
    | trigonometric kind a b k z =>
      simpa [trigCurveImage_def] using isPolynomiallyDetermining_image_Icc_of_ne
        (continuous_of_isTrigPolyDegLE (isParametricArc_trigonometric.mp harc).2.2.2).continuousOn
        (by simpa using hnc)
  exact isOptimalAdmissibleMesh_iff.mpr <| isAdmissibleMesh_iff.mpr
    ⟨isCompact_parametricArc_image harc, hdet, chebyshevMeshConst_pos hm, le_rfl,
      fun n hn ↦ isDegreeLENorming_parametricArc harc hn hm,
      2 * m * (arc.degBound : ℝ) + 2, by positivity, fun n hn ↦ by
        rw [Real.rpow_one]; exact card_parametricArc_mesh_le arc (zero_lt_one.trans hm).le hn⟩

/-- Optimal admissible Chebyshev mesh on an algebraic curve (`a < b`, `1 ≤ q.natDegree`). -/
theorem isOptimalAdmissibleMesh_algCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a < b)
    {k : ℕ} {q : ℂ[X]} (hq_pos : 1 ≤ q.natDegree) (hq : q.natDegree ≤ k) {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh (algCurveImage a b q) (algCurveMesh kind a b m k q)
      (chebyshevMeshConst m) := by
  rw [← ParametricArc.image_algebraic kind a b k q,
    ← funext (ParametricArc.mesh_algebraic kind a b k q m)]
  exact isOptimalAdmissibleMesh_parametricArc
    (isParametricArc_algebraic.mpr ⟨hab.le, hq_pos.trans hq, hq⟩)
    (isNonconstantOnInterval_algebraic kind hab k hq_pos) hm

/-- Optimal admissible Chebyshev mesh on a non-constant trigonometric curve (`a < b`). -/
theorem isOptimalAdmissibleMesh_trigCurveMesh (kind : ChebyshevNodeKind) {a b : ℝ} (hab : a < b)
    (hlen : b - a ≤ 2 * Real.pi) {k : ℕ} {z : ℝ → ℂ}
    (hz : Complex.IsTrigPolyDegLE k z) (hnc : ¬ Complex.IsTrigPolyDegLE 0 z)
    {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh (trigCurveImage a b z) (trigCurveMesh kind a b m k z)
      (chebyshevMeshConst m) := by
  have hk : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ hnc (hk0 ▸ hz)
  rw [← ParametricArc.image_trigonometric kind a b k z,
    ← funext (ParametricArc.mesh_trigonometric kind a b k z m)]
  exact isOptimalAdmissibleMesh_parametricArc
    (isParametricArc_trigonometric.mpr ⟨hab.le, hlen, hk, hz⟩)
    (isNonconstantOnInterval_trigonometric kind hab hz hnc) hm

/-- Compactness of a finite piecewise curve union `piecewiseCurveImage J arcs`. -/
theorem isCompact_piecewiseCurveImage {ι : Type*} {J : Finset ι} {arcs : ι → ParametricArc}
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j)) : IsCompact (piecewiseCurveImage J arcs) := by
  rw [piecewiseCurveImage_def]
  exact J.finite_toSet.isCompact_biUnion fun j hj ↦ isCompact_parametricArc_image (harcs j hj)

/-- Degree-`n` norming property of `piecewiseChebyshevMesh` on `piecewiseCurveImage`. -/
theorem isDegreeLENorming_piecewiseChebyshevMesh {ι : Type*} {J : Finset ι}
    {arcs : ι → ParametricArc} (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) :
    IsDegreeLENorming (piecewiseCurveImage J arcs) n (piecewiseChebyshevMesh J arcs m n)
      (chebyshevMeshConst m) := by
  rw [piecewiseCurveImage_def, piecewiseChebyshevMesh_def]
  exact IsDegreeLENorming.biUnion (chebyshevMeshConst_pos hm).le
    (fun j hj ↦ isCompact_parametricArc_image (harcs j hj))
    (fun j hj ↦ isDegreeLENorming_parametricArc (harcs j hj) hn hm)

/-- Polynomial norming inequality `‖p‖_Γ ≤ c_m ‖p‖_{Z_n^m}` on a finite arc union. -/
theorem supNormOn_piecewiseCurveImage_le_piecewiseChebyshevMesh {ι : Type*} {J : Finset ι}
    {arcs : ι → ParametricArc} (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) {p : ℂ[X]} (hp : p ∈ Polynomial.degreeLE ℂ n) :
    Set.supNormOn (piecewiseCurveImage J arcs) p.eval ≤ chebyshevMeshConst m *
      Set.supNormOn (piecewiseChebyshevMesh J arcs m n : Set ℂ) p.eval :=
  (isDegreeLENorming_iff.mp (isDegreeLENorming_piecewiseChebyshevMesh harcs hn hm)).2 p hp

/-- Optimal admissible Chebyshev mesh on a finite arc union containing a nonconstant arc. -/
theorem isOptimalAdmissibleMesh_piecewiseChebyshevMesh {ι : Type*} {J : Finset ι}
    {arcs : ι → ParametricArc} (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hnc : ∃ j₀ ∈ J, IsNonconstantOnInterval (arcs j₀)) {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh (piecewiseCurveImage J arcs) (piecewiseChebyshevMesh J arcs m)
      (chebyshevMeshConst m) := by
  rcases hnc with ⟨j₀, hj₀, hnc₀⟩
  have hm0 : 0 ≤ m := (zero_lt_one.trans hm).le
  have hdet : IsPolynomiallyDetermining (piecewiseCurveImage J arcs) := by
    rw [piecewiseCurveImage_def]
    exact ((isAdmissibleMesh_iff.mp (isOptimalAdmissibleMesh_iff.mp
      (isOptimalAdmissibleMesh_parametricArc (harcs j₀ hj₀) hnc₀ hm))).2.1).mono
      (Set.subset_biUnion_of_mem (u := fun j ↦ (arcs j).image) hj₀)
  refine isOptimalAdmissibleMesh_iff.mpr (isAdmissibleMesh_iff.mpr
    ⟨isCompact_piecewiseCurveImage harcs, hdet, chebyshevMeshConst_pos hm, le_rfl,
      fun n hn ↦ isDegreeLENorming_piecewiseChebyshevMesh harcs hn hm,
      ∑ j ∈ J, (2 * m * ((arcs j).degBound : ℝ) + 2),
      Finset.sum_pos (fun _ _ ↦ by positivity) ⟨j₀, hj₀⟩, fun n hn ↦ ?_⟩)
  rw [Real.rpow_one, piecewiseChebyshevMesh_def]
  have hsum := Finset.sum_le_sum fun j (_ : j ∈ J) ↦ card_parametricArc_mesh_le (arcs j) hm0 hn
  exact ((Nat.cast_le.mpr Finset.card_biUnion_le).trans (by push_cast; exact hsum)).trans_eq
    (Finset.sum_mul J _ (n : ℝ)).symm

/-- Transfer of `IsDegreeLENorming` from `Γ` to any compact `K ⊆ ℂ` with `∂K_out ⊆ Γ ⊆ K`. -/
theorem IsDegreeLENorming.of_outerBoundary_subset {K Γ : Set ℂ} {n : ℕ} {Z : Finset ℂ} {c : ℝ}
    (hZ : IsDegreeLENorming Γ n Z c) (hK : IsCompact K) (hΓ : IsCompact Γ)
    (hout : Complex.outerBoundary K ⊆ Γ) (hsub : Γ ⊆ K) : IsDegreeLENorming K n Z c := by
  rcases isDegreeLENorming_iff.mp hZ with ⟨hZsub, hZnorm⟩
  refine isDegreeLENorming_iff.mpr ⟨hZsub.trans hsub, fun p hp ↦ ?_⟩
  rcases K.eq_empty_or_nonempty with rfl | hKne
  · rw [Set.eq_empty_of_subset hZsub (Set.eq_empty_of_subset hsub rfl),
      Set.supNormOn_empty, mul_zero]
  · exact (Complex.supNormOn_eval_eq_outerBoundary hK hKne p).trans_le <|
      (Set.supNormOn_mono hout (Set.bddAbove_norm_image_of_isCompact hΓ
        p.continuous.continuousOn)).trans (hZnorm p hp)

/-- Transfer of `IsAdmissibleMesh` from `Γ` to any compact `K ⊆ ℂ` with `∂K_out ⊆ Γ ⊆ K`. -/
theorem IsAdmissibleMesh.of_outerBoundary_subset {K Γ : Set ℂ} {Z : ℕ → Finset ℂ} {c α : ℝ}
    (h : IsAdmissibleMesh Γ Z c α) (hK : IsCompact K)
    (hout : Complex.outerBoundary K ⊆ Γ) (hsub : Γ ⊆ K) : IsAdmissibleMesh K Z c α := by
  rcases isAdmissibleMesh_iff.mp h with ⟨hΓ, hdet, hc, hα, hnorm, hcard⟩
  exact isAdmissibleMesh_iff.mpr ⟨hK, hdet.mono hsub, hc, hα,
    fun n hn ↦ (hnorm n hn).of_outerBoundary_subset hK hΓ hout hsub, hcard⟩

/-- Transfer of `IsOptimalAdmissibleMesh` from `Γ` to any compact `K` with `∂K_out ⊆ Γ ⊆ K`. -/
theorem IsOptimalAdmissibleMesh.of_outerBoundary_subset {K Γ : Set ℂ} {Z : ℕ → Finset ℂ} {c : ℝ}
    (h : IsOptimalAdmissibleMesh Γ Z c) (hK : IsCompact K)
    (hout : Complex.outerBoundary K ⊆ Γ) (hsub : Γ ⊆ K) : IsOptimalAdmissibleMesh K Z c :=
  isOptimalAdmissibleMesh_iff.mpr
    ((isOptimalAdmissibleMesh_iff.mp h).of_outerBoundary_subset hK hout hsub)

/-- Degree-`n` norming of `piecewiseChebyshevMesh` on compact `K` with `∂K_out ⊆ Γ ⊆ K`. -/
theorem isDegreeLENorming_of_outerBoundary_subset_piecewiseCurve {ι : Type*} {K : Set ℂ}
    (hK : IsCompact K) {J : Finset ι} {arcs : ι → ParametricArc}
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) {n : ℕ} (hn : 1 ≤ n) {m : ℝ} (hm : 1 < m) :
    IsDegreeLENorming K n (piecewiseChebyshevMesh J arcs m n) (chebyshevMeshConst m) :=
  (isDegreeLENorming_piecewiseChebyshevMesh harcs hn hm).of_outerBoundary_subset
    hK (isCompact_piecewiseCurveImage harcs) hout hsub

/-- Optimal admissible Chebyshev mesh on compact `K` with `∂K_out ⊆ Γ ⊆ K` and a nonconstant
arc. -/
theorem isOptimalAdmissibleMesh_of_outerBoundary_subset_piecewiseCurve {ι : Type*} {K : Set ℂ}
    (hK : IsCompact K) {J : Finset ι} {arcs : ι → ParametricArc}
    (harcs : ∀ j ∈ J, IsParametricArc (arcs j))
    (hnc : ∃ j₀ ∈ J, IsNonconstantOnInterval (arcs j₀))
    (hout : Complex.outerBoundary K ⊆ piecewiseCurveImage J arcs)
    (hsub : piecewiseCurveImage J arcs ⊆ K) {m : ℝ} (hm : 1 < m) :
    IsOptimalAdmissibleMesh K (piecewiseChebyshevMesh J arcs m) (chebyshevMeshConst m) :=
  (isOptimalAdmissibleMesh_piecewiseChebyshevMesh harcs hnc hm).of_outerBoundary_subset
    hK hout hsub

/-- A polar curve `θ ↦ r(θ) (cos θ + i sin θ)` whose radial profile `r : ℝ → ℂ` has
trigonometric degree at most `d` has complex trigonometric degree at most `d + 1`. -/
theorem isTrigPolyDegLE_polarCurve {d : ℕ} {r : ℝ → ℂ} (hr : Complex.IsTrigPolyDegLE d r) :
    Complex.IsTrigPolyDegLE (d + 1)
      (fun θ : ℝ ↦ r θ * ((Real.cos θ : ℂ) + Complex.I * (Real.sin θ : ℂ))) :=
  hr.mul ((Complex.isTrigPolyDegLE_cos_sin (le_rfl : 1 ≤ 1) 1 Complex.I).congr fun _ ↦ by
    simp [Complex.ofReal_cos, Complex.ofReal_sin])

end Papers.arxiv_2311_06511
end
