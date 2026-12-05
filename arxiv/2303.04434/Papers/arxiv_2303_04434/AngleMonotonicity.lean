module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleš Vavpetič, Emil Žagar, "Optimal
   approximation of spherical squares by tensor product quadratic B\'ezier patches",
   arXiv:2303.04434 (v1), https://arxiv.org/abs/2303.04434. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_04434.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue

/-!
# Monotonicity, Domination, and Side-Error Equioscillation on the Angle Set

This module formalizes the compactness and extremum helpers on `[-1, 1]` and `∠`, together with
Lemmas 3.1–3.2 and Corollary 3.3 (`lem:monotonicity_fs_fd`, `lem:f_s>f_d`,
`eq:fs_on_boundary_of_I`, `col:fs_equioscillates`) from Section 3 of `arXiv:2303.04434v1`.

## Main declarations

* `Papers.«arxiv-2303.04434».hasDerivAt_sideError_alpha`,
  `Papers.«arxiv-2303.04434».hasDerivAt_diagonalError_alpha`,
  `Papers.«arxiv-2303.04434».hasDerivAt_diagonalError_beta`,
  `Papers.«arxiv-2303.04434».strictMonoOn_sideError_alpha`,
  `Papers.«arxiv-2303.04434».strictMonoOn_diagonalError_alpha`,
  `Papers.«arxiv-2303.04434».strictMonoOn_diagonalError_beta`: partial derivatives and strict
  monotonicity of `f_s` and `f_d` in `α` and `β` (Lemma 3.1).
* `Papers.«arxiv-2303.04434».diagonalError_lt_sideError` and
  `Papers.«arxiv-2303.04434».diagonalError_le_sideError`: pointwise domination `f_d < f_s` on
  `(0, 1)` when `α ∈ [1/2, 1/(2 - 2a^2)]` and `f_d(0, α, β) ≤ f_s(0, α)` (Lemma 3.2).
* `Papers.«arxiv-2303.04434».equioscillationAlpha`,
  `Papers.«arxiv-2303.04434».sideError_equioscillates`, and
  `Papers.«arxiv-2303.04434».col_fs_equioscillates`: existence and uniqueness of the side-error
  equioscillation parameter `α_e` and non-optimality of `α_e` (Corollary 3.3).

## Source correspondence

* Section 3 (`lem:monotonicity_fs_fd`, `lem:f_s>f_d`, `eq:fs_on_boundary_of_I`,
  `col:fs_equioscillates`) of `arXiv:2303.04434v1`.
-/

public section

namespace Papers.arxiv_2303_04434

/-! ### Compactness, Symmetry, and Extremum Helpers on `[-1, 1]` and `∠` -/

lemma unitIcc_nonempty : (Set.Icc (-1 : ℝ) 1).Nonempty := ⟨0, by norm_num⟩

lemma continuous_sideError (a α : ℝ) : Continuous (sideError a α) := by
  rw [sideError_def]; fun_prop

lemma continuous_diagonalError (a α β : ℝ) : Continuous (diagonalError a α β) := by
  rw [diagonalError_def]; fun_prop

lemma sideError_abs (a α u : ℝ) : sideError a α |u| = sideError a α u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, sideError_neg]

lemma diagonalError_abs (a α β u : ℝ) : diagonalError a α β |u| = diagonalError a α β u := by
  rcases abs_cases u with ⟨h, _⟩ | ⟨h, _⟩
  · rw [h]
  · rw [h, diagonalError_neg]

lemma even_le_on_Icc {f g : ℝ → ℝ} (hf : ∀ u, f (-u) = f u) (hg : ∀ u, g (-u) = g u)
    (h0 : f 0 ≤ g 0) (h1 : f 1 ≤ g 1) (hoo : ∀ u ∈ Set.Ioo (0 : ℝ) 1, f u ≤ g u) :
    ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≤ g u := by
  suffices h : ∀ v ∈ Set.Icc (0 : ℝ) 1, f v ≤ g v by
    intro u hu
    rcases le_or_gt 0 u with hu0 | hu0
    · exact h u ⟨hu0, hu.2⟩
    · rw [← hf u, ← hg u]; exact h (-u) ⟨by linarith, by linarith [hu.1]⟩
  intro v hv
  rcases eq_or_lt_of_le hv.1 with rfl | hv0
  · exact h0
  · rcases eq_or_lt_of_le hv.2 with rfl | hv1
    · exact h1
    · exact hoo v ⟨hv0, hv1⟩

lemma bddBelow_image_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    BddBelow (f '' Set.Icc (-1 : ℝ) 1) := (isCompact_Icc.image hf).bddBelow

lemma bddAbove_image_Icc {f : ℝ → ℝ} (hf : Continuous f) :
    BddAbove (f '' Set.Icc (-1 : ℝ) 1) := (isCompact_Icc.image hf).bddAbove

lemma exists_mem_Icc_eq_sInf {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, f u = sInf (f '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u, hu, hmin⟩ := isCompact_Icc.exists_isMinOn unitIcc_nonempty hf.continuousOn
  exact ⟨u, hu, le_antisymm
    (le_csInf (unitIcc_nonempty.image f) (by rintro _ ⟨v, hv, rfl⟩; exact hmin hv))
    (csInf_le (bddBelow_image_Icc hf) ⟨u, hu, rfl⟩)⟩

lemma exists_mem_Icc_eq_sSup {f : ℝ → ℝ} (hf : Continuous f) :
    ∃ u ∈ Set.Icc (-1 : ℝ) 1, f u = sSup (f '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn unitIcc_nonempty hf.continuousOn
  exact ⟨u, hu, le_antisymm
    (le_csSup (bddAbove_image_Icc hf) ⟨u, hu, rfl⟩)
    (csSup_le (unitIcc_nonempty.image f) (by rintro _ ⟨v, hv, rfl⟩; exact hmax hv))⟩

lemma exists_Ioo_sInf_Icc {f : ℝ → ℝ} (hf : Continuous f)
    (h1 : sInf (f '' Set.Icc (-1 : ℝ) 1) < f (-1))
    (h2 : sInf (f '' Set.Icc (-1 : ℝ) 1) < f 1) :
    ∃ u ∈ Set.Ioo (-1 : ℝ) 1, f u = sInf (f '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u, hu, hmin⟩ := exists_mem_Icc_eq_sInf hf
  refine ⟨u, ⟨?_, ?_⟩, hmin⟩
  · rcases eq_or_lt_of_le hu.1 with rfl | hlt
    · linarith
    · exact hlt
  · rcases eq_or_lt_of_le hu.2 with rfl | hlt
    · linarith
    · exact hlt

lemma sInf_le_apply {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    sInf (f '' Set.Icc (-1 : ℝ) 1) ≤ f u := csInf_le (bddBelow_image_Icc hf) ⟨u, hu, rfl⟩

lemma apply_le_sSup {f : ℝ → ℝ} (hf : Continuous f) (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    f u ≤ sSup (f '' Set.Icc (-1 : ℝ) 1) := le_csSup (bddAbove_image_Icc hf) ⟨u, hu, rfl⟩

lemma sInf_le_sInf_of_forall_le {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (hle : ∀ u ∈ Set.Icc (-1 : ℝ) 1, f u ≤ g u) :
    sInf (f '' Set.Icc (-1 : ℝ) 1) ≤ sInf (g '' Set.Icc (-1 : ℝ) 1) := by
  obtain ⟨u, hu, hmin⟩ := exists_mem_Icc_eq_sInf hg
  rw [← hmin]; exact le_trans (sInf_le_apply hf u hu) (hle u hu)

lemma sSup_abs_eq_max {f : ℝ → ℝ} (hf : Continuous f) :
    sSup ((fun u ↦ |f u|) '' Set.Icc (-1 : ℝ) 1) =
      max (-sInf (f '' Set.Icc (-1 : ℝ) 1)) (sSup (f '' Set.Icc (-1 : ℝ) 1)) := by
  have habs : Continuous (fun u ↦ |f u|) := hf.abs
  refine le_antisymm ?_ ?_
  · refine csSup_le (unitIcc_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; dsimp only
    rcases abs_cases (f u) with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]; exact le_max_of_le_right (apply_le_sSup hf u hu)
    · rw [h]; exact le_max_of_le_left (neg_le_neg (sInf_le_apply hf u hu))
  · refine max_le ?_ ?_
    · obtain ⟨u, hu, hmin⟩ := exists_mem_Icc_eq_sInf hf
      rw [← hmin]; exact le_trans (neg_le_abs (f u)) (apply_le_sSup habs u hu)
    · obtain ⟨u, hu, hmax⟩ := exists_mem_Icc_eq_sSup hf
      rw [← hmax]; exact le_trans (le_abs_self (f u)) (apply_le_sSup habs u hu)

lemma continuous_sInf_Icc {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    {g : X → ℝ → ℝ} (hg : Continuous (fun q : ℝ × X ↦ g q.2 q.1)) :
    Continuous (fun t ↦ sInf ((g t) '' Set.Icc (-1 : ℝ) 1)) := by
  refine continuous_iff_seqContinuous.mpr fun x y hxy ↦ ?_
  have hcont_t : ∀ t, Continuous (g t) := fun t ↦ hg.comp (continuous_id.prodMk continuous_const)
  rw [tendsto_order]; refine ⟨fun b hb ↦ ?_, fun b hb ↦ ?_⟩
  · have hopen : IsOpen {p : ℝ × X | b < g p.2 p.1} := isOpen_lt continuous_const hg
    have hsub : Set.Icc (-1 : ℝ) 1 ×ˢ {y} ⊆ {p : ℝ × X | b < g p.2 p.1} := by
      rintro ⟨u, t⟩ ⟨hu, ht⟩
      obtain rfl : t = y := ht
      exact lt_of_lt_of_le hb (sInf_le_apply (hcont_t t) u hu)
    obtain ⟨U, V, _, hV, hIU, hyV, hUV⟩ :=
      generalized_tube_lemma isCompact_Icc isCompact_singleton hopen hsub
    filter_upwards [hxy.eventually (hV.mem_nhds (hyV rfl))] with n hn
    obtain ⟨u, hu, hmin⟩ := exists_mem_Icc_eq_sInf (hcont_t (x n))
    change b < sInf (g (x n) '' Set.Icc (-1 : ℝ) 1)
    rw [← hmin]
    exact @hUV (u, x n) ⟨hIU hu, hn⟩
  · obtain ⟨u, hu, hmin⟩ := exists_mem_Icc_eq_sInf (hcont_t y)
    have hlim : Filter.Tendsto (fun n ↦ g (x n) u) Filter.atTop (nhds (g y u)) :=
      ((hg.comp (continuous_const.prodMk continuous_id)).tendsto y).comp hxy
    rw [hmin] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds hb)] with n hn
    exact lt_of_le_of_lt (sInf_le_apply (hcont_t (x n)) u hu) hn

lemma continuous_sSup_Icc {X : Type*} [TopologicalSpace X] [SequentialSpace X]
    {g : X → ℝ → ℝ} (hg : Continuous (fun q : ℝ × X ↦ g q.2 q.1)) :
    Continuous (fun t ↦ sSup ((g t) '' Set.Icc (-1 : ℝ) 1)) := by
  have hcont_t : ∀ t, Continuous (g t) := fun t ↦ hg.comp (continuous_id.prodMk continuous_const)
  have heq : (fun t ↦ sSup ((g t) '' Set.Icc (-1 : ℝ) 1)) =
      (fun t ↦ -sInf ((fun s u ↦ -g s u) t '' Set.Icc (-1 : ℝ) 1)) := by
    ext t; refine le_antisymm ?_ ?_
    · refine csSup_le (unitIcc_nonempty.image _) ?_
      rintro _ ⟨u, hu, rfl⟩; exact le_neg_of_le_neg (sInf_le_apply (hcont_t t).neg u hu)
    · refine neg_le_of_neg_le (le_csInf (unitIcc_nonempty.image _) ?_)
      rintro _ ⟨u, hu, rfl⟩; exact neg_le_neg (apply_le_sSup (hcont_t t) u hu)
  rw [heq]; exact (continuous_sInf_Icc hg.neg).neg

lemma angle_image_eq_union {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β : ℝ) :
    (fun p : ℝ × ℝ ↦ simplifiedRadialError a α β p.1 p.2) '' angleSet =
      ((sideError a α) '' Set.Icc (-1 : ℝ) 1) ∪ ((diagonalError a α β) '' Set.Icc (-1 : ℝ) 1) := by
  ext r; simp only [Set.mem_image, Set.mem_union, mem_angleSet_iff]
  constructor
  · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv | rfl⟩, rfl⟩
    · dsimp only at hu huv; rw [huv]; right
      exact ⟨v, hv, by dsimp only; exact (simplifiedRadialError_diagonal a α β v).symm⟩
    · left; exact ⟨u, hu, by dsimp only; exact (simplifiedRadialError_side ha α β u).symm⟩
  · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
    · exact ⟨(u, -1), ⟨hu, ⟨by norm_num, by norm_num⟩, Or.inr rfl⟩,
        by dsimp only; exact simplifiedRadialError_side ha α β u⟩
    · exact ⟨(u, u), ⟨hu, hu, Or.inl rfl⟩,
        by dsimp only; exact simplifiedRadialError_diagonal a α β u⟩

lemma angleMaxSimplifiedError_eq_max {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β : ℝ) :
    angleMaxSimplifiedError a α β =
      max (sSup ((fun u ↦ |sideError a α u|) '' Set.Icc (-1 : ℝ) 1))
          (sSup ((fun u ↦ |diagonalError a α β u|) '' Set.Icc (-1 : ℝ) 1)) := by
  rw [angleMaxSimplifiedError_apply]
  have hset : {r : ℝ | ∃ p ∈ angleSet, r = |simplifiedRadialError a α β p.1 p.2|} =
      ((fun u ↦ |sideError a α u|) '' Set.Icc (-1 : ℝ) 1) ∪
      ((fun u ↦ |diagonalError a α β u|) '' Set.Icc (-1 : ℝ) 1) := by
    ext r; simp only [Set.mem_ofPred_eq, Set.mem_union, Set.mem_image, mem_angleSet_iff]
    constructor
    · rintro ⟨⟨u, v⟩, ⟨hu, hv, huv | rfl⟩, rfl⟩
      · dsimp only at hu huv; rw [huv]; right
        exact ⟨v, hv, by dsimp only; rw [simplifiedRadialError_diagonal]⟩
      · left; exact ⟨u, hu, by dsimp only; rw [simplifiedRadialError_side ha]⟩
    · rintro (⟨u, hu, rfl⟩ | ⟨u, hu, rfl⟩)
      · exact ⟨(u, -1), ⟨hu, ⟨by norm_num, by norm_num⟩, Or.inr rfl⟩,
          by dsimp only; rw [simplifiedRadialError_side ha]⟩
      · exact ⟨(u, u), ⟨hu, hu, Or.inl rfl⟩,
          by dsimp only; rw [simplifiedRadialError_diagonal]⟩
  rw [hset, csSup_union (bddAbove_image_Icc (continuous_sideError a α).abs)
    (unitIcc_nonempty.image _)
    (bddAbove_image_Icc (continuous_diagonalError a α β).abs)
    (unitIcc_nonempty.image _)]

lemma angleMaxSimplifiedError_eq_max_four {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β : ℝ) :
    angleMaxSimplifiedError a α β =
      max (max (-sInf ((sideError a α) '' Set.Icc (-1 : ℝ) 1))
               (sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1)))
          (max (-sInf ((diagonalError a α β) '' Set.Icc (-1 : ℝ) 1))
               (sSup ((diagonalError a α β) '' Set.Icc (-1 : ℝ) 1))) := by
  rw [angleMaxSimplifiedError_eq_max ha,
    sSup_abs_eq_max (continuous_sideError a α),
    sSup_abs_eq_max (continuous_diagonalError a α β)]

lemma sideError_le_angleMaxSimplifiedError {a : ℝ} (ha : IsAdmissibleSquareParam a)
    {α β : ℝ} (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |sideError a α u| ≤ angleMaxSimplifiedError a α β := by
  rw [angleMaxSimplifiedError_eq_max ha]
  exact le_max_of_le_left (apply_le_sSup (continuous_sideError a α).abs u hu)

lemma diagonalError_le_angleMaxSimplifiedError {a : ℝ} (ha : IsAdmissibleSquareParam a)
    {α β : ℝ} (u : ℝ) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    |diagonalError a α β u| ≤ angleMaxSimplifiedError a α β := by
  rw [angleMaxSimplifiedError_eq_max ha]
  exact le_max_of_le_right (apply_le_sSup (continuous_diagonalError a α β).abs u hu)

lemma nhds_of_lt_continuous {f : ℝ → ℝ} (hf : Continuous f) {x₀ b : ℝ} (hxb : f x₀ < b) :
    ∃ δ > 0, ∀ x, |x - x₀| < δ → f x < b := by
  obtain ⟨δ, hδ, hsub⟩ := Metric.isOpen_iff.mp (isOpen_lt hf continuous_const) x₀ hxb
  refine ⟨δ, hδ, fun x hx ↦ hsub ?_⟩; rwa [Metric.mem_ball, Real.dist_eq]

lemma one_sub_pow_four_pos {u : ℝ} (hu2 : 0 < 1 - u ^ 2) : 0 < 1 - u ^ 4 := by
  have : 1 - u ^ 4 = (1 - u ^ 2) * (1 + u ^ 2) := by ring
  nlinarith [sq_nonneg u]

lemma one_sub_pow_eight_pos {u : ℝ} (hu2 : 0 < 1 - u ^ 2) : 0 < 1 - u ^ 8 := by
  have h4 := one_sub_pow_four_pos hu2
  have : 1 - u ^ 8 = (1 - u ^ 4) * (1 + u ^ 4) := by ring
  nlinarith [sq_nonneg (u ^ 2)]

/-! ### Lemma 3.1 (`lem:monotonicity_fs_fd`): Partial Derivatives and Monotonicity -/

/-- Exact partial derivative `∂f_s/∂α(u, α)` (Lemma 3.1, `lem:monotonicity_fs_fd`). -/
lemma hasDerivAt_sideError_alpha (a α u : ℝ) :
    HasDerivAt (fun t ↦ sideError a t u)
      ((1 - a ^ 2) * (1 - u ^ 2) * (1 + u ^ 2 + 2 * α * (1 - u ^ 2))) α := by
  simp_rw [sideError_apply]
  have hlin : HasDerivAt (fun t ↦ (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) / 2)
      ((2 * 1 * (1 - u ^ 2)) / 2) α :=
    (((hasDerivAt_id' α).const_mul 2 |>.mul_const (1 - u ^ 2)).const_add (1 + u ^ 2)).div_const 2
  refine ((((hlin.pow 2).const_mul (1 - a ^ 2)).const_add
    (a ^ 2 * u ^ 2)).sub_const 1).congr_deriv ?_
  ring

/-- Exact partial derivative `∂f_d/∂α(u, α, β)` (Lemma 3.1, `lem:monotonicity_fs_fd`). -/
lemma hasDerivAt_diagonalError_alpha {a : ℝ} (ha : IsAdmissibleSquareParam a) (α β u : ℝ) :
    HasDerivAt (fun t ↦ diagonalError a t β u)
      (1 / 2 * Real.sqrt (1 - 2 * a ^ 2) * β * (1 - u ^ 4) * (1 - u ^ 2) ^ 2
        + 2 * α * (1 - 2 * a ^ 2) * (1 - u ^ 4) ^ 2
        + 4 * a ^ 2 * α * u ^ 2 * (1 - u ^ 2) ^ 2
        + 1 / 2 * (1 - 2 * a ^ 2) * (1 - u ^ 8)
        + u ^ 2 * (1 - u ^ 4)) α := by
  simp_rw [diagonalError_apply]
  have h1 : HasDerivAt (fun t ↦ a * u * (1 + u ^ 2 + 2 * t * (1 - u ^ 2)) / 2)
      (a * u * (2 * 1 * (1 - u ^ 2)) / 2) α :=
    ((((hasDerivAt_id' α).const_mul 2 |>.mul_const (1 - u ^ 2)).const_add
      (1 + u ^ 2)).const_mul (a * u)).div_const 2
  have h2 : HasDerivAt
      (fun t ↦ (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
        + 4 * t * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + β * (1 - u ^ 2) ^ 2) / 4)
      ((4 * 1 * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4)) / 4) α :=
    (((((hasDerivAt_id' α).const_mul 4 |>.mul_const (Real.sqrt (1 - 2 * a ^ 2))).mul_const
      (1 - u ^ 4)).const_add (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2)).add_const
      (β * (1 - u ^ 2) ^ 2)).div_const 4
  have hs : Real.sqrt (1 - 2 * a ^ 2) ^ 2 = 1 - 2 * a ^ 2 :=
    Real.sq_sqrt ha.one_sub_two_sq_nonneg
  refine ((((h1.pow 2).const_mul 2).add (h2.pow 2)).sub_const 1).congr_deriv ?_
  simp only [mul_one]
  linear_combination ((1 + u ^ 2) ^ 2 * (1 - u ^ 4) / 2 + 2 * α * (1 - u ^ 4) ^ 2) * hs

/-- Exact partial derivative `∂f_d/∂β(u, α, β)` (Lemma 3.1, `lem:monotonicity_fs_fd`). -/
lemma hasDerivAt_diagonalError_beta (a α β u : ℝ) :
    HasDerivAt (fun t ↦ diagonalError a α t u)
      (1 / 8 * (1 - u ^ 2) ^ 2 * (β * (1 - u ^ 2) ^ 2
        + Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
        + 4 * Real.sqrt (1 - 2 * a ^ 2) * α * (1 - u ^ 4))) β := by
  simp_rw [diagonalError_apply]
  have hlin : HasDerivAt
      (fun t ↦ (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
        + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4) + t * (1 - u ^ 2) ^ 2) / 4)
      ((1 * (1 - u ^ 2) ^ 2) / 4) β :=
    (((hasDerivAt_id' β).mul_const ((1 - u ^ 2) ^ 2)).const_add
      (Real.sqrt (1 - 2 * a ^ 2) * (1 + u ^ 2) ^ 2
        + 4 * α * Real.sqrt (1 - 2 * a ^ 2) * (1 - u ^ 4))).div_const 4
  refine (((hlin.pow 2).const_add
    (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2)).sub_const 1).congr_deriv ?_
  ring

/-- For every `u ∈ [0, 1)`, `α ↦ f_s(u, α)` is strictly increasing on `(0, ∞)` (Lemma 3.1). -/
lemma strictMonoOn_sideError_alpha {a u : ℝ} (ha : IsAdmissibleSquareParam a)
    (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (fun α ↦ sideError a α u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (by simp_rw [sideError_apply]; fun_prop) ?_
  intro α hα; rw [interior_Ioi] at hα; rw [(hasDerivAt_sideError_alpha a α u).deriv]
  have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hα0 : 0 < α := hα
  positivity

/-- For every `u ∈ (0, 1)` and `β > 0`, `α ↦ f_d(u, α, β)` is strictly increasing on `(0, ∞)`
even at the boundary `a = √2 / 2` (Lemma 3.1). -/
lemma strictMonoOn_diagonalError_alpha_of_mem_Ioo {a β u : ℝ} (ha : IsAdmissibleSquareParam a)
    (hβ : 0 < β) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    StrictMonoOn (fun α ↦ diagonalError a α β u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (by simp_rw [diagonalError_apply]; fun_prop) ?_
  intro α hα; rw [interior_Ioi] at hα; rw [(hasDerivAt_diagonalError_alpha ha α β u).deriv]
  have hs2 : 0 ≤ 1 - 2 * a ^ 2 := ha.one_sub_two_sq_nonneg
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hu4 : 0 < 1 - u ^ 4 := one_sub_pow_four_pos hu2
  have hu8 : 0 < 1 - u ^ 8 := one_sub_pow_eight_pos hu2
  have ha0 : 0 < a := ha.pos; have hu0 : 0 < u := hu.1; have hα0 : 0 < α := hα
  positivity

/-- For every `u ∈ [0, 1)` and `β > 0`, `α ↦ f_d(u, α, β)` is strictly increasing on `(0, ∞)`
for `a < √2 / 2` (Lemma 3.1, `lem:monotonicity_fs_fd`). -/
lemma strictMonoOn_diagonalError_alpha {a β u : ℝ} (ha : IsAdmissibleSquareParam a)
    (ha' : a < Real.sqrt 2 / 2) (hβ : 0 < β) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (fun α ↦ diagonalError a α β u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (by simp_rw [diagonalError_apply]; fun_prop) ?_
  intro α hα; rw [interior_Ioi] at hα; rw [(hasDerivAt_diagonalError_alpha ha α β u).deriv]
  have hs2 : 0 < 1 - 2 * a ^ 2 := by
    have hsq : a ^ 2 < (Real.sqrt 2 / 2) ^ 2 := by nlinarith [ha.pos, ha']
    have h2 : (Real.sqrt 2 / 2) ^ 2 = 1 / 2 := by
      rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hu4 : 0 < 1 - u ^ 4 := one_sub_pow_four_pos hu2
  have hu8 : 0 < 1 - u ^ 8 := one_sub_pow_eight_pos hu2
  have hα0 : 0 < α := hα
  positivity

/-- For every `u ∈ [0, 1)` and `α > 0`, `β ↦ f_d(u, α, β)` is strictly increasing on `(0, ∞)`
(Lemma 3.1, `lem:monotonicity_fs_fd`). -/
lemma strictMonoOn_diagonalError_beta {a α u : ℝ} (hα : 0 < α) (hu : u ∈ Set.Ico (0 : ℝ) 1) :
    StrictMonoOn (fun β ↦ diagonalError a α β u) (Set.Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0) (by simp_rw [diagonalError_apply]; fun_prop) ?_
  intro β hβ; rw [interior_Ioi] at hβ; rw [(hasDerivAt_diagonalError_beta a α β u).deriv]
  have hs2 : 0 ≤ Real.sqrt (1 - 2 * a ^ 2) := Real.sqrt_nonneg _
  have hu2 : 0 < 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have hu4 : 0 < 1 - u ^ 4 := one_sub_pow_four_pos hu2
  have hβ0 : 0 < β := hβ
  positivity

lemma strictMonoOn_sideError_Ioo {a α₁ α₂ : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα₁ : 0 < α₁) (hlt : α₁ < α₂) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    sideError a α₁ u < sideError a α₂ u := by
  have habs : |u| ∈ Set.Ico (0 : ℝ) 1 := ⟨abs_nonneg u, abs_lt.mpr hu⟩
  have h := strictMonoOn_sideError_alpha ha habs hα₁ (lt_trans hα₁ hlt) hlt
  dsimp only at h; rwa [sideError_abs, sideError_abs] at h

lemma strictMonoOn_diagonalError_beta_Ioo {a α β₁ β₂ : ℝ} (hα : 0 < α)
    (hβ₁ : 0 < β₁) (hlt : β₁ < β₂) {u : ℝ} (hu : u ∈ Set.Ioo (-1 : ℝ) 1) :
    diagonalError a α β₁ u < diagonalError a α β₂ u := by
  have habs : |u| ∈ Set.Ico (0 : ℝ) 1 := ⟨abs_nonneg u, abs_lt.mpr hu⟩
  have h := @strictMonoOn_diagonalError_beta a α |u| hα habs β₁ hβ₁ β₂ (lt_trans hβ₁ hlt) hlt
  dsimp only at h; rwa [diagonalError_abs, diagonalError_abs] at h

/-! ### Lemma 3.2 (`lem:f_s>f_d`): Side Error Dominates Diagonal Error -/

lemma sqrt_one_sub_two_sq_mul_sqrt_one_sub_sq_le {a : ℝ}
    (ha : IsAdmissibleSquareParam a) :
    Real.sqrt (1 - 2 * a ^ 2) * Real.sqrt (1 - a ^ 2) ≤ 1 - 3 / 2 * a ^ 2 - a ^ 4 / 8 := by
  rw [← Real.sqrt_mul ha.one_sub_two_sq_nonneg, Real.sqrt_le_iff]
  have hsq : a ^ 2 ≤ 1 / 2 := ha.sq_le_half
  refine ⟨by nlinarith [sq_nonneg (a ^ 2)], ?_⟩
  have hdiff : (1 - 3 / 2 * a ^ 2 - a ^ 4 / 8) ^ 2 - (1 - 2 * a ^ 2) * (1 - a ^ 2) =
      3 / 8 * a ^ 6 + 1 / 64 * a ^ 8 := by ring
  nlinarith [pow_pos ha.pos 6, pow_pos ha.pos 8]

private lemma poly_id_lemma32 (a u t s1 s2 : ℝ) (ha1 : 1 - a ^ 2 ≠ 0) :
    let α := (a ^ 2 * t + (1 - a ^ 2)) / (2 * (1 - a ^ 2))
    let β := 2 * (1 + 2 * α) * s1 - (1 + 4 * α) * s2
    (a ^ 2 * u ^ 2 + (1 - a ^ 2) * ((1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2 - 1)
    - (2 * (a * u * (1 + u ^ 2 + 2 * α * (1 - u ^ 2)) / 2) ^ 2
      + ((s2 * (1 + u ^ 2) ^ 2 + 4 * α * s2 * (1 - u ^ 4) + β * (1 - u ^ 2) ^ 2) / 4) ^ 2 - 1)
    = u ^ 2 * (1 - u ^ 2) *
        (2 * (1 - s2 * s1 - 3 * a ^ 2 / 2) * (1 - u ^ 2) * (2 - u ^ 2) + a ^ 2) * (1 - t)
      + u ^ 2 * (1 - u ^ 2) ^ 2 / (1 - a ^ 2) *
        ((1 - s2 * s1 - 3 * a ^ 2 / 2) * (4 - 2 * u ^ 2 - a ^ 2 * u ^ 2) + a ^ 4 * u ^ 2 / 2) *
        (t * (1 - t))
      + u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2) ^ 2) *
        ((1 - s2 * s1 - 3 * a ^ 2 / 2 - a ^ 4 / 8) * (8 - 4 * a ^ 2) * (2 - a ^ 2 - u ^ 2)
          + 1 / 2 * a ^ 6 * (a ^ 2 + 3 * u ^ 2)) * t ^ 2
      - (4 * u ^ 4 * (a ^ 2 * t * (1 - u ^ 2) + (1 - a ^ 2) * (2 - u ^ 2)) ^ 2 *
            (s2 ^ 2 - (1 - 2 * a ^ 2))
          + (u ^ 2 - 1) ^ 4 * (a ^ 2 * t + 2 * (1 - a ^ 2)) ^ 2 * (s1 ^ 2 - (1 - a ^ 2))) /
        (4 * (1 - a ^ 2) ^ 2) := by
  dsimp only; field_simp; ring

private lemma sideError_sub_diagonalError_centerMatched_pos {a α u : ℝ}
    (ha : IsAdmissibleSquareParam a) (hα : α ∈ Set.Icc (1 / 2) (1 / (2 - 2 * a ^ 2)))
    (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    0 < sideError a α u - diagonalError a α (equalCenterBeta a α) u := by
  have ha0 : 0 < a := ha.pos; have ha2 : 0 < a ^ 2 := sq_pos_of_pos ha0
  have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have h2a1 : 2 - 2 * a ^ 2 = 2 * (1 - a ^ 2) := by ring
  let t : ℝ := (α - 1 / 2) * (2 * (1 - a ^ 2)) / a ^ 2
  have ht0 : 0 ≤ t := by
    have : 0 ≤ α - 1 / 2 := by linarith [hα.1]
    dsimp only [t]; positivity
  have ht1 : t ≤ 1 := by
    have hle : α ≤ 1 / (2 * (1 - a ^ 2)) := by have hr := hα.2; rwa [h2a1] at hr
    dsimp only [t]; rw [div_le_one ha2]
    linarith [(le_div_iff₀ (by positivity : 0 < 2 * (1 - a ^ 2))).mp hle]
  have hα_eq : α = (a ^ 2 * t + (1 - a ^ 2)) / (2 * (1 - a ^ 2)) := by
    dsimp only [t]; field_simp; ring
  let s2 : ℝ := Real.sqrt (1 - 2 * a ^ 2); let s1 : ℝ := Real.sqrt (1 - a ^ 2)
  have hs2_sq : s2 ^ 2 = 1 - 2 * a ^ 2 := Real.sq_sqrt ha.one_sub_two_sq_nonneg
  have hs1_sq : s1 ^ 2 = 1 - a ^ 2 := Real.sq_sqrt ha.one_sub_sq_nonneg
  have hrad : 0 ≤ 1 - s2 * s1 - 3 * a ^ 2 / 2 - a ^ 4 / 8 := by
    dsimp only [s2, s1]; linarith [sqrt_one_sub_two_sq_mul_sqrt_one_sub_sq_le ha]
  have hrad' : 0 ≤ 1 - s2 * s1 - 3 * a ^ 2 / 2 := by nlinarith [pow_pos ha0 4]
  have hid := poly_id_lemma32 a u t s1 s2 ha1.ne'
  dsimp only at hid; rw [← hα_eq, hs2_sq, hs1_sq, sub_self, sub_self] at hid
  simp only [mul_zero, add_zero, sub_zero, zero_div] at hid
  rw [sideError_apply, diagonalError_apply, equalCenterBeta_apply, hid]
  have hu0 : 0 < u := hu.1; have hu1 : u < 1 := hu.2
  have hu_sq_lt : u ^ 2 < 1 := by nlinarith only [hu0, hu1]
  have ha_sq_le : a ^ 2 ≤ 1 / 2 := ha.sq_le_half
  have hu2 : 0 < 1 - u ^ 2 := by linarith
  have h2u : 0 < 2 - u ^ 2 := by linarith
  have h4u : 0 < 4 - 2 * u ^ 2 - a ^ 2 * u ^ 2 := by
    nlinarith only [hu_sq_lt, ha_sq_le, sq_nonneg u]
  have h2au : 0 < 2 - a ^ 2 - u ^ 2 := by linarith
  have h8a : 0 < 8 - 4 * a ^ 2 := by linarith
  have hT₁ : 0 < u ^ 2 * (1 - u ^ 2) *
      (2 * (1 - s2 * s1 - 3 * a ^ 2 / 2) * (1 - u ^ 2) * (2 - u ^ 2) + a ^ 2) := by positivity
  have hT₂ : 0 < u ^ 2 * (1 - u ^ 2) ^ 2 / (1 - a ^ 2) *
      ((1 - s2 * s1 - 3 * a ^ 2 / 2) * (4 - 2 * u ^ 2 - a ^ 2 * u ^ 2) + a ^ 4 * u ^ 2 / 2) := by
    positivity
  have hT₃ : 0 < u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2) ^ 2) *
      ((1 - s2 * s1 - 3 * a ^ 2 / 2 - a ^ 4 / 8) * (8 - 4 * a ^ 2) * (2 - a ^ 2 - u ^ 2)
        + 1 / 2 * a ^ 6 * (a ^ 2 + 3 * u ^ 2)) := by positivity
  have h1t : 0 ≤ 1 - t := sub_nonneg.mpr ht1
  have hterm1 : 0 ≤ u ^ 2 * (1 - u ^ 2) *
      (2 * (1 - s2 * s1 - 3 * a ^ 2 / 2) * (1 - u ^ 2) * (2 - u ^ 2) + a ^ 2) * (1 - t) :=
    mul_nonneg (le_of_lt hT₁) h1t
  have hterm2 : 0 ≤ u ^ 2 * (1 - u ^ 2) ^ 2 / (1 - a ^ 2) *
      ((1 - s2 * s1 - 3 * a ^ 2 / 2) * (4 - 2 * u ^ 2 - a ^ 2 * u ^ 2) + a ^ 4 * u ^ 2 / 2) *
      (t * (1 - t)) :=
    mul_nonneg (le_of_lt hT₂) (mul_nonneg ht0 h1t)
  rcases eq_or_lt_of_le ht0 with ht_eq0 | ht_pos
  · rw [← ht_eq0]
    have hterm3 : 0 ≤ u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2) ^ 2) *
        ((1 - s2 * s1 - 3 * a ^ 2 / 2 - a ^ 4 / 8) * (8 - 4 * a ^ 2) * (2 - a ^ 2 - u ^ 2)
          + 1 / 2 * a ^ 6 * (a ^ 2 + 3 * u ^ 2)) * (0 : ℝ) ^ 2 := by positivity
    linarith only [hT₁, hterm2, hterm3]
  · have hterm3 : 0 < u ^ 2 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2) ^ 2) *
        ((1 - s2 * s1 - 3 * a ^ 2 / 2 - a ^ 4 / 8) * (8 - 4 * a ^ 2) * (2 - a ^ 2 - u ^ 2)
          + 1 / 2 * a ^ 6 * (a ^ 2 + 3 * u ^ 2)) * t ^ 2 :=
      mul_pos hT₃ (sq_pos_of_pos ht_pos)
    linarith only [hterm1, hterm2, hterm3]

/-- Strict domination `f_d(u, α, β) < f_s(u, α)` on `(0, 1)` for `α ∈ [1/2, 1/(2 - 2a^2)]` and
`f_d(0, α, β) ≤ f_s(0, α)` (Lemma 3.2, `lem:f_s>f_d`). -/
lemma diagonalError_lt_sideError {a α β u : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc (1 / 2) (1 / (2 - 2 * a ^ 2))) (hβ : 0 < β)
    (h0 : diagonalError a α β 0 ≤ sideError a α 0) (hu : u ∈ Set.Ioo (0 : ℝ) 1) :
    diagonalError a α β u < sideError a α u := by
  have hα0 : 0 ≤ α := by linarith [hα.1]
  have hαpos : 0 < α := by linarith [hα.1]
  have hcm := sideError_sub_diagonalError_centerMatched_pos ha hα hu
  rcases eq_or_lt_of_le h0 with heq | hlt
  · rw [(diagonalError_zero_eq_sideError_zero_iff ha hα0 hβ).mp heq]; linarith
  · have hβlt := (diagonalError_zero_lt_sideError_zero_iff ha hα0 hβ).mp hlt
    have hdlt := @strictMonoOn_diagonalError_beta a α u hαpos ⟨le_of_lt hu.1, hu.2⟩ β hβ
      (equalCenterBeta a α) (equalCenterBeta_pos ha hα0) hβlt
    linarith

/-- Non-strict domination `f_d(u, α, β) ≤ f_s(u, α)` on `[-1, 1]` under the assumptions of
Lemma 3.2 (`lem:f_s>f_d`). -/
lemma diagonalError_le_sideError {a α β u : ℝ} (ha : IsAdmissibleSquareParam a)
    (hα : α ∈ Set.Icc (1 / 2) (1 / (2 - 2 * a ^ 2))) (hβ : 0 < β)
    (h0 : diagonalError a α β 0 ≤ sideError a α 0) (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    diagonalError a α β u ≤ sideError a α u :=
  even_le_on_Icc (diagonalError_neg a α β) (sideError_neg a α) h0
    (by rw [diagonalError_one ha, sideError_one])
    (fun v hv ↦ le_of_lt (diagonalError_lt_sideError ha hα hβ h0 hv)) u hu

/-! ### Boundary Identities, `equioscillationAlpha`, and Corollary 3.3 -/

/-- Exact value `f_s(u, 1/2) = -a^2(1 - u^2)` (`eq:fs_on_boundary_of_I`). -/
lemma sideError_half (a u : ℝ) : sideError a (1 / 2) u = -a ^ 2 * (1 - u ^ 2) := by
  rw [sideError_apply]; ring

/-- Exact value `f_s(u, 1/(2(1 - a^2))) = a^4(1 - u^2)^2 / (4(1 - a^2))`
(`eq:fs_on_boundary_of_I`). -/
lemma sideError_upperEndpoint {a : ℝ} (ha : IsAdmissibleSquareParam a) (u : ℝ) :
    sideError a (1 / (2 * (1 - a ^ 2))) u = a ^ 4 * (1 - u ^ 2) ^ 2 / (4 * (1 - a ^ 2)) := by
  rw [sideError_apply]; have h1a : 1 - a ^ 2 ≠ 0 := ha.one_sub_sq_pos.ne'; field_simp; ring

private lemma sideError_convex_identity (a α u : ℝ) :
    sideError a α u =
      (1 - u ^ 2) * sideError a α 0 -
        (1 - a ^ 2) * (1 - 2 * α) ^ 2 * u ^ 2 * (1 - u ^ 2) / 4 := by
  rw [sideError_apply, sideError_zero]; ring

lemma sideError_le_max_zero_one {a : ℝ} (ha : IsAdmissibleSquareParam a) (α : ℝ)
    {u : ℝ} (hu : u ∈ Set.Icc (-1 : ℝ) 1) :
    sideError a α u ≤ max (sideError a α 0) 0 := by
  have hu2_nonneg : 0 ≤ u ^ 2 := sq_nonneg u; have h1u : 0 ≤ 1 - u ^ 2 := by nlinarith [hu.1, hu.2]
  have ha1 : 0 ≤ 1 - a ^ 2 := ha.one_sub_sq_nonneg
  have hsub : sideError a α u ≤ (1 - u ^ 2) * sideError a α 0 := by
    rw [sideError_convex_identity]
    have hpen : 0 ≤ (1 - a ^ 2) * (1 - 2 * α) ^ 2 * u ^ 2 * (1 - u ^ 2) / 4 := by positivity
    linarith
  rcases le_or_gt 0 (sideError a α 0) with hs0 | hs0
  · exact le_trans hsub (le_trans (by nlinarith) (le_max_left _ _))
  · exact le_trans hsub (le_trans (by nlinarith) (le_max_right _ _))

lemma sSup_sideError_eq_max {a : ℝ} (ha : IsAdmissibleSquareParam a) (α : ℝ) :
    sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1) = max (sideError a α 0) 0 := by
  refine le_antisymm ?_ ?_
  · refine csSup_le (unitIcc_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩; exact sideError_le_max_zero_one ha α hu
  · refine max_le (apply_le_sSup (continuous_sideError a α) 0 ⟨by norm_num, by norm_num⟩) ?_
    rw [← sideError_one a α]
    exact apply_le_sSup (continuous_sideError a α) 1 ⟨by norm_num, by norm_num⟩

private lemma sideError_oscSum_strictMonoOn {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    StrictMonoOn
      (fun α ↦ sInf ((sideError a α) '' Set.Icc (-1 : ℝ) 1) +
        sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1))
      (Set.Ioi 0) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hle_pt := even_le_on_Icc (sideError_neg a α₁) (sideError_neg a α₂)
    (le_of_lt (strictMonoOn_sideError_Ioo ha hα₁ hlt (u := 0) ⟨by norm_num, by norm_num⟩))
    (by rw [sideError_one, sideError_one])
    (fun u hu ↦ le_of_lt (strictMonoOn_sideError_Ioo ha hα₁ hlt ⟨by linarith [hu.1], hu.2⟩))
  have hm_le := sInf_le_sInf_of_forall_le (continuous_sideError a α₁)
    (continuous_sideError a α₂) hle_pt
  have hM_le : sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) ≤
      sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
    refine csSup_le (unitIcc_nonempty.image _) ?_
    rintro _ ⟨u, hu, rfl⟩
    exact le_trans (hle_pt u hu) (apply_le_sSup (continuous_sideError a α₂) u hu)
  obtain ⟨u₂, hu₂, hmin₂⟩ := exists_mem_Icc_eq_sInf (continuous_sideError a α₂)
  have hend : sInf ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) = 0 →
      sInf ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) +
        sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) <
      sInf ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) +
        sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
    intro hm₂0
    have h0_lt := strictMonoOn_sideError_Ioo ha hα₁ hlt (u := 0) ⟨by norm_num, by norm_num⟩
    have hM₂_pos : 0 < sideError a α₂ 0 := by
      have hge0 := sInf_le_apply (continuous_sideError a α₂) 0 ⟨by norm_num, by norm_num⟩
      rw [hm₂0] at hge0
      rcases eq_or_lt_of_le hge0 with h0 | hpos
      · exfalso
        have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
        have hα₂_ne : 1 - 2 * α₂ ≠ 0 := by
          intro h2; have : α₂ = 1 / 2 := by linarith
          rw [this, sideError_half] at h0; nlinarith [sq_pos_of_pos ha.pos]
        have hhalf : sideError a α₂ (1 / 2) < 0 := by
          rw [sideError_convex_identity, ← h0]
          have : 0 < (1 - a ^ 2) * (1 - 2 * α₂) ^ 2 * (1 / 2 : ℝ) ^ 2 *
              (1 - (1 / 2 : ℝ) ^ 2) / 4 := by positivity
          linarith
        linarith [sInf_le_apply (continuous_sideError a α₂) (1 / 2) ⟨by norm_num, by norm_num⟩]
      · exact hpos
    have hM_lt : sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) <
        sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
      rw [sSup_sideError_eq_max ha, sSup_sideError_eq_max ha, max_eq_left (le_of_lt hM₂_pos)]
      exact max_lt h0_lt hM₂_pos
    linarith
  rcases eq_or_lt_of_le hu₂.1 with rfl | hu₂_1
  · exact hend (by rw [← hmin₂, sideError_neg, sideError_one])
  · rcases eq_or_lt_of_le hu₂.2 with rfl | hu₂_2
    · exact hend (by rw [← hmin₂, sideError_one])
    · have hm_lt : sInf ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) <
          sInf ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
        rw [← hmin₂]; exact lt_of_le_of_lt (sInf_le_apply (continuous_sideError a α₁) u₂ hu₂)
          (strictMonoOn_sideError_Ioo ha hα₁ hlt ⟨hu₂_1, hu₂_2⟩)
      linarith

lemma exists_sideError_equioscillates {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    ∃ α ∈ Set.Ioo (1 / 2) (1 / (2 * (1 - a ^ 2))),
      sInf ((sideError a α) '' Set.Icc (-1 : ℝ) 1) +
        sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1) = 0 := by
  have ha0 : 0 < a := ha.pos; have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  let α₁ : ℝ := 1 / 2; let α₂ : ℝ := 1 / (2 * (1 - a ^ 2))
  have hα₁₂ : α₁ < α₂ := by
    dsimp only [α₁, α₂]; rw [div_lt_div_iff₀ (by norm_num) (by positivity)]
    nlinarith [sq_pos_of_pos ha0]
  let φ : ℝ → ℝ := fun α ↦
    sInf ((sideError a α) '' Set.Icc (-1 : ℝ) 1) + sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1)
  have hcont : Continuous φ :=
    (continuous_sInf_Icc (g := sideError a) (by simp_rw [sideError_apply]; fun_prop)).add
      (continuous_sSup_Icc (g := sideError a) (by simp_rw [sideError_apply]; fun_prop))
  have hφ₁ : φ α₁ < 0 := by
    have hm : sInf ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) ≤ -a ^ 2 := by
      have h0 : sideError a α₁ 0 = -a ^ 2 := by dsimp only [α₁]; rw [sideError_half]; ring
      rw [← h0]; exact sInf_le_apply (continuous_sideError a α₁) 0 ⟨by norm_num, by norm_num⟩
    have hM : sSup ((sideError a α₁) '' Set.Icc (-1 : ℝ) 1) = 0 := by
      rw [sSup_sideError_eq_max ha]; dsimp only [α₁]; rw [sideError_half]
      exact max_eq_right (by nlinarith [sq_pos_of_pos ha0])
    dsimp only [φ]; linarith [sq_pos_of_pos ha0]
  have hφ₂ : 0 < φ α₂ := by
    have hm : 0 ≤ sInf ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) := by
      refine le_csInf (unitIcc_nonempty.image _) ?_
      rintro _ ⟨u, _, rfl⟩; dsimp only [α₂]; rw [sideError_upperEndpoint ha]; positivity
    have hM : sSup ((sideError a α₂) '' Set.Icc (-1 : ℝ) 1) = a ^ 4 / (4 * (1 - a ^ 2)) := by
      rw [sSup_sideError_eq_max ha]; dsimp only [α₂]; rw [sideError_upperEndpoint ha]
      rw [max_eq_left (by positivity)]; ring
    dsimp only [φ]
    have : 0 < a ^ 4 / (4 * (1 - a ^ 2)) := by positivity
    linarith
  obtain ⟨α, hα_mem, hφα⟩ := intermediate_value_Icc (le_of_lt hα₁₂) hcont.continuousOn
    ⟨le_of_lt hφ₁, le_of_lt hφ₂⟩
  refine ⟨α, ⟨?_, ?_⟩, hφα⟩
  · rcases eq_or_lt_of_le hα_mem.1 with rfl | hlt
    · linarith
    · exact hlt
  · rcases eq_or_lt_of_le hα_mem.2 with rfl | hlt
    · linarith
    · exact hlt

/-- The unique parameter `α_e ∈ (1/2, 1/(2(1 - a^2)))` for which `f_s(·, α_e)` equioscillates
on `[-1, 1]`. -/
noncomputable def equioscillationAlpha (a : ℝ) : ℝ := by
  classical
  exact if ha : IsAdmissibleSquareParam a then
    Classical.choose (exists_sideError_equioscillates ha)
  else 0

lemma equioscillationAlpha_def :
    equioscillationAlpha = fun a ↦ by
      classical
      exact if ha : IsAdmissibleSquareParam a then
        Classical.choose (exists_sideError_equioscillates ha)
      else 0 := by
  unfold equioscillationAlpha
  rfl

lemma equioscillationAlpha_apply (a : ℝ) :
    equioscillationAlpha a = by
      classical
      exact if ha : IsAdmissibleSquareParam a then
        Classical.choose (exists_sideError_equioscillates ha)
      else 0 := by
  unfold equioscillationAlpha
  rfl

lemma equioscillationAlpha_mem_Ioo {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    equioscillationAlpha a ∈ Set.Ioo (1 / 2) (1 / (2 * (1 - a ^ 2))) := by
  classical
  simp only [equioscillationAlpha_apply, ha, ↓reduceDIte]
  exact (Classical.choose_spec (exists_sideError_equioscillates ha)).1

/-- The side error `f_s(·, α_e)` equioscillates on `[-1, 1]`. -/
lemma sideError_equioscillates {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    sInf ((sideError a (equioscillationAlpha a)) '' Set.Icc (-1 : ℝ) 1) +
      sSup ((sideError a (equioscillationAlpha a)) '' Set.Icc (-1 : ℝ) 1) = 0 := by
  classical
  simp only [equioscillationAlpha_apply, ha, ↓reduceDIte]
  exact (Classical.choose_spec (exists_sideError_equioscillates ha)).2

lemma equioscillationAlpha_unique {a α : ℝ} (ha : IsAdmissibleSquareParam a) (hα : 0 < α)
    (heq : sInf ((sideError a α) '' Set.Icc (-1 : ℝ) 1) +
      sSup ((sideError a α) '' Set.Icc (-1 : ℝ) 1) = 0) :
    α = equioscillationAlpha a := by
  have hpos : 0 < equioscillationAlpha a := by linarith [(equioscillationAlpha_mem_Ioo ha).1]
  exact (sideError_oscSum_strictMonoOn ha).injOn hα hpos
    (heq.trans (sideError_equioscillates ha).symm)

private lemma sideError_equioscillationAlpha_zero_pos {a : ℝ} (ha : IsAdmissibleSquareParam a) :
    0 < sideError a (equioscillationAlpha a) 0 := by
  let αe := equioscillationAlpha a; have hmem := equioscillationAlpha_mem_Ioo ha
  have heq := sideError_equioscillates ha; have hM := sSup_sideError_eq_max ha αe
  by_contra hle; push Not at hle
  have hM0 : sSup ((sideError a αe) '' Set.Icc (-1 : ℝ) 1) = 0 := by rw [hM, max_eq_right hle]
  have hm0 : sInf ((sideError a αe) '' Set.Icc (-1 : ℝ) 1) = 0 := by linarith
  have hge0 := sInf_le_apply (continuous_sideError a αe) (1 / 2) ⟨by norm_num, by norm_num⟩
  rw [hm0, sideError_convex_identity] at hge0
  have ha1 : 0 < 1 - a ^ 2 := ha.one_sub_sq_pos
  have h2α : 1 - 2 * αe ≠ 0 := by have : 1 / 2 < αe := hmem.1; linarith
  have hpen_pos : 0 < (1 - a ^ 2) * (1 - 2 * αe) ^ 2 * (1 / 2 : ℝ) ^ 2 *
      (1 - (1 / 2 : ℝ) ^ 2) / 4 := by positivity
  linarith

/-- Corollary 3.3 (`col:fs_equioscillates`): at `α = α_e`, for every `β > 0`, the maximum of
`|f_d(·, α_e, β)|` strictly exceeds the maximum of `|f_s(·, α_e)|`. -/
lemma col_fs_equioscillates {a β : ℝ} (ha : IsAdmissibleSquareParam a) (hβ : 0 < β) :
    sSup ((fun u ↦ |diagonalError a (equioscillationAlpha a) β u|) '' Set.Icc (-1 : ℝ) 1) >
      sSup ((fun u ↦ |sideError a (equioscillationAlpha a) u|) '' Set.Icc (-1 : ℝ) 1) := by
  let αe := equioscillationAlpha a; have hmem := equioscillationAlpha_mem_Ioo ha
  have heq := sideError_equioscillates ha
  have hs0_pos := sideError_equioscillationAlpha_zero_pos ha
  have hMs : sSup ((sideError a αe) '' Set.Icc (-1 : ℝ) 1) = sideError a αe 0 := by
    rw [sSup_sideError_eq_max ha, max_eq_left (le_of_lt hs0_pos)]
  have hms : sInf ((sideError a αe) '' Set.Icc (-1 : ℝ) 1) = -sideError a αe 0 := by linarith
  have hMs_abs : sSup ((fun u ↦ |sideError a αe u|) '' Set.Icc (-1 : ℝ) 1) = sideError a αe 0 := by
    rw [sSup_abs_eq_max (continuous_sideError a αe), hms, hMs, neg_neg, max_self]
  by_contra hle; push Not at hle
  change sSup ((fun u ↦ |diagonalError a αe β u|) '' Set.Icc (-1 : ℝ) 1) ≤
    sSup ((fun u ↦ |sideError a αe u|) '' Set.Icc (-1 : ℝ) 1) at hle
  rw [hMs_abs] at hle
  have hd0 : diagonalError a αe β 0 ≤ sideError a αe 0 := le_trans (le_abs_self _) (le_trans
    (apply_le_sSup (continuous_diagonalError a αe β).abs 0 ⟨by norm_num, by norm_num⟩) hle)
  obtain ⟨u₀, hu₀_ioo, hmin⟩ := exists_Ioo_sInf_Icc (continuous_sideError a αe)
    (by rw [sideError_neg, sideError_one, hms]; linarith)
    (by rw [sideError_one, hms]; linarith)
  rw [hms] at hmin
  have habs_mem : |u₀| ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨abs_pos.mpr (by rintro rfl; linarith), abs_lt.mpr hu₀_ioo⟩
  have hαe_icc : αe ∈ Set.Icc (1 / 2) (1 / (2 - 2 * a ^ 2)) := by
    have h2a : 2 - 2 * a ^ 2 = 2 * (1 - a ^ 2) := by ring
    rw [h2a]; exact ⟨le_of_lt hmem.1, le_of_lt hmem.2⟩
  have hdlt := diagonalError_lt_sideError ha hαe_icc hβ hd0 habs_mem
  have hs_abs : sideError a αe |u₀| = -sideError a αe 0 := by rw [sideError_abs, hmin]
  have hbound := apply_le_sSup (continuous_diagonalError a αe β).abs |u₀|
    ⟨by linarith [habs_mem.1], le_of_lt habs_mem.2⟩
  linarith [neg_le_abs (diagonalError a αe β |u₀|)]

end Papers.arxiv_2303_04434
