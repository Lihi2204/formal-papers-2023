module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stefan Gerdjikov, Nikolai Nikolov, "Some
   inequalities for norms in $\mathbb{R}^n$ and $\mathbb{C}^n$", arXiv:2303.03210 (v1),
   https://arxiv.org/abs/2303.03210v1, DOI: https://doi.org/10.1007/s00605-024-02004-7. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_03210.ExtremalBases

import Papers.arxiv_2303_03210.DualSeminorms

/-!
# Basis Equivalence and the $(2^n - 1)$ Inverted Triangle Inequalities

This module formalizes collinearity equivalence of orthonormal bases, stepwise uniqueness criteria,
the coordinate triangle upper bound, and the sharp $(2^n - 1)$ inverted
triangle inequalities for $f$-minimal and $f$-maximal
orthonormal bases from Section 3 of Stefan Gerdjikov and Nikolai Nikolov, *Some inequalities for
norms in $\mathbb{R}^n$ and $\mathbb{C}^n$* (`arXiv:2303.03210v1`).

## Main declarations

* `Papers.arxiv_2303_03210.AreEquivalent`, `Papers.arxiv_2303_03210.areEquivalent_def`,
  `Papers.arxiv_2303_03210.areEquivalent_iff`, `Papers.arxiv_2303_03210.AreEquivalent.refl`,
  `Papers.arxiv_2303_03210.AreEquivalent.symm`, `Papers.arxiv_2303_03210.AreEquivalent.trans`,
  `Papers.arxiv_2303_03210.AreEquivalent.seminorm_eq`,
  `Papers.arxiv_2303_03210.AreEquivalent.norm_inner_right_eq`,
  `Papers.arxiv_2303_03210.AreEquivalent.norm_inner_left_eq`,
  `Papers.arxiv_2303_03210.AreEquivalent.isMinimalBasis_iff`,
  `Papers.arxiv_2303_03210.AreEquivalent.isMaximalBasis_iff`,
  `Papers.arxiv_2303_03210.isMinimalBasis_iff_areEquivalent_of_unique`,
  `Papers.arxiv_2303_03210.isMaximalBasis_iff_areEquivalent_of_unique`: unit-scalar collinearity
  equivalence of orthonormal bases and stepwise uniqueness criteria.
* `Papers.arxiv_2303_03210.seminorm_le_sum_norm_inner_left_mul`,
  `Papers.arxiv_2303_03210.seminorm_le_sum_norm_inner_mul`: coordinate triangle upper bound.
* `Papers.arxiv_2303_03210.IsMinimalBasis.sum_norm_inner_left_mul_le`,
  `Papers.arxiv_2303_03210.IsMinimalBasis.sum_norm_inner_mul_le`,
  `Papers.arxiv_2303_03210.IsMaximalBasis.sum_norm_inner_left_mul_le`,
  `Papers.arxiv_2303_03210.IsMaximalBasis.sum_norm_inner_mul_le`: $(2^n - 1)$ inverted triangle
  inequalities (`\label{minimal}` and `\label{maximal}`).

## Source correspondence

* `main.tex` (`\section{Minimal and Maximal Bases}`, lines 165–182, 272–346):
  * Equivalence of orthonormal bases (lines 272–274): `AreEquivalent`, `areEquivalent_iff`,
    `AreEquivalent.isMinimalBasis_iff`, `AreEquivalent.isMaximalBasis_iff`,
    `isMinimalBasis_iff_areEquivalent_of_unique`, `isMaximalBasis_iff_areEquivalent_of_unique`.
  * `\label{eq_basic2}` (lines 165–169): `seminorm_le_sum_norm_inner_left_mul`,
    `seminorm_le_sum_norm_inner_mul`.
  * `\label{minimal}` (lines 276–316): `IsMinimalBasis.sum_norm_inner_left_mul_le`,
    `IsMinimalBasis.sum_norm_inner_mul_le`.
  * `\label{maximal}` (lines 318–346): `IsMaximalBasis.sum_norm_inner_left_mul_le`,
    `IsMaximalBasis.sum_norm_inner_mul_le`.

## Formalization Notes

None.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2303_03210

section EquivalenceAndBounds

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [NormedAddCommGroup V] [InnerProductSpace 𝕜 V]

/-! ### 1. Collinearity equivalence of orthonormal bases and stepwise uniqueness -/

/-- Two `Fin n`-indexed orthonormal bases `b` and `e` are *equivalent* if each vector `e i` is a
unit-modulus scalar multiple of `b i`. -/
def AreEquivalent {n : ℕ} (b e : OrthonormalBasis (Fin n) 𝕜 V) : Prop :=
  ∀ i : Fin n, ∃ α : 𝕜, ‖α‖ = 1 ∧ e i = α • b i

/-- Propositional unfolding equation for `AreEquivalent`. -/
theorem areEquivalent_def {n : ℕ} (b e : OrthonormalBasis (Fin n) 𝕜 V) :
    AreEquivalent b e = ∀ i : Fin n, ∃ α : 𝕜, ‖α‖ = 1 ∧ e i = α • b i := by
  rfl

/-- Characterization of `AreEquivalent`. -/
@[simp, grind =]
theorem areEquivalent_iff {n : ℕ} (b e : OrthonormalBasis (Fin n) 𝕜 V) :
    AreEquivalent b e ↔ ∀ i : Fin n, ∃ α : 𝕜, ‖α‖ = 1 ∧ e i = α • b i := by
  rfl

/-- `AreEquivalent` is reflexive. -/
theorem AreEquivalent.refl {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V) : AreEquivalent b b :=
  fun i ↦ ⟨1, norm_one, (one_smul 𝕜 (b i)).symm⟩

/-- `AreEquivalent` is symmetric. -/
theorem AreEquivalent.symm {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V} (h : AreEquivalent b e) :
    AreEquivalent e b := by
  intro i
  obtain ⟨α, hα, hei⟩ := h i
  have hα0 : α ≠ 0 := fun h0 ↦ by simp [h0] at hα
  exact ⟨α⁻¹, by rw [norm_inv, hα, inv_one], by rw [hei, inv_smul_smul₀ hα0]⟩

/-- `AreEquivalent` is transitive. -/
theorem AreEquivalent.trans {n : ℕ} {b₁ b₂ b₃ : OrthonormalBasis (Fin n) 𝕜 V}
    (h₁₂ : AreEquivalent b₁ b₂) (h₂₃ : AreEquivalent b₂ b₃) : AreEquivalent b₁ b₃ := by
  intro i
  obtain ⟨α, hα, h₁⟩ := h₁₂ i
  obtain ⟨β, hβ, h₂⟩ := h₂₃ i
  exact ⟨β * α, by rw [norm_mul, hβ, hα, mul_one], by rw [h₂, h₁, mul_smul]⟩

/-- Equivalent orthonormal bases have equal seminorm on every index. -/
theorem AreEquivalent.seminorm_eq {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) (f : Seminorm 𝕜 V) (i : Fin n) : f (e i) = f (b i) := by
  obtain ⟨α, hα, hei⟩ := h i
  rw [hei, map_smul_eq_mul, hα, one_mul]

/-- Equivalent orthonormal bases yield equal inner-product norms `‖⟪v, e i⟫_𝕜‖ = ‖⟪v, b i⟫_𝕜‖`. -/
theorem AreEquivalent.norm_inner_right_eq {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) (v : V) (i : Fin n) : ‖⟪v, e i⟫_𝕜‖ = ‖⟪v, b i⟫_𝕜‖ := by
  obtain ⟨α, hα, hei⟩ := h i
  rw [hei, inner_smul_right, norm_mul, hα, one_mul]

/-- Equivalent orthonormal bases yield equal inner-product norms `‖⟪e i, v⟫_𝕜‖ = ‖⟪b i, v⟫_𝕜‖`. -/
theorem AreEquivalent.norm_inner_left_eq {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) (v : V) (i : Fin n) : ‖⟪e i, v⟫_𝕜‖ = ‖⟪b i, v⟫_𝕜‖ := by
  obtain ⟨α, hα, hei⟩ := h i
  rw [hei, inner_smul_left, norm_mul, RCLike.norm_conj, hα, one_mul]

private lemma AreEquivalent.isMinimalBasis {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f) :
    IsMinimalBasis e f := by
  rw [Papers.arxiv_2303_03210.isMinimalBasis_iff] at hb ⊢
  intro i u hu horth
  rw [h.seminorm_eq f i]
  exact hb i u hu fun k hk ↦ by
    rw [← norm_eq_zero, ← h.norm_inner_left_eq u k, norm_eq_zero]
    exact horth k hk

/-- Equivalence of orthonormal bases preserves $f$-minimality. -/
theorem AreEquivalent.isMinimalBasis_iff {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) {f : Seminorm 𝕜 V} :
    IsMinimalBasis b f ↔ IsMinimalBasis e f :=
  ⟨h.isMinimalBasis, h.symm.isMinimalBasis⟩

private lemma AreEquivalent.isMaximalBasis {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) :
    IsMaximalBasis e f := by
  rw [Papers.arxiv_2303_03210.isMaximalBasis_iff] at hb ⊢
  intro i u hu horth
  rw [h.seminorm_eq f i]
  exact hb i u hu fun k hk ↦ by
    rw [← norm_eq_zero, ← h.norm_inner_left_eq u k, norm_eq_zero]
    exact horth k hk

/-- Equivalence of orthonormal bases preserves $f$-maximality. -/
theorem AreEquivalent.isMaximalBasis_iff {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    (h : AreEquivalent b e) {f : Seminorm 𝕜 V} :
    IsMaximalBasis b f ↔ IsMaximalBasis e f :=
  ⟨h.isMaximalBasis, h.symm.isMaximalBasis⟩

private lemma inner_eq_zero_of_collinear_prefix {n : ℕ} {b e : OrthonormalBasis (Fin n) 𝕜 V}
    {i : Fin n} (ih : ∀ k < i, ∃ α : 𝕜, ‖α‖ = 1 ∧ e k = α • b k) :
    (∀ k < i, ⟪b k, e i⟫_𝕜 = 0) ∧ (∀ k < i, ⟪e k, b i⟫_𝕜 = 0) := by
  refine ⟨fun k hk ↦ ?_, fun k hk ↦ ?_⟩
  · obtain ⟨α, hα, hek⟩ := ih k hk
    have he0 : ⟪e k, e i⟫_𝕜 = 0 := e.inner_eq_zero hk.ne
    rw [← norm_eq_zero] at he0 ⊢
    simpa only [hek, inner_smul_left, norm_mul, RCLike.norm_conj, hα, one_mul] using he0
  · obtain ⟨α, _, hek⟩ := ih k hk
    rw [hek, inner_smul_left, b.inner_eq_zero hk.ne, mul_zero]

/-- If `b` is an $f$-minimal orthonormal basis and at each step `i` every unit vector `u`
orthogonal to `{b k | k < i}` with `f u ≤ f (b i)` is a unit scalar multiple of `b i`, then an
orthonormal basis `e` is $f$-minimal if and only if `b` and `e` are equivalent. -/
theorem isMinimalBasis_iff_areEquivalent_of_unique {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f)
    (huniq : ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      f u ≤ f (b i) → ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • b i)
    (e : OrthonormalBasis (Fin n) 𝕜 V) :
    IsMinimalBasis e f ↔ AreEquivalent b e := by
  refine ⟨fun he i ↦ ?_, fun h ↦ h.isMinimalBasis_iff.mp hb⟩
  refine WellFounded.induction (C := fun i ↦ ∃ α : 𝕜, ‖α‖ = 1 ∧ e i = α • b i)
    wellFounded_lt i fun i ih ↦ ?_
  obtain ⟨hb_ei, he_bi⟩ := inner_eq_zero_of_collinear_prefix ih
  exact huniq i (e i) (e.orthonormal.1 i) hb_ei
    (((Papers.arxiv_2303_03210.isMinimalBasis_iff e f).mp he) i (b i) (b.orthonormal.1 i) he_bi)

/-- If `b` is an $f$-maximal orthonormal basis and at each step `i` every unit vector `u`
orthogonal to `{b k | k < i}` with `f (b i) ≤ f u` is a unit scalar multiple of `b i`, then an
orthonormal basis `e` is $f$-maximal if and only if `b` and `e` are equivalent. -/
theorem isMaximalBasis_iff_areEquivalent_of_unique {n : ℕ}
    {b : OrthonormalBasis (Fin n) 𝕜 V} {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f)
    (huniq : ∀ (i : Fin n) (u : V), ‖u‖ = 1 → (∀ k < i, ⟪b k, u⟫_𝕜 = 0) →
      f (b i) ≤ f u → ∃ α : 𝕜, ‖α‖ = 1 ∧ u = α • b i)
    (e : OrthonormalBasis (Fin n) 𝕜 V) :
    IsMaximalBasis e f ↔ AreEquivalent b e := by
  refine ⟨fun he i ↦ ?_, fun h ↦ h.isMaximalBasis_iff.mp hb⟩
  refine WellFounded.induction (C := fun i ↦ ∃ α : 𝕜, ‖α‖ = 1 ∧ e i = α • b i)
    wellFounded_lt i fun i ih ↦ ?_
  obtain ⟨hb_ei, he_bi⟩ := inner_eq_zero_of_collinear_prefix ih
  exact huniq i (e i) (e.orthonormal.1 i) hb_ei
    (((Papers.arxiv_2303_03210.isMaximalBasis_iff e f).mp he) i (b i) (b.orthonormal.1 i) he_bi)

/-! ### 2. Coordinate triangle bound and $(2^n - 1)$ inverted triangle inequalities -/

/-- Coordinate triangle upper bound (left-inner convention): for any orthonormal basis `b`,
seminorm `f`, and vector `v`, `f v ≤ ∑ i, ‖⟪b i, v⟫_𝕜‖ * f (b i)`. -/
theorem seminorm_le_sum_norm_inner_left_mul {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) (v : V) :
    f v ≤ ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) := by
  have hsum_le : ∀ s : Finset (Fin n),
      f (∑ i ∈ s, ⟪b i, v⟫_𝕜 • b i) ≤ ∑ i ∈ s, f (⟪b i, v⟫_𝕜 • b i) := by
    intro s
    induction s using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons]
      exact (map_add_le_add f _ _).trans (by gcongr)
  calc
    f v = f (∑ i : Fin n, ⟪b i, v⟫_𝕜 • b i) := by rw [b.sum_repr' v]
    _ ≤ ∑ i : Fin n, f (⟪b i, v⟫_𝕜 • b i) := hsum_le Finset.univ
    _ = ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) :=
      Finset.sum_congr rfl fun i _ ↦ map_smul_eq_mul f _ _

/-- Coordinate triangle upper bound (right-inner convention): for any orthonormal basis `b`,
seminorm `f`, and vector `v`, `f v ≤ ∑ i, ‖⟪v, b i⟫_𝕜‖ * f (b i)`. -/
theorem seminorm_le_sum_norm_inner_mul {n : ℕ} (b : OrthonormalBasis (Fin n) 𝕜 V)
    (f : Seminorm 𝕜 V) (v : V) :
    f v ≤ ∑ i : Fin n, ‖⟪v, b i⟫_𝕜‖ * f (b i) := by
  simpa only [norm_inner_symm v] using seminorm_le_sum_norm_inner_left_mul b f v

private lemma sum_norm_inner_left_mul_succ_le {n : ℕ} (b : OrthonormalBasis (Fin (n + 1)) 𝕜 V)
    (f : Seminorm 𝕜 V) (v : V) (hcoord : ‖⟪b 0, v⟫_𝕜‖ * f (b 0) ≤ f v)
    (htail_le : ∀ u' : (𝕜 ∙ b 0)ᗮ,
      ∑ j : Fin n,
        ‖⟪tailOrthogonal b j, u'⟫_𝕜‖ * (f.comp (𝕜 ∙ b 0)ᗮ.subtype) (tailOrthogonal b j) ≤
          (2 ^ n - 1) * (f.comp (𝕜 ∙ b 0)ᗮ.subtype) u') :
    ∑ i : Fin (n + 1), ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ (n + 1) - 1) * f v := by
  let α : 𝕜 := ⟪b 0, v⟫_𝕜
  let u : V := v - α • b 0
  have hu_mem : u ∈ (𝕜 ∙ b 0)ᗮ := by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    simp [u, α, inner_sub_right, inner_smul_right, inner_self_eq_norm_sq_to_K, b.orthonormal.1 0]
  let u' : (𝕜 ∙ b 0)ᗮ := ⟨u, hu_mem⟩
  have hfu_le : f u ≤ 2 * f v := by
    calc
      f u = f (v - α • b 0) := rfl
      _ ≤ f v + f (α • b 0) := map_sub_le_add f v (α • b 0)
      _ = f v + ‖α‖ * f (b 0) := by rw [map_smul_eq_mul]
      _ ≤ f v + f v := by gcongr
      _ = 2 * f v := (two_mul (f v)).symm
  have hinner_succ : ∀ j : Fin n, ⟪tailOrthogonal b j, u'⟫_𝕜 = ⟪b j.succ, v⟫_𝕜 := by
    intro j
    change ⟪(tailOrthogonal b j : V), v - α • b 0⟫_𝕜 = ⟪b j.succ, v⟫_𝕜
    rw [coe_tailOrthogonal_apply, inner_sub_right, inner_smul_right,
      b.inner_eq_zero (Fin.succ_ne_zero j), mul_zero, sub_zero]
  have h_ih : ∑ j : Fin n, ‖⟪b j.succ, v⟫_𝕜‖ * f (b j.succ) ≤ (2 ^ n - 1) * f u := by
    simpa only [hinner_succ, Seminorm.comp_apply, Submodule.coe_subtype,
      coe_tailOrthogonal_apply] using htail_le u'
  have hpow_nonneg : (0 : ℝ) ≤ 2 ^ n - 1 := by
    have : (1 : ℝ) ≤ 2 ^ n := one_le_pow₀ (by norm_num)
    linarith
  calc
    ∑ i : Fin (n + 1), ‖⟪b i, v⟫_𝕜‖ * f (b i)
      = ‖α‖ * f (b 0) + ∑ j : Fin n, ‖⟪b j.succ, v⟫_𝕜‖ * f (b j.succ) :=
        Fin.sum_univ_succ _
    _ ≤ f v + (2 ^ n - 1) * f u := add_le_add hcoord h_ih
    _ ≤ f v + (2 ^ n - 1) * (2 * f v) := by gcongr
    _ = (2 ^ (n + 1) - 1) * f v := by ring

/-- **Inverted triangle inequality for $f$-minimal bases** (left-inner convention): for any
`𝕜`-seminorm `f`, any $f$-minimal orthonormal basis `b` of `V` indexed by `Fin n`, and any `v : V`,
`∑ i, ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v`. -/
theorem IsMinimalBasis.sum_norm_inner_left_mul_le {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f) (v : V) :
    ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    obtain ⟨hmin0, htail⟩ := (isMinimalBasis_succ_iff b f).mp hb
    have hcoord : ‖⟪b 0, v⟫_𝕜‖ * f (b 0) ≤ f v := by
      by_cases hv : v = 0
      · subst hv; simp
      · have hv_norm_ne : (‖v‖ : 𝕜) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.mpr hv
        let v' : V := (‖v‖ : 𝕜)⁻¹ • v
        have hv'_mem : v' ∈ Metric.sphere (0 : V) 1 := by
          rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, RCLike.norm_ofReal, abs_norm,
            inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv)]
        have hfb0_le : f (b 0) ≤ f v' := hmin0 hv'_mem
        have hfv_eq : f v = ‖v‖ * f v' := by
          have hv_eq : v = (‖v‖ : 𝕜) • v' := (smul_inv_smul₀ hv_norm_ne v).symm
          nth_rw 1 [hv_eq]
          rw [map_smul_eq_mul, RCLike.norm_ofReal, abs_norm]
        have hcs : ‖⟪b 0, v⟫_𝕜‖ ≤ ‖v‖ := by
          simpa only [b.orthonormal.1 0, one_mul] using norm_inner_le_norm (b 0) v
        calc
          ‖⟪b 0, v⟫_𝕜‖ * f (b 0) ≤ ‖v‖ * f (b 0) :=
            mul_le_mul_of_nonneg_right hcs (apply_nonneg f (b 0))
          _ ≤ ‖v‖ * f v' := mul_le_mul_of_nonneg_left hfb0_le (norm_nonneg v)
          _ = f v := hfv_eq.symm
    exact sum_norm_inner_left_mul_succ_le b f v hcoord (ih htail)

/-- **Inverted triangle inequality for $f$-minimal bases** (right-inner convention): for any
`𝕜`-seminorm `f`, any $f$-minimal orthonormal basis `b` of `V` indexed by `Fin n`, and any `v : V`,
`∑ i, ‖⟪v, b i⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v`. -/
theorem IsMinimalBasis.sum_norm_inner_mul_le {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMinimalBasis b f) (v : V) :
    ∑ i : Fin n, ‖⟪v, b i⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v := by
  simpa only [norm_inner_symm v] using hb.sum_norm_inner_left_mul_le v

/-- **Inverted triangle inequality for $f$-maximal bases** (left-inner convention): for any
`𝕜`-seminorm `f`, any $f$-maximal orthonormal basis `b` of `V` indexed by `Fin n`, and any `v : V`,
`∑ i, ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v`. -/
theorem IsMaximalBasis.sum_norm_inner_left_mul_le {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) (v : V) :
    ∑ i : Fin n, ‖⟪b i, v⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v := by
  induction n generalizing V with
  | zero => simp
  | succ n ih =>
    obtain ⟨hmax0, htail⟩ := (isMaximalBasis_succ_iff b f).mp hb
    have hb0_mem : b 0 ∈ Metric.sphere (0 : V) 1 :=
      mem_sphere_zero_iff_norm.mpr (b.orthonormal.1 0)
    exact sum_norm_inner_left_mul_succ_le b f v
      (norm_inner_mul_le_of_isMaxOn_sphere f hb0_mem hmax0 v) (ih htail)

/-- **Inverted triangle inequality for $f$-maximal bases** (right-inner convention): for any
`𝕜`-seminorm `f`, any $f$-maximal orthonormal basis `b` of `V` indexed by `Fin n`, and any `v : V`,
`∑ i, ‖⟪v, b i⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v`. -/
theorem IsMaximalBasis.sum_norm_inner_mul_le {n : ℕ} {b : OrthonormalBasis (Fin n) 𝕜 V}
    {f : Seminorm 𝕜 V} (hb : IsMaximalBasis b f) (v : V) :
    ∑ i : Fin n, ‖⟪v, b i⟫_𝕜‖ * f (b i) ≤ (2 ^ n - 1) * f v := by
  simpa only [norm_inner_symm v] using hb.sum_norm_inner_left_mul_le v

end EquivalenceAndBounds

end Papers.arxiv_2303_03210
