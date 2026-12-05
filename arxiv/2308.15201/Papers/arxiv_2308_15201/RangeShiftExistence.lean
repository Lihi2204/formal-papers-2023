module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. L. Stachó, "On Hermitian interpolation
   of first order data with locally generated C1-splines over triangular meshes",
   arXiv:2308.15201, https://arxiv.org/abs/2308.15201v1. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15201.RangeShift

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Symmetrization and Existence of Range-Shift RSD Rules

Formalization of the symmetrization and existence results in Section 4 of L. L. Stachó
(`arXiv:2308.15201`) under standard Lean axioms.

## Main declarations (`namespace Papers.arxiv_2308_15201`)

- $d$-symmetry and symmetrization: `IsDSymmetric`, `isDSymmetric_def`, `isDSymmetric_iff`,
  `IsDSymmetric.isC1OnReal`, `IsDSymmetric.deriv_one_sub`, `IsDSymmetric.add_one_sub_eq_one`,
  `isDSymmetric_PhiShape`, `chiSymm`, `chiSymm_def`, `chiSymm_swap`, `chiSymm_swap_apply`,
  `chiSymm_isC0OneOn`, `IsRsdRuleOn.chiSymm`, `IsRsdRuleOn.chiSymm_nonnegOrthant`,
  `IsRsdRuleOn.chiSymm_nonnegOrthantPunctured`, `IsRsdRule.chiSymm`,
  `rsdInterp_chiSymm_constGerm_one`.
- Existence of symmetric range-shift RSD rules: `exists_hasRangeShift_isRsdRuleOn_nonnegOrthant`.

## Source correspondence & errata

- `main.tex` (Section 4, lines `1648–1937` excluding `\DEL{...}`):
  - `IsDSymmetric`, `chiSymm`, `IsRsdRule.chiSymm`, `rsdInterp_chiSymm_constGerm_one`:
    Definition `4.11` and Corollary `4.12` (repaired `(4.14)` with factor `1 / 2` in front of
    `chiSymm χ₀`).
  - `exists_hasRangeShift_isRsdRuleOn_nonnegOrthant`: Theorem `4.15` (repaired on all of
    `nonnegOrthant 3` including `0` via `(1 / 3) • δhat` with quadratic radial damping).
- Source discrepancies:
  - `(4.14)` prints `χ₀^{[s]}` with coefficient `1` instead of `1 / 2` inside `sum_s3`.
  - Proof of Theorem `4.15` (`(4.16)`): uses factor `1 / 6` instead of `1 / 3` and omits radial
    damping at `0`.
-/

@[expose] public section

open Filter Finset Set
open scoped Topology

namespace Papers.arxiv_2308_15201

/-! ### 1. d-Symmetry and Symmetrization of RSD Rules -/

section Symmetry411

/-- A shape function $\psi \in C^1([0, 1])$ is $d$-symmetric if its derivative satisfies
$\psi'(t) = \psi'(1 - t)$ for all $t \in [0, 1]$. -/
def IsDSymmetric (ψ : ℝ → ℝ) : Prop :=
  IsC1OnReal (Set.Icc 0 1) ψ ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      extDerivReal (Set.Icc 0 1) ψ t = extDerivReal (Set.Icc 0 1) ψ (1 - t)

/-- Definitional unfolding of `IsDSymmetric`. -/
theorem isDSymmetric_def (ψ : ℝ → ℝ) :
    IsDSymmetric ψ = (IsC1OnReal (Set.Icc 0 1) ψ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        extDerivReal (Set.Icc 0 1) ψ t = extDerivReal (Set.Icc 0 1) ψ (1 - t)) := rfl

/-- Equivalence characterization of `IsDSymmetric`. -/
theorem isDSymmetric_iff (ψ : ℝ → ℝ) :
    IsDSymmetric ψ ↔ IsC1OnReal (Set.Icc 0 1) ψ ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        extDerivReal (Set.Icc 0 1) ψ t = extDerivReal (Set.Icc 0 1) ψ (1 - t) := Iff.rfl

theorem IsDSymmetric.isC1OnReal {ψ : ℝ → ℝ} (h : IsDSymmetric ψ) :
    IsC1OnReal (Set.Icc 0 1) ψ := h.1

theorem IsDSymmetric.deriv_one_sub {ψ : ℝ → ℝ} (h : IsDSymmetric ψ)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    extDerivReal (Set.Icc 0 1) ψ t = extDerivReal (Set.Icc 0 1) ψ (1 - t) := h.2 t ht

/-- Any $d$-symmetric admissible primary shape function satisfies $\psi_0(t) + \psi_0(1 - t) = 1$
on $[0, 1]$. -/
theorem IsDSymmetric.add_one_sub_eq_one {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁) (hd : IsDSymmetric ψ₀)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    ψ₀ t + ψ₀ (1 - t) = 1 := by
  let g : ℝ → ℝ := fun s ↦ ψ₀ s + ψ₀ (1 - s)
  have hg_d : ∀ s ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt g 0 (Set.Icc 0 1) s := fun s hs ↦ by
    have h1 := hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1) hd.1 hs
    have hs' : 1 - s ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr hs.2, by linarith [hs.1]⟩
    have hsub_d : HasDerivWithinAt (fun r : ℝ ↦ 1 - r) (-1) (Set.Icc 0 1) s := by
      simpa using ((hasDerivAt_id s).const_sub 1).hasDerivWithinAt
    have h2 := (hasDerivWithinAt_extDerivReal_of_convex (convex_Icc (0 : ℝ) 1) hd.1 hs').comp s
      hsub_d fun r hr ↦ ⟨sub_nonneg.mpr hr.2, by linarith [hr.1]⟩
    exact (h1.add h2).congr_deriv (by linarith [hd.deriv_one_sub hs])
  have hmvt := (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le (C := 0) hg_d
    (fun _ _ ↦ by rw [norm_zero]) ht ⟨le_rfl, zero_le_one⟩
  simp only [zero_mul, norm_le_zero_iff, sub_eq_zero] at hmvt
  dsimp [g] at hmvt
  rw [← hmvt, hψ.left_zero, sub_zero, hψ.left_one]; ring

/-- The quintic Hermite shape function `PhiShape` is $d$-symmetric. -/
theorem isDSymmetric_PhiShape : IsDSymmetric PhiShape := by
  refine ⟨isC1OnReal_PhiShape, fun t ht ↦ ?_⟩
  have ht' : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
  rw [extDerivReal_PhiShape ht, extDerivReal_PhiShape ht']
  ring

/-- Symmetrization of a complementary shape function in its first two arguments:
$\chi^{[s]}(t_0, t_1, t_2) = \frac{1}{2}\chi(t_0, t_1, t_2) + \frac{1}{2}\chi(t_1, t_0, t_2)$. -/
noncomputable def chiSymm (χ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (t : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (1 / 2 : ℝ) * χ (vec3 (t 0) (t 1) (t 2)) + (1 / 2 : ℝ) * χ (vec3 (t 1) (t 0) (t 2))

/-- Definitional unfolding of `chiSymm`. -/
theorem chiSymm_def (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    chiSymm χ t = (1 / 2 : ℝ) * χ (vec3 (t 0) (t 1) (t 2)) +
      (1 / 2 : ℝ) * χ (vec3 (t 1) (t 0) (t 2)) := rfl

/-- `chiSymm χ` is symmetric in its first two arguments on all of `ℝ³`. -/
theorem chiSymm_swap (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    chiSymm χ (vec3 (t 1) (t 0) (t 2)) = chiSymm χ (vec3 (t 0) (t 1) (t 2)) := by
  simp only [chiSymm_def, vec3_apply_0, vec3_apply_1, vec3_apply_2]; ring

/-- `chiSymm χ` agrees with its `(0, 1)`-swapped evaluation at every `t ∈ ℝ³`. -/
theorem chiSymm_swap_apply (χ : EuclideanSpace ℝ (Fin 3) → ℝ) (t : EuclideanSpace ℝ (Fin 3)) :
    chiSymm χ (vec3 (t 1) (t 0) (t 2)) = chiSymm χ t := by
  rw [chiSymm_swap]
  have heq : vec3 (t 0) (t 1) (t 2) = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
  rw [heq]

private lemma permVec3_102_mapsTo_interior {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    (hswap : MapsTo (permVec3 1 0 2) Ω Ω) :
    MapsTo (permVec3 1 0 2) (interior Ω) (interior Ω) := by
  intro t ht
  obtain ⟨U, hUsub, hUopen, htU⟩ := mem_interior.mp ht
  refine mem_interior.mpr ⟨permVec3 1 0 2 ⁻¹' U, fun s hs ↦ ?_,
    hUopen.preimage (permVec3_continuous 1 0 2), ?_⟩
  · have hinv : permVec3 1 0 2 (permVec3 1 0 2 s) = s :=
      PiLp.ext fun q ↦ by fin_cases q <;> simp [permVec3_def]
    exact hinv ▸ hswap (hUsub hs)
  · have hinv : permVec3 1 0 2 (permVec3 1 0 2 t) = t :=
      PiLp.ext fun q ↦ by fin_cases q <;> simp [permVec3_def]
    simpa [Set.mem_preimage, hinv] using htU

/-- If `χ ∈ C_0^1(ℝ_+^3)`, then its symmetrization `chiSymm χ` also lies in `C_0^1(ℝ_+^3)`. -/
theorem chiSymm_isC0OneOn {χ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hχ : IsC0OneOn (nonnegOrthant 3) χ) :
    IsC0OneOn (nonnegOrthant 3) (chiSymm χ) := by
  have hmap : MapsTo (permVec3 1 0 2) (nonnegOrthant 3) (nonnegOrthant 3) := fun t ht q ↦ by
    fin_cases q <;> simp [permVec3_def, ht 0, ht 1, ht 2]
  have hcomp : IsC1On (nonnegOrthant 3) (χ ∘ permVec3 1 0 2) :=
    hχ.2.1.comp_affine_of_convex (convex_nonnegOrthant 3)
      (nonnegOrthant_subset_closure_interior 3) (permVec3 1 0 2) hmap
  have heq : chiSymm χ = (1 / 2 : ℝ) • χ + (1 / 2 : ℝ) • (χ ∘ permVec3 1 0 2) := by
    ext t
    have hid : vec3 (t 0) (t 1) (t 2) = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
    simp [chiSymm_def, permVec3_def, hid]
  refine ⟨hχ.1, ?_, fun t ht ↦ ?_⟩
  · rw [heq]; exact (hχ.2.1.smul (1 / 2)).add (hcomp.smul (1 / 2))
  · rw [frontier_nonnegOrthant 3] at ht
    obtain ⟨k, hk⟩ := ht.2
    have hfr2 : permVec3 1 0 2 t ∈ frontier (nonnegOrthant 3) := by
      rw [frontier_nonnegOrthant 3]
      refine ⟨hmap ht.1, ?_⟩
      rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl
      · exact ⟨1, by simp [permVec3_def, hk]⟩
      · exact ⟨0, by simp [permVec3_def, hk]⟩
      · exact ⟨2, by simp [permVec3_def, hk]⟩
    have hid : vec3 (t 0) (t 1) (t 2) = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
    rw [chiSymm_def, hid, ← permVec3_def, hχ.2.2 t (frontier_nonnegOrthant 3 ▸ ht),
      hχ.2.2 _ hfr2]; ring

/-- Symmetrizing `χ₀` in a `d`-symmetric RSD rule preserves the RSD rule property on any
swap-invariant domain `Ω`. -/
theorem IsRsdRuleOn.chiSymm {Ω : Set (EuclideanSpace ℝ (Fin 3))}
    {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn Ω ψ₀ ψ₁ χ₀ χ₁) (hd : IsDSymmetric ψ₀)
    (hswap : MapsTo (permVec3 1 0 2) Ω Ω) :
    IsRsdRuleOn Ω ψ₀ ψ₁ (Papers.arxiv_2308_15201.chiSymm χ₀) χ₁ := by
  have hdense := hrule.isC1On_left.subset_closure_interior
  have hswap_int := permVec3_102_mapsTo_interior hswap
  have hcomp : IsC1On Ω (χ₀ ∘ permVec3 1 0 2) :=
    hrule.isC1On_left.comp_affine hdense (permVec3 1 0 2) hswap hswap_int
  have heq : Papers.arxiv_2308_15201.chiSymm χ₀ =
      (1 / 2 : ℝ) • χ₀ + (1 / 2 : ℝ) • (χ₀ ∘ permVec3 1 0 2) := by
    ext t
    have hid : vec3 (t 0) (t 1) (t 2) = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
    simp [chiSymm_def, permVec3_def, hid]
  have hc1_s : IsC1On Ω (Papers.arxiv_2308_15201.chiSymm χ₀) :=
    heq ▸ (hrule.isC1On_left.smul _).add (hcomp.smul _)
  have hpd : ∀ m : Fin 3, ∀ t ∈ Ω,
      extPartialDeriv Ω (Papers.arxiv_2308_15201.chiSymm χ₀) m t =
      (1 / 2 : ℝ) * extPartialDeriv Ω χ₀ m t +
        (1 / 2 : ℝ) * extPartialDeriv Ω χ₀ (![(1 : Fin 3), 0, 2] m) (permVec3 1 0 2 t) := by
    intro m t ht
    have hsm : ∀ (c : ℝ) {f : EuclideanSpace ℝ (Fin 3) → ℝ}, IsC1On Ω f →
        extPartialDeriv Ω (c • f) m t = c * extPartialDeriv Ω f m t := fun c f hf ↦ by
      rw [← c1FDeriv_single Ω (c • f) t m, c1FDeriv_smul c hf ht, smul_apply,
        smul_eq_mul, c1FDeriv_single]
    rw [heq, extPartialDeriv_add (hrule.isC1On_left.smul _) (hcomp.smul _) m ht,
      hsm _ hrule.isC1On_left, hsm _ hcomp,
      extPartialDeriv_comp_affine hrule.isC1On_left hdense (permVec3 1 0 2) hswap hswap_int m ht]
    have hsum3 : (∑ q : Fin 3, extPartialDeriv Ω χ₀ q (permVec3 1 0 2 t) *
        (permVec3 1 0 2).linear (EuclideanSpace.single m 1) q) =
        extPartialDeriv Ω χ₀ (![(1 : Fin 3), 0, 2] m) (permVec3 1 0 2 t) := by
      rw [Fin.sum_univ_three]
      fin_cases m <;> simp [permVec3_linear_coord]
    rw [hsum3]
  have hsw_edge : ∀ k : Fin 3, ∀ {t : EuclideanSpace ℝ (Fin 3)}, t ∈ unitSimplex3Edge k →
      permVec3 1 0 2 t ∈ unitSimplex3Edge (![(1 : Fin 3), 0, 2] k) := by
    intro k t ht
    have hS : (1, 0, 2) ∈ S3 := by decide
    refine ⟨permVec3_mapsTo_unitSimplex3 hS ht.1, ?_⟩
    rcases (by omega : k = 0 ∨ k = 1 ∨ k = 2) with rfl | rfl | rfl <;>
      simpa [permVec3_def] using ht.2
  refine ⟨hrule.isAdmissibleShapePair, hrule.unitSimplex3_subset,
    hrule.unitSimplex3Interior_subset_interior, hc1_s, hrule.isC1On_right, ?_, ?_, ?_, ?_⟩
  · intro k t ht
    have hsw := hsw_edge k ht
    have hid : vec3 (t 0) (t 1) (t 2) = t := PiLp.ext fun q ↦ by fin_cases q <;> rfl
    refine ⟨?_, (hrule.eq_zero_edge ht).2⟩
    rw [chiSymm_def, hid, ← permVec3_def, (hrule.eq_zero_edge ht).1, (hrule.eq_zero_edge hsw).1]
    ring
  · intro t ht
    have ht1 : 1 - t ∈ Set.Icc (0 : ℝ) 1 := ⟨sub_nonneg.mpr ht.2, by linarith [ht.1]⟩
    have hm : vec3 t (1 - t) 0 ∈ Ω := hrule.unitSimplex3_subset
      ⟨fun q ↦ by fin_cases q <;> simp [ht.1, sub_nonneg.mpr ht.2], by simp⟩
    refine ⟨?_, (hrule.extPartialDeriv_two ht).2⟩
    rw [hpd 2 _ hm]
    have h2 : extPartialDeriv Ω χ₀ 2 (vec3 t (1 - t) 0) = extDerivReal (Set.Icc 0 1) ψ₀ t :=
      (hrule.extPartialDeriv_two ht).1
    have h2' : extPartialDeriv Ω χ₀ (![(1 : Fin 3), 0, 2] 2)
        (permVec3 1 0 2 (vec3 t (1 - t) 0)) = extDerivReal (Set.Icc 0 1) ψ₀ (1 - t) := by
      have hp : permVec3 1 0 2 (vec3 t (1 - t) 0) = vec3 (1 - t) (1 - (1 - t)) 0 := by
        simp [permVec3_def]
      change extPartialDeriv Ω χ₀ 2 (permVec3 1 0 2 (vec3 t (1 - t) 0)) = _
      rw [hp]; exact (hrule.extPartialDeriv_two ht1).1
    rw [h2, h2', ← hd.deriv_one_sub ht]; ring
  · intro t ht m
    rcases ht with ht0 | ht1
    · have hm := hrule.unitSimplex3_subset ht0.1
      refine ⟨?_, (hrule.extPartialDeriv_edge_zero_one (Or.inl ht0) m).2⟩
      rw [hpd m t hm, (hrule.extPartialDeriv_edge_zero_one (Or.inl ht0) m).1,
        (hrule.extPartialDeriv_edge_zero_one (Or.inr (hsw_edge 0 ht0)) _).1]; ring
    · have hm := hrule.unitSimplex3_subset ht1.1
      refine ⟨?_, (hrule.extPartialDeriv_edge_zero_one (Or.inr ht1) m).2⟩
      rw [hpd m t hm, (hrule.extPartialDeriv_edge_zero_one (Or.inr ht1) m).1,
        (hrule.extPartialDeriv_edge_zero_one (Or.inl (hsw_edge 1 ht1)) _).1]; ring
  · intro t ht m hm
    have hmem := hrule.unitSimplex3_subset ht.1
    refine ⟨?_, (hrule.extPartialDeriv_edge_two ht hm).2⟩
    rw [hpd m t hmem, (hrule.extPartialDeriv_edge_two ht hm).1]
    have hm' : (![(1 : Fin 3), 0, 2] m) ∈ ({0, 1} : Finset (Fin 3)) := by
      rcases Finset.mem_insert.mp hm with rfl | hm1
      · decide
      · rw [Finset.mem_singleton.mp hm1]; decide
    rw [(hrule.extPartialDeriv_edge_two (hsw_edge 2 ht) hm').1]; ring

/-- On `nonnegOrthant 3`, symmetrizing `χ₀` in a `d`-symmetric RSD rule yields an RSD rule. -/
theorem IsRsdRuleOn.chiSymm_nonnegOrthant {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁ χ₀ χ₁) (hd : IsDSymmetric ψ₀) :
    IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁ (Papers.arxiv_2308_15201.chiSymm χ₀) χ₁ :=
  hrule.chiSymm hd fun t ht q ↦ by fin_cases q <;> simp [permVec3_def, ht 0, ht 1, ht 2]

/-- On `nonnegOrthantPunctured 3`, symmetrizing `χ₀` yields an RSD rule. -/
theorem IsRsdRuleOn.chiSymm_nonnegOrthantPunctured {ψ₀ ψ₁ : ℝ → ℝ}
    {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRuleOn (nonnegOrthantPunctured 3) ψ₀ ψ₁ χ₀ χ₁) (hd : IsDSymmetric ψ₀) :
    IsRsdRuleOn (nonnegOrthantPunctured 3) ψ₀ ψ₁
      (Papers.arxiv_2308_15201.chiSymm χ₀) χ₁ :=
  hrule.chiSymm hd fun t ht ↦ ⟨fun q ↦ by fin_cases q <;> simp [permVec3_def, ht.1 0, ht.1 1,
    ht.1 2], fun h0 ↦ ht.2 (PiLp.ext fun q ↦ by
      have hq := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v (![(1 : Fin 3), 0, 2] q)) h0
      fin_cases q <;> simpa [permVec3_def] using hq)⟩

/-- Domain-free symmetrization: if `[ψ₀, ψ₁, χ₀, χ₁]` is an RSD rule and `ψ₀` is `d`-symmetric,
then `[ψ₀, ψ₁, chiSymm χ₀, χ₁]` is also an RSD rule. -/
theorem IsRsdRule.chiSymm {ψ₀ ψ₁ : ℝ → ℝ} {χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hrule : IsRsdRule ψ₀ ψ₁ χ₀ χ₁) (hd : IsDSymmetric ψ₀) :
    IsRsdRule ψ₀ ψ₁ (Papers.arxiv_2308_15201.chiSymm χ₀) χ₁ := by
  obtain ⟨Ω, hΩ⟩ := hrule
  let U := interior Ω ∩ permVec3 1 0 2 ⁻¹' interior Ω ∩ interior (nonnegOrthant 3)
  let Ω' := unitSimplex3 ∪ U
  have hU_open : IsOpen U := (isOpen_interior.inter
    (isOpen_interior.preimage (permVec3_continuous 1 0 2))).inter isOpen_interior
  have hU_int : unitSimplex3Interior ⊆ U := fun t ht ↦
    ⟨⟨hΩ.unitSimplex3Interior_subset_interior ht,
      hΩ.unitSimplex3Interior_subset_interior
        (permVec3_mapsTo_unitSimplex3Interior (l := 1) (m := 0) (n := 2) (by decide) ht)⟩,
     unitSimplex3Interior_subset_interior_nonnegOrthant ht⟩
  have hsub_nn : Ω' ⊆ nonnegOrthant 3 := Set.union_subset unitSimplex3_subset_nonnegOrthant
    (fun _ ht ↦ interior_subset ht.2)
  have hint' : interior Ω' = U := by
    refine Subset.antisymm (fun t ht ↦ ?_) (interior_maximal Set.subset_union_right hU_open)
    have ht_nn := interior_mono hsub_nn ht
    rcases interior_subset ht with htS | htU
    · rw [interior_nonnegOrthant_eq_posOrthant] at ht_nn; exact hU_int ⟨htS, ht_nn⟩
    · exact htU
  have hdense' : Ω' ⊆ closure (interior Ω') := by
    rw [hint']
    rintro t (htS | htU)
    · exact closure_mono hU_int (unitSimplex3_subset_closure_interior htS)
    · exact subset_closure htU
  have hsubΩ : Ω' ⊆ Ω :=
    Set.union_subset hΩ.unitSimplex3_subset (fun _ ht ↦ interior_subset ht.1.1)
  have hswap' : MapsTo (permVec3 1 0 2) Ω' Ω' := by
    rintro t (htS | htU)
    · exact Or.inl (permVec3_mapsTo_unitSimplex3 (by decide) htS)
    · refine Or.inr ⟨⟨htU.1.2, ?_⟩, ?_⟩
      · have hinv : permVec3 1 0 2 (permVec3 1 0 2 t) = t :=
          PiLp.ext fun q ↦ by fin_cases q <;> simp [permVec3_def]
        simpa [Set.mem_preimage, hinv] using htU.1.1
      · dsimp only [U] at htU
        rw [interior_nonnegOrthant_eq_posOrthant] at htU ⊢
        intro q; fin_cases q <;> simp [permVec3_def, htU.2 0, htU.2 1, htU.2 2]
  exact ⟨Ω', (hΩ.mono hsubΩ Set.subset_union_left (hint' ▸ hU_int) hdense').chiSymm hd hswap'⟩

/-- Symmetrized constant-unit RSD expansion (with symmetric `1 / 2` weighting on both `ψ₀` and
`chiSymm χ₀`): for any triangle `T` and transversal edge directions `u`, `rsdInterp` of
`constGerm T 1` using `chiSymm χ₀` equals
`sum_s3 (fun l m n ↦ (1 / 2) * ψ₀ (λ_l) + (1 / 2) * chiSymm χ₀ (λ_l, λ_m, λ_n))`. -/
theorem rsdInterp_chiSymm_constGerm_one (ψ₀ ψ₁ : ℝ → ℝ)
    (χ₀ χ₁ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    {u : Fin 3 → EuclideanSpace ℝ (Fin 2)} (hu : IsTransversalEdgeDirs T u)
    (x : EuclideanSpace ℝ (Fin 2)) :
    rsdInterp ψ₀ ψ₁ (chiSymm χ₀) χ₁ (FirstOrderGerm.constGerm T 1) u x =
      sum_s3 (fun l m n ↦ (1 / 2 : ℝ) * ψ₀ (baryWeight T l x) +
        (1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T l m n x)) := by
  rw [rsdInterp_constGerm_one_grouped]
  have hterm : ∀ n : Fin 3,
      (derivWeight T (n + 1) (u n) / derivWeight T n (u n)) *
          chiSymm χ₀ (permBaryTriple T (n + 1) (n + 2) n x) +
        (derivWeight T (n + 2) (u n) / derivWeight T n (u n)) *
          chiSymm χ₀ (permBaryTriple T (n + 2) (n + 1) n x) =
      -((1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T (n + 1) (n + 2) n x) +
        (1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T (n + 2) (n + 1) n x)) := by
    intro n
    have hχeq : chiSymm χ₀ (permBaryTriple T (n + 2) (n + 1) n x) =
        chiSymm χ₀ (permBaryTriple T (n + 1) (n + 2) n x) := by
      have h := chiSymm_swap χ₀ (permBaryTriple T (n + 1) (n + 2) n x)
      simpa [permBaryTriple_def] using h
    have hsumG : derivWeight T (n + 1) (u n) + derivWeight T (n + 2) (u n) +
        derivWeight T n (u n) = 0 := by
      have h0 := sum_derivWeight_apply_eq_zero T (u n)
      rw [Fin.sum_univ_three] at h0
      rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2) with rfl | rfl | rfl <;>
        [change derivWeight T 1 (u 0) + derivWeight T 2 (u 0) + derivWeight T 0 (u 0) = 0;
         change derivWeight T 2 (u 1) + derivWeight T 0 (u 1) + derivWeight T 1 (u 1) = 0;
         change derivWeight T 0 (u 2) + derivWeight T 1 (u 2) + derivWeight T 2 (u 2) = 0] <;>
        linarith
    have hne : derivWeight T n (u n) ≠ 0 := hu.derivWeight_ne_zero n
    have hratio : derivWeight T (n + 1) (u n) / derivWeight T n (u n) +
        derivWeight T (n + 2) (u n) / derivWeight T n (u n) = -1 := by
      field_simp [hne]; linarith
    rw [hχeq, ← add_mul, hratio]; ring
  simp_rw [hterm, sub_neg_eq_add]
  have h1 : (∑ n : Fin 3, ψ₀ (baryWeight T n x)) =
      sum_s3 (fun l _ _ ↦ (1 / 2 : ℝ) * ψ₀ (baryWeight T l x)) := by
    rw [sum_s3_eq_sum_first]; refine Finset.sum_congr rfl fun l _ ↦ ?_; ring
  have h2 : (∑ n : Fin 3, ((1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T (n + 1) (n + 2) n x) +
        (1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T (n + 2) (n + 1) n x))) =
      sum_s3 (fun l m n ↦ (1 / 2 : ℝ) * chiSymm χ₀ (permBaryTriple T l m n x)) := by
    rw [sum_s3_eq_sum_third]
  rw [Finset.sum_add_distrib, h1, h2, sum_s3_def, sum_s3_def, sum_s3_def, ← Finset.sum_add_distrib]

end Symmetry411

/-! ### 2. Existence of Range-Shift RSD Rules on the Nonnegative Orthant -/

section Existence415

private noncomputable def s3Sum (t : EuclideanSpace ℝ (Fin 3)) : ℝ := t 0 + t 1 + t 2

private lemma continuousOn_nonnegOrthant3_of_pos_bound {F : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hF0 : F 0 = 0) (hcont : ContinuousOn F (nonnegOrthant 3 \ {0}))
    (hbd : ∃ C > 0, ∀ t ∈ nonnegOrthant 3, s3Sum t ≤ 1 → |F t| ≤ C * s3Sum t) :
    ContinuousOn F (nonnegOrthant 3) := by
  intro x hx
  by_cases hx0 : x = 0
  · subst hx0
    rw [Metric.continuousWithinAt_iff]
    intro ε hε
    obtain ⟨C, hC0, hC⟩ := hbd
    let δ := min (1 / 3 : ℝ) (ε / (3 * C))
    refine ⟨δ, lt_min (by norm_num) (div_pos hε (by positivity)), fun y hy hdist ↦ ?_⟩
    have hy_le : ∀ k : Fin 3, y k ≤ dist y 0 := fun k ↦ by
      have := PiLp.norm_apply_le y k
      rw [Real.norm_of_nonneg (hy k), ← dist_zero_right] at this
      exact this
    have hs_le : s3Sum y ≤ 3 * dist y 0 := by
      dsimp [s3Sum]; linarith [hy_le 0, hy_le 1, hy_le 2]
    have hs1 : s3Sum y ≤ 1 := hs_le.trans (by linarith [min_le_left (1 / 3 : ℝ) (ε / (3 * C))])
    rw [Real.dist_eq, hF0, sub_zero]
    calc |F y| ≤ C * s3Sum y := hC y hy hs1
      _ ≤ C * (3 * dist y 0) := mul_le_mul_of_nonneg_left hs_le hC0.le
      _ < C * (3 * (ε / (3 * C))) := by
        gcongr; exact hdist.trans_le (min_le_right _ _)
      _ = ε := by field_simp [hC0.ne']
  · have hc_diff : ContinuousWithinAt F (nonnegOrthant 3 \ {0}) x := hcont x ⟨hx, hx0⟩
    rw [Metric.continuousWithinAt_iff] at hc_diff ⊢
    intro ε hε
    obtain ⟨δ, hδ0, hδ⟩ := hc_diff ε hε
    refine ⟨min δ (dist x 0), lt_min hδ0 (dist_pos.mpr hx0), fun y hy hdist ↦ ?_⟩
    have hy0 : y ≠ 0 := by
      intro hyz; subst hyz; linarith [min_le_right δ (dist x 0), dist_comm x 0]
    exact hδ ⟨hy, hy0⟩ (hdist.trans_le (min_le_left _ _))

private lemma sum_s3_permVec3 (F : ℝ → ℝ → ℝ → ℝ) {a b c : Fin 3} (hS : (a, b, c) ∈ S3)
    (t : EuclideanSpace ℝ (Fin 3)) :
    sum_s3 (fun l m n ↦ F (vec3 (t a) (t b) (t c) l) (vec3 (t a) (t b) (t c) m)
        (vec3 (t a) (t b) (t c) n)) =
      sum_s3 (fun l m n ↦ F (t l) (t m) (t n)) := by
  rw [mem_S3_iff] at hS; simp only [sum_s3_eq]
  rcases (by omega : a = 0 ∨ a = 1 ∨ a = 2) with rfl | rfl | rfl <;>
    rcases (by omega : b = 0 ∨ b = 1 ∨ b = 2) with rfl | rfl | rfl <;>
    rcases (by omega : c = 0 ∨ c = 1 ∨ c = 2) with rfl | rfl | rfl <;>
    first
    | exact absurd rfl hS.1 | exact absurd rfl hS.2.1 | exact absurd rfl hS.2.2
    | (simp only [vec3_apply_0, vec3_apply_1, vec3_apply_2]; first | done | ring)

private lemma c1FDeriv_const_sub {N : ℕ} {Ω : Set (EuclideanSpace ℝ (Fin N))} (c : ℝ)
    {f : EuclideanSpace ℝ (Fin N) → ℝ} (hf : IsC1On Ω f) {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ Ω) : c1FDeriv Ω (fun y ↦ c - f y) x = -c1FDeriv Ω f x := by
  rw [show (fun y ↦ c - f y) = (fun _ ↦ c) - f from rfl,
    c1FDeriv_sub (IsC1On.const hf.subset_closure_interior c) hf hx,
    c1FDeriv_const hf.subset_closure_interior c hx, zero_sub]

/-- Existence of range-shift RSD rules on the closed nonnegative orthant: for every
admissible shape pair `(ψ₀, ψ₁)` with `ψ₀` $d$-symmetric, there exist symmetric
$\chi_0^* \in C_0^1(\mathbb{R}_+^3)$ and $\chi_1^* \in C_0^1(\mathbb{R}_+^3)$ forming an RSD
rule `[ψ₀, ψ₁, χ₀*, χ₁*]` on `nonnegOrthant 3` with the range shift property. -/
theorem exists_hasRangeShift_isRsdRuleOn_nonnegOrthant {ψ₀ ψ₁ : ℝ → ℝ}
    (hψ : IsAdmissibleShapePair ψ₀ ψ₁) (hd : IsDSymmetric ψ₀) :
    ∃ χ₀' χ₁' : EuclideanSpace ℝ (Fin 3) → ℝ,
      IsC0OneOn (nonnegOrthant 3) χ₀' ∧
      IsC0OneOn (nonnegOrthant 3) χ₁' ∧
      IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁ χ₀' χ₁' ∧
      HasRangeShift ψ₀ ψ₁ χ₀' χ₁' ∧
      ∀ t : EuclideanSpace ℝ (Fin 3),
        χ₀' (vec3 (t 0) (t 1) (t 2)) = χ₀' (vec3 (t 1) (t 0) (t 2)) := by
  obtain ⟨χ₀, χ₁, hc0, hc1, hrule⟩ := exists_isRsdRuleOn_nonnegOrthant hψ
  let χs := chiSymm χ₀
  have hcs : IsC0OneOn (nonnegOrthant 3) χs := chiSymm_isC0OneOn hc0
  have hrules : IsRsdRuleOn (nonnegOrthant 3) ψ₀ ψ₁ χs χ₁ :=
    hrule.chiSymm_nonnegOrthant hd
  let δ : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    sum_s3 (fun l m n ↦ 1 / 6 - (1 / 2 : ℝ) * ψ₀ (t l) - (1 / 2 : ℝ) * χs (vec3 (t l) (t m) (t n)))
  have hδ_c1 : IsC1On unitCube3 δ := by
    let pr : Fin 3 → EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ :=
      fun i ↦ PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) i
    have hpr : ∀ i : Fin 3, IsC1On unitCube3 (pr i) :=
      fun i ↦ IsC1On.of_contDiff unitCube3_subset_closure_interior (pr i).contDiff
    have hψ_t : ∀ l : Fin 3, IsC1On unitCube3 (ψ₀ ∘ pr l) := fun l ↦
      hψ.isC1OnReal_left.comp_isC1On_of_convex (convex_Icc 0 1) (hpr l) fun t ht ↦ ht l
    have hχ_t : ∀ l m n : Fin 3, IsC1On unitCube3 (χs ∘ permVec3 l m n) := fun l m n ↦
      hcs.2.1.comp_affine_of_convex (convex_nonnegOrthant 3) unitCube3_subset_closure_interior
        (permVec3 l m n) fun t ht q ↦ by fin_cases q <;> simp [permVec3_def, (ht _).1]
    have heq : δ = ∑ p ∈ S3, fun t ↦ (1 / 6 : ℝ) - (1 / 2 : ℝ) * (ψ₀ ∘ pr p.1) t -
        (1 / 2 : ℝ) * (χs ∘ permVec3 p.1 p.2.1 p.2.2) t := by
      ext t; simp [δ, sum_s3_def, permVec3_def, pr]
    rw [heq]
    refine IsC1On.sum S3 unitCube3_subset_closure_interior _ fun p _ ↦ ?_
    exact ((IsC1On.const unitCube3_subset_closure_interior (1 / 6)).sub
      ((hψ_t p.1).smul (1 / 2))).sub ((hχ_t p.1 p.2.1 p.2.2).smul (1 / 2))
  have hδ_edge : ∀ k : Fin 3, ∀ t ∈ unitSimplex3Edge k,
      δ t = 0 ∧
      extPartialDeriv unitCube3 δ 0 t = extPartialDeriv unitCube3 δ 1 t ∧
      extPartialDeriv unitCube3 δ 1 t = extPartialDeriv unitCube3 δ 2 t := by
    intro k t ht
    let T := stdPlanarTriangle
    let u := stdEdgeDirs
    have hu := isTransversalEdgeDirs_stdEdgeDirs
    obtain ⟨x, hx, hbx⟩ := baryTriple_surjective_unitSimplex T t
      ((mem_unitSimplex_iff_unitSimplex3 t).mpr ht.1)
    let F := rsdInterp ψ₀ ψ₁ χs χ₁ (FirstOrderGerm.constGerm T 1) u
    have hF_c1 : IsC1On T.closedSimplex F :=
      rsdInterp_isC1On hψ.isC1OnReal_left hψ.isC1OnReal_right hrules.unitSimplex3_subset
        hrules.unitSimplex3Interior_subset_interior hcs.2.1 hc1.2.1
        (FirstOrderGerm.constGerm T 1) u
    have hF_eq : ∀ y : EuclideanSpace ℝ (Fin 2), 1 - F y = δ (baryTriple T y) := fun y ↦ by
      dsimp only [F]
      rw [rsdInterp_chiSymm_constGerm_one ψ₀ ψ₁ χ₀ χ₁ T hu y]
      have h16 : sum_s3 (fun _ _ _ : Fin 3 ↦ (1 / 6 : ℝ)) = 1 := by simp [sum_s3_eq]; norm_num
      simp only [δ, baryTriple_apply, permBaryTriple_def, sum_s3_def]
      have hs6 : (∑ _ ∈ S3, (1 / 6 : ℝ)) = 1 := by simpa [sum_s3_def] using h16
      calc (1 : ℝ) - ∑ p ∈ S3, ((1 / 2 : ℝ) * ψ₀ (baryWeight T p.1 y) +
          (1 / 2 : ℝ) * χs (vec3 (baryWeight T p.1 y) (baryWeight T p.2.1 y)
            (baryWeight T p.2.2 y)))
          = ∑ _ ∈ S3, (1 / 6 : ℝ) - ∑ p ∈ S3, ((1 / 2 : ℝ) * ψ₀ (baryWeight T p.1 y) +
              (1 / 2 : ℝ) * χs (vec3 (baryWeight T p.1 y) (baryWeight T p.2.1 y)
                (baryWeight T p.2.2 y))) := by rw [hs6]
        _ = ∑ p ∈ S3, ((1 / 6 : ℝ) - (1 / 2 : ℝ) * ψ₀ (baryWeight T p.1 y) -
              (1 / 2 : ℝ) * χs (vec3 (baryWeight T p.1 y) (baryWeight T p.2.1 y)
                (baryWeight T p.2.2 y))) := by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
    have hS3k : (k + 1, k + 2, k) ∈ S3 := by fin_cases k <;> decide
    have hne_k : k + 1 ≠ k + 2 := by fin_cases k <;> decide
    have hne1 : k + 1 ≠ k := by fin_cases k <;> decide
    have hne2 : k + 2 ≠ k := by fin_cases k <;> decide
    have hx_face : x ∈ T.faceSet {k + 1, k + 2} := by
      rw [mem_faceSet_pair_iff_baryWeight T hne_k hne1 hne2 x]
      refine ⟨hx, ?_⟩
      rw [← baryTriple_apply T x k, hbx]; exact ht.2
    obtain ⟨r, hr, hxr⟩ := (mem_faceSet_pair_iff_exists_edgePoint T (k + 1) (k + 2) x).mp hx_face
    have hedge_val : ∀ s ∈ Set.Icc (0 : ℝ) 1, 1 - F (edgePoint T (k + 1) (k + 2) s) = 0 := by
      intro s hs
      dsimp only [F]
      rw [rsdInterp_eq_basicTriInterp_on_edge hrules (FirstOrderGerm.constGerm T 1) u hne_k
          (edgePoint_mem_faceSet T (k + 1) (k + 2) hs)]
      have hbt := basicTriInterp_edgePoint hψ (FirstOrderGerm.constGerm T 1) hne_k hne2 hne1 s
      simp only [FirstOrderGerm.constGerm_tri, FirstOrderGerm.constGerm_val,
        FirstOrderGerm.constGerm_grad, zero_apply, mul_zero, mul_one, add_zero] at hbt
      rw [hbt, hd.add_one_sub_eq_one hψ hs, sub_self]
    have hδ0 : δ t = 0 := by rw [← hbx, ← hF_eq x, hxr]; exact hedge_val r hr
    have hsub_c1 : IsC1On T.closedSimplex (fun y ↦ 1 - F y) :=
      (IsC1On.const (closedSimplex_subset_closure_interior T) 1).sub hF_c1
    have hdir_edge : c1FDeriv T.closedSimplex (fun y ↦ 1 - F y) x
        (T.points (k + 1) - T.points (k + 2)) = 0 := by
      have hγ_d : HasDerivAt (fun s : ℝ ↦ edgePoint T (k + 1) (k + 2) s)
          (T.points (k + 1) - T.points (k + 2)) r := by
        have heq : (fun s : ℝ ↦ edgePoint T (k + 1) (k + 2) s) =
            fun s ↦ T.points (k + 2) + s • (T.points (k + 1) - T.points (k + 2)) :=
          funext fun s ↦ by simp [edgePoint_def]; module
        rw [heq]
        simpa using ((hasDerivAt_id r).smul_const (T.points (k + 1) - T.points (k + 2))).const_add
          (T.points (k + 2))
      have hx_ep : edgePoint T (k + 1) (k + 2) r ∈ T.closedSimplex := hxr ▸ hx
      have hcomp := (hasFDerivWithinAt_c1FDeriv_of_convex T.convex_closedSimplex hsub_c1
        hx_ep).comp_hasDerivWithinAt r hγ_d.hasDerivWithinAt
        fun s hs ↦ edgePoint_mem_closedSimplex T (k + 1) (k + 2) hs
      have hzero : HasDerivWithinAt ((fun y ↦ 1 - F y) ∘ edgePoint T (k + 1) (k + 2)) 0
          (Set.Icc 0 1) r :=
        (hasDerivWithinAt_const r (Set.Icc 0 1) (0 : ℝ)).congr hedge_val (hedge_val r hr)
      have heq := congrArg (fun L : ℝ →L[ℝ] ℝ ↦ L 1)
        ((uniqueDiffOn_Icc zero_lt_one r hr).eq hcomp hzero)
      simpa [← hxr] using heq
    have hdir_u : c1FDeriv T.closedSimplex (fun y ↦ 1 - F y) x (u k) = 0 := by
      have hmod := isRsdMod_rsdCorrection hrules (FirstOrderGerm.constGerm T 1) hu
      have hdu := hmod.2 (k + 1) (k + 2) k hS3k x hx_face
      simp only [FirstOrderGerm.constGerm_grad, zero_apply, mul_zero, add_zero] at hdu
      have hF_u : c1FDeriv T.closedSimplex F x (u k) = 0 := hdu
      rw [c1FDeriv_const_sub 1 hF_c1 hx, neg_apply, hF_u, neg_zero]
    have hc_z : c1FDeriv T.closedSimplex (fun y ↦ 1 - F y) x = 0 :=
      hu.eq_zero_of_edge_and_dir hne_k hne2 hne1 hdir_edge hdir_u
    have hcomp_z : c1FDeriv T.closedSimplex (δ ∘ baryTriple T) x = 0 :=
      (c1FDeriv_congr (fun y _ ↦ (hF_eq y).symm) x).trans hc_z
    rw [c1FDeriv_comp_baryTriple_eq_zero_iff unitSimplex3_subset_unitCube3
        unitSimplex3Interior_subset_interior_unitCube3 hδ_c1 T hx, hbx] at hcomp_z
    exact ⟨hδ0, hcomp_z⟩
  let δhat : EuclideanSpace ℝ (Fin 3) → ℝ := fun t ↦
    if s3Sum t = 0 then 0 else (s3Sum t) ^ 2 * δ ((s3Sum t)⁻¹ • t)
  let δhatDeriv : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ := fun m t ↦
    if s3Sum t = 0 then 0 else
      2 * s3Sum t * δ ((s3Sum t)⁻¹ • t) +
        s3Sum t * extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t) -
        ∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)
  have hnorm_mem : ∀ {t : EuclideanSpace ℝ (Fin 3)}, t ∈ nonnegOrthant 3 → s3Sum t ≠ 0 →
      (s3Sum t)⁻¹ • t ∈ unitSimplex3 := fun {t} ht hs0 ↦ by
    have hsp : 0 < s3Sum t := lt_of_le_of_ne
      (add_nonneg (add_nonneg (ht 0) (ht 1)) (ht 2)) hs0.symm
    refine ⟨fun q ↦ mul_nonneg (inv_nonneg.mpr hsp.le) (ht q), ?_⟩
    simp only [PiLp.smul_apply, smul_eq_mul, ← mul_add]
    exact inv_mul_cancel₀ hs0
  have hbound : ∃ M > 0, ∀ t ∈ unitSimplex3,
      |δ t| ≤ M ∧ ∀ q : Fin 3, |extPartialDeriv unitCube3 δ q t| ≤ M := by
    have hne_s : unitSimplex3.Nonempty := ⟨vec3 1 0 0,
      ⟨fun q ↦ by fin_cases q <;> simp, by norm_num⟩⟩
    obtain ⟨t₀, _, ht₀⟩ := isCompact_unitSimplex3.exists_isMaxOn hne_s
      ((hδ_c1.continuousOn.mono unitSimplex3_subset_unitCube3).abs)
    have hq_max : ∀ q : Fin 3, ∃ Mq : ℝ, 0 ≤ Mq ∧ ∀ t ∈ unitSimplex3,
        |extPartialDeriv unitCube3 δ q t| ≤ Mq := fun q ↦ by
      obtain ⟨tq, _, htq⟩ := isCompact_unitSimplex3.exists_isMaxOn hne_s
        (((hδ_c1.continuousOn_extPartialDeriv q).mono unitSimplex3_subset_unitCube3).abs)
      exact ⟨|extPartialDeriv unitCube3 δ q tq|, abs_nonneg _, fun t ht ↦ htq ht⟩
    obtain ⟨M0, hM0_nn, hM0⟩ := hq_max 0
    obtain ⟨M1, hM1_nn, hM1⟩ := hq_max 1
    obtain ⟨M2, hM2_nn, hM2⟩ := hq_max 2
    refine ⟨|δ t₀| + M0 + M1 + M2 + 1, by positivity, fun t ht ↦ ⟨?_, fun q ↦ ?_⟩⟩
    · have h0 : |δ t| ≤ |δ t₀| := ht₀ ht
      exact h0.trans (by linarith)
    · rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl
      · exact (hM0 t ht).trans (by linarith [abs_nonneg (δ t₀)])
      · exact (hM1 t ht).trans (by linarith [abs_nonneg (δ t₀)])
      · exact (hM2 t ht).trans (by linarith [abs_nonneg (δ t₀)])
  have hs3_cont : Continuous s3Sum :=
    ((PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 0).continuous.add
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 1).continuous).add
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) 2).continuous
  have hs0_ne : ∀ {t : EuclideanSpace ℝ (Fin 3)},
      t ∈ nonnegOrthant 3 \ ({0} : Set (EuclideanSpace ℝ (Fin 3))) → s3Sum t ≠ 0 :=
    fun {t} ht h ↦ ht.2 (PiLp.ext fun q ↦ by
      have h0 : 0 ≤ t 0 := ht.1 0
      have h1 : 0 ≤ t 1 := ht.1 1
      have h2 : 0 ≤ t 2 := ht.1 2
      have hs : t 0 + t 1 + t 2 = 0 := h
      rcases (by omega : q = 0 ∨ q = 1 ∨ q = 2) with rfl | rfl | rfl <;>
        simp only [PiLp.zero_apply] <;> linarith)
  have hray_cont : ContinuousOn (fun t : EuclideanSpace ℝ (Fin 3) ↦ (s3Sum t)⁻¹ • t)
      (nonnegOrthant 3 \ {0}) := fun x hx ↦
    ((hs3_cont.continuousAt.inv₀ (hs0_ne hx)).smul continuousAt_id).continuousWithinAt
  have hray_map : MapsTo (fun t : EuclideanSpace ℝ (Fin 3) ↦ (s3Sum t)⁻¹ • t)
      (nonnegOrthant 3 \ {0}) unitSimplex3 := fun t ht ↦ hnorm_mem ht.1 (hs0_ne ht)
  have hcont_δhat : ContinuousOn δhat (nonnegOrthant 3) := by
    refine continuousOn_nonnegOrthant3_of_pos_bound (by simp [δhat, s3Sum]) ?_ ?_
    · have hcont_nz : ContinuousOn (fun t ↦ (s3Sum t) ^ 2 * δ ((s3Sum t)⁻¹ • t))
          (nonnegOrthant 3 \ {0}) :=
        (hs3_cont.continuousOn.pow 2).mul
          ((hδ_c1.continuousOn.mono unitSimplex3_subset_unitCube3).comp hray_cont hray_map)
      refine hcont_nz.congr fun t ht ↦ ?_
      simp [δhat, hs0_ne ht]
    · obtain ⟨M, hM0, hM⟩ := hbound
      refine ⟨M, hM0, fun t ht hs1 ↦ ?_⟩
      by_cases hs0 : s3Sum t = 0
      · simp [δhat, hs0]
      · have hsp : 0 < s3Sum t := lt_of_le_of_ne
          (add_nonneg (add_nonneg (ht 0) (ht 1)) (ht 2)) (Ne.symm hs0)
        simp only [δhat, ite_eq_right_iff.mpr fun h ↦ absurd h hs0, abs_mul, abs_sq]
        calc (s3Sum t) ^ 2 * |δ ((s3Sum t)⁻¹ • t)|
            ≤ (s3Sum t) ^ 2 * M :=
              mul_le_mul_of_nonneg_left (hM _ (hnorm_mem ht hs0)).1 (sq_nonneg _)
          _ ≤ s3Sum t * M := mul_le_mul_of_nonneg_right (by nlinarith) hM0.le
          _ = M * s3Sum t := mul_comm _ _
  have hcont_d : ∀ m : Fin 3, ContinuousOn (δhatDeriv m) (nonnegOrthant 3) := fun m ↦ by
    refine continuousOn_nonnegOrthant3_of_pos_bound (by simp [δhatDeriv, s3Sum]) ?_ ?_
    · have hc_num : ContinuousOn (fun t ↦ 2 * s3Sum t * δ ((s3Sum t)⁻¹ • t) +
          s3Sum t * extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t) -
          ∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t))
          (nonnegOrthant 3 \ {0}) := by
        have hd_c : ∀ q : Fin 3, ContinuousOn
            (fun t ↦ extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t))
            (nonnegOrthant 3 \ {0}) := fun q ↦
          ((hδ_c1.continuousOn_extPartialDeriv q).mono unitSimplex3_subset_unitCube3).comp
            hray_cont hray_map
        have hc_term : ∀ q : Fin 3, ContinuousOn
            (fun t : EuclideanSpace ℝ (Fin 3) ↦
              t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t))
            (nonnegOrthant 3 \ {0}) := fun q ↦
          (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 ↦ ℝ) q).continuous.continuousOn.mul (hd_c q)
        have hc_sum : ContinuousOn
            (fun t : EuclideanSpace ℝ (Fin 3) ↦
              ∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t))
            (nonnegOrthant 3 \ {0}) := by
          have h3 : (fun t : EuclideanSpace ℝ (Fin 3) ↦
              ∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)) =
              fun t ↦ t 0 * extPartialDeriv unitCube3 δ 0 ((s3Sum t)⁻¹ • t) +
                t 1 * extPartialDeriv unitCube3 δ 1 ((s3Sum t)⁻¹ • t) +
                t 2 * extPartialDeriv unitCube3 δ 2 ((s3Sum t)⁻¹ • t) :=
            funext fun _ ↦ Fin.sum_univ_three _
          rw [h3]
          exact ((hc_term 0).add (hc_term 1)).add (hc_term 2)
        exact (((continuousOn_const.mul hs3_cont.continuousOn).mul
          ((hδ_c1.continuousOn.mono unitSimplex3_subset_unitCube3).comp hray_cont hray_map)).add
          (hs3_cont.continuousOn.mul (hd_c m))).sub hc_sum
      refine hc_num.congr fun t ht ↦ ?_
      simp [δhatDeriv, hs0_ne ht]
    · obtain ⟨M, hM0, hM⟩ := hbound
      refine ⟨4 * M, by positivity, fun t ht _ ↦ ?_⟩
      by_cases hs0 : s3Sum t = 0
      · simp [δhatDeriv, hs0]
      · have hsp : 0 < s3Sum t := lt_of_le_of_ne
          (add_nonneg (add_nonneg (ht 0) (ht 1)) (ht 2)) (Ne.symm hs0)
        have hmem := hnorm_mem ht hs0
        simp only [δhatDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
        have h1 : |2 * s3Sum t * δ ((s3Sum t)⁻¹ • t)| ≤ 2 * M * s3Sum t := by
          rw [abs_mul, abs_of_nonneg (mul_nonneg zero_le_two hsp.le)]
          calc 2 * s3Sum t * |δ ((s3Sum t)⁻¹ • t)| ≤ 2 * s3Sum t * M :=
                mul_le_mul_of_nonneg_left (hM _ hmem).1 (mul_nonneg zero_le_two hsp.le)
            _ = 2 * M * s3Sum t := by ring
        have h2 : |s3Sum t * extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t)| ≤ M * s3Sum t := by
          rw [abs_mul, abs_of_nonneg hsp.le]
          calc s3Sum t * |extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t)|
              ≤ s3Sum t * M := mul_le_mul_of_nonneg_left ((hM _ hmem).2 m) hsp.le
            _ = M * s3Sum t := by ring
        have h3 : |∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)| ≤
            M * s3Sum t := by
          calc |∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)|
              ≤ ∑ q : Fin 3, |t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)| :=
                Finset.abs_sum_le_sum_abs _ _
            _ ≤ ∑ q : Fin 3, t q * M := Finset.sum_le_sum fun q _ ↦ by
                rw [abs_mul, abs_of_nonneg (ht q)]
                exact mul_le_mul_of_nonneg_left ((hM _ hmem).2 q) (ht q)
            _ = M * s3Sum t := by simp [Fin.sum_univ_three, s3Sum]; ring
        linarith [abs_sub (2 * s3Sum t * δ ((s3Sum t)⁻¹ • t) +
            s3Sum t * extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t))
          (∑ q : Fin 3, t q * extPartialDeriv unitCube3 δ q ((s3Sum t)⁻¹ • t)),
          abs_add_le (2 * s3Sum t * δ ((s3Sum t)⁻¹ • t))
            (s3Sum t * extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t))]
  have hderiv : ∀ t ∈ interior (nonnegOrthant 3), ∀ m : Fin 3,
      HasDerivAt (fun r : ℝ ↦ δhat (t + EuclideanSpace.single m r)) (δhatDeriv m t) 0 := by
    intro t ht m
    rw [interior_nonnegOrthant_eq_posOrthant] at ht
    have hsp : 0 < s3Sum t := add_pos (add_pos (ht 0) (ht 1)) (ht 2)
    have ht_int : (s3Sum t)⁻¹ • t ∈ interior unitCube3 :=
      unitSimplex3Interior_subset_interior_unitCube3
        ⟨hnorm_mem (fun q ↦ (ht q).le) hsp.ne', fun q ↦ mul_pos (inv_pos.mpr hsp) (ht q)⟩
    have hfd := hasFDerivAt_c1FDeriv_of_isC1On_interior hδ_c1 ht_int
    let γ : ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun r ↦ (s3Sum t + r)⁻¹ • (t + EuclideanSpace.single m r)
    have hγ0 : γ 0 = (s3Sum t)⁻¹ • t := by simp [γ]
    have hγ_line : (fun r : ℝ ↦ t + EuclideanSpace.single m r) =
        fun r ↦ t + r • EuclideanSpace.single m (1 : ℝ) := funext fun r ↦ PiLp.ext fun q ↦ by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
      by_cases hqm : q = m <;> simp [hqm]
    have hγ_d : HasDerivAt γ
        (-(1 / (s3Sum t) ^ 2) • t + (s3Sum t)⁻¹ • EuclideanSpace.single m (1 : ℝ)) 0 := by
      have hinv := ((hasDerivAt_id (0 : ℝ)).const_add (s3Sum t)).inv (by simpa using hsp.ne')
      have hlin :=
        ((hasDerivAt_id (0 : ℝ)).smul_const (EuclideanSpace.single m (1 : ℝ))).const_add t
      refine ((hinv.smul hlin).congr_of_eventuallyEq (Eventually.of_forall fun r ↦ ?_)).congr_deriv
        ?_
      · dsimp only [γ, id_eq, Pi.smul_apply, Pi.inv_apply]
        rw [congrFun hγ_line r]; rfl
      · dsimp only [id_eq, Pi.inv_apply]
        simp only [add_zero, zero_smul, neg_div, one_div]
        module
    have hfd_γ : HasFDerivAt δ (c1FDeriv unitCube3 δ (γ 0)) (γ 0) := hγ0.symm ▸ hfd
    have hcomp := hfd_γ.comp_hasDerivAt 0 hγ_d
    have hsq := ((hasDerivAt_id (0 : ℝ)).const_add (s3Sum t)).pow 2
    refine ((hsq.mul hcomp).congr_deriv ?_).congr_of_eventuallyEq ?_
    · dsimp only [δhatDeriv, Function.comp_apply, id_eq, Pi.pow_apply]
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h hsp.ne', hγ0, c1FDeriv_apply, Fin.sum_univ_three]
      fin_cases m <;> simp [Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;>
        field_simp [hsp.ne'] <;> ring
    · filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hsp] with r hr
      rw [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_lt] at hr
      have hs_eq : s3Sum (t + EuclideanSpace.single m r) = s3Sum t + r := by
        fin_cases m <;> simp [s3Sum] <;> ring
      have hsr : 0 < s3Sum t + r := by linarith
      simp [δhat, hs_eq, hsr.ne', γ]
  have hδhat_c1 : IsC1On (nonnegOrthant 3) δhat :=
    ⟨nonnegOrthant_subset_closure_interior 3, hcont_δhat, δhatDeriv, hcont_d, hderiv⟩
  have hδhat_fr : ∀ t ∈ frontier (nonnegOrthant 3),
      δhat t = 0 ∧ ∀ m : Fin 3, extPartialDeriv (nonnegOrthant 3) δhat m t = 0 := by
    intro t ht
    have ht_nn : t ∈ nonnegOrthant 3 := frontier_nonnegOrthant 3 ▸ ht |>.1
    obtain ⟨k, hk⟩ := (frontier_nonnegOrthant 3 ▸ ht).2
    by_cases hs0 : s3Sum t = 0
    · refine ⟨by simp [δhat, hs0], fun m ↦ ?_⟩
      rw [extPartialDeriv_eq_of_continuousOn (nonnegOrthant_subset_closure_interior 3)
          hcont_d hderiv ht_nn]
      simp [δhatDeriv, hs0]
    · have hsp : 0 < s3Sum t := lt_of_le_of_ne
        (add_nonneg (add_nonneg (ht_nn 0) (ht_nn 1)) (ht_nn 2)) (Ne.symm hs0)
      have he_k : (s3Sum t)⁻¹ • t ∈ unitSimplex3Edge k :=
        ⟨hnorm_mem ht_nn hs0, by simp [PiLp.smul_apply, smul_eq_mul, hk]⟩
      obtain ⟨hd0, hd01, hd12⟩ := hδ_edge k _ he_k
      refine ⟨by simp [δhat, hs0, hd0], fun m ↦ ?_⟩
      rw [extPartialDeriv_eq_of_continuousOn (nonnegOrthant_subset_closure_interior 3)
          hcont_d hderiv ht_nn]
      simp only [δhatDeriv, ite_eq_right_iff.mpr fun h ↦ absurd h hs0, hd0, mul_zero, zero_add,
        Fin.sum_univ_three, ← hd01, ← hd12]
      have hm012 : extPartialDeriv unitCube3 δ m ((s3Sum t)⁻¹ • t) =
          extPartialDeriv unitCube3 δ 0 ((s3Sum t)⁻¹ • t) := by
        rcases (by omega : m = 0 ∨ m = 1 ∨ m = 2) with rfl | rfl | rfl <;> linarith
      rw [hm012]
      have hs : t 0 + t 1 + t 2 = s3Sum t := rfl
      linear_combination -hs * extPartialDeriv unitCube3 δ 0 ((s3Sum t)⁻¹ • t)
  have hδhat_c01 : IsC0OneOn (nonnegOrthant 3) δhat :=
    ⟨isClosed_nonnegOrthant 3, hδhat_c1, fun t ht ↦ (hδhat_fr t ht).1⟩
  have hδ_sw : ∀ t : EuclideanSpace ℝ (Fin 3),
      δhat (vec3 (t 0) (t 1) (t 2)) = δhat (vec3 (t 1) (t 0) (t 2)) := fun t ↦ by
    have hsum_sw : s3Sum (vec3 (t 0) (t 1) (t 2)) = s3Sum (vec3 (t 1) (t 0) (t 2)) := by
      simp [s3Sum]; ring
    let u := (s3Sum (vec3 (t 1) (t 0) (t 2)))⁻¹ • vec3 (t 1) (t 0) (t 2)
    have hsm_sw : (s3Sum (vec3 (t 1) (t 0) (t 2)))⁻¹ • vec3 (t 0) (t 1) (t 2) =
        vec3 (u 1) (u 0) (u 2) :=
      PiLp.ext fun q ↦ by fin_cases q <;> simp [u]
    dsimp only [δhat]
    rw [hsum_sw]
    split_ifs with hs0
    · rfl
    · rw [hsm_sw]
      dsimp only [δ]
      exact congrArg (fun z ↦ s3Sum (vec3 (t 1) (t 0) (t 2)) ^ 2 * z)
        (sum_s3_permVec3 (fun a b c ↦ 1 / 6 - 1 / 2 * ψ₀ a - 1 / 2 * χs (vec3 a b c))
          (by decide : (1, 0, 2) ∈ S3) u)
  let χ₀' := χs + (1 / 3 : ℝ) • δhat
  refine ⟨χ₀', χ₁, hcs.add (hδhat_c01.smul _), hc1, ?_, ?_, fun t ↦ by
      simp [χ₀', χs, chiSymm_swap, hδ_sw t]⟩
  · have hep_eq : ∀ m : Fin 3, ∀ t ∈ nonnegOrthant 3,
        extPartialDeriv (nonnegOrthant 3) χ₀' m t =
          extPartialDeriv (nonnegOrthant 3) χs m t +
            (1 / 3 : ℝ) * extPartialDeriv (nonnegOrthant 3) δhat m t := fun m t ht ↦ by
      have hsm : extPartialDeriv (nonnegOrthant 3) ((1 / 3 : ℝ) • δhat) m t =
          (1 / 3 : ℝ) * extPartialDeriv (nonnegOrthant 3) δhat m t := by
        rw [← c1FDeriv_single (nonnegOrthant 3) ((1 / 3 : ℝ) • δhat) t m,
          c1FDeriv_smul (1 / 3 : ℝ) hδhat_c01.2.1 ht, smul_apply, smul_eq_mul,
          c1FDeriv_single]
      rw [extPartialDeriv_add hcs.2.1 (hδhat_c01.2.1.smul _) m ht, hsm]
    have hfr_edge : ∀ k : Fin 3, ∀ t ∈ unitSimplex3Edge k, t ∈ frontier (nonnegOrthant 3) := by
      intro k t ht
      rw [frontier_nonnegOrthant 3]
      exact ⟨unitSimplex3_subset_nonnegOrthant ht.1, ⟨k, ht.2⟩⟩
    refine ⟨hψ, hrules.unitSimplex3_subset, hrules.unitSimplex3Interior_subset_interior,
      hcs.2.1.add (hδhat_c01.2.1.smul _), hrules.isC1On_right, ?_, ?_, ?_, ?_⟩
    · intro k t ht
      exact ⟨by simp [χ₀', (hrules.eq_zero_edge ht).1, (hδhat_fr t (hfr_edge k t ht)).1],
        (hrules.eq_zero_edge ht).2⟩
    · intro t ht
      have h2m : vec3 t (1 - t) 0 ∈ unitSimplex3Edge 2 :=
        ⟨⟨fun q ↦ by fin_cases q <;> simp [ht.1, sub_nonneg.mpr ht.2], by simp⟩, rfl⟩
      rw [hep_eq 2 _ (unitSimplex3_subset_nonnegOrthant h2m.1),
        (hδhat_fr _ (hfr_edge 2 _ h2m)).2 2, mul_zero, add_zero]
      exact hrules.extPartialDeriv_two ht
    · intro t ht m
      rcases ht with ht0 | ht1
      · rw [hep_eq m _ (unitSimplex3_subset_nonnegOrthant ht0.1),
          (hδhat_fr t (hfr_edge 0 t ht0)).2 m, mul_zero, add_zero]
        exact hrules.extPartialDeriv_edge_zero_one (Or.inl ht0) m
      · rw [hep_eq m _ (unitSimplex3_subset_nonnegOrthant ht1.1),
          (hδhat_fr t (hfr_edge 1 t ht1)).2 m, mul_zero, add_zero]
        exact hrules.extPartialDeriv_edge_zero_one (Or.inr ht1) m
    · intro t ht m hm
      rw [hep_eq m _ (unitSimplex3_subset_nonnegOrthant ht.1),
        (hδhat_fr t (hfr_edge 2 t ht)).2 m, mul_zero, add_zero]
      exact hrules.extPartialDeriv_edge_two ht hm
  · refine hasRangeShift_of_symm_and_sum (fun t _ ↦ by simp [χ₀', χs, chiSymm_swap, hδ_sw t])
      fun t ht ↦ ?_
    have hδhat_perm : ∀ {l m n : Fin 3}, (l, m, n) ∈ S3 →
        δhat (vec3 (t l) (t m) (t n)) = δ t := fun {l m n} hS ↦ by
      have hs1 : s3Sum (vec3 (t l) (t m) (t n)) = 1 := by
        rw [mem_S3_iff] at hS
        simp only [s3Sum, vec3_apply_0, vec3_apply_1, vec3_apply_2]
        rw [← sum_fin3_eq_of_distinct (fun q ↦ t q) hS.1 hS.2.1 hS.2.2, Fin.sum_univ_three]
        exact ht.2
      simp only [δhat, hs1, one_ne_zero, ↓reduceIte, one_pow, one_mul, inv_one, one_smul]
      dsimp only [δ]
      exact sum_s3_permVec3 (fun a b c ↦ 1 / 6 - 1 / 2 * ψ₀ a - 1 / 2 * χs (vec3 a b c)) hS t
    rw [rsdConstSum_def, Fin.sum_univ_three, sum_s3Plus_eq]
    simp only [χ₀', Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    rw [hδhat_perm (by decide : (0, 1, 2) ∈ S3), hδhat_perm (by decide : (1, 2, 0) ∈ S3),
      hδhat_perm (by decide : (2, 0, 1) ∈ S3)]
    have hψ_s : (ψ₀ (t 0) + ψ₀ (t 1) + ψ₀ (t 2)) +
        (χs (vec3 (t 0) (t 1) (t 2)) + χs (vec3 (t 1) (t 2) (t 0)) +
          χs (vec3 (t 2) (t 0) (t 1))) + δ t = 1 := by
      have h16 : sum_s3 (fun _ _ _ : Fin 3 ↦ (1 / 6 : ℝ)) = 1 := by simp [sum_s3_eq]; norm_num
      have hψ1 : sum_s3 (fun l _ _ ↦ (1 / 2 : ℝ) * ψ₀ (t l)) =
          ψ₀ (t 0) + ψ₀ (t 1) + ψ₀ (t 2) := by
        rw [sum_s3_eq_sum_first, Fin.sum_univ_three]; ring
      have hχ1 : sum_s3 (fun l m n ↦ (1 / 2 : ℝ) * χs (vec3 (t l) (t m) (t n))) =
          χs (vec3 (t 0) (t 1) (t 2)) + χs (vec3 (t 1) (t 2) (t 0)) +
            χs (vec3 (t 2) (t 0) (t 1)) := by
        have hs0 : χs (vec3 (t 1) (t 0) (t 2)) = χs (vec3 (t 0) (t 1) (t 2)) :=
          chiSymm_swap _ _
        have hs1 : χs (vec3 (t 2) (t 1) (t 0)) = χs (vec3 (t 1) (t 2) (t 0)) := by
          simpa [χs] using chiSymm_swap χ₀ (vec3 (t 1) (t 2) (t 0))
        have hs2 : χs (vec3 (t 0) (t 2) (t 1)) = χs (vec3 (t 2) (t 0) (t 1)) := by
          simpa [χs] using chiSymm_swap χ₀ (vec3 (t 2) (t 0) (t 1))
        rw [sum_s3_eq, hs0, hs1, hs2]; ring
      dsimp only [δ]
      simp only [sum_s3_def] at h16 hψ1 hχ1 ⊢
      calc (ψ₀ (t 0) + ψ₀ (t 1) + ψ₀ (t 2)) +
          (χs (vec3 (t 0) (t 1) (t 2)) + χs (vec3 (t 1) (t 2) (t 0)) +
            χs (vec3 (t 2) (t 0) (t 1))) +
          ∑ p ∈ S3, (1 / 6 - (1 / 2) * ψ₀ (t p.1) -
            (1 / 2) * χs (vec3 (t p.1) (t p.2.1) (t p.2.2)))
          = (∑ p ∈ S3, (1 / 2 : ℝ) * ψ₀ (t p.1) +
              ∑ p ∈ S3, (1 / 2 : ℝ) * χs (vec3 (t p.1) (t p.2.1) (t p.2.2)) +
              ∑ p ∈ S3, (1 / 6 - (1 / 2) * ψ₀ (t p.1) -
                (1 / 2) * χs (vec3 (t p.1) (t p.2.1) (t p.2.2)))) := by
            rw [hψ1, hχ1]
        _ = ∑ _ ∈ S3, (1 / 6 : ℝ) := by
            rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl fun p _ ↦ ?_; ring
        _ = 1 := h16
    linarith

end Existence415

end Papers.arxiv_2308_15201
