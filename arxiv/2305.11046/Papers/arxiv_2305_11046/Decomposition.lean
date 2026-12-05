module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marwa El Halabi, George Orfanides, Tim
   Hoheisel, "Difference of Submodular Minimization via DC Programming", arXiv:2305.11046 (v1),
   https://arxiv.org/abs/2305.11046. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_11046.Defs

import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Analysis.Convex.FenchelMoreau

/-!
# Regularized DS-to-DC Decomposition, Subdifferential Domains, Error Transfer, and SubSup

Formalization of the DS-to-DC decomposition from Section 3 (`DSviaDCA.tex:1-41`), bounded-domain
quadratic regularization transfer (`Lemma lem:eps-subdiff-reg`, `appendix-proofs.tex:201-226`),
and the identification of the SubSup procedure as an exact instance of DCA at `ρ = εx = 0`
(Appendix A, `appendix-exps.tex:1-14`) of El Halabi, Orfanides, and Hoheisel
(`arXiv:2305.11046v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_11046.dsG0`, `Papers.arxiv_2305_11046.dsG`,
  `Papers.arxiv_2305_11046.dsH`, `Papers.arxiv_2305_11046.dsF`:
  the unregularized and quadratically regularized DS-to-DC components on `EuclideanSpace ℝ E`,
  along with `InGamma0`, `IsStronglyConvexEReal`, and `strongConvexityModulus` bounds.
* `Papers.arxiv_2305_11046.domSubdiff_dsG_eq`, `Papers.arxiv_2305_11046.domSubdiff_dsH_eq`,
  `Papers.arxiv_2305_11046.domSubdiff_fenchelConjugate_dsG_eq`,
  `Papers.arxiv_2305_11046.domSubdiff_fenchelConjugate_dsH_zero_eq`,
  `Papers.arxiv_2305_11046.domSubdiff_fenchelConjugate_dsH_pos_eq`,
  `Papers.arxiv_2305_11046.dca_wellDefined_dsG_dsH`,
  `Papers.arxiv_2305_11046.mem_epsSubdifferential_fenchelConjugate_dsG_iff`:
  subdifferential domain equations, well-definedness of approximate DCA for `(dsG, dsH)`, and
  equivalence between `x^{k+1} ∈ ∂_{εx} g⋆(y^k)` and `εx`-optimality of the regularized hypercube
  subproblem.
* `Papers.arxiv_2305_11046.epsRegBound`, `Papers.arxiv_2305_11046.isGLB_epsRegBound`,
  `Papers.arxiv_2305_11046.epsSubdiffReg_forward`,
  `Papers.arxiv_2305_11046.epsSubdiffReg_reverse`,
  `Papers.arxiv_2305_11046.mem_epsSubdifferential_dsG0_of_dsG`:
  bounded-domain quadratic regularization transfer for `ε`-subdifferentials.
* `Papers.arxiv_2305_11046.sInf_dsG_zero_sub_inner_eq`,
  `Papers.arxiv_2305_11046.subSup_is_valid_dca_step`:
  reduction of the `ρ = 0` primal step to submodular minimization and Appendix A proof that every
  SubSup iteration is an exact DCA step for `(dsG G 0, dsH H 0)` with `ρ = εx = 0`.

## Source correspondence

Formalizes Section 3 (`DSviaDCA.tex:1-41`), Lemma C.3 (`appendix-proofs.tex:201-226`), and
Appendix A (`appendix-exps.tex:1-14`) of El Halabi–Orfanides–Hoheisel (`arXiv:2305.11046v1`):

* `DSviaDCA.tex`: `dsG0`, `dsG`, `dsH`,
  `dsF`, `inGamma0_dsG0`, `inGamma0_dsG`, `inGamma0_dsH`, `isStronglyConvexEReal_dsG`,
  `isStronglyConvexEReal_dsH`, `le_strongConvexityModulus_dsG`, `le_strongConvexityModulus_dsH`,
  `domSubdiff_dsG_eq`, `domSubdiff_dsH_eq`, `domSubdiff_fenchelConjugate_dsG_eq`,
  `domSubdiff_fenchelConjugate_dsH_zero_eq`, `domSubdiff_fenchelConjugate_dsH_pos_eq`,
  `dca_wellDefined_dsG_dsH`, `mem_epsSubdifferential_fenchelConjugate_dsG_iff`,
  `sInf_dsG_zero_sub_inner_eq`.
* `appendix-proofs.tex`: `epsRegBound`, `isGLB_epsRegBound`,
  `epsSubdiffReg_forward`, `epsSubdiffReg_reverse`, `mem_epsSubdifferential_dsG0_of_dsG`.
* `appendix-exps.tex`: `subSup_is_valid_dca_step`.

## Formalization Notes

None.
-/

public section
noncomputable section

open Filter Set Topology Optimization
open scoped BigOperators NNReal RealInnerProductSpace

namespace Papers.arxiv_2305_11046

/-! ### DS-to-DC decomposition (`eq:DS-DCdecomposition`) -/

section DSToDCDecomposition

variable {E : Type*} [Fintype E]

/-- Unregularized convex part `g₀ = g_L + ι_{[0, 1]^E}` of the DS-to-DC decomposition. -/
def dsG0 (G : Finset E → ℝ) (x : EuclideanSpace ℝ E) : EReal :=
  ((lovaszExtension G x.ofLp : ℝ) : EReal) + TauCeti.erealIndicator (hypercubeSet E) x

/-- Regularized convex part `g = g₀ + (ρ / 2) * ‖·‖^2` of the DS-to-DC decomposition. -/
def dsG (G : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) : EReal :=
  dsG0 G x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Regularized subtracted convex part `h = h_L + (ρ / 2) * ‖·‖^2` of the DS-to-DC
decomposition. -/
def dsH (H : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) : EReal :=
  ((lovaszExtension H x.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal)

/-- Objective functional `f = g - h` on `[0, 1]^E`, equal to `g_L - h_L + ι_{[0, 1]^E}`. -/
def dsF (G H : Finset E → ℝ) (x : EuclideanSpace ℝ E) : EReal :=
  ((lovaszExtension G x.ofLp - lovaszExtension H x.ofLp : ℝ) : EReal) +
    TauCeti.erealIndicator (hypercubeSet E) x

/-- Definitional formula for `dsG0`. -/
theorem dsG0_def (G : Finset E → ℝ) (x : EuclideanSpace ℝ E) :
    dsG0 G x = ((lovaszExtension G x.ofLp : ℝ) : EReal) +
      TauCeti.erealIndicator (hypercubeSet E) x := by
  rfl

/-- Definitional formula for `dsG`. -/
theorem dsG_def (G : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) :
    dsG G ρ x = dsG0 G x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Definitional formula for `dsH`. -/
theorem dsH_def (H : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) :
    dsH H ρ x = ((lovaszExtension H x.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rfl

/-- Definitional formula for `dsF`. -/
theorem dsF_def (G H : Finset E → ℝ) (x : EuclideanSpace ℝ E) :
    dsF G H x = ((lovaszExtension G x.ofLp - lovaszExtension H x.ofLp : ℝ) : EReal) +
      TauCeti.erealIndicator (hypercubeSet E) x := by
  rfl

@[simp]
theorem dsG0_of_mem {G : Finset E → ℝ} {x : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E) :
    dsG0 G x = ((lovaszExtension G x.ofLp : ℝ) : EReal) := by
  rw [dsG0_def, TauCeti.erealIndicator_of_mem hx, add_zero]

@[simp]
theorem dsG0_of_notMem {G : Finset E → ℝ} {x : EuclideanSpace ℝ E} (hx : x ∉ hypercubeSet E) :
    dsG0 G x = ⊤ := by
  rw [dsG0_def, TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top]

@[simp]
theorem dsG0_ne_bot (G : Finset E → ℝ) (x : EuclideanSpace ℝ E) : dsG0 G x ≠ ⊥ := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsG0_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [dsG0_of_notMem hx]; simp

@[simp]
theorem dsG0_ne_top_iff {G : Finset E → ℝ} {x : EuclideanSpace ℝ E} :
    dsG0 G x ≠ ⊤ ↔ x ∈ hypercubeSet E := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsG0_of_mem hx]; simp [hx]
  · rw [dsG0_of_notMem hx]; simp [hx]

@[simp]
theorem dsG_of_mem {G : Finset E → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ E}
    (hx : x ∈ hypercubeSet E) :
    dsG G ρ x = ((lovaszExtension G x.ofLp + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [dsG_def, dsG0_of_mem hx, ← EReal.coe_add]

@[simp]
theorem dsG_of_notMem {G : Finset E → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ E}
    (hx : x ∉ hypercubeSet E) :
    dsG G ρ x = ⊤ := by
  rw [dsG_def, dsG0_of_notMem hx, EReal.top_add_coe]

@[simp]
theorem dsG_ne_bot (G : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) : dsG G ρ x ≠ ⊥ := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsG_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [dsG_of_notMem hx]; simp

@[simp]
theorem dsG_ne_top_iff {G : Finset E → ℝ} {ρ : ℝ} {x : EuclideanSpace ℝ E} :
    dsG G ρ x ≠ ⊤ ↔ x ∈ hypercubeSet E := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsG_of_mem hx]; exact iff_of_true (EReal.coe_ne_top _) hx
  · rw [dsG_of_notMem hx]; exact iff_of_false (not_not_intro rfl) hx

/-- Real value of `dsH H ρ x`. -/
theorem dsH_eq_coe (H : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) :
    dsH H ρ x = ((lovaszExtension H x.ofLp + ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
  rw [dsH_def, ← EReal.coe_add]

@[simp]
theorem dsH_ne_bot (H : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) : dsH H ρ x ≠ ⊥ := by
  rw [dsH_eq_coe]; exact EReal.coe_ne_bot _

@[simp]
theorem dsH_ne_top (H : Finset E → ℝ) (ρ : ℝ) (x : EuclideanSpace ℝ E) : dsH H ρ x ≠ ⊤ := by
  rw [dsH_eq_coe]; exact EReal.coe_ne_top _

@[simp]
theorem dsF_of_mem {G H : Finset E → ℝ} {x : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E) :
    dsF G H x = ((lovaszExtension G x.ofLp - lovaszExtension H x.ofLp : ℝ) : EReal) := by
  rw [dsF_def, TauCeti.erealIndicator_of_mem hx, add_zero]

@[simp]
theorem dsF_of_notMem {G H : Finset E → ℝ} {x : EuclideanSpace ℝ E} (hx : x ∉ hypercubeSet E) :
    dsF G H x = ⊤ := by
  rw [dsF_def, TauCeti.erealIndicator_of_notMem hx, EReal.coe_add_top]

@[simp]
theorem dsF_ne_bot (G H : Finset E → ℝ) (x : EuclideanSpace ℝ E) : dsF G H x ≠ ⊥ := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsF_of_mem hx]; exact EReal.coe_ne_bot _
  · rw [dsF_of_notMem hx]; simp

@[simp]
theorem dsF_ne_top_iff {G H : Finset E → ℝ} {x : EuclideanSpace ℝ E} :
    dsF G H x ≠ ⊤ ↔ x ∈ hypercubeSet E := by
  by_cases hx : x ∈ hypercubeSet E
  · rw [dsF_of_mem hx]; exact iff_of_true (EReal.coe_ne_top _) hx
  · rw [dsF_of_notMem hx]; exact iff_of_false (not_not_intro rfl) hx

/-- On `hypercubeSet E`, `(dsG G ρ x).toReal - (dsH H ρ x).toReal` equals
`lovaszExtension G x.ofLp - lovaszExtension H x.ofLp` (and `(dsF G H x).toReal`). -/
theorem dsG_toReal_sub_dsH_toReal {G H : Finset E → ℝ} (ρ : ℝ) {x : EuclideanSpace ℝ E}
    (hx : x ∈ hypercubeSet E) :
    (dsG G ρ x).toReal - (dsH H ρ x).toReal =
      lovaszExtension G x.ofLp - lovaszExtension H x.ofLp := by
  rw [dsG_of_mem hx, dsH_eq_coe, EReal.toReal_coe, EReal.toReal_coe]
  ring

/-- On `hypercubeSet E`, `(dsF G H x).toReal` equals `(dsG G ρ x).toReal - (dsH H ρ x).toReal`. -/
theorem dsF_toReal_eq_sub {G H : Finset E → ℝ} (ρ : ℝ) {x : EuclideanSpace ℝ E}
    (hx : x ∈ hypercubeSet E) :
    (dsF G H x).toReal = (dsG G ρ x).toReal - (dsH H ρ x).toReal := by
  rw [dsF_of_mem hx, EReal.toReal_coe, dsG_toReal_sub_dsH_toReal ρ hx]

/-- At an indicator vector `indicatorLp X`, `(dsG G ρ (indicatorLp X)).toReal -
(dsH H ρ (indicatorLp X)).toReal = G X - H X` when `G ∅ = 0` and `H ∅ = 0`. -/
theorem dsG_toReal_sub_dsH_toReal_indicatorLp [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hH0 : H ∅ = 0) (ρ : ℝ) (X : Finset E) :
    (dsG G ρ (indicatorLp X)).toReal - (dsH H ρ (indicatorLp X)).toReal = G X - H X := by
  rw [dsG_toReal_sub_dsH_toReal ρ (indicatorLp_mem_hypercubeSet X),
    lovaszExtension_indicatorLp_of_map_empty hG0 X,
    lovaszExtension_indicatorLp_of_map_empty hH0 X]

/-- If `G ∅ = 0` and `G` is submodular, then `dsG0 G ∈ Γ₀` (`TauCeti.InGamma0`). -/
theorem inGamma0_dsG0 [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) : TauCeti.InGamma0 (dsG0 G) := by
  classical
  rw [TauCeti.inGamma0_iff]
  refine ⟨TauCeti.isProper_iff.2 ⟨dsG0_ne_bot G, 0, dsG0_ne_top_iff.2 zero_mem_hypercubeSet⟩,
    ?_, ?_⟩
  · have hite : ∀ x : EuclideanSpace ℝ E, dsG0 G x =
        if x ∈ hypercubeSet E then ((lovaszExtension G x.ofLp : ℝ) : EReal) else ⊤ := fun x ↦ by
      by_cases hx : x ∈ hypercubeSet E <;> simp [hx]
    simp_rw [hite]
    convert (TauCeti.convexOn_iff_convex_epigraph_ite (Ω := hypercubeSet E)
      (u := fun x : EuclideanSpace ℝ E ↦ lovaszExtension G x.ofLp)).1
      ((convexOn_lovaszExtension_euclidean hG0 hG).subset (Set.subset_univ _)
        convex_hypercubeSet) using 4
  · refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
    induction r with
    | top => simp [isClosed_univ]
    | bot =>
      have hempty : dsG0 G ⁻¹' Set.Iic (⊥ : EReal) = ∅ :=
        Set.eq_empty_of_forall_notMem fun x hx ↦
          dsG0_ne_bot G x (le_bot_iff.1 hx)
      rw [hempty]; exact isClosed_empty
    | coe c =>
      have heq : dsG0 G ⁻¹' Set.Iic (c : EReal) =
          hypercubeSet E ∩ {x : EuclideanSpace ℝ E | lovaszExtension G x.ofLp ≤ c} := by
        ext x
        simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
        by_cases hx : x ∈ hypercubeSet E
        · rw [dsG0_of_mem hx, EReal.coe_le_coe_iff]; simp [hx]
        · rw [dsG0_of_notMem hx]; simp [hx]
      rw [heq]
      refine isClosed_hypercubeSet.inter ?_
      exact isClosed_le (lipschitzWith_lovaszExtension hG0 hG).continuous continuous_const

/-- If `G ∅ = 0`, `G` is submodular, and `0 ≤ ρ`, then `dsG G ρ` is `ρ`-strongly convex in
`EReal`. -/
theorem isStronglyConvexEReal_dsG [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsStronglyConvexEReal (dsG G ρ) ρ := by
  have heq : dsG G ρ = fun x ↦ dsG0 G x + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; rw [dsG_def]
  rw [heq]
  simpa only [zero_add] using
    isStronglyConvexEReal_add_half_sq
      (isStronglyConvexEReal_zero_iff.2 (inGamma0_dsG0 hG0 hG).convex_epigraph) hρ

/-- When `Nonempty E`, `G ∅ = 0`, `G` is submodular, and `0 ≤ ρ`, `ρ` is bounded above by
`strongConvexityModulus (dsG G ρ)`. -/
theorem le_strongConvexityModulus_dsG [DecidableEq E] [Nonempty E] {G : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ≤ strongConvexityModulus (dsG G ρ) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hne : (0 : EuclideanSpace ℝ E) ≠ indicatorLp {e₀} := by
    intro h
    have he := congrFun (congrArg WithLp.ofLp h) e₀
    simp at he
  exact le_strongConvexityModulus_of_exists_ne (isStronglyConvexEReal_dsG hG0 hG hρ) hne
    (dsG_ne_top_iff.2 zero_mem_hypercubeSet)
    (dsG_ne_top_iff.2 (indicatorLp_mem_hypercubeSet {e₀})) (dsG_ne_bot G ρ)

/-- If `G ∅ = 0`, `G` is submodular, and `0 ≤ ρ`, then `dsG G ρ ∈ Γ₀` (`TauCeti.InGamma0`). -/
theorem inGamma0_dsG [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TauCeti.InGamma0 (dsG G ρ) := by
  rw [TauCeti.inGamma0_iff]
  refine ⟨TauCeti.isProper_iff.2 ⟨dsG_ne_bot G ρ, 0, dsG_ne_top_iff.2 zero_mem_hypercubeSet⟩,
    (isStronglyConvexEReal_dsG hG0 hG hρ).convex_epigraph, ?_⟩
  refine lowerSemicontinuous_iff_isClosed_preimage.2 fun r ↦ ?_
  induction r with
  | top => simp [isClosed_univ]
  | bot =>
    have hempty : dsG G ρ ⁻¹' Set.Iic (⊥ : EReal) = ∅ :=
      Set.eq_empty_of_forall_notMem fun x hx ↦ dsG_ne_bot G ρ x (le_bot_iff.1 hx)
    rw [hempty]; exact isClosed_empty
  | coe c =>
    have heq : dsG G ρ ⁻¹' Set.Iic (c : EReal) =
        hypercubeSet E ∩ {x : EuclideanSpace ℝ E |
          lovaszExtension G x.ofLp + ρ / 2 * ‖x‖ ^ 2 ≤ c} := by
      ext x
      simp only [Set.mem_preimage, Set.mem_Iic, Set.mem_inter_iff, Set.mem_ofPred_eq]
      by_cases hx : x ∈ hypercubeSet E
      · rw [dsG_of_mem hx, EReal.coe_le_coe_iff]; simp [hx]
      · rw [dsG_of_notMem hx]; simp [hx]
    rw [heq]
    refine isClosed_hypercubeSet.inter ?_
    exact isClosed_le ((lipschitzWith_lovaszExtension hG0 hG).continuous.add
      (continuous_const.mul (continuous_norm.pow 2))) continuous_const

/-- If `H ∅ = 0`, `H` is submodular, and `0 ≤ ρ`, then `dsH H ρ` is `ρ`-strongly convex in
`EReal`. -/
theorem isStronglyConvexEReal_dsH [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    IsStronglyConvexEReal (dsH H ρ) ρ := by
  have heq : dsH H ρ = fun x ↦
      ((lovaszExtension H x.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖x‖ ^ 2 : ℝ) : EReal) := by
    ext x; rw [dsH_def]
  rw [heq]
  simpa only [zero_add] using
    isStronglyConvexEReal_add_half_sq
      (isStronglyConvexEReal_zero_iff.2
        (inGamma0_lovaszExtension hH0 hH).convex_epigraph) hρ

/-- When `Nonempty E`, `H ∅ = 0`, `H` is submodular, and `0 ≤ ρ`, `ρ` is bounded above by
`strongConvexityModulus (dsH H ρ)`. -/
theorem le_strongConvexityModulus_dsH [DecidableEq E] [Nonempty E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    ρ ≤ strongConvexityModulus (dsH H ρ) := by
  obtain ⟨e₀⟩ := ‹Nonempty E›
  have hne : (0 : EuclideanSpace ℝ E) ≠ indicatorLp {e₀} := by
    intro h
    have he := congrFun (congrArg WithLp.ofLp h) e₀
    simp at he
  exact le_strongConvexityModulus_of_exists_ne (isStronglyConvexEReal_dsH hH0 hH hρ) hne
    (dsH_ne_top H ρ 0) (dsH_ne_top H ρ (indicatorLp {e₀})) (dsH_ne_bot H ρ)

/-- If `H ∅ = 0`, `H` is submodular, and `0 ≤ ρ`, then `dsH H ρ ∈ Γ₀` (`TauCeti.InGamma0`). -/
theorem inGamma0_dsH [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    TauCeti.InGamma0 (dsH H ρ) := by
  have hcont : Continuous (fun x : EuclideanSpace ℝ E ↦ (dsH H ρ x).toReal) := by
    have hfn : (fun x : EuclideanSpace ℝ E ↦ (dsH H ρ x).toReal) =
        fun x ↦ lovaszExtension H x.ofLp + ρ / 2 * ‖x‖ ^ 2 := by
      ext x; rw [dsH_eq_coe, EReal.toReal_coe]
    rw [hfn]
    exact (lipschitzWith_lovaszExtension hH0 hH).continuous.add
      (continuous_const.mul (continuous_norm.pow 2))
  have hconv : ConvexOn ℝ Set.univ (fun x : EuclideanSpace ℝ E ↦ (dsH H ρ x).toReal) := by
    have hdom : {x : EuclideanSpace ℝ E | dsH H ρ x ≠ ⊤} = Set.univ :=
      Set.eq_univ_of_forall (dsH_ne_top H ρ)
    simpa only [hdom] using TauCeti.convexOn_toReal
      (isStronglyConvexEReal_dsH hH0 hH hρ).convex_epigraph (dsH_ne_bot H ρ)
  have heq : (fun x : EuclideanSpace ℝ E ↦ ((dsH H ρ x).toReal : EReal)) = dsH H ρ :=
    funext fun x ↦ EReal.coe_toReal (dsH_ne_top H ρ x) (dsH_ne_bot H ρ x)
  exact heq ▸ TauCeti.inGamma0_coe_of_convexOn hconv hcont

/-! ### Subdifferential characterizations and domains (`DSviaDCA.tex:11-22`) -/

/-- Exact subdifferential shift for `dsG G ρ`: `y ∈ ∂ (dsG G ρ)(x) ↔ y - ρ • x ∈ ∂ (dsG0 G)(x)`. -/
theorem mem_subdifferential_dsG_iff [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : EuclideanSpace ℝ E} :
    y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) x ↔
      y - ρ • x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG0 G) x := by
  have heq : dsG G ρ = fun z ↦ dsG0 G z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [dsG_def]
  rw [heq]
  exact subdifferential_add_half_sq_iff hρ (inGamma0_dsG0 hG0 hG).convex_epigraph

/-- Exact subdifferential characterization for `dsH H ρ`:
`y ∈ ∂ (dsH H ρ)(x) ↔ (y - ρ • x).ofLp ∈ basePolyhedron H ∧ ∑ e, x.ofLp e * (y - ρ • x).ofLp e =
lovaszExtension H x.ofLp`. -/
theorem mem_subdifferential_dsH_iff [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ) {x y : EuclideanSpace ℝ E} :
    y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x ↔
      (y - ρ • x).ofLp ∈ basePolyhedron H ∧
        ∑ e : E, x.ofLp e * (y - ρ • x).ofLp e = lovaszExtension H x.ofLp := by
  have heq : dsH H ρ = fun z ↦
      ((lovaszExtension H z.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [dsH_def]
  rw [heq, subdifferential_add_half_sq_iff hρ (inGamma0_lovaszExtension hH0 hH).convex_epigraph,
    mem_subdifferential_lovaszExtension_iff hH0 hH]

/-- For `x ∈ hypercubeSet E`, any subgradient of `lovaszExtension G ·.ofLp` at `x` is also a
subgradient of `dsG0 G` at `x`. -/
theorem mem_subdifferential_dsG0_of_mem_lovaszExtension {G : Finset E → ℝ}
    {x y : EuclideanSpace ℝ E} (hx : x ∈ hypercubeSet E)
    (hy : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (fun z ↦ ((lovaszExtension G z.ofLp : ℝ) : EReal)) x) :
    y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG0 G) x := by
  rw [TauCeti.mem_subdifferential_iff]
  refine ⟨dsG0_ne_bot G x, dsG0_ne_top_iff.2 hx, fun z ↦ ?_⟩
  by_cases hz : z ∈ hypercubeSet E
  · rw [dsG0_of_mem hx, dsG0_of_mem hz]
    exact TauCeti.add_le_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ E)) hy z
  · rw [dsG0_of_notMem hz]; exact le_top

/-- Domain of `∂ (dsG G ρ)` equals `hypercubeSet E`. -/
theorem domSubdiff_dsG_eq [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    domSubdiff (dsG G ρ) = hypercubeSet E := by
  ext x
  rw [mem_domSubdiff_iff]
  constructor
  · rintro ⟨y, hy⟩
    exact dsG_ne_top_iff.1 (TauCeti.ne_top_of_mem_subdifferential (innerₗ (EuclideanSpace ℝ E)) hy)
  · intro hx
    obtain ⟨w, hw⟩ := subdifferential_lovaszExtension_nonempty hG0 hG x
    refine ⟨w + ρ • x, (mem_subdifferential_dsG_iff hG0 hG hρ).2 ?_⟩
    simpa only [add_sub_cancel_right] using mem_subdifferential_dsG0_of_mem_lovaszExtension hx hw

/-- Domain of `∂ (dsH H ρ)` equals `Set.univ`. -/
theorem domSubdiff_dsH_eq [DecidableEq E] {H : Finset E → ℝ} (hH0 : H ∅ = 0)
    (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ) :
    domSubdiff (dsH H ρ) = Set.univ := by
  ext x
  simp only [mem_domSubdiff_iff, Set.mem_univ, iff_true]
  obtain ⟨w, hw⟩ := subdifferential_lovaszExtension_nonempty hH0 hH x
  refine ⟨w + ρ • x, ?_⟩
  have heq : dsH H ρ = fun z ↦
      ((lovaszExtension H z.ofLp : ℝ) : EReal) + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [dsH_def]
  rw [heq, subdifferential_add_half_sq_iff hρ (inGamma0_lovaszExtension hH0 hH).convex_epigraph]
  simpa only [add_sub_cancel_right] using hw

/-- For any nonincreasing enumeration `σ` of `x.ofLp`, `WithLp.toLp 2 (greedyVec H σ) + ρ • x`
lies in `∂ (dsH H ρ)(x)`. -/
theorem greedyVec_add_smul_mem_subdifferential_dsH [DecidableEq E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 ≤ ρ)
    (x : EuclideanSpace ℝ E) {n : ℕ} {σ : Fin n ≃ E} (hxσ : Antitone (x.ofLp ∘ σ)) :
    WithLp.toLp 2 (greedyVec H σ) + ρ • x ∈
      TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x := by
  rw [mem_subdifferential_dsH_iff hH0 hH hρ, add_sub_cancel_right, WithLp.ofLp_toLp]
  exact ⟨greedyVec_mem_basePolyhedron hH0 hH σ, (lovaszExtension_eq_sum_greedyVec H hxσ).symm⟩

/-- Domain of `∂ (dsG G ρ)⋆` equals `Set.univ` for all `ρ : ℝ`. -/
theorem domSubdiff_fenchelConjugate_dsG_eq [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) (ρ : ℝ) :
    domSubdiff (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) = Set.univ := by
  ext y
  simp only [mem_domSubdiff_iff, Set.mem_univ, iff_true]
  let φ : EuclideanSpace ℝ E → ℝ := fun x ↦ lovaszExtension G x.ofLp + ρ / 2 * ‖x‖ ^ 2 - ⟪y, x⟫
  have hφ_cont : Continuous φ :=
    ((lipschitzWith_lovaszExtension hG0 hG).continuous.add
      (continuous_const.mul (continuous_norm.pow 2))).sub (continuous_const.inner continuous_id)
  obtain ⟨x, hx, hx_min⟩ := isCompact_hypercubeSet.exists_isMinOn hypercubeSet_nonempty
    hφ_cont.continuousOn
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) x := by
    rw [TauCeti.mem_subdifferential_iff]
    refine ⟨dsG_ne_bot G ρ x, dsG_ne_top_iff.2 hx, fun z ↦ ?_⟩
    by_cases hz : z ∈ hypercubeSet E
    · rw [dsG_of_mem hx, dsG_of_mem hz, ← EReal.coe_add, EReal.coe_le_coe_iff,
        innerₗ_apply_apply, real_inner_comm, inner_sub_right]
      have hmin_z : φ x ≤ φ z := hx_min hz
      dsimp only [φ] at hmin_z
      linarith
    · rw [dsG_of_notMem hz]; exact le_top
  have hflip : (innerₗ (EuclideanSpace ℝ E)).flip = innerₗ (EuclideanSpace ℝ E) :=
    LinearMap.ext₂ fun _ _ ↦ by simp
  exact ⟨x, by
    simpa only [hflip] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ E)) hy_sub⟩

/-- When `ρ = 0`, `domSubdiff (dsH H 0)⋆` equals `WithLp.toLp 2 '' basePolyhedron H`. -/
theorem domSubdiff_fenchelConjugate_dsH_zero_eq [DecidableEq E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) :
    domSubdiff (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsH H 0)) =
      WithLp.toLp 2 '' basePolyhedron H := by
  have hbiconj_h := TauCeti.fenchelConjugate_innerₗ_fenchelConjugate_innerₗ
    (inGamma0_dsH hH0 hH le_rfl).convex_epigraph
    (inGamma0_dsH hH0 hH le_rfl).lowerSemicontinuous
    (inGamma0_dsH hH0 hH le_rfl).isProper.ne_bot
  have hflip : (innerₗ (EuclideanSpace ℝ E)).flip = innerₗ (EuclideanSpace ℝ E) :=
    LinearMap.ext₂ fun _ _ ↦ by simp
  ext y
  rw [mem_domSubdiff_iff]
  constructor
  · rintro ⟨x, hx⟩
    have hy : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H 0) x := by
      have h' : x ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)).flip
          (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsH H 0)) y := by
        simpa only [hflip] using hx
      exact (TauCeti.mem_subdifferential_fenchelConjugate_iff (innerₗ (EuclideanSpace ℝ E))
        (by simpa only [hflip] using congr_fun hbiconj_h x)).1 h'
    have hy' := ((mem_subdifferential_dsH_iff hH0 hH le_rfl).1 hy).1
    simp only [zero_smul, sub_zero] at hy'
    exact ⟨y.ofLp, hy', rfl⟩
  · rintro ⟨s, hs, rfl⟩
    have hy0 : WithLp.toLp 2 s ∈
        TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H 0) 0 := by
      rw [mem_subdifferential_dsH_iff hH0 hH le_rfl]
      simpa only [smul_zero, sub_zero, WithLp.ofLp_toLp, WithLp.ofLp_zero, Pi.zero_apply,
        zero_mul, Finset.sum_const_zero, lovaszExtension_zero] using ⟨hs, trivial⟩
    exact ⟨0, by
      simpa only [hflip] using
        TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
          (innerₗ (EuclideanSpace ℝ E)) hy0⟩

/-- When `0 < ρ`, `domSubdiff (dsH H ρ)⋆` equals `Set.univ`. -/
theorem domSubdiff_fenchelConjugate_dsH_pos_eq [DecidableEq E] {H : Finset E → ℝ}
    (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H) {ρ : ℝ} (hρ : 0 < ρ) :
    domSubdiff (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ)) = Set.univ := by
  ext y
  simp only [mem_domSubdiff_iff, Set.mem_univ, iff_true]
  let L : ℝ := 3 * Finset.univ.sup' ⟨∅, Finset.mem_univ _⟩ (fun S ↦ |H S|)
  have hL : 0 ≤ L := mul_nonneg (by norm_num)
    ((abs_nonneg (H ∅)).trans (Finset.le_sup' (fun S ↦ |H S|) (Finset.mem_univ ∅)))
  let R : ℝ := 2 * (L + ‖y‖ + 1) / ρ
  have hR_nonneg : 0 ≤ R := by positivity
  let φ : EuclideanSpace ℝ E → ℝ := fun x ↦ lovaszExtension H x.ofLp + ρ / 2 * ‖x‖ ^ 2 - ⟪y, x⟫
  have hφ_cont : Continuous φ :=
    ((lipschitzWith_lovaszExtension hH0 hH).continuous.add
      (continuous_const.mul (continuous_norm.pow 2))).sub (continuous_const.inner continuous_id)
  have hcomp : IsCompact (Metric.closedBall (0 : EuclideanSpace ℝ E) R) :=
    isCompact_closedBall 0 R
  have hne : (Metric.closedBall (0 : EuclideanSpace ℝ E) R).Nonempty :=
    ⟨0, Metric.mem_closedBall_self hR_nonneg⟩
  obtain ⟨x, hxR, hx_min⟩ := hcomp.exists_isMinOn hne hφ_cont.continuousOn
  have hx_global : IsMinOn φ Set.univ x := by
    intro z _
    change φ x ≤ φ z
    by_cases hz : z ∈ Metric.closedBall (0 : EuclideanSpace ℝ E) R
    · exact hx_min hz
    · have hz_gt : R < ‖z‖ := by
        simpa only [Metric.mem_closedBall, dist_zero_right, not_le] using hz
      have h0_le : φ x ≤ 0 := by
        have h0 : φ x ≤ φ 0 := hx_min (Metric.mem_closedBall_self hR_nonneg)
        simpa only [φ, WithLp.ofLp_zero, lovaszExtension_zero, norm_zero, ne_eq,
          OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero,
          inner_zero_right, sub_zero] using h0
      have hlip := abs_lovaszExtension_sub_le hH0 hH z 0
      simp only [WithLp.ofLp_zero, lovaszExtension_zero, sub_zero, abs_le] at hlip
      have hcs : |⟪y, z⟫| ≤ ‖y‖ * ‖z‖ := abs_real_inner_le_norm y z
      have hrz : (L + ‖y‖ + 1) * ‖z‖ ≤ ρ / 2 * ‖z‖ ^ 2 := by
        have h1 : R * ρ = 2 * (L + ‖y‖ + 1) := by
          dsimp only [R]; field_simp [hρ.ne']
        have hz_nonneg : 0 ≤ ‖z‖ := norm_nonneg z
        nlinarith [mul_le_mul_of_nonneg_right hz_gt.le hρ.le]
      have hz_pos : 0 < φ z := by
        have h1 : -L * ‖z‖ ≤ lovaszExtension H z.ofLp := by
          dsimp only [L]; linarith [hlip.1]
        have h2 : ⟪y, z⟫ ≤ ‖y‖ * ‖z‖ := (abs_le.1 hcs).2
        have hz0 : 0 < ‖z‖ := hR_nonneg.trans_lt hz_gt
        dsimp only [φ]
        nlinarith
      linarith
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ) x := by
    rw [show dsH H ρ = fun z ↦
        ((lovaszExtension H z.ofLp + ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) from
      funext (dsH_eq_coe H ρ), TauCeti.mem_subdifferential_coe_iff]
    intro z
    rw [innerₗ_apply_apply, real_inner_comm, inner_sub_right]
    have hxz : φ x ≤ φ z := hx_global (Set.mem_univ z)
    dsimp only [φ] at hxz
    linarith
  have hflip : (innerₗ (EuclideanSpace ℝ E)).flip = innerₗ (EuclideanSpace ℝ E) :=
    LinearMap.ext₂ fun _ _ ↦ by simp
  exact ⟨x, by
    simpa only [hflip] using
      TauCeti.mem_subdifferential_fenchelConjugate_of_mem_subdifferential
        (innerₗ (EuclideanSpace ℝ E)) hy_sub⟩

/-- Verification of `dca_wellDefined` on the DS-to-DC pair `(dsG G ρ, dsH H ρ)`:
`domSubdiff (dsG G ρ) ⊆ domSubdiff (dsH H ρ)` and
`domSubdiff (dsH H ρ)⋆ ⊆ domSubdiff (dsG G ρ)⋆`, so approximate DCA sequences exist from any
`x₀ ∈ hypercubeSet E`. -/
theorem dca_wellDefined_dsG_dsH [DecidableEq E] {G H : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {ρ εx εy : ℝ} (hρ : 0 ≤ ρ) (hεx : 0 ≤ εx) (hεy : 0 ≤ εy)
    {x₀ : EuclideanSpace ℝ E} (hx₀ : x₀ ∈ hypercubeSet E) :
    ∃ (xSeq ySeq : ℕ → EuclideanSpace ℝ E),
      xSeq 0 = x₀ ∧
      (∀ k : ℕ, xSeq k ∈ hypercubeSet E) ∧
      (∀ k : ℕ, ySeq k ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (dsH H ρ) εy (xSeq k)) ∧
      (∀ k : ℕ, xSeq (k + 1) ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx (ySeq k)) := by
  have hgh : domSubdiff (dsG G ρ) ⊆ domSubdiff (dsH H ρ) := by
    rw [domSubdiff_dsG_eq hG0 hG hρ, domSubdiff_dsH_eq hH0 hH hρ]
    exact Set.subset_univ _
  have hconj : domSubdiff (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsH H ρ)) ⊆
      domSubdiff (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) := by
    rw [domSubdiff_fenchelConjugate_dsG_eq hG0 hG ρ]
    exact Set.subset_univ _
  have hx₀' : x₀ ∈ domSubdiff (dsG G ρ) := by
    rwa [domSubdiff_dsG_eq hG0 hG hρ]
  obtain ⟨xSeq, ySeq, h0, hxmem, hy, hxnext⟩ :=
    dca_wellDefined (inGamma0_dsG hG0 hG hρ) hgh hconj hεx hεy hx₀'
  simp_rw [domSubdiff_dsG_eq hG0 hG hρ] at hxmem
  exact ⟨xSeq, ySeq, h0, hxmem, hy, hxnext⟩

/-- Equivalence between `xNext ∈ ∂_{εx} (dsG G ρ)⋆(y)` and `xNext` being an `εx`-minimizer of
`x ↦ g_L(x) - ⟪x, y⟫ + (ρ / 2) * ‖x‖ ^ 2` over `hypercubeSet E` (`eq:DCASet-x`). -/
theorem mem_epsSubdifferential_fenchelConjugate_dsG_iff [DecidableEq E] {G : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) {ρ εx : ℝ} (hρ : 0 ≤ ρ)
    {xNext y : EuclideanSpace ℝ E} :
    xNext ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ)) εx y ↔
      xNext ∈ hypercubeSet E ∧
        ∀ z ∈ hypercubeSet E,
          lovaszExtension G xNext.ofLp - ⟪xNext, y⟫ + ρ / 2 * ‖xNext‖ ^ 2 ≤
            lovaszExtension G z.ofLp - ⟪z, y⟫ + ρ / 2 * ‖z‖ ^ 2 + εx := by
  rw [← mem_epsSubdifferential_iff_mem_epsSubdifferential_fenchelConjugate
    (inGamma0_dsG hG0 hG hρ), TauCeti.mem_epsSubdifferential_iff]
  constructor
  · rintro ⟨_, hx_top, hle⟩
    have hxNext : xNext ∈ hypercubeSet E := dsG_ne_top_iff.1 hx_top
    refine ⟨hxNext, fun z hz ↦ ?_⟩
    have hz' := hle z
    rw [dsG_of_mem hxNext, dsG_of_mem hz, innerₗ_apply_apply, real_inner_comm, inner_sub_right,
      ← EReal.coe_add, EReal.coe_le_coe_iff] at hz'
    linarith [real_inner_comm y xNext, real_inner_comm y z]
  · rintro ⟨hxNext, hmin⟩
    refine ⟨dsG_ne_bot G ρ xNext, dsG_ne_top_iff.2 hxNext, fun z ↦ ?_⟩
    by_cases hz : z ∈ hypercubeSet E
    · rw [dsG_of_mem hxNext, dsG_of_mem hz, innerₗ_apply_apply, real_inner_comm, inner_sub_right,
        ← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [hmin z hz, real_inner_comm y xNext, real_inner_comm y z]
    · rw [dsG_of_notMem hz]; exact le_top

/-! ### Reduction at `ρ = 0` and Appendix A (`SubSup` as a special case of DCA) -/

private lemma lovaszExtension_modular_sum (w x : E → ℝ) :
    lovaszExtension (fun X : Finset E ↦ ∑ e ∈ X, w e) x = ∑ e : E, x e * w e := by
  classical
  obtain ⟨σ, hxσ⟩ := exists_equiv_antitone x
  rw [lovaszExtension_eq_sum_greedyVec _ hxσ]
  calc
    ∑ e : E, x e * greedyVec (fun X : Finset E ↦ ∑ a ∈ X, w a) σ e =
        ∑ i : Fin (Fintype.card E),
          x (σ i) * greedyVec (fun X : Finset E ↦ ∑ a ∈ X, w a) σ (σ i) :=
      (Equiv.sum_comp σ fun e ↦ x e * greedyVec (fun X : Finset E ↦ ∑ a ∈ X, w a) σ e).symm
    _ = ∑ i : Fin (Fintype.card E), x (σ i) * w (σ i) := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [greedyVec_sigma, chainPrefix_succ,
        Finset.sum_insert (notMem_chainPrefix_castSucc σ i), add_sub_cancel_right]
    _ = ∑ e : E, x e * w e := Equiv.sum_comp σ fun e ↦ x e * w e

/-- When `ρ = 0` and `G ∅ = 0`, minimizing `g_L(x) - ⟪x, y⟫` over `hypercubeSet E` equals
minimizing `G(X) - ∑_{e ∈ X} y_e` over `X : Finset E` (`DSviaDCA.tex:34-35`). -/
theorem sInf_dsG_zero_sub_inner_eq {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (y : EuclideanSpace ℝ E) :
    sInf ((fun x : EuclideanSpace ℝ E ↦ lovaszExtension G x.ofLp - ⟪x, y⟫) '' hypercubeSet E) =
      sInf (Set.range fun X : Finset E ↦ G X - ∑ e ∈ X, y.ofLp e) := by
  let F' : Finset E → ℝ := fun X ↦ G X - ∑ e ∈ X, y.ofLp e
  have hF'0 : F' ∅ = 0 := by simp [F', hG0]
  have hlin : ∀ x : EuclideanSpace ℝ E,
      lovaszExtension F' x.ofLp = lovaszExtension G x.ofLp - ⟪x, y⟫ := fun x ↦ by
    rw [lovaszExtension_sub_left, lovaszExtension_modular_sum,
      Optimization.euclideanSpace_inner_eq_sum]
  have himg : (fun x : EuclideanSpace ℝ E ↦ lovaszExtension G x.ofLp - ⟪x, y⟫) '' hypercubeSet E =
      (fun x : EuclideanSpace ℝ E ↦ lovaszExtension F' x.ofLp) '' hypercubeSet E := by
    ext r; simp only [Set.mem_image]; constructor <;>
    · rintro ⟨x, hx, rfl⟩; exact ⟨x, hx, by rw [hlin]⟩
  rw [himg]
  exact sInf_lovaszExtension_hypercubeSet_eq_sInf_range hF'0

/-- **Appendix A (`sec:SubSupDCA`, `eq:SubSup`)**: Let `G, H : Finset E → ℝ` be normalized
submodular set functions. Suppose `σ : Fin |E| ≃ E` satisfies `chainPrefix σ ⟨|X|, ...⟩ = X`,
`y = WithLp.toLp 2 (greedyVec H σ)`, and `XNext` minimizes `S ↦ G S - ∑ e ∈ S, y e` over all
subsets `S : Finset E`. Then `(y, indicatorLp XNext)` is a valid exact DCA step from `indicatorLp X`
for `(dsG G 0, dsH H 0)` (`ρ = εx = εy = 0`). -/
theorem subSup_is_valid_dca_step [DecidableEq E] {G H : Finset E → ℝ}
    (hG0 : G ∅ = 0) (hG : TauCeti.IsSubmodular G) (hH0 : H ∅ = 0) (hH : TauCeti.IsSubmodular H)
    {X XNext : Finset E} {σ : Fin (Fintype.card E) ≃ E}
    (hXσ : chainPrefix σ ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ = X)
    (hXNext : IsMinOn (fun S : Finset E ↦ G S - ∑ e ∈ S, greedyVec H σ e) Set.univ XNext) :
    let y : EuclideanSpace ℝ E := WithLp.toLp 2 (greedyVec H σ)
    y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E)) (dsH H 0) (indicatorLp X) ∧
      indicatorLp XNext ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
        (TauCeti.fenchelConjugate (innerₗ (EuclideanSpace ℝ E)) (dsG G 0)) y := by
  intro y
  have hant : Antitone ((indicatorLp X).ofLp ∘ σ) := by
    intro i j hij
    simp only [Function.comp_apply, indicatorLp_ofLp]
    by_cases hj : σ j ∈ X
    · have hj' : σ j ∈ chainPrefix σ ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ :=
        hXσ.symm ▸ hj
      rw [mem_chainPrefix_iff, σ.symm_apply_apply] at hj'
      have hi' : σ i ∈ chainPrefix σ ⟨X.card, Nat.lt_succ_of_le (Finset.card_le_univ X)⟩ := by
        rw [mem_chainPrefix_iff, σ.symm_apply_apply]
        exact lt_of_le_of_lt (Fin.le_iff_val_le_val.mp hij) hj'
      have hi : σ i ∈ X := hXσ ▸ hi'
      simp [hi, hj]
    · by_cases hi : σ i ∈ X <;> simp [hi, hj]
  have hy_sub : y ∈ TauCeti.subdifferential (innerₗ (EuclideanSpace ℝ E))
      (dsH H 0) (indicatorLp X) := by
    simpa only [y, zero_smul, add_zero] using
      greedyVec_add_smul_mem_subdifferential_dsH hH0 hH le_rfl (indicatorLp X) hant
  refine ⟨hy_sub, ?_⟩
  rw [← TauCeti.epsSubdifferential_zero,
    mem_epsSubdifferential_fenchelConjugate_dsG_iff hG0 hG le_rfl]
  refine ⟨indicatorLp_mem_hypercubeSet XNext, fun z hz ↦ ?_⟩
  simp only [zero_div, zero_mul, add_zero]
  let F' : Finset E → ℝ := fun S ↦ G S - ∑ e ∈ S, greedyVec H σ e
  have hF'0 : F' ∅ = 0 := by simp [F', hG0]
  have hlin : ∀ u : EuclideanSpace ℝ E,
      lovaszExtension F' u.ofLp = lovaszExtension G u.ofLp - ⟪u, y⟫ := fun u ↦ by
    rw [lovaszExtension_sub_left, lovaszExtension_modular_sum,
      Optimization.euclideanSpace_inner_eq_sum]
  have hmin_z : lovaszExtension F' (indicatorLp XNext).ofLp ≤ lovaszExtension F' z.ofLp :=
    isMinOn_indicatorLp_of_isMinOn hF'0 hXNext hz
  simpa only [hlin] using hmin_z

/-! ### Bounded-domain quadratic regularization error transfer (`Lemma lem:eps-subdiff-reg`) -/

/-- Bounded-domain quadratic regularization `ε`-transfer constant
`if ε ≤ ρ D² / 2 then √(2 ρ ε) D else ρ D² / 2 + ε`. -/
def epsRegBound (ρ D ε : ℝ) : ℝ :=
  if ε ≤ ρ * D ^ 2 / 2 then Real.sqrt (2 * ρ * ε) * D else ρ * D ^ 2 / 2 + ε

/-- Definitional formula for `epsRegBound`. -/
theorem epsRegBound_def (ρ D ε : ℝ) :
    epsRegBound ρ D ε =
      if ε ≤ ρ * D ^ 2 / 2 then Real.sqrt (2 * ρ * ε) * D else ρ * D ^ 2 / 2 + ε := by
  rfl

/-- `epsRegBound ρ D ε` is nonnegative whenever `0 ≤ ρ`, `0 ≤ D`, and `0 ≤ ε`. -/
theorem epsRegBound_nonneg {ρ D ε : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (hε : 0 ≤ ε) :
    0 ≤ epsRegBound ρ D ε := by
  rw [epsRegBound_def]
  split_ifs
  · positivity
  · positivity

/-- Monotonicity of `epsRegBound ρ D ·` on `[0, ∞)` when `0 ≤ ρ` and `0 ≤ D`. -/
theorem epsRegBound_mono {ρ D ε₁ ε₂ : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (hε₁ : 0 ≤ ε₁)
    (h12 : ε₁ ≤ ε₂) :
    epsRegBound ρ D ε₁ ≤ epsRegBound ρ D ε₂ := by
  rw [epsRegBound_def, epsRegBound_def]
  split_ifs with h1 h2
  · refine mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt ?_) hD
    nlinarith
  · have hlt : ρ * D ^ 2 / 2 < ε₂ := lt_of_not_ge h2
    have hsq : (Real.sqrt (2 * ρ * ε₁) * D - ε₁) ≤ ρ * D ^ 2 / 2 := by
      have hnonneg : 0 ≤ (Real.sqrt (ρ / 2) * D - Real.sqrt ε₁) ^ 2 := sq_nonneg _
      have hmul : Real.sqrt (2 * ρ * ε₁) = 2 * Real.sqrt (ρ / 2) * Real.sqrt ε₁ := by
        have h4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        calc
          Real.sqrt (2 * ρ * ε₁) = Real.sqrt (4 * (ρ / 2) * ε₁) := by ring_nf
          _ = Real.sqrt (4 * (ρ / 2)) * Real.sqrt ε₁ := Real.sqrt_mul (by positivity) _
          _ = Real.sqrt 4 * Real.sqrt (ρ / 2) * Real.sqrt ε₁ := by
            rw [Real.sqrt_mul (by norm_num)]
          _ = 2 * Real.sqrt (ρ / 2) * Real.sqrt ε₁ := by rw [← h4]
      nlinarith [Real.sq_sqrt (div_nonneg hρ zero_le_two), Real.sq_sqrt hε₁]
    linarith
  · exfalso; linarith
  · linarith

/-- Specialization of `epsRegBound` to the hypercube diameter `D = √d`. -/
theorem epsRegBound_sqrt_nat {ρ ε : ℝ} (hρ : 0 ≤ ρ) (hε : 0 ≤ ε) (d : ℕ) :
    epsRegBound ρ (Real.sqrt d) ε =
      if ε ≤ ρ * (d : ℝ) / 2 then Real.sqrt (2 * ρ * (d : ℝ) * ε) else ρ * (d : ℝ) / 2 + ε := by
  rw [epsRegBound_def, Real.sq_sqrt (Nat.cast_nonneg d)]
  split_ifs with h
  · rw [← Real.sqrt_mul (by positivity)]
    congr 1
    ring
  · rfl

/-- At `ρ = 0` and `0 ≤ ε`, `epsRegBound 0 D ε = ε`. -/
@[simp]
theorem epsRegBound_zero_left {D ε : ℝ} (hε : 0 ≤ ε) : epsRegBound 0 D ε = ε := by
  rw [epsRegBound_def]
  simp only [zero_mul, zero_div, zero_add]
  split_ifs with h
  · have h0 : ε = 0 := le_antisymm h hε
    simp [h0]
  · rfl

/-- Variational `IsGLB` identity: for `0 ≤ ρ`, `0 ≤ D`, `0 ≤ ε`, `epsRegBound ρ D ε` equals the
infimum of `t ↦ ρ * t * D ^ 2 / 2 + ε / t` over `t ∈ (0, 1]`. -/
theorem isGLB_epsRegBound {ρ D ε : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D) (hε : 0 ≤ ε) :
    IsGLB ((fun t : ℝ ↦ ρ * t * D ^ 2 / 2 + ε / t) '' Set.Ioc 0 1) (epsRegBound ρ D ε) := by
  set A : ℝ := ρ * D ^ 2 / 2
  have hA : 0 ≤ A := by positivity
  have hrewrite : (fun t : ℝ ↦ ρ * t * D ^ 2 / 2 + ε / t) = fun t ↦ t * A + ε / t := by
    ext t; dsimp only [A]; ring
  rw [hrewrite, epsRegBound_def]
  have hlb : ∀ t ∈ Set.Ioc (0 : ℝ) 1,
      (if ε ≤ A then Real.sqrt (2 * ρ * ε) * D else A + ε) ≤ t * A + ε / t := by
    intro t ht
    have ht0 : 0 < t := ht.1
    have ht1 : t ≤ 1 := ht.2
    split_ifs with hcond
    · have h2 : Real.sqrt (2 * ρ * ε) * D = 2 * Real.sqrt (A * ε) := by
        have hsqrt4 : (2 : ℝ) = Real.sqrt 4 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
        calc
          Real.sqrt (2 * ρ * ε) * D = Real.sqrt (2 * ρ * ε) * Real.sqrt (D ^ 2) := by
            rw [Real.sqrt_sq hD]
          _ = Real.sqrt (2 * ρ * ε * D ^ 2) := (Real.sqrt_mul (by positivity) _).symm
          _ = Real.sqrt (4 * (A * ε)) := by congr 1; dsimp only [A]; ring
          _ = Real.sqrt 4 * Real.sqrt (A * ε) := Real.sqrt_mul (by norm_num) _
          _ = 2 * Real.sqrt (A * ε) := by rw [← hsqrt4]
      rw [h2]
      have hprod : (t * A) * (ε / t) = A * ε := by
        field_simp [ht0.ne']
      have hamgm : 2 * Real.sqrt (A * ε) ≤ t * A + ε / t := by
        rw [← hprod, Real.sqrt_mul (mul_nonneg ht0.le hA)]
        have hsq : 0 ≤ (Real.sqrt (t * A) - Real.sqrt (ε / t)) ^ 2 := sq_nonneg _
        nlinarith [Real.sq_sqrt (mul_nonneg ht0.le hA), Real.sq_sqrt (div_nonneg hε ht0.le)]
      exact hamgm
    · have hlt : A < ε := lt_of_not_ge hcond
      have hdiff : t * A + ε / t - (A + ε) = (1 - t) * (ε / t - A) := by
        field_simp [ht0.ne']
        ring
      have hge : A ≤ ε / t := by
        rw [le_div_iff₀ ht0]
        exact (mul_le_of_le_one_right hA ht1).trans hlt.le
      have hnonneg : 0 ≤ (1 - t) * (ε / t - A) :=
        mul_nonneg (sub_nonneg.2 ht1) (sub_nonneg.2 hge)
      linarith
  refine ⟨by rintro _ ⟨t, ht, rfl⟩; exact hlb t ht, fun b hb ↦ ?_⟩
  split_ifs with hcond
  · rcases eq_or_lt_of_le hε with rfl | hε_pos
    · simp only [mul_zero, Real.sqrt_zero, zero_mul]
      refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
      set t : ℝ := min 1 (δ / (A + 1))
      have ht : t ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨lt_min zero_lt_one (div_pos hδ (by linarith)), min_le_left _ _⟩
      have hbt := hb ⟨t, ht, rfl⟩
      have htA : t * A ≤ δ := by
        calc t * A ≤ (δ / (A + 1)) * A := mul_le_mul_of_nonneg_right (min_le_right _ _) hA
          _ = δ * (A / (A + 1)) := by ring
          _ ≤ δ * 1 := mul_le_mul_of_nonneg_left ((div_le_one (by linarith)).2 (by linarith)) hδ.le
          _ = δ := mul_one δ
      simp only [zero_div, add_zero] at hbt
      linarith
    · have hA_pos : 0 < A := hε_pos.trans_le hcond
      set t : ℝ := Real.sqrt (ε / A)
      have ht : t ∈ Set.Ioc (0 : ℝ) 1 :=
        ⟨Real.sqrt_pos.2 (div_pos hε_pos hA_pos),
          Real.sqrt_le_one.2 ((div_le_one hA_pos).2 hcond)⟩
      have hbt := hb ⟨t, ht, rfl⟩
      have h1 : t * A = Real.sqrt (ε * A) := by
        calc t * A = Real.sqrt (ε / A) * Real.sqrt (A ^ 2) := by rw [Real.sqrt_sq hA_pos.le]
          _ = Real.sqrt ((ε / A) * A ^ 2) := (Real.sqrt_mul (div_pos hε_pos hA_pos).le _).symm
          _ = Real.sqrt (ε * A) := by congr 1; field_simp [hA_pos.ne']
      have h2 : ε / t = Real.sqrt (ε * A) := by
        calc ε / t = Real.sqrt (ε ^ 2) / Real.sqrt (ε / A) := by rw [Real.sqrt_sq hε_pos.le]
          _ = Real.sqrt (ε ^ 2 / (ε / A)) := (Real.sqrt_div (sq_nonneg ε) _).symm
          _ = Real.sqrt (ε * A) := by congr 1; field_simp [hε_pos.ne', hA_pos.ne']
      have h2_eq : (2 : ℝ) = Real.sqrt 4 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
      have hsum : t * A + ε / t = Real.sqrt (2 * ρ * ε) * D := by
        rw [h1, h2, ← two_mul, h2_eq, ← Real.sqrt_mul (by norm_num)]
        rw [← Real.sqrt_sq hD, ← Real.sqrt_mul (by positivity)]
        congr 1; rw [← h2_eq]; dsimp only [A]; ring
      linarith
  · have h1 : (1 : ℝ) ∈ Set.Ioc (0 : ℝ) 1 := ⟨zero_lt_one, le_rfl⟩
    have hbt := hb ⟨1, h1, rfl⟩
    simpa only [one_mul, div_one] using hbt

/-- **Forward direction of `Lemma lem:eps-subdiff-reg`**: on any real inner product space `H`,
if `0 ≤ ρ` and `y - ρ • x ∈ ∂_ε Φ(x)`, then `y ∈ ∂_ε (Φ + (ρ / 2) ‖·‖²)(x)`. -/
theorem epsSubdiffReg_forward {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} {ρ ε : ℝ} (hρ : 0 ≤ ρ) {x y : H}
    (hy : y - ρ • x ∈ TauCeti.epsSubdifferential (innerₗ H) Φ ε x) :
    y ∈ TauCeti.epsSubdifferential (innerₗ H)
      (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x :=
  epsSubdifferential_add_half_sq hρ hy

/-- **Reverse direction of `Lemma lem:eps-subdiff-reg`**: on any real inner product space `H`,
if `Φ` has convex real epigraph and effective domain of diameter at most `D ≥ 0`, then
`y ∈ ∂_ε (Φ + (ρ / 2) ‖·‖²)(x)` implies `y - ρ • x ∈ ∂_{epsRegBound ρ D ε} Φ(x)`. -/
theorem epsSubdiffReg_reverse {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {Φ : H → EReal} {ρ D ε : ℝ} (hρ : 0 ≤ ρ) (hD : 0 ≤ D)
    (hconv : Convex ℝ {p : H × ℝ | Φ p.1 ≤ p.2})
    (hdiam : ∀ u v : H, Φ u ≠ ⊤ → Φ v ≠ ⊤ → ‖u - v‖ ≤ D) {x y : H}
    (hy : y ∈ TauCeti.epsSubdifferential (innerₗ H)
      (fun z ↦ Φ z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal)) ε x) :
    y - ρ • x ∈ TauCeti.epsSubdifferential (innerₗ H) Φ (epsRegBound ρ D ε) x := by
  rw [epsRegBound_def]
  exact epsSubdifferential_sub_smul_of_add_half_sq hρ hD hconv hdiam hy

/-- Bounded-domain `ε`-subgradient transfer from `dsG G ρ` to `dsG0 G` via `epsRegBound`. -/
theorem mem_epsSubdifferential_dsG0_of_dsG [DecidableEq E] {G : Finset E → ℝ} (hG0 : G ∅ = 0)
    (hG : TauCeti.IsSubmodular G) {ρ ε : ℝ} (hρ : 0 ≤ ρ) {x y : EuclideanSpace ℝ E}
    (hy : y ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG G ρ) ε x) :
    y - ρ • x ∈ TauCeti.epsSubdifferential (innerₗ (EuclideanSpace ℝ E)) (dsG0 G)
      (epsRegBound ρ (Real.sqrt (Fintype.card E)) ε) x := by
  have hdiam : ∀ u v : EuclideanSpace ℝ E, dsG0 G u ≠ ⊤ → dsG0 G v ≠ ⊤ →
      ‖u - v‖ ≤ Real.sqrt (Fintype.card E) := by
    intro u v hu hv
    rw [dsG0_ne_top_iff] at hu hv
    exact norm_sub_le_sqrt_card_of_mem_hypercubeSet hu hv
  have heq : dsG G ρ = fun z ↦ dsG0 G z + ((ρ / 2 * ‖z‖ ^ 2 : ℝ) : EReal) := by
    ext z; rw [dsG_def]
  rw [heq] at hy
  exact epsSubdiffReg_reverse hρ (Real.sqrt_nonneg (Fintype.card E))
    (inGamma0_dsG0 hG0 hG).convex_epigraph hdiam hy

end DSToDCDecomposition

end Papers.arxiv_2305_11046

end
end
