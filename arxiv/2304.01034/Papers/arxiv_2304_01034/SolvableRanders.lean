module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ju Tan, Ming Xu, "Cyclic Finser metrics on
   homogeneous spaces", arXiv:2304.01034, https://arxiv.org/abs/2304.01034. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_01034.AlphaBeta

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Solvable Cyclic Lie Algebras and Left-Invariant Cyclic Randers Metrics

Formalization of the remainder of Section 4 (Proposition 4.2 `\label{prop1.8}` and the solvable
Randers construction `\label{equ17}`) of Ju Tan and Ming Xu, "Cyclic Finser metrics on
homogeneous spaces" (`arXiv:2304.01034`):

1. **General Randers Minkowski norm (`isMinkowskiNorm_randers`)**: On any finite-dimensional real
   inner product space $(V, \alpha)$ and vector $X \in V$ with $\alpha(X, X) < 1$, the Randers
   functional $F(y) = \sqrt{\alpha(y, y)} + \alpha(X, y)$ is a smooth Minkowski norm
   (`FinslerGeometry.IsMinkowskiNorm F`), and is non-Riemannian (`¬IsRiemannianAlphaBeta`)
   whenever $X \ne 0$ and $\dim V \ge 2$.
2. **Proposition 4.2**: On a Lie algebra $(\mathfrak{g}, \alpha)$ equipped with
   a flag of ideals $\mathfrak{g} = \mathfrak{g}_0 \supset \mathfrak{g}_1 \supset \cdots \supset
   \mathfrak{g}_n = 0$ and adapted orthonormal basis $\{e_0, \dots, e_{n-1}\}$ with
   $\mathfrak{g}_{n-i} = \mathrm{span}\{e_0, \dots, e_{i-1}\}$, $(G, \alpha)$ is cyclic
   (`IsCyclicBilinForm (topDecomp 𝔤) α.toBilinForm`) if and only if $\mathrm{ad}(e_k)$ is
   self-adjoint on $\mathfrak{g}_{n-k} = \mathrm{span}\{e_0, \dots, e_{k-1}\}$ for every
   $k \in \mathrm{Fin}\,n$, equivalently the structure constants
   $c_{ij}^k = \alpha([e_i, e_j], e_k)$ satisfy $c_{ik}^j = c_{jk}^i$ for all
   $0 \le i < j < k < n$.
3. **Section 4 Solvable Randers Construction**:
   - Formalizes the $(d+1)$-dimensional solvable Lie algebra on `EuclideanSpace ℝ (Fin (d + 1))`
     with $[e_d, e_i] = a e_i$ ($i < d$), $[e_i, e_j] = 0$ ($i, j < d$), $a > 0$, and
     $X = c e_d$ ($c \in (-1, 1) \setminus \{0\}$).
   - Proves via Proposition 4.2 that $\alpha$ is cyclic, $F = \alpha + \beta$ is a
     non-Riemannian Douglas Randers norm satisfying
     $a(\alpha(y,y)\alpha(X,u) - \alpha(X,y)\alpha(u,y)) + c\,\alpha([y,u],y) = 0$, and hence
     $(G, F)$ is a genuine non-Riemannian left-invariant cyclic Randers metric
     (`isCyclicFinslerLieAlgebra_solvableSemidirect`).

## Source correspondence

* Section 4 (`arXiv:2304.01034`, lines 775–805): Proposition 4.2 and the
  solvable Randers construction.
-/

namespace Papers.arxiv_2304_01034

public section

open Filter Set Topology
open scoped ContDiff RealInnerProductSpace

/-! ### 1. Minkowski Norm Criterion for Randers Metrics -/

section RandersMinkowski

/-- Continuous bilinear form induced by the real inner product on `V`. -/
@[expose]
noncomputable def innerBilin (V : Type*) [NormedAddCommGroup V] [InnerProductSpace ℝ V] :
    V →L[ℝ] V →L[ℝ] ℝ :=
  innerSL ℝ

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
@[simp]
theorem innerBilin_apply (u v : V) : innerBilin V u v = ⟪u, v⟫ := rfl

omit [FiniteDimensional ℝ V] in
/-- The Randers function `alphaBetaNorm (innerBilin V) X (fun r ↦ 1 + r) y` simplifies to
`‖y‖ + ⟪X, y⟫`. -/
theorem alphaBetaNorm_randers_eq (X y : V) :
    alphaBetaNorm (innerBilin V).toBilinForm X (fun r ↦ 1 + r) y = ‖y‖ + ⟪X, y⟫ := by
  rw [alphaBetaNorm_apply]
  simp only [ContinuousLinearMap.toBilinForm_apply, innerBilin_apply, real_inner_self_eq_norm_sq,
    Real.sqrt_sq (norm_nonneg y)]
  by_cases hy : ‖y‖ = 0
  · have hy0 : y = 0 := norm_eq_zero.mp hy
    subst hy0
    simp
  · field_simp [hy]

/-- On any real inner product space `V`, if `‖X‖ < 1`, then the Randers functional
`F(y) = ‖y‖ + ⟪X, y⟫` is a smooth Minkowski norm (`FinslerGeometry.IsMinkowskiNorm F`). -/
theorem isMinkowskiNorm_randers {X : V} (hX : ‖X‖ < 1) :
    FinslerGeometry.IsMinkowskiNorm
      (alphaBetaNorm (innerBilin V).toBilinForm X (fun r ↦ 1 + r)) := by
  set α : LinearMap.BilinForm ℝ V := (innerBilin V).toBilinForm
  set F : V → ℝ := alphaBetaNorm α X (fun r ↦ 1 + r)
  have hFeq : ∀ y : V, F y = ‖y‖ + ⟪X, y⟫ := alphaBetaNorm_randers_eq X
  have hFpos_ne : ∀ y ≠ 0, 0 < F y := fun y hy ↦ by
    rw [hFeq y]
    have hypos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hcs : |⟪X, y⟫| ≤ ‖X‖ * ‖y‖ := abs_real_inner_le_norm X y
    have hlt : ‖X‖ * ‖y‖ < 1 * ‖y‖ := mul_lt_mul_of_pos_right hX hypos
    linarith [(abs_le.mp hcs).1]
  refine FinslerGeometry.isMinkowskiNorm_iff.mpr
    ⟨fun y ↦ ?_, alphaBetaNorm_zero α X _, hFpos_ne, ?_, ?_, fun y hy u hu ↦ ?_⟩
  · by_cases hy : y = 0
    · subst hy
      exact (alphaBetaNorm_zero α X _).ge
    · exact (hFpos_ne y hy).le
  · intro y _ t ht
    rw [Real.rpow_one, smul_eq_mul]
    exact alphaBetaNorm_smul_pos X _ ht y
  · have hfun : F = fun y : V ↦ Real.sqrt ⟪y, y⟫ + ⟪X, y⟫ := by
      ext y
      rw [hFeq y, real_inner_self_eq_norm_sq, Real.sqrt_sq (norm_nonneg y)]
    rw [hfun]
    intro y hy
    have hypos : 0 < ⟪y, y⟫ := real_inner_self_pos.mpr hy
    have hsq : ContDiff ℝ ∞ (fun z : V ↦ ⟪z, z⟫) := ContDiff.inner ℝ contDiff_id contDiff_id
    have hsqrt : ContDiffAt ℝ ∞ (fun z : V ↦ Real.sqrt ⟪z, z⟫) y :=
      ContDiffAt.comp y (Real.contDiffAt_sqrt hypos.ne') hsq.contDiffAt
    have hlin : ContDiffAt ℝ ∞ (fun z : V ↦ ⟪X, z⟫) y :=
      (innerSL ℝ X).contDiff.contDiffAt
    exact (hsqrt.add hlin).contDiffWithinAt
  · have hposdef : α.IsPosDef :=
      ⟨⟨fun u v ↦ real_inner_comm v u⟩, fun u hu ↦ real_inner_self_pos.mpr hu⟩
    have hαpos : 0 < α y y := real_inner_self_pos.mpr hy
    have hφ : ContDiff ℝ ⊤ (fun r : ℝ ↦ 1 + r) := contDiff_const.add contDiff_id
    have hFpos : 0 < F y := hFpos_ne y hy
    rw [fundamentalTensor_alphaBetaNorm hposdef X hφ hy u u]
    have hd1 : ∀ r : ℝ, deriv (fun t : ℝ ↦ 1 + t) r = 1 := fun r ↦ by simp
    have hd2 : ∀ r : ℝ, deriv (deriv (fun t : ℝ ↦ 1 + t)) r = 0 := by
      have hfun : deriv (fun t : ℝ ↦ 1 + t) = fun _ ↦ (1 : ℝ) := funext hd1
      intro r
      rw [hfun]
      simp
    simp only [hd1, hd2, mul_one, one_pow, mul_zero, add_zero]
    set s : ℝ := Real.sqrt (α y y)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hαpos
    have hs_sq : s ^ 2 = α y y := Real.sq_sqrt hαpos.le
    have hF_rw : s * (1 + α X y / s) = F y := by
      rw [← alphaBetaNorm_apply]
    have hcs : α y u ^ 2 ≤ α y y * α u u := by
      have h0 := real_inner_mul_inner_self_le y u
      simpa [α, sq, real_inner_self_eq_norm_sq] using h0
    have hquad_id :
        (1 + α X y / s) ^ 2 * α u u -
          (1 + α X y / s) * (α y u * α y u * α X y / s ^ 3) +
          (1 + α X y / s) *
            ((α y u * α X u + α y u * α X u - α u u * α X y) / s) +
          1 * (α X u - α y u * α X y / α y y) * (α X u - α y u * α X y / α y y) =
        (1 + α X y / s) * (α u u - α y u ^ 2 / α y y) + (α X u + α y u / s) ^ 2 := by
      have hαyy : α y y = s ^ 2 := hs_sq.symm
      rw [hαyy]
      field_simp [hs_pos.ne']
      ring
    rw [hquad_id]
    have hc1 : 0 < 1 + α X y / s := pos_of_mul_pos_right (hF_rw ▸ hFpos) hs_pos.le
    have horth_nonneg : 0 ≤ α u u - α y u ^ 2 / α y y := by
      rw [sub_nonneg, div_le_iff₀ hαpos]
      linarith
    have hterm2 : 0 ≤ (α X u + α y u / s) ^ 2 := sq_nonneg _
    by_cases hcoll : α y u ^ 2 = α y y * α u u
    · have horth0 : α u u - α y u ^ 2 / α y y = 0 := by
        rw [hcoll, mul_div_cancel_left₀ _ hαpos.ne', sub_self]
      rw [horth0, mul_zero, zero_add]
      let c : ℝ := α y u / α y y
      have hdiff_norm : α (u - c • y) (u - c • y) = 0 := by
        simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply,
          smul_eq_mul, c]
        rw [show α u y = α y u from hposdef.isSymm.eq u y]
        field_simp [hαpos.ne']
        linarith
      have hu_eq : u = c • y := sub_eq_zero.mp (by
        by_contra hne
        linarith [hposdef.pos_of_ne_zero hne])
      rw [hu_eq]
      have hval : α X (c • y) + α y (c • y) / s = c * s + c * α X y := by
        have h1 : α X (c • y) = c * α X y := by simp [α]
        have h2 : α y (c • y) = c * α y y := by simp [α]
        have hdiv_s : c * α y y / s = c * s := by
          rw [← hs_sq, sq, ← mul_assoc, mul_div_cancel_right₀ _ hs_pos.ne']
        rw [h1, h2, hdiv_s]
        ring
      rw [hval]
      have hc0 : c ≠ 0 := by
        intro hc0
        apply hu
        rw [hu_eq, hc0, zero_smul]
      have hrhs_ne : c * s + c * α X y ≠ 0 := by
        have heq : c * s + c * α X y = c * (s * (1 + α X y / s)) := by
          rw [mul_add, mul_one, mul_div_cancel₀ _ hs_pos.ne']
          ring
        rw [heq]
        exact mul_ne_zero hc0 (mul_ne_zero hs_pos.ne' hc1.ne')
      exact sq_pos_of_ne_zero hrhs_ne
    · have hlt_cs : α y u ^ 2 < α y y * α u u := lt_of_le_of_ne hcs hcoll
      have horth_pos : 0 < α u u - α y u ^ 2 / α y y := by
        rw [sub_pos, div_lt_iff₀ hαpos]
        linarith
      have hpos1 : 0 < (1 + α X y / s) * (α u u - α y u ^ 2 / α y y) :=
        mul_pos hc1 horth_pos
      linarith

omit [FiniteDimensional ℝ V] in
/-- A Randers metric $F(y) = \|y\| + \langle X, y \rangle$ with $X \ne 0$ and a nonzero vector
$w \perp X$ is non-Riemannian (`¬IsRiemannianAlphaBeta`). -/
theorem not_isRiemannianAlphaBeta_randers {X w : V} (hX : X ≠ 0) (hw : w ≠ 0)
    (horth : ⟪X, w⟫ = 0) :
    ¬IsRiemannianAlphaBeta (innerBilin V).toBilinForm X
      (alphaBetaNorm (innerBilin V).toBilinForm X (fun r ↦ 1 + r)) := by
  rintro ⟨c₁, c₂, hquad⟩
  have h1 := hquad X
  have h2 := hquad (-X)
  have h3 := hquad w
  rw [alphaBetaNorm_randers_eq] at h1 h2 h3
  simp only [ContinuousLinearMap.toBilinForm_apply, innerBilin_apply, inner_neg_right, norm_neg,
    real_inner_self_eq_norm_sq, horth, add_zero, zero_pow (by norm_num : 2 ≠ 0),
    mul_zero] at h1 h2 h3
  have hXpos : 0 < ‖X‖ := norm_pos_iff.mpr hX
  have hwpos : 0 < ‖w‖ := norm_pos_iff.mpr hw
  have hc2 : c₂ = 1 := by
    have : ‖w‖ ^ 2 = c₂ * ‖w‖ ^ 2 := by linarith
    exact mul_right_cancel₀ (pow_ne_zero 2 hwpos.ne') (by linarith)
  subst hc2
  have hnegXX : ⟪-X, X⟫ = -‖X‖ ^ 2 := by
    rw [inner_neg_left, real_inner_self_eq_norm_sq]
  rw [hnegXX] at h2
  have hdiff : (‖X‖ + ‖X‖ ^ 2) ^ 2 - (‖X‖ - ‖X‖ ^ 2) ^ 2 = 0 := by linarith
  have hprod : 4 * ‖X‖ ^ 3 = 0 := by linarith
  exact absurd hprod (mul_ne_zero (by norm_num) (pow_ne_zero 3 hXpos.ne'))

end RandersMinkowski


/-! ### 2. Proposition 4.2: Solvable Lie Algebras with Flag of Ideals -/

section Proposition42

variable {𝔤 : Type*} [PaperLib.NormedLieRing 𝔤] [PaperLib.NormedLieAlgebra ℝ 𝔤]

private lemma topDecomp_projRight {𝔤 : Type*} [LieRing 𝔤] [LieAlgebra ℝ 𝔤] (w : 𝔤) :
    ((topDecomp 𝔤).projRight w : 𝔤) = w :=
  congrArg Subtype.val ((topDecomp 𝔤).projRight_coe_right ⟨w, Submodule.mem_top⟩)

/-- **Proposition 4.2**: Let $(\mathfrak{g}, \alpha)$ be a metric Lie
algebra with a flag of ideals $\mathfrak{g} = \mathfrak{g}_0 \supset \mathfrak{g}_1 \supset \cdots
\supset \mathfrak{g}_n = 0$ and adapted orthonormal basis $\{e_0, \dots, e_{n-1}\}$
($\mathfrak{g}_{n-i} = \mathrm{span}\{e_0, \dots, e_{i-1}\}$, so $[e_a, e_b] \in
\mathrm{span}\{e_0, \dots, e_{\min(a,b)}\}$ and $c_{ab}^d = \alpha([e_a, e_b], e_d) = 0$ whenever
$a < b$ and $a < d$). Then $(G, \alpha)$ is cyclic (`IsCyclicBilinForm`) if and only if
$\mathrm{ad}(e_k)$ is self-adjoint on $\mathfrak{g}_{n-k} = \mathrm{span}\{e_0, \dots, e_{k-1}\}$
for every $k \in \mathrm{Fin}\,n$, equivalently the structure constants
$c_{ij}^k = \alpha([e_i, e_j], e_k)$ satisfy $c_{ik}^j = c_{jk}^i$ for all
$i < j < k$ in $\mathrm{Fin}\,n$. -/
theorem isCyclicBilinForm_iff_structureConstants {n : ℕ}
    (α : 𝔤 →L[ℝ] 𝔤 →L[ℝ] ℝ) (hα : α.toBilinForm.IsSymm)
    (e : Module.Basis (Fin n) ℝ 𝔤)
    (hideal : ∀ a b d : Fin n, a < b → a < d → α ⁅e a, e b⁆ (e d) = 0) :
    IsCyclicBilinForm (topDecomp 𝔤) α.toBilinForm ↔
      (∀ k i j : Fin n, i < k → j < k → α ⁅e k, e i⁆ (e j) = α (e i) ⁅e k, e j⁆) ∧
      (∀ i j k : Fin n, i < j → j < k → α ⁅e i, e k⁆ (e j) = α ⁅e j, e k⁆ (e i)) := by
  have hbasis : IsCyclicBilinForm (topDecomp 𝔤) α.toBilinForm ↔
      ∀ a b d : Fin n, α ⁅e a, e b⁆ (e d) + α ⁅e b, e d⁆ (e a) + α ⁅e d, e a⁆ (e b) = 0 := by
    constructor
    · intro hcyc a b d
      simpa [topDecomp_projRight] using
        hcyc (e a) Submodule.mem_top (e b) Submodule.mem_top (e d) Submodule.mem_top
    · intro h x _ y _ z _
      rw [← e.sum_repr x, ← e.sum_repr y, ← e.sum_repr z]
      simp only [topDecomp_projRight, ContinuousLinearMap.toBilinForm_apply, sum_lie, lie_sum,
        smul_lie, lie_smul, LinearMap.BilinForm.sum_left, LinearMap.BilinForm.sum_right,
        LinearMap.BilinForm.smul_left, LinearMap.BilinForm.smul_right]
      simp_rw [Finset.mul_sum]
      have hsum1 :
          (∑ d : Fin n, ∑ b : Fin n, ∑ a : Fin n,
            e.repr z d * (e.repr y b * (e.repr x a * (α ⁅e a, e b⁆) (e d)))) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            e.repr z d * (e.repr y b * (e.repr x a * (α ⁅e a, e b⁆) (e d))) := by
        refine (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hsum2 :
          (∑ a : Fin n, ∑ d : Fin n, ∑ b : Fin n,
            e.repr x a * (e.repr z d * (e.repr y b * (α ⁅e b, e d⁆) (e a)))) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            e.repr x a * (e.repr z d * (e.repr y b * (α ⁅e b, e d⁆) (e a))) :=
        Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm
      have hsum3 :
          (∑ b : Fin n, ∑ a : Fin n, ∑ d : Fin n,
            e.repr y b * (e.repr x a * (e.repr z d * (α ⁅e d, e a⁆) (e b)))) =
          ∑ a : Fin n, ∑ b : Fin n, ∑ d : Fin n,
            e.repr y b * (e.repr x a * (e.repr z d * (α ⁅e d, e a⁆) (e b))) :=
        Finset.sum_comm
      rw [hsum1, hsum2, hsum3]
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun a _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_eq_zero fun d _ ↦ ?_
      have habd := h a b d
      calc
        e.repr z d * (e.repr y b * (e.repr x a * (α ⁅e a, e b⁆) (e d))) +
            e.repr x a * (e.repr z d * (e.repr y b * (α ⁅e b, e d⁆) (e a))) +
            e.repr y b * (e.repr x a * (e.repr z d * (α ⁅e d, e a⁆) (e b)))
          = e.repr x a * e.repr y b * e.repr z d *
              ((α ⁅e a, e b⁆) (e d) + (α ⁅e b, e d⁆) (e a) + (α ⁅e d, e a⁆) (e b)) := by ring
        _ = 0 := by rw [habd, mul_zero]
  have hstruct :
      (∀ a b d : Fin n, α ⁅e a, e b⁆ (e d) + α ⁅e b, e d⁆ (e a) + α ⁅e d, e a⁆ (e b) = 0) ↔
        (∀ i j k : Fin n, i < j → j < k → α ⁅e i, e k⁆ (e j) = α ⁅e j, e k⁆ (e i)) := by
    have hsorted : ∀ i j k : Fin n, i < j → j < k →
        α ⁅e i, e j⁆ (e k) + α ⁅e j, e k⁆ (e i) + α ⁅e k, e i⁆ (e j) =
          α ⁅e j, e k⁆ (e i) - α ⁅e i, e k⁆ (e j) := by
      intro i j k hij hjk
      rw [hideal i j k hij (hij.trans hjk), zero_add, ← lie_skew (e i) (e k), map_neg, neg_apply]
      ring
    constructor
    · intro h i j k hij hjk
      have h1 := h i j k
      rw [hsorted i j k hij hjk] at h1
      linarith
    · intro h a b d
      have hcyc_shift (u v w : Fin n)
          (huvw : α ⁅e u, e v⁆ (e w) + α ⁅e v, e w⁆ (e u) + α ⁅e w, e u⁆ (e v) = 0) :
          α ⁅e v, e w⁆ (e u) + α ⁅e w, e u⁆ (e v) + α ⁅e u, e v⁆ (e w) = 0 := by
        linarith
      have hswap12 (u v w : Fin n)
          (huvw : α ⁅e u, e v⁆ (e w) + α ⁅e v, e w⁆ (e u) + α ⁅e w, e u⁆ (e v) = 0) :
          α ⁅e v, e u⁆ (e w) + α ⁅e u, e w⁆ (e v) + α ⁅e w, e v⁆ (e u) = 0 := by
        rw [← lie_skew (e v) (e u), ← lie_skew (e u) (e w), ← lie_skew (e w) (e v)]
        simp only [map_neg, neg_apply]
        linarith
      have h_ordered : ∀ i j k : Fin n, i ≤ j → j ≤ k →
          α ⁅e i, e j⁆ (e k) + α ⁅e j, e k⁆ (e i) + α ⁅e k, e i⁆ (e j) = 0 := by
        intro i j k hij hjk
        rcases eq_or_lt_of_le hij with rfl | hij'
        · rw [lie_self, map_zero, zero_apply, zero_add, ← lie_skew (e i) (e k), map_neg,
            neg_apply, neg_add_cancel]
        · rcases eq_or_lt_of_le hjk with rfl | hjk'
          · rw [lie_self, map_zero, zero_apply, add_zero, ← lie_skew (e i) (e j), map_neg,
              neg_apply, neg_add_cancel]
          · rw [hsorted i j k hij' hjk', h i j k hij' hjk', sub_self]
      rcases le_total a b with hab | hba
      · rcases le_total b d with hbd | hdb
        · exact h_ordered a b d hab hbd
        · rcases le_total a d with had | hda
          · exact hcyc_shift _ _ _ (hswap12 a d b (h_ordered a d b had hdb))
          · exact hcyc_shift d a b (h_ordered d a b hda hab)
      · rcases le_total a d with had | hda
        · exact hswap12 b a d (h_ordered b a d hba had)
        · rcases le_total b d with hbd | hdb
          · exact hcyc_shift _ _ _ (hcyc_shift b d a (h_ordered b d a hbd hda))
          · exact hcyc_shift _ _ _ (hcyc_shift _ _ _ (hswap12 d b a (h_ordered d b a hdb hba)))
  have hadj :
      (∀ k i j : Fin n, i < k → j < k → α ⁅e k, e i⁆ (e j) = α (e i) ⁅e k, e j⁆) ↔
        (∀ i j k : Fin n, i < j → j < k → α ⁅e i, e k⁆ (e j) = α ⁅e j, e k⁆ (e i)) := by
    have hterm : ∀ k i j : Fin n,
        (α ⁅e k, e i⁆ (e j) = α (e i) ⁅e k, e j⁆) ↔ (α ⁅e i, e k⁆ (e j) = α ⁅e j, e k⁆ (e i)) := by
      intro k i j
      have h1 : α ⁅e k, e i⁆ (e j) = -α ⁅e i, e k⁆ (e j) := by
        rw [← lie_skew (e i) (e k), map_neg, neg_apply, neg_neg]
      have h2 : α (e i) ⁅e k, e j⁆ = -α ⁅e j, e k⁆ (e i) := by
        have hs : α (e i) ⁅e k, e j⁆ = α ⁅e k, e j⁆ (e i) := hα.eq (e i) ⁅e k, e j⁆
        rw [hs, ← lie_skew (e j) (e k), map_neg, neg_apply, neg_neg]
      rw [h1, h2]
      constructor <;> intro h <;> linarith
    constructor
    · intro h i j k hij hjk
      exact (hterm k i j).mp (h k i j (hij.trans hjk) hjk)
    · intro h k i j hik hjk
      rcases lt_trichotomy i j with hij | rfl | hji
      · exact (hterm k i j).mpr (h i j k hij hjk)
      · exact hα.eq _ _
      · exact (hα.eq _ _).trans (((hterm k j i).mpr (h j i k hji hik)).symm.trans (hα.eq _ _))
  rw [hbasis, hstruct]
  exact ⟨fun h ↦ ⟨hadj.mpr h, h⟩, fun h ↦ h.2⟩

end Proposition42

/-! ### 3. Section 4 Solvable Randers Construction -/

section SolvableConstruction

/-- Lie bracket on `EuclideanSpace ℝ (Fin (d + 1))` realizing the $(d+1)$-dimensional solvable
Lie algebra from Section 4 with $[e_d, e_i] = a e_i$ ($i < d$) and
$[e_i, e_j] = 0$ ($i, j < d$):
$$[u, v]_i = a (u_d v_i - v_d u_i) \quad (i < d), \qquad [u, v]_d = 0.$$ -/
@[expose]
def solvableSemidirectBracket (d : ℕ) (a : ℝ) (u v : EuclideanSpace ℝ (Fin (d + 1))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  WithLp.toLp 2 fun i : Fin (d + 1) ↦
    if i = Fin.last d then 0 else a * (u (Fin.last d) * v i - v (Fin.last d) * u i)

@[simp]
lemma solvableSemidirectBracket_apply_last (d : ℕ) (a : ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 1))) :
    solvableSemidirectBracket d a u v (Fin.last d) = 0 := by
  simp [solvableSemidirectBracket]

lemma solvableSemidirectBracket_apply_of_ne_last (d : ℕ) (a : ℝ)
    (u v : EuclideanSpace ℝ (Fin (d + 1))) {i : Fin (d + 1)} (hi : i ≠ Fin.last d) :
    solvableSemidirectBracket d a u v i =
      a * (u (Fin.last d) * v i - v (Fin.last d) * u i) := by
  simp [solvableSemidirectBracket, hi]

/-- `PaperLib.NormedLieRing` structure on `EuclideanSpace ℝ (Fin (d + 1))` induced by
`solvableSemidirectBracket d a`. -/
noncomputable abbrev solvableNormedLieRing (d : ℕ) (a : ℝ) :
    PaperLib.NormedLieRing (EuclideanSpace ℝ (Fin (d + 1))) where
  toNormedAddCommGroup := inferInstance
  bracket := solvableSemidirectBracket d a
  add_lie u v w := by
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = Fin.last d
    · subst hi; simp
    · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.add_apply]
      ring
  lie_add u v w := by
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = Fin.last d
    · subst hi; simp
    · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.add_apply]
      ring
  lie_self u := by
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = Fin.last d
    · subst hi; simp
    · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi]
      simp [sub_self]
  leibniz_lie u v w := by
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = Fin.last d
    · subst hi; simp
    · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi,
        solvableSemidirectBracket_apply_last, PiLp.add_apply]
      ring
  exists_norm_lie_le :=
    PaperLib.NormedLieRing.exists_norm_bilinear_le_of_finiteDimensional
      ({ toFun := fun u ↦
          { toFun := fun v ↦ solvableSemidirectBracket d a u v
            map_add' := fun v₁ v₂ ↦ by
              refine PiLp.ext fun i ↦ ?_
              by_cases hi : i = Fin.last d
              · subst hi; simp
              · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.add_apply]
                ring
            map_smul' := fun c v ↦ by
              refine PiLp.ext fun i ↦ ?_
              by_cases hi : i = Fin.last d
              · subst hi; simp
              · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi,
                  PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
                ring }
         map_add' := fun u₁ u₂ ↦ LinearMap.ext fun v ↦ by
           refine PiLp.ext fun i ↦ ?_
           by_cases hi : i = Fin.last d
           · subst hi; simp
           · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply,
               solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.add_apply]
             ring
         map_smul' := fun c u ↦ LinearMap.ext fun v ↦ by
           refine PiLp.ext fun i ↦ ?_
           by_cases hi : i = Fin.last d
           · subst hi; simp
           · simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply,
               solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.smul_apply,
               smul_eq_mul, RingHom.id_apply]
             ring } :
        EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
          EuclideanSpace ℝ (Fin (d + 1)) →ₗ[ℝ]
            EuclideanSpace ℝ (Fin (d + 1)))

/-- `PaperLib.NormedLieAlgebra ℝ` structure on `EuclideanSpace ℝ (Fin (d + 1))` induced by
`solvableSemidirectBracket d a`. -/
noncomputable abbrev solvableNormedLieAlgebra (d : ℕ) (a : ℝ) :
    @PaperLib.NormedLieAlgebra ℝ _ (EuclideanSpace ℝ (Fin (d + 1)))
      (solvableNormedLieRing d a) :=
  let : PaperLib.NormedLieRing (EuclideanSpace ℝ (Fin (d + 1))) := solvableNormedLieRing d a
  { toNormedSpace := inferInstance
    lie_smul := fun c u v ↦ by
      refine PiLp.ext fun i ↦ ?_
      change (solvableSemidirectBracket d a u (c • v)) i =
        c * (solvableSemidirectBracket d a u v) i
      by_cases hi : i = Fin.last d
      · subst hi; simp
      · simp only [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, PiLp.smul_apply,
          smul_eq_mul]
        ring }

/-- **Section 4 Solvable Randers Construction**: On the $(d+1)$-dimensional
solvable Lie algebra $\mathfrak{g}$ (`EuclideanSpace ℝ (Fin (d + 1))` with $[e_d, e_i] = a e_i$
for $i < d$, $[e_i, e_j] = 0$ for $i, j < d$, and $a > 0$), choosing $X = c e_d$ with
$c \in (-1, 1) \setminus \{0\}$ yields a genuine non-Riemannian left-invariant cyclic Randers
metric $F = \alpha + \beta$ on a non-Abelian solvable Lie group:
1. the standard inner product $\alpha$ is cyclic (`IsCyclicBilinForm`),
2. $F$ is a smooth Minkowski norm (`FinslerGeometry.IsMinkowskiNorm F`),
3. $F$ is non-Riemannian (`¬IsRiemannianAlphaBeta`),
4. $F$ is a Douglas metric (`α X ⁅u, v⁆ = 0`),
5. $(\mathfrak{g}, F)$ is cyclic (`IsCyclicFinslerLieAlgebra F`), and
6. $\mathfrak{g}$ is non-Abelian (`¬IsLieAbelian`). -/
theorem isCyclicFinslerLieAlgebra_solvableSemidirect {d : ℕ} (hd : 0 < d) {a c : ℝ}
    (ha : 0 < a) (hc_lo : -1 < c) (hc_hi : c < 1) (hc_ne : c ≠ 0) :
    let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
    let α := (innerBilin (EuclideanSpace ℝ (Fin (d + 1)))).toBilinForm
    let X := c • e (Fin.last d)
    let F := alphaBetaNorm α X (fun r ↦ 1 + r)
    @IsCyclicBilinForm (EuclideanSpace ℝ (Fin (d + 1)))
        (solvableNormedLieRing d a)
        (solvableNormedLieAlgebra d a :
          @PaperLib.NormedLieAlgebra ℝ _ _ (solvableNormedLieRing d a)) _ _
        (@topDecomp (EuclideanSpace ℝ (Fin (d + 1)))
          (solvableNormedLieRing d a).toLieRing
          (@PaperLib.NormedLieAlgebra.toLieAlgebra ℝ _ _
            (solvableNormedLieRing d a) (solvableNormedLieAlgebra d a))) α ∧
      FinslerGeometry.IsMinkowskiNorm F ∧
      ¬IsRiemannianAlphaBeta α X F ∧
      (∀ u v : EuclideanSpace ℝ (Fin (d + 1)), α X (solvableSemidirectBracket d a u v) = 0) ∧
      @IsCyclicFinslerLieAlgebra (EuclideanSpace ℝ (Fin (d + 1)))
        (solvableNormedLieRing d a)
        (solvableNormedLieAlgebra d a :
          @PaperLib.NormedLieAlgebra ℝ _ _ (solvableNormedLieRing d a)) F ∧
      ¬@IsLieAbelian (EuclideanSpace ℝ (Fin (d + 1)))
        (solvableNormedLieRing d a).toBracket _ := by
  dsimp only
  let instR : PaperLib.NormedLieRing (EuclideanSpace ℝ (Fin (d + 1))) :=
    solvableNormedLieRing d a
  let instA : PaperLib.NormedLieAlgebra ℝ (EuclideanSpace ℝ (Fin (d + 1))) :=
    solvableNormedLieAlgebra d a
  let e := EuclideanSpace.basisFun (Fin (d + 1)) ℝ
  let α := (innerBilin (EuclideanSpace ℝ (Fin (d + 1)))).toBilinForm
  let X := c • e (Fin.last d)
  let F := alphaBetaNorm α X (fun r ↦ 1 + r)
  have hbr_basis : ∀ u v : Fin (d + 1),
      solvableSemidirectBracket d a (e u) (e v) =
        if u = Fin.last d then
          if v = Fin.last d then 0 else a • e v
        else if v = Fin.last d then (-a) • e u else 0 := by
    intro u v
    refine PiLp.ext fun i ↦ ?_
    by_cases hi : i = Fin.last d
    · subst hi
      by_cases hu : u = Fin.last d <;> by_cases hv : v = Fin.last d <;>
        simp [e, EuclideanSpace.basisFun_apply, hu, hv, Ne.symm]
    · by_cases hu : u = Fin.last d <;> by_cases hv : v = Fin.last d <;>
        simp [e, EuclideanSpace.basisFun_apply,
          solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi, hu, hv]
  have hideal : ∀ u v w : Fin (d + 1), u < v → u < w →
      (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
        (solvableSemidirectBracket d a (e u) (e v)) (e w) = 0 := by
    intro u v w huv huw
    rw [hbr_basis u v]
    have hu_ne : u ≠ Fin.last d := Fin.ne_last_of_lt huv
    simp only [hu_ne, ↓reduceIte]
    by_cases hv : v = Fin.last d
    · subst hv
      simp only [↓reduceIte, innerBilin_apply, inner_smul_left, RCLike.conj_to_real]
      have huw_ne : u ≠ w := huw.ne
      rw [(e.orthonormal).2 huw_ne, mul_zero]
    · simp [hv]
  have hαcyc : @IsCyclicBilinForm (EuclideanSpace ℝ (Fin (d + 1))) instR instA _ _
      (@topDecomp (EuclideanSpace ℝ (Fin (d + 1))) instR.toLieRing instA.toLieAlgebra) α := by
    rw [@isCyclicBilinForm_iff_structureConstants (EuclideanSpace ℝ (Fin (d + 1))) instR instA
      (d + 1) (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
      ⟨fun u v ↦ real_inner_comm v u⟩ e.toBasis hideal]
    refine ⟨?_, ?_⟩
    · intro k i j hik hjk
      have hi : i ≠ Fin.last d := Fin.ne_last_of_lt hik
      have hj : j ≠ Fin.last d := Fin.ne_last_of_lt hjk
      change (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
          (solvableSemidirectBracket d a (e k) (e i)) (e j) =
        (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
          (e i) (solvableSemidirectBracket d a (e k) (e j))
      by_cases hk : k = Fin.last d
      · subst hk
        simp only [hbr_basis, ↓reduceIte, hi, hj, innerBilin_apply, inner_smul_left,
          inner_smul_right, RCLike.conj_to_real]
      · simp [hbr_basis, hi, hj, hk]
    · intro i j k hij hjk
      have hi : i ≠ Fin.last d := Fin.ne_last_of_lt (hij.trans hjk)
      have hj : j ≠ Fin.last d := Fin.ne_last_of_lt hjk
      change (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
          (solvableSemidirectBracket d a (e i) (e k)) (e j) =
        (innerBilin (EuclideanSpace ℝ (Fin (d + 1))))
          (solvableSemidirectBracket d a (e j) (e k)) (e i)
      by_cases hk : k = Fin.last d
      · subst hk
        simp only [hbr_basis, hi, hj, ↓reduceIte, innerBilin_apply, inner_smul_left,
          RCLike.conj_to_real]
        rw [(e.orthonormal).2 hij.ne, (e.orthonormal).2 hij.ne', mul_zero]
      · simp [hbr_basis, hi, hj, hk]
  have hXnorm : ‖X‖ < 1 := by
    have hlast : ‖e (Fin.last d)‖ = 1 := (e.orthonormal).1 (Fin.last d)
    dsimp only [X]
    rw [norm_smul, Real.norm_eq_abs, hlast, mul_one, abs_lt]
    exact ⟨hc_lo, hc_hi⟩
  have hF : FinslerGeometry.IsMinkowskiNorm F := isMinkowskiNorm_randers hXnorm
  have hXne : X ≠ 0 := by
    intro h0
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z (Fin.last d)) h0
    apply hc_ne
    simpa [X, e, EuclideanSpace.basisFun_apply] using h1
  let e₀ := e ⟨0, Nat.lt_succ_of_lt hd⟩
  have he₀_ne : e₀ ≠ 0 := (e.orthonormal).ne_zero _
  have horth_Xe₀ : ⟪X, e₀⟫ = 0 := by
    dsimp only [X, e₀]
    rw [inner_smul_left]
    have hne : Fin.last d ≠ ⟨0, Nat.lt_succ_of_lt hd⟩ := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    rw [(e.orthonormal).2 hne, mul_zero]
  have hnonriem : ¬IsRiemannianAlphaBeta α X F :=
    not_isRiemannianAlphaBeta_randers hXne he₀_ne horth_Xe₀
  have hα_apply : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)),
      α u v = (∑ i : Fin d, u i.castSucc * v i.castSucc) + u (Fin.last d) * v (Fin.last d) := by
    intro u v
    simp only [α, ContinuousLinearMap.toBilinForm_apply, innerBilin_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_castSucc,
      star_trivial, mul_comm]
  have hX_castSucc : ∀ i : Fin d, X i.castSucc = 0 := by
    intro i
    have hi : i.castSucc ≠ Fin.last d := Fin.ne_of_lt (Fin.castSucc_lt_last i)
    simp [X, e, EuclideanSpace.basisFun_apply, hi]
  have hX_last : X (Fin.last d) = c := by
    simp [X, e, EuclideanSpace.basisFun_apply]
  have hαX : ∀ w : EuclideanSpace ℝ (Fin (d + 1)), α X w = c * w (Fin.last d) := by
    intro w
    rw [hα_apply]
    simp [hX_castSucc, hX_last]
  have hdoug : ∀ u v : EuclideanSpace ℝ (Fin (d + 1)),
      α X (solvableSemidirectBracket d a u v) = 0 := by
    intro u v
    rw [hαX, solvableSemidirectBracket_apply_last, mul_zero]
  have hψ : ∀ u v y : EuclideanSpace ℝ (Fin (d + 1)),
      @alphaBetaPsi (EuclideanSpace ℝ (Fin (d + 1))) instR instA _ _
        (@topDecomp (EuclideanSpace ℝ (Fin (d + 1))) instR.toLieRing instA.toLieAlgebra)
        α X u v y = 0 := by
    have hid : ∀ w y : EuclideanSpace ℝ (Fin (d + 1)),
        a * (α y y * α X w - α X y * α w y) +
          c * α (solvableSemidirectBracket d a y w) y = 0 := by
      intro w y
      rw [hα_apply y y, hαX w, hαX y, hα_apply w y,
        hα_apply (solvableSemidirectBracket d a y w) y, solvableSemidirectBracket_apply_last]
      have hterm : ∀ i : Fin d,
          (solvableSemidirectBracket d a y w) i.castSucc * y i.castSucc =
            a * (y (Fin.last d) * (y i.castSucc * w i.castSucc) -
              w (Fin.last d) * y i.castSucc ^ 2) := by
        intro i
        have hi : i.castSucc ≠ Fin.last d := Fin.ne_of_lt (Fin.castSucc_lt_last i)
        rw [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hi]
        ring
      simp only [hterm]
      simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← sq]
      have hcomm_sum :
          (∑ i : Fin d, w i.castSucc * y i.castSucc) =
            ∑ i : Fin d, y i.castSucc * w i.castSucc :=
        Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
      rw [hcomm_sum]
      ring
    intro u v y
    rw [@alphaBetaPsi_apply (EuclideanSpace ℝ (Fin (d + 1))) instR instA,
      topDecomp_projRight, topDecomp_projRight]
    have hskew : @Bracket.bracket _ _ instR.toBracket v y =
        -solvableSemidirectBracket d a y v :=
      neg_eq_iff_eq_neg.mp (@lie_skew (EuclideanSpace ℝ (Fin (d + 1))) instR.toLieRing y v)
    change α y (solvableSemidirectBracket d a y u) * (α y y * α X v - α y v * α X y) +
      α y (@Bracket.bracket _ _ instR.toBracket v y) * (α y y * α X u - α y u * α X y) = 0
    rw [hskew, map_neg]
    have hu := hid u y
    have hv := hid v y
    have hs1 : α y v = α v y := real_inner_comm v y
    have hs2 : α y u = α u y := real_inner_comm u y
    have hs3 : α y (solvableSemidirectBracket d a y u) =
        α (solvableSemidirectBracket d a y u) y := real_inner_comm _ y
    have hs4 : α y (solvableSemidirectBracket d a y v) =
        α (solvableSemidirectBracket d a y v) y := real_inner_comm _ y
    rw [hs1, hs2, hs3, hs4]
    apply mul_left_cancel₀ ha.ne'
    calc
      a * (α (solvableSemidirectBracket d a y u) y * (α y y * α X v - α v y * α X y) +
            -(α (solvableSemidirectBracket d a y v) y) * (α y y * α X u - α u y * α X y))
        = α (solvableSemidirectBracket d a y u) y * (a * (α y y * α X v - α X y * α v y)) -
            α (solvableSemidirectBracket d a y v) y *
              (a * (α y y * α X u - α X y * α u y)) := by ring
      _ = α (solvableSemidirectBracket d a y u) y * (-c * α (solvableSemidirectBracket d a y v) y) -
            α (solvableSemidirectBracket d a y v) y *
              (-c * α (solvableSemidirectBracket d a y u) y) := by
          rw [show a * (α y y * α X v - α X y * α v y) =
                -c * α (solvableSemidirectBracket d a y v) y by linarith,
              show a * (α y y * α X u - α X y * α u y) =
                -c * α (solvableSemidirectBracket d a y u) y by linarith]
      _ = a * 0 := by ring
  have hFcyc : @IsCyclicFinslerLieAlgebra (EuclideanSpace ℝ (Fin (d + 1))) instR instA F := by
    have hα_posdef : α.IsPosDef :=
      ⟨⟨fun u v ↦ real_inner_comm v u⟩, fun u hu ↦ real_inner_self_pos.mpr hu⟩
    have hFcyc_decomp : @IsCyclicFinsler (EuclideanSpace ℝ (Fin (d + 1))) instR instA _ _
        (@topDecomp (EuclideanSpace ℝ (Fin (d + 1))) instR.toLieRing instA.toLieAlgebra)
        (alphaBetaNorm α X (fun r ↦ 1 + r)) := by
      rw [@isCyclicFinsler_alphaBetaNorm_iff_psi_eq_zero
        (EuclideanSpace ℝ (Fin (d + 1))) instR instA _ _ _
        (@topDecomp (EuclideanSpace ℝ (Fin (d + 1))) instR.toLieRing instA.toLieAlgebra)
        α hα_posdef hαcyc X Submodule.mem_top hXne
        (fun r ↦ 1 + r) (contDiff_const.add contDiff_id) hnonriem
        (fun u _ v _ ↦ by
          rw [topDecomp_projRight]
          exact hdoug u v)]
      intro u _ v _ y _
      exact hψ u v y
    rw [@isCyclicFinslerLieAlgebra_iff (EuclideanSpace ℝ (Fin (d + 1))) instR instA F]
    intro y hy0 x z
    simpa [topDecomp_projRight] using
      hFcyc_decomp y Submodule.mem_top hy0 x Submodule.mem_top z Submodule.mem_top
  have hnonab : ¬@IsLieAbelian (EuclideanSpace ℝ (Fin (d + 1))) instR.toBracket _ := by
    rintro ⟨htriv⟩
    have h0 := htriv (e (Fin.last d)) e₀
    have hcoord := congrArg
      (fun z : EuclideanSpace ℝ (Fin (d + 1)) ↦ z ⟨0, Nat.lt_succ_of_lt hd⟩) h0
    have hne : (⟨0, Nat.lt_succ_of_lt hd⟩ : Fin (d + 1)) ≠ Fin.last d := by
      intro h
      have hval := congrArg Fin.val h
      simp at hval
      omega
    change (solvableSemidirectBracket d a (e (Fin.last d)) e₀)
      ⟨0, Nat.lt_succ_of_lt hd⟩ = 0 at hcoord
    rw [solvableSemidirectBracket_apply_of_ne_last _ _ _ _ hne] at hcoord
    apply ha.ne'
    simpa [e, e₀, EuclideanSpace.basisFun_apply, hd.ne'] using hcoord
  exact ⟨hαcyc, hF, hnonriem, hdoug, hFcyc, hnonab⟩

end SolvableConstruction

end

end Papers.arxiv_2304_01034
