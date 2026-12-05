module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.CovDerivFormula

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The Tensor Field `h` on Weak Almost Para-`S` and Weak Para-`K` Manifolds (Section 3)

Properties of the operator fields `h_i = (1 / 2) N^(3)_i = (1 / 2) 𝓛_{ξ_i} f` and their `g`-adjoints
`h_i^*` on weak almost para-`S`-manifolds (Proposition 3.1, Remark 3.1) and the covariant derivative
formula for `f` on weak para-`K`-manifolds (Corollary 3.1) from Vladimir Rovenski, *Geometry of a
weak para-`f`-structure* (`arXiv:2306.03062v1`).

## Main declarations

- `MetricWeakParaF.hOp_eq_hOpTensor`, `MetricWeakParaF.hOp_eq_covDerivF`: agreement between `h_i`
  and the pointwise `(1, 1)`-tensor `hOpTensor` via `\eqref{4.2}`.
- `MetricWeakParaF.N3_f_add_f_N3_eq`: general Lie-derivative anticommutator formula relating
  `(𝓛_{ξ_i} f)(f X) + f((𝓛_{ξ_i} f) X)` to `(𝓛_{ξ_i} Q̃) X`, `N^(4)_{ij}`, and `[ξ_i, ξ_j]`.
- `MetricWeakParaF.hOp_xi_eq_zero_of_isWeakAlmostParaS`,
  `MetricWeakParaF.hOpTensor_xi_eq_zero_of_isWeakAlmostParaS`: eq. `\eqref{4.2b}` (`h_i ξ_j = 0`).
- `MetricWeakParaF.metric_cov_xi_xi_eq_zero_of_isWeakAlmostParaS`,
  `MetricWeakParaF.hOpTensor_mem_imgDist_of_isWeakAlmostParaS`,
  `MetricWeakParaF.hOpStar_xi_eq_zero_of_isWeakAlmostParaS`: eq. `\eqref{E-30-xi}` and Remark 3.1.
- `MetricWeakParaF.proposition_3_1`: Proposition 3.1 (eqs. `\eqref{E-31}`, `\eqref{E-30b}`, and
  sign-repaired `\eqref{E-31A}` with `+(1 / 2) 𝓛_{ξ_i} Q̃`).
- `MetricWeakParaF.corollary_3_1`: Corollary 3.1 (eq. `\eqref{3.1K}` and its `X = ξ_i`
  specialization on weak para-`K`-manifolds).

## Source correspondence

- `main.tex` (`arXiv:2306.03062v1`), Section 3:
  eqs. `\eqref{4.2}`, `\eqref{4.2b}`, Proposition 3.1 (`\eqref{E-31}`, `\eqref{E-30b}`, repaired
  `\eqref{E-31A}`), Remark 3.1, and Corollary 3.1 (`\eqref{3.1K}`).

## Formalization notes

- Proposition 3.1, eq. `\eqref{E-31}` requires the repaired tensor `N^(5)` from Proposition 2.2.
- Proposition 3.1, eq. `\eqref{E-31A}` (`main.tex:753`) has a sign flip in the preprint (`-1/2`
  printed instead of `+1/2` due to dropping the sign of `∇_{ξ_i} Q̃` at `main.tex:850`); proved here
  with the sharp `+1/2` sign and disproved with `-1/2` in `Counterexamples.lean`.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

namespace MetricWeakParaF

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-! ### 1. General Covariant and Anticommutator Identities for `h_i` and `N^(3)_i` -/

/-- Eq. `\eqref{4.2}` expressed in terms of `h_i`:
`h_i(X) = (1 / 2) ((∇_{ξ_i} f) X - ∇_{f X} ξ_i + f (∇_X ξ_i))`. -/
theorem hOp_eq_covDerivF (i : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    S.hOp i X x = (1 / 2 : ℝ) • (S.covDerivF (S.ξ i) X x -
      S.cov (S.ξ i) x (S.f x (X x)) + S.f x (S.cov (S.ξ i) x (X x))) := by
  rw [hOp_def, S.N3_eq_covDerivF_sub i hX]

/-- Agreement between `S.hOp i X x` and the pointwise linear map `S.hOpTensor i x (X x)` on any
differentiable vector field `X`. -/
theorem hOp_eq_hOpTensor (i : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    S.hOp i X x = S.hOpTensor i x (X x) := by
  rw [S.hOp_eq_covDerivF i hX, S.covDerivF_eq_tensor hX, hOpTensor_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem section_sum_apply' {α : Type*} (s : Finset α)
    (v : α → Π y : M, TangentSpace I y) (y : M) :
    (∑ j ∈ s, v j) y = ∑ j ∈ s, v j y :=
  Finset.sum_apply y s v

/-- General anticommutator identity for `N^(3)_i = 𝓛_{ξ_i} f`:
`(𝓛_{ξ_i} f)(f X) + f((𝓛_{ξ_i} f) X)` equals
`(𝓛_{ξ_i} Q̃) X - ∑ j, (N^(4)_{ij}(X) • ξ_j + η^j(X) • [ξ_i, ξ_j])`. -/
theorem N3_f_add_f_N3_eq (i : Fin p) {X : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) :
    S.N3 i (fun y ↦ S.f y (X y)) x + S.f x (S.N3 i X x) =
      lieDerivEnd I S.Qtilde (S.ξ i) X x -
        ∑ j : Fin p, (S.N4 i j X x • S.ξ j x +
          S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x) := by
  have htele : S.N3 i (fun y ↦ S.f y (X y)) x + S.f x (S.N3 i X x) =
      mlieBracket I (S.ξ i) (fun y ↦ S.f y (S.f y (X y))) x -
        S.f x (S.f x (mlieBracket I (S.ξ i) X x)) := by
    rw [N3_def, N3_def, map_sub]
    abel
  have hf2_eq : (fun y ↦ S.f y (S.f y (X y))) =
      (X + fun y ↦ S.Qtilde y (X y)) -
        (∑ j : Fin p, (fun y ↦ S.η j y (X y)) • S.ξ j : Π y : M, TangentSpace I y) := by
    ext y
    rw [Pi.sub_apply, Pi.add_apply, S.Qtilde_apply, section_sum_apply', S.f_apply_f]
    abel
  have hQtX : MDiffAt (T% fun y ↦ S.Qtilde y (X y)) x := S.mdifferentiableAt_Qtilde_apply hX
  have hSm : ∀ j : Fin p, MDiffAt (T% ((fun y ↦ S.η j y (X y)) • S.ξ j)) x := fun j ↦
    (S.mdifferentiableAt_η_apply j hX).smul_section (S.mdifferentiableAt_ξ j x)
  have hSum : ∀ s : Finset (Fin p),
      MDiffAt (T% (∑ j ∈ s, (fun y ↦ S.η j y (X y)) • S.ξ j :
        Π y : M, TangentSpace I y)) x := fun s ↦ by
    have hs := MDifferentiableAt.sum_section (s := s)
      (t := fun j y ↦ ((fun z ↦ S.η j z (X z)) • S.ξ j) y) (fun j _ ↦ hSm j)
    have heq_tot : (fun y : M ↦ (⟨y, (∑ j ∈ s, (fun z ↦ S.η j z (X z)) • S.ξ j :
        Π z : M, TangentSpace I z) y⟩ : TotalSpace E (TangentSpace I))) =
        fun y : M ↦ ⟨y, ∑ j ∈ s, ((fun z ↦ S.η j z (X z)) • S.ξ j) y⟩ := by
      funext y; congr 1; exact section_sum_apply' s _ y
    exact heq_tot.symm ▸ hs
  have hbr_sum : mlieBracket I
      (∑ j : Fin p, (fun y ↦ S.η j y (X y)) • S.ξ j : Π y : M, TangentSpace I y) (S.ξ i) x =
      ∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x := by
    induction (Finset.univ : Finset (Fin p)) using Finset.cons_induction with
    | empty => simp [mlieBracket_zero_left]
    | cons a s ha ih =>
      rw [Finset.sum_cons, Finset.sum_cons, mlieBracket_add_left (hSm a) (hSum s), ih]
  have hbr_f2 : mlieBracket I (S.ξ i) (fun y ↦ S.f y (S.f y (X y))) x =
      mlieBracket I (S.ξ i) X x + mlieBracket I (S.ξ i) (fun y ↦ S.Qtilde y (X y)) x +
        ∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x := by
    rw [mlieBracket_swap_apply (V := S.ξ i), hf2_eq, sub_eq_add_neg,
      mlieBracket_add_left (mdifferentiableAt_add_section hX hQtX)
        (mdifferentiableAt_neg_section (hSum Finset.univ)),
      mlieBracket_add_left hX hQtX, mlieBracket_neg_left, hbr_sum,
      mlieBracket_swap_apply (V := X), mlieBracket_swap_apply (V := fun y ↦ S.Qtilde y (X y))]
    abel
  have hbr_term : ∀ j : Fin p,
      mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x =
        -(mvfderiv I (fun y ↦ S.η j y (X y)) x (S.ξ i x) • S.ξ j x) -
          S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x := fun j ↦ by
    rw [mlieBracket_smul_left (S.mdifferentiableAt_η_apply j hX) (S.mdifferentiableAt_ξ j x),
      mlieBracket_swap_apply (V := S.ξ j) (W := S.ξ i), smul_neg]
    module
  rw [htele, hbr_f2, S.f_apply_f x (mlieBracket I (S.ξ i) X x),
    show S.Q x (mlieBracket I (S.ξ i) X x) =
      S.Qtilde x (mlieBracket I (S.ξ i) X x) + mlieBracket I (S.ξ i) X x by
      rw [S.Qtilde_apply]; abel,
    lieDerivEnd_def]
  have hcomb : (∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x) +
      (∑ j : Fin p, S.η j x (mlieBracket I (S.ξ i) X x) • S.ξ j x) =
      -∑ j : Fin p, (S.N4 i j X x • S.ξ j x +
        S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hbr_term j, N4_def, sub_smul]
    abel
  calc mlieBracket I (S.ξ i) X x + mlieBracket I (S.ξ i) (fun y ↦ S.Qtilde y (X y)) x +
        (∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x) -
        (S.Qtilde x (mlieBracket I (S.ξ i) X x) + mlieBracket I (S.ξ i) X x -
          ∑ j : Fin p, S.η j x (mlieBracket I (S.ξ i) X x) • S.ξ j x)
      = (mlieBracket I (S.ξ i) (fun y ↦ S.Qtilde y (X y)) x -
          S.Qtilde x (mlieBracket I (S.ξ i) X x)) +
        ((∑ j : Fin p, mlieBracket I ((fun y ↦ S.η j y (X y)) • S.ξ j) (S.ξ i) x) +
          ∑ j : Fin p, S.η j x (mlieBracket I (S.ξ i) X x) • S.ξ j x) := by abel
    _ = (mlieBracket I (S.ξ i) (fun y ↦ S.Qtilde y (X y)) x -
          S.Qtilde x (mlieBracket I (S.ξ i) X x)) -
        ∑ j : Fin p, (S.N4 i j X x • S.ξ j x +
          S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x) := by rw [hcomb]; abel

/-! ### 2. Weak Almost Para-`S`-Manifolds: Proposition 3.1 and Remark 3.1 -/

section WeakAlmostParaS

variable [T2Space M]

/-- Equivalence `h_i = 0 ↔ IsKillingField ξ_i` on a weak almost para-`S`-manifold
(`main.tex:726`). -/
theorem hOp_eq_zero_iff_isKillingField_of_isWeakAlmostParaS
    (hS : S.IsWeakAlmostParaS) (i : Fin p) :
    (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M, S.hOp i X x = 0) ↔
      S.metric.IsKillingField S.cov (S.ξ i) := by
  rw [← S.N3_eq_zero_iff_isKillingField_of_isWeakAlmostParaS hS i]
  refine ⟨fun h X hX x ↦ ?_, fun h X hX x ↦ by rw [hOp_def, h hX x, smul_zero]⟩
  have h0 := h hX x
  rw [hOp_def] at h0
  exact (smul_eq_zero.mp h0).resolve_left (by norm_num)

/-- Eq. `\eqref{4.2b}` (`main.tex:737`) for `hOpTensor`: `h_i(ξ_j) = 0`. -/
theorem hOpTensor_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) :
    S.hOpTensor i x (S.ξ j x) = 0 := by
  rw [hOpTensor_apply, ← S.covDerivF_eq_tensor (S.mdifferentiableAt_ξ j x), S.covDerivF_xi,
    S.cov_xi_eq_zero_of_isWeakAlmostParaS hS i j x,
    S.cov_xi_eq_zero_of_isWeakAlmostParaS hS j i x, S.f_ξ]
  simp

/-- Eq. `\eqref{4.2b}` (`main.tex:737`) for `hOp`: `h_i(ξ_j) = 0`. -/
theorem hOp_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) :
    S.hOp i (S.ξ j) x = 0 := by
  rw [S.hOp_eq_hOpTensor i (S.mdifferentiableAt_ξ j x),
    S.hOpTensor_xi_eq_zero_of_isWeakAlmostParaS hS i j x]

/-- Eq. `\eqref{E-30-xi}` (`main.tex:810`): `g(∇_u ξ_i, ξ_k) = 0` for all `u ∈ T_x M` and `i, k`. -/
theorem metric_cov_xi_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i k : Fin p) (x : M) (u : TangentSpace I x) :
    S.metric x (S.cov (S.ξ i) x u) (S.ξ k x) = 0 := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  have h := S.two_mul_dEta_eq_cov i ((hX x).mdifferentiableAt (by simp))
    (S.mdifferentiableAt_ξ k x)
  rw [S.isWeakAlmostParaS_def.mp hS i hX (S.contMDiff_ξ k) x, S.Phi_ξ_right,
    S.cov_xi_eq_zero_of_isWeakAlmostParaS hS k i x, map_zero, zero_apply, hXu] at h
  linarith

/-- Eq. `\eqref{3.1A3}` (`main.tex:814`): `g((∇_{ξ_i} f) Y, ξ_j) = 0`. -/
theorem metric_covDerivF_xi_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) {Y : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.metric x (S.covDerivF (S.ξ i) Y x) (S.ξ j x) = 0 := by
  have h := S.corollary_2_1_covDerivF_xi hS i hY (S.contMDiff_ξ j) x
  rw [S.N5_xi_left_xi_right] at h
  linarith

/-- Eq. `\eqref{4.5}` & Remark 3.1 (`main.tex:819, 871`): `g(h_i u, ξ_j) = 0`. -/
theorem metric_hOpTensor_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) (u : TangentSpace I x) :
    S.metric x (S.hOpTensor i x u) (S.ξ j x) = 0 := by
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  rw [← hXu, ← S.hOp_eq_hOpTensor i ((hX x).mdifferentiableAt (by simp)),
    S.hOp_eq_covDerivF i ((hX x).mdifferentiableAt (by simp)),
    map_smul, smul_apply, map_add, add_apply, map_sub, sub_apply,
    S.metric_covDerivF_xi_xi_eq_zero_of_isWeakAlmostParaS hS i j hX x,
    S.metric_cov_xi_xi_eq_zero_of_isWeakAlmostParaS hS i j x (S.f x (X x)),
    S.metric_apply_ξ, S.η_f]
  simp

/-- Remark 3.1 (`main.tex:874`): `h_i(u) ∈ f(TM)` for all `u ∈ T_x M`; in particular, `f(TM)` is
invariant under `h_i`. -/
theorem hOpTensor_mem_imgDist_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i : Fin p) (x : M) (u : TangentSpace I x) :
    S.hOpTensor i x u ∈ S.imgDist x := by
  rw [S.mem_imgDist_iff]
  intro j
  rw [← S.metric_apply_ξ]
  exact S.metric_hOpTensor_xi_eq_zero_of_isWeakAlmostParaS hS i j x u

/-- Remark 3.1 (`main.tex:875`): `h_i^*(ξ_j) = 0` for all `i, j`. -/
theorem hOpStar_xi_eq_zero_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i j : Fin p) (x : M) :
    S.hOpStar i x (S.ξ j x) = 0 := by
  refine (S.metric.nondegenerate x).2 _ fun u ↦ ?_
  change S.metric x u (S.hOpStar i x (S.ξ j x)) = 0
  rw [S.metric_hOpStar_right]
  exact S.metric_hOpTensor_xi_eq_zero_of_isWeakAlmostParaS hS i j x u

/-- Proposition 3.1, part (i) (`\eqref{E-31}`):
`g((h_i - h_i^*) X, Y) = (1 / 2) N^(5)(ξ_i, X, Y)`. -/
theorem metric_hOp_sub_hOpStar_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i : Fin p) {X Y : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.metric x (S.hOp i X x - S.hOpStar i x (X x)) (Y x) =
      (1 / 2 : ℝ) * S.N5 (S.ξ i) X Y x := by
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have h1 : 2 * S.metric x (S.hOp i X x) (Y x) =
      (1 / 2 : ℝ) * S.N5 (S.ξ i) X Y x -
        S.metric x (S.cov (S.ξ i) x (S.f x (X x))) (Y x) -
        S.metric x (S.cov (S.ξ i) x (X x)) (S.f x (Y x)) := by
    rw [S.hOp_eq_covDerivF i hXat, map_smul, smul_apply, smul_eq_mul,
      map_add, add_apply, map_sub, sub_apply, S.metric_f_left]
    have hcov := S.corollary_2_1_covDerivF_xi hS i hX hY x
    linarith
  have h2 : 2 * S.metric x (S.hOpStar i x (X x)) (Y x) =
      -(1 / 2 : ℝ) * S.N5 (S.ξ i) X Y x -
        S.metric x (S.cov (S.ξ i) x (S.f x (Y x))) (X x) -
        S.metric x (S.cov (S.ξ i) x (Y x)) (S.f x (X x)) := by
    rw [S.metric_hOpStar_left, S.metric.apply_comm, ← S.hOp_eq_hOpTensor i hYat,
      S.hOp_eq_covDerivF i hYat, map_smul, smul_apply, smul_eq_mul,
      map_add, add_apply, map_sub, sub_apply, S.metric_f_left]
    have hcov := S.corollary_2_1_covDerivF_xi hS i hY hX x
    rw [S.N5_skew] at hcov
    linarith
  have hN2 := S.N2_eq_zero_of_isWeakAlmostParaS hS i hX hY x
  rw [S.N2_eq_two_dEta,
    S.two_mul_dEta_eq_cov i (S.mdifferentiableAt_f_apply hXat) hYat,
    S.two_mul_dEta_eq_cov i (S.mdifferentiableAt_f_apply hYat) hXat] at hN2
  rw [map_sub, sub_apply]
  linarith

/-- Proposition 3.1, part (ii) (`\eqref{E-30b}`): `∇_u ξ_i = Q⁻¹ (f (h_i^* u)) - f u`. -/
theorem cov_xi_eq_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i : Fin p) (x : M) (u : TangentSpace I x) :
    S.cov (S.ξ i) x u = S.Qinv x (S.f x (S.hOpStar i x u)) - S.f x u := by
  have : NeZero p := ⟨(Fin.pos i).ne'⟩
  apply S.Q_injective x
  rw [map_sub, S.Q_Qinv]
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨W, hW, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  let Z : Π y : M, TangentSpace I y := fun y ↦ S.f y (W y)
  have hZ : CMDiff ∞ (T% Z) := S.contMDiff_f_apply hW
  have hZat : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hZx : Z x = S.f x w := by dsimp [Z]; rw [hWw]
  have hcor := S.corollary_2_1_covDerivF hS hX (S.contMDiff_ξ i) hZ x
  have hLHS : 2 * S.metric x (S.covDerivF X (S.ξ i) x) (Z x) =
      2 * S.metric x (S.Q x (S.cov (S.ξ i) x u)) w := by
    rw [S.covDerivF_xi, hXu, hZx, map_neg, neg_apply, S.metric_f_f']
    have hsum : (∑ k : Fin p, S.η k x (S.cov (S.ξ i) x u) * S.η k x w) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [← S.metric_apply_ξ, S.metric_cov_xi_xi_eq_zero_of_isWeakAlmostParaS hS i k x u,
          zero_mul]
    rw [hsum, add_zero, ← S.metric_Q_left]
    ring
  have hN3_eq : S.N3 i Z x = (2 : ℝ) • S.hOpTensor i x (S.f x w) := by
    have hh := S.hOp_eq_hOpTensor i hZat
    rw [hOp_def, hZx] at hh
    calc S.N3 i Z x = (2 : ℝ) • ((1 / 2 : ℝ) • S.N3 i Z x) := by rw [smul_smul]; norm_num
      _ = (2 : ℝ) • S.hOpTensor i x (S.f x w) := by rw [hh]
  have hT1 : -S.metric x (S.N1 (S.ξ i) Z x) (S.f x (X x)) =
      -2 * S.metric x (S.hOpTensor i x (S.f x w)) (S.Q x u) := by
    rw [N1_def, S.nijenhuis_xi_left_eq_neg_f_N3, hXu, map_sub, sub_apply, map_neg, neg_apply,
      map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : (∑ k : Fin p, S.metric x ((2 * S.dEta k (S.ξ i) Z x) • S.ξ k x) (S.f x u)) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_f, mul_zero]
    rw [hsum0, sub_zero, neg_neg, S.metric_f_f']
    have hsum1 : (∑ k : Fin p, S.η k x (S.N3 i Z x) * S.η k x u) = 0 :=
      Finset.sum_eq_zero fun k _ ↦ by
        rw [hN3_eq, map_smul, smul_eq_mul,
          (S.mem_imgDist_iff x _).mp
            (S.hOpTensor_mem_imgDist_of_isWeakAlmostParaS hS i x (S.f x w)) k,
          mul_zero, zero_mul]
    rw [hsum1, add_zero, hN3_eq, map_smul, smul_apply, smul_eq_mul]
    ring
  have hT3 : 2 * S.metric x (S.f x (X x)) (S.f x (Z x)) * S.barEta x (S.ξ i x) =
      2 * S.metric x (S.Q x (S.f x u)) w := by
    rw [hXu, hZx, S.barEta_ξ, mul_one, S.metric_f_left x u, S.f_apply_f_apply_f,
      ← S.Q_f_comm x w, ← S.metric_Q_left, S.metric_f_right, S.Q_f_comm x u]
    ring
  have hT4 : S.N5 X (S.ξ i) Z x =
      2 * S.metric x (S.hOpTensor i x (S.f x w)) (S.Q x u) +
        2 * S.metric x (S.f x (S.hOpStar i x u)) w := by
    rw [S.N5_xi_mid, hXu, hN3_eq, S.Qtilde_apply, map_smul, smul_apply, smul_eq_mul, map_sub]
    have hadj : S.metric x (S.hOpTensor i x (S.f x w)) u =
        -S.metric x (S.f x (S.hOpStar i x u)) w := by
      rw [← S.metric_hOpStar_right, S.metric_f_left, S.metric.apply_comm]
    rw [hadj]
    ring
  rw [hLHS, hT1, S.f_ξ, map_zero, hT3, hT4] at hcor
  change S.metric x (S.Q x (S.cov (S.ξ i) x u) -
    (S.f x (S.hOpStar i x u) - S.Q x (S.f x u))) w = 0
  rw [map_sub, sub_apply, map_sub, sub_apply]
  linarith

/-- Proposition 3.1, part (iii) (sign-repaired `\eqref{E-31A}`):
`h_i(f X) + f(h_i X) = +(1 / 2) • (𝓛_{ξ_i} Q̃) X`. -/
theorem hOp_f_add_f_hOp_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS)
    (i : Fin p) {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    S.hOp i (fun y ↦ S.f y (X y)) x + S.f x (S.hOp i X x) =
      (1 / 2 : ℝ) • lieDerivEnd I S.Qtilde (S.ξ i) X x := by
  rw [hOp_def, hOp_def, map_smul, ← smul_add,
    S.N3_f_add_f_N3_eq i ((hX x).mdifferentiableAt (by simp))]
  have hsum : (∑ j : Fin p, (S.N4 i j X x • S.ξ j x +
      S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [S.N4_eq_zero_of_isWeakAlmostParaS hS i j hX x,
        S.mlieBracket_xi_eq_zero_of_isWeakAlmostParaS hS i j x, zero_smul, smul_zero, add_zero]
  rw [hsum, sub_zero]

/-- **Proposition 3.1**: Full bundle of identities for `h_i` and `h_i^*` on a weak almost
para-`S`-manifold (`\eqref{E-31}`, `\eqref{E-30b}`, and repaired `\eqref{E-31A}`). -/
theorem proposition_3_1 (hS : S.IsWeakAlmostParaS) (i : Fin p) :
    (∀ ⦃X Y : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.metric x (S.hOp i X x - S.hOpStar i x (X x)) (Y x) =
        (1 / 2 : ℝ) * S.N5 (S.ξ i) X Y x) ∧
    (∀ (x : M) (u : TangentSpace I x),
      S.cov (S.ξ i) x u = S.Qinv x (S.f x (S.hOpStar i x u)) - S.f x u) ∧
    (∀ ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M,
      S.hOp i (fun y ↦ S.f y (X y)) x + S.f x (S.hOp i X x) =
        (1 / 2 : ℝ) • lieDerivEnd I S.Qtilde (S.ξ i) X x) :=
  ⟨fun _ _ hX hY x ↦ S.metric_hOp_sub_hOpStar_of_isWeakAlmostParaS hS i hX hY x,
   fun x u ↦ S.cov_xi_eq_of_isWeakAlmostParaS hS i x u,
   fun _ hX x ↦ S.hOp_f_add_f_hOp_of_isWeakAlmostParaS hS i hX x⟩

end WeakAlmostParaS

/-! ### 3. Corollary 3.1 (`\eqref{3.1K}`): Weak Para-`K`-Manifolds -/

section WeakParaK

/-- Eq. `\eqref{3.1K}` (`main.tex:888-891`): covariant derivative formula for `f` on any weak
para-`K`-manifold. -/
theorem covDerivF_of_isWeakParaK (hK : S.IsWeakParaK)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF X Y x) (Z x) =
      (∑ i : Fin p, (2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
        2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x) +
        S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x) *
          S.η i x (X x))) + S.N5 X Y Z x := by
  obtain ⟨hN, hdPhi⟩ := S.isWeakParaK_iff.mp hK
  rw [S.proposition_2_2 ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)),
    S.isClosedPhi_def.mp hdPhi hX (S.contMDiff_f_apply hY) (S.contMDiff_f_apply hZ) x,
    S.isClosedPhi_def.mp hdPhi hX hY hZ x,
    S.isNormal_def.mp hN hY hZ x, map_zero, zero_apply]
  have hsum : (∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x))) =
      ∑ i : Fin p, (2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
        2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x) +
        S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x) *
          S.η i x (X x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.N2_eq_of_isNormal hN i hY hZ x]
    ring
  rw [hsum]
  ring

/-- On a weak para-`K`-manifold, `𝓛_{ξ_i} Q̃ = 0`. -/
theorem lieDerivEnd_Qtilde_eq_zero_of_isWeakParaK [T2Space M] (hK : S.IsWeakParaK)
    (i : Fin p) {X : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (x : M) :
    lieDerivEnd I S.Qtilde (S.ξ i) X x = 0 := by
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  have h := S.N3_f_add_f_N3_eq i ((hX x).mdifferentiableAt (by simp))
  rw [S.N3_eq_zero_of_isNormal hN i (S.contMDiff_f_apply hX) x,
    S.N3_eq_zero_of_isNormal hN i hX x, map_zero, add_zero] at h
  have hsum : (∑ j : Fin p, (S.N4 i j X x • S.ξ j x +
      S.η j x (X x) • mlieBracket I (S.ξ i) (S.ξ j) x)) = 0 :=
    Finset.sum_eq_zero fun j _ ↦ by
      rw [S.N4_eq_zero_of_isNormal hN i j hX x,
        S.mlieBracket_xi_eq_zero_of_isWeakParaK hK i j x, zero_smul, smul_zero, add_zero]
  rw [hsum, sub_zero] at h
  exact h.symm

/-- On a weak para-`K`-manifold, `N^(5)(ξ_i, Y, Z) = 0`. -/
theorem N5_xi_left_eq_zero_of_isWeakParaK [T2Space M] (hK : S.IsWeakParaK)
    (i : Fin p) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.N5 (S.ξ i) Y Z x = 0 := by
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  rw [S.N5_xi_left_eq_metric_lieDerivEnd_Qtilde i (S.isKillingField_ξ_of_isWeakParaK hK i)
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
    (S.N3_eq_zero_of_isNormal hN i hY x) (S.N3_eq_zero_of_isNormal hN i hZ x),
    S.lieDerivEnd_Qtilde_eq_zero_of_isWeakParaK hK i hZ x, map_zero]

/-- Corollary 3.1, second assertion (`main.tex:895`): on a weak para-`K`-manifold,
`2 g((∇_{ξ_i} f) Y, Z) = η^i([Q̃ Y, f Z])`. -/
theorem covDerivF_xi_of_isWeakParaK [T2Space M] (hK : S.IsWeakParaK)
    (i : Fin p) {Y Z : Π y : M, TangentSpace I y}
    (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF (S.ξ i) Y x) (Z x) =
      S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x) := by
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  rw [S.covDerivF_of_isWeakParaK hK (S.contMDiff_ξ i) hY hZ x,
    S.N5_xi_left_eq_zero_of_isWeakParaK hK i hY hZ x, add_zero]
  have hdswap : ∀ (k : Fin p) {W : Π y : M, TangentSpace I y}, CMDiff ∞ (T% W) →
      S.dEta k (fun y ↦ S.f y (W y)) (S.ξ i) x = 0 := fun k {W} hW ↦ by
    have hsw : S.dEta k (fun y ↦ S.f y (W y)) (S.ξ i) x =
        -S.dEta k (S.ξ i) (fun y ↦ S.f y (W y)) x := by
      rw [dEta_def, dEta_def, mlieBracket_swap_apply (V := fun y ↦ S.f y (W y)), map_neg]; ring
    rw [hsw, S.dEta_xi_eq_zero_of_isNormal hN i k (S.contMDiff_f_apply hW) x, neg_zero]
  have hterm : ∀ k : Fin p,
      2 * S.dEta k (fun y ↦ S.f y (Y y)) (S.ξ i) x * S.η k x (Z x) -
        2 * S.dEta k (fun y ↦ S.f y (Z y)) (S.ξ i) x * S.η k x (Y x) +
        S.η k x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x) *
          S.η k x (S.ξ i x) =
        if k = i then
          S.η k x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x)
        else 0 := fun k ↦ by
    rw [hdswap k hY, hdswap k hZ, S.η_apply_ξ]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-- **Corollary 3.1 (`\eqref{3.1K}`)**: Covariant derivative formula for `f` and its `X = ξ_i`
specialization on a weak para-`K`-manifold. -/
theorem corollary_3_1 [T2Space M] (hK : S.IsWeakParaK) :
    (∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      2 * S.metric x (S.covDerivF X Y x) (Z x) =
        (∑ i : Fin p, (2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
          2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x) +
          S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x) *
            S.η i x (X x))) + S.N5 X Y Z x) ∧
    (∀ (i : Fin p) ⦃Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      2 * S.metric x (S.covDerivF (S.ξ i) Y x) (Z x) =
        S.η i x (mlieBracket I (fun y ↦ S.Qtilde y (Y y)) (fun y ↦ S.f y (Z y)) x)) :=
  ⟨fun _ _ _ hX hY hZ x ↦ S.covDerivF_of_isWeakParaK hK hX hY hZ x,
   fun i _ _ hY hZ x ↦ S.covDerivF_xi_of_isWeakParaK hK i hY hZ x⟩

end WeakParaK

end MetricWeakParaF

end Papers.arxiv_2306_03062
