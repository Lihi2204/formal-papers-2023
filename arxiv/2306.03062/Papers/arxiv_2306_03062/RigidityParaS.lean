module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.TensorH

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension

/-!
# The Rigidity of a Para-`S`-Structure (Section 4)

Proposition 4.1 (`\eqref{4.10}`), Remark 4.1, Theorem 4.1 (`\label{T-4.1}`, rigidity of
para-`S`-structures among weak para-`S`-structures), Corollary 4.1 (Killing characteristic vector
fields and Riemannian totally geodesic foliation), and Corollary 4.2 (`p = 1` para-Sasakian
rigidity) from Vladimir Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062v1`).

## Main declarations

- `MetricWeakParaF.proposition_4_1`: Proposition 4.1 (`\eqref{4.10}`).
- `MetricWeakParaF.metric_f_cov_xi_of_isWeakParaS`, `MetricWeakParaF.f_cov_xi_of_isWeakParaS`,
  `MetricWeakParaF.cov_xi_eq_neg_f_of_isParaS`: Remark 4.1 (`main.tex:937-940`).
- `MetricWeakParaF.theorem_4_1`: Theorem 4.1: for `[NeZero p]`, a metric weak
  para-`f`-structure is a weak para-`S`-structure iff it is a classical para-`S`-structure
  (`Q = id`).
- `MetricWeakParaF.corollary_4_1`: Corollary 4.1 (direct proof of `h_i = 0`, Killing `ξ_i`, and
  Riemannian totally geodesic foliation `ker f`).
- `MetricWeakParaF.corollary_4_2`: Corollary 4.2 (`p = 1` weak para-Sasakian rigidity).

## Source correspondence

- `main.tex` (`arXiv:2306.03062v1`), Section 4:
  Proposition 4.1 (`\eqref{4.10}`), Remark 4.1, Theorem 4.1, Corollary 4.1, and
  Corollary 4.2.

## Formalization notes

- Proposition 4.1 (`\eqref{4.10}`) uses the repaired tensor `N^(5)` from Proposition 2.2.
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

/-! ### 1. Proposition 4.1 (`\eqref{4.10}`) and Remark 4.1 -/

/-- **Proposition 4.1 (`\eqref{4.10}`)**: Covariant derivative of `f` on a weak para-`S`-structure.
Because `IsWeakParaS` includes `IsWeakParaK` (`dΦ = 0` and `N^(1) = 0`), this formula holds for all
`p : ℕ`. -/
theorem proposition_4_1 (hWS : S.IsWeakParaS)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.metric x (S.covDerivF X Y x) (Z x) =
      S.metric x (S.Q x (X x)) (Z x) * S.barEta x (Y x) -
        S.metric x (S.Q x (X x)) (Y x) * S.barEta x (Z x) +
        (1 / 2 : ℝ) * S.N5 X Y Z x -
        ∑ j : Fin p, S.η j x (X x) *
          (S.barEta x (Y x) * S.η j x (Z x) - S.η j x (Y x) * S.barEta x (Z x)) := by
  obtain ⟨hK, hS⟩ := S.isWeakParaS_iff.mp hWS
  obtain ⟨hN, hdPhi⟩ := S.isWeakParaK_iff.mp hK
  have hS' := S.isWeakAlmostParaS_def.mp hS
  have hp := S.proposition_2_2 ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  rw [S.isClosedPhi_def.mp hdPhi hX (S.contMDiff_f_apply hY) (S.contMDiff_f_apply hZ) x,
    S.isClosedPhi_def.mp hdPhi hX hY hZ x,
    S.isNormal_def.mp hN hY hZ x, map_zero, zero_apply] at hp
  have hsum : (∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x))) =
      2 * S.metric x (S.f x (X x)) (S.f x (Y x)) * S.barEta x (Z x) -
        2 * S.metric x (S.f x (X x)) (S.f x (Z x)) * S.barEta x (Y x) := by
    rw [barEta_def, barEta_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.N2_eq_zero_of_isWeakAlmostParaS hS i hY hZ x,
      hS' i (S.contMDiff_f_apply hY) hX x, hS' i (S.contMDiff_f_apply hZ) hX x, Phi_def, Phi_def,
      S.metric.apply_comm x (S.f x (Y x)) (S.f x (X x)),
      S.metric.apply_comm x (S.f x (Z x)) (S.f x (X x))]
    ring
  rw [hsum, S.metric_f_f' x (X x) (Y x), S.metric_f_f' x (X x) (Z x),
    ← S.metric_Q_left x (X x) (Y x), ← S.metric_Q_left x (X x) (Z x)] at hp
  have halg : (-S.metric x (S.Q x (X x)) (Y x) + ∑ j : Fin p, S.η j x (X x) * S.η j x (Y x)) *
        S.barEta x (Z x) -
      (-S.metric x (S.Q x (X x)) (Z x) + ∑ j : Fin p, S.η j x (X x) * S.η j x (Z x)) *
        S.barEta x (Y x) =
      S.metric x (S.Q x (X x)) (Z x) * S.barEta x (Y x) -
        S.metric x (S.Q x (X x)) (Y x) * S.barEta x (Z x) -
        ∑ j : Fin p, S.η j x (X x) *
          (S.barEta x (Y x) * S.η j x (Z x) - S.η j x (Y x) * S.barEta x (Z x)) := by
    have hdist : (∑ j : Fin p, S.η j x (X x) * S.η j x (Y x)) * S.barEta x (Z x) -
        (∑ j : Fin p, S.η j x (X x) * S.η j x (Z x)) * S.barEta x (Y x) =
        -∑ j : Fin p, S.η j x (X x) *
          (S.barEta x (Y x) * S.η j x (Z x) - S.η j x (Y x) * S.barEta x (Z x)) := by
      rw [Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib, ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    linarith
  linarith

/-- Remark 4.1 (`main.tex:938`): setting `Y = ξ_i` in `\eqref{4.10}` gives
`g(f (∇_X ξ_i), Z) = -g(f² X, Z) - (1 / 2) N^(5)(X, ξ_i, Z)`. -/
theorem metric_f_cov_xi_of_isWeakParaS (hWS : S.IsWeakParaS) (i : Fin p)
    {X Z : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.metric x (S.f x (S.cov (S.ξ i) x (X x))) (Z x) =
      -S.metric x (S.f x (S.f x (X x))) (Z x) - (1 / 2 : ℝ) * S.N5 X (S.ξ i) Z x := by
  have hp := S.proposition_4_1 hWS hX (S.contMDiff_ξ i) hZ x
  rw [S.covDerivF_xi, map_neg, neg_apply, S.barEta_ξ, mul_one, S.metric_apply_ξ, S.η_Q] at hp
  have hsum : (∑ j : Fin p, S.η j x (X x) *
      (1 * S.η j x (Z x) - S.η j x (S.ξ i x) * S.barEta x (Z x))) =
      (∑ j : Fin p, S.η j x (X x) * S.η j x (Z x)) - S.η i x (X x) * S.barEta x (Z x) := by
    have hsub : ∀ j : Fin p, S.η j x (X x) *
        (1 * S.η j x (Z x) - S.η j x (S.ξ i x) * S.barEta x (Z x)) =
        S.η j x (X x) * S.η j x (Z x) -
          if j = i then S.η j x (X x) * S.barEta x (Z x) else 0 := fun j ↦ by
      rw [S.η_apply_ξ]
      split_ifs <;> ring
    simp_rw [hsub]
    simp [Finset.sum_sub_distrib]
  rw [hsum] at hp
  have hf2 : S.metric x (S.f x (S.f x (X x))) (Z x) =
      S.metric x (S.Q x (X x)) (Z x) - ∑ j : Fin p, S.η j x (X x) * S.η j x (Z x) := by
    rw [S.f_apply_f, map_sub, sub_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ by
      rw [map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply]
  linarith

/-- Remark 4.1 (`main.tex:938, 958`): since `N^(3)_i = 0` on a weak para-`S`-structure,
`N^(5)(X, ξ_i, Z) = 0` and hence `f (∇_u ξ_i) = -f² u` (`\eqref{4.14}`). -/
theorem f_cov_xi_of_isWeakParaS [T2Space M] (hWS : S.IsWeakParaS) (i : Fin p)
    (x : M) (u : TangentSpace I x) :
    S.f x (S.cov (S.ξ i) x u) = -S.f x (S.f x u) := by
  obtain ⟨hK, _⟩ := S.isWeakParaS_iff.mp hWS
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  refine sub_eq_zero.mp ((S.metric.nondegenerate x).1 _ fun w ↦ ?_)
  obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
  obtain ⟨Z, hZ, hZw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
  have hm := S.metric_f_cov_xi_of_isWeakParaS hWS i hX hZ x
  rw [S.N5_xi_mid, S.N3_eq_zero_of_isNormal hN i hZ x, map_zero, zero_apply, hXu, hZw] at hm
  change S.metric x (S.f x (S.cov (S.ξ i) x u) - (-S.f x (S.f x u))) w = 0
  rw [map_sub, sub_apply, map_neg, neg_apply]
  linarith

/-- Remark 4.1 (`main.tex:939`): on a classical para-`S`-structure (`Q = id`), `∇_u ξ_i = -f u`. -/
theorem cov_xi_eq_neg_f_of_isParaS [T2Space M] (hP : S.IsParaS) (i : Fin p)
    (x : M) (u : TangentSpace I x) :
    S.cov (S.ξ i) x u = -S.f x u := by
  obtain ⟨hWS, -⟩ := S.isParaS_iff.mp hP
  obtain ⟨hK, hS⟩ := S.isWeakParaS_iff.mp hWS
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  rw [S.cov_xi_eq_of_isWeakAlmostParaS hS i x u]
  have hh0 : S.hOpStar i x u = 0 := by
    refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
    change S.metric x (S.hOpStar i x u) w = 0
    obtain ⟨W, hW, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    rw [S.metric_hOpStar_left, ← hWw, ← S.hOp_eq_hOpTensor i ((hW x).mdifferentiableAt (by simp)),
      hOp_def, S.N3_eq_zero_of_isNormal hN i hW x, smul_zero, map_zero]
  rw [hh0, map_zero, map_zero, zero_sub]

/-! ### 2. Theorem 4.1, Corollary 4.1, and Corollary 4.2 -/

section Rigidity

variable [T2Space M]

omit [FiniteDimensional ℝ E] [T2Space M] in
/-- Eq. `\eqref{4.18}` (`main.tex:990`): on a weak almost para-`S`-manifold,
`g(N^(1)(X, Y), ξ_i) = 2 g(Q̃ X, f Y)` (equivalently `2 g(X, f Q̃ Y)` with opposite sign on `f`). -/
theorem metric_N1_xi_of_isWeakAlmostParaS (hS : S.IsWeakAlmostParaS) (i : Fin p)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.metric x (S.N1 X Y x) (S.ξ i x) =
      2 * S.metric x (X x) (S.f x (S.Qtilde x (Y x))) := by
  have hv := congrArg (S.η i x) (S.vertProj_N1_eq_of_isWeakAlmostParaS hS hX hY x)
  rw [vertProj_apply, barXi_def, map_sum, map_smul, map_sum] at hv
  have hLHS : (∑ j : Fin p, S.η i x (S.η j x (S.N1 X Y x) • S.ξ j x)) =
      S.η i x (S.N1 X Y x) := by
    simp [map_smul, S.η_apply_ξ]
  have hRHS : (∑ j : Fin p, S.η i x (S.ξ j x)) = 1 := by simp [S.η_apply_ξ]
  rw [hLHS, hRHS, smul_eq_mul, mul_one, ← S.metric_apply_ξ] at hv
  exact hv

/-- **Theorem 4.1**: For `p ≥ 1` (`[NeZero p]`), a metric weak para-`f`-structure
is a weak para-`S`-structure if and only if it is a classical para-`S`-structure (`Q = id`). -/
theorem theorem_4_1 [NeZero p] : S.IsWeakParaS ↔ S.IsParaS := by
  rw [S.isParaS_iff]
  refine ⟨fun hWS ↦ ⟨hWS, fun x u ↦ ?_⟩, fun h ↦ h.1⟩
  obtain ⟨hK, hS⟩ := S.isWeakParaS_iff.mp hWS
  obtain ⟨hN, _⟩ := S.isWeakParaK_iff.mp hK
  have hfQt : S.f x (S.Qtilde x u) = 0 := by
    refine (S.metric.nondegenerate x).2 _ fun w ↦ ?_
    change S.metric x w (S.f x (S.Qtilde x u)) = 0
    obtain ⟨X, hX, hXw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    obtain ⟨Y, hY, hYu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have h418 := S.metric_N1_xi_of_isWeakAlmostParaS hS (0 : Fin p) hX hY x
    rw [S.isNormal_def.mp hN hX hY x, map_zero, zero_apply, hXw, hYu] at h418
    linarith
  have hmem_ker : S.Qtilde x u ∈ S.kerDist x := (S.mem_kerDist_iff x _).mpr hfQt
  have hmem_img : S.Qtilde x u ∈ S.imgDist x := S.Qtilde_mem_imgDist x u
  have hzero : S.Qtilde x u = 0 :=
    Submodule.disjoint_def.mp (S.isCompl_imgDist_kerDist x).disjoint _ hmem_img hmem_ker
  rw [Qtilde_apply] at hzero
  exact sub_eq_zero.mp hzero

/-- **Corollary 4.1**: On a weak para-`S`-structure, `ξ_1, …, ξ_p` are Killing vector fields, `h_i`
vanishes, and `ker f` is integrable and defines a Riemannian totally geodesic foliation. -/
theorem corollary_4_1 (hWS : S.IsWeakParaS) :
    (∀ (i : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M,
      S.hOp i X x = 0) ∧
    (∀ i : Fin p, S.metric.IsKillingField S.cov (S.ξ i)) ∧
    IsInvolutiveDistribution I S.kerDist ∧
    S.IsTotallyGeodesicDist S.kerDist ∧
    S.IsRiemannianFoliation := by
  obtain ⟨hK, hS⟩ := S.isWeakParaS_iff.mp hWS
  have ht21 := S.theorem_2_1 hK
  have hh0 : ∀ (i : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M,
      S.hOp i X x = 0 := fun i ↦
    (S.hOp_eq_zero_iff_isKillingField_of_isWeakAlmostParaS hS i).mpr (ht21.1 i)
  exact ⟨hh0, ht21.1, ht21.2.2.1, ht21.2.2.2.1, ht21.2.2.2.2.1⟩

/-- **Corollary 4.2**: For `p = 1` (weak almost paracontact metric structures), a metric weak
para-`f`-structure `(S : MetricWeakParaF I M 1)` is a weak para-Sasakian structure (`S.IsWeakParaS`)
if and only if it is a para-Sasakian structure (`S.IsParaS`). -/
theorem corollary_4_2 {S₁ : MetricWeakParaF I M 1} : S₁.IsWeakParaS ↔ S₁.IsParaS :=
  S₁.theorem_4_1

end Rigidity

end MetricWeakParaF

end Papers.arxiv_2306_03062
