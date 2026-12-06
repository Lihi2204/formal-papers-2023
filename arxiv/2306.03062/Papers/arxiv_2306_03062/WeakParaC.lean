module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.RigidityParaS

import TauCeti.Geometry.Manifold.VectorBundle.CovariantDerivative.LeviCivita.VectorSpace
import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# The Characteristic of a Weak Para-`C`-Structure (Section 5)

Proposition 5.1 (eqs. `\eqref{6.1}`, `\eqref{6.1b}`, `\eqref{6.1c}`, and `main.tex:1062`),
Theorem 5.1 (`\label{thm6.2D}`, repaired by including `\eqref{E-cond1}` for `p ≥ 2`), Corollary 5.1
(normal parallel-`f` characterization), Corollary 5.2 (`p = 1` unconditional weak
para-cosymplectic characterization), and Example 5.1 (product family on `ℝ² × ℝ^p` with `Q ≠ id`)
from Vladimir Rovenski, *Geometry of a weak para-`f`-structure* (`arXiv:2306.03062v1`).

## Main declarations

- `MetricWeakParaF.covDerivF_of_isWeakAlmostParaC`: eq. `\eqref{6.1a}`.
- `MetricWeakParaF.proposition_5_1`: Proposition 5.1 (`\eqref{6.1}`, `\eqref{6.1b}`,
  `\eqref{6.1c}`, and `g(∇_X ξ_i, Q Z) = -(1 / 2) N^(5)(X, ξ_i, f Z)`).
- `MetricWeakParaF.cov_xi_all_eq_zero_of_isWeakParaC`: `∇_u ξ_i = 0` on every weak
  para-`C`-manifold (`main.tex:1042`).
- `MetricWeakParaF.theorem_5_1_repaired`: Theorem 5.1 (`\label{thm6.2D}`, repaired by adding
  `\eqref{E-cond1}`, `∇_{f X} ξ_i = f ∇_X ξ_i`).
- `MetricWeakParaF.corollary_5_1`: Corollary 5.1 (a normal metric weak para-`f`-structure with
  `∇f = 0` is a weak para-`C`-structure with `N^(5) = 0`).
- `MetricWeakParaF.corollary_5_2`: Corollary 5.2 (for `p = 1`, any metric weak almost paracontact
  structure with `∇f = 0` is unconditionally a weak para-cosymplectic structure with `N^(5) = 0`).
- `example5_1`, `isParallelF_example5_1`, `isWeakParaC_example5_1`,
  `example5_1_nonclassical_witness`: Example 5.1 (`main.tex:1152-1168`) on `ℝ² × ℝ^p` providing
  concrete non-degenerate `Q ≠ id` instances of `IsParallelF`, `IsWeakParaC`, `IsWeakAlmostParaC`,
  `IsWeakParaK`, `IsNormal`, `IsClosedPhi`, `IsClosedEta`, `IsTotallyGeodesicDist`, and
  `IsRiemannianFoliation`.

## Source correspondence

- `main.tex` (`arXiv:2306.03062v1`), Section 5:
  Proposition 5.1 (`\eqref{6.1}`–`\eqref{6.1c}`), Theorem 5.1, Corollary 5.1,
  Example 5.1, and Corollary 5.2.

## Formalization notes

- Proposition 5.1 uses the repaired tensor `N^(5)` from Proposition 2.2.
- Theorem 5.1 (`\label{thm6.2D}`, `main.tex:1102-1104`) relies at `main.tex:1110` on
  `\eqref{4.NNxi}` without the outer `f`, so for `p ≥ 2` the condition `\eqref{E-cond1}`
  (`∇_{f X} ξ_i = f ∇_X ξ_i`)
  does not follow from `∇f = 0` and `[ξ_i, ξ_j]^⊥ = 0` alone (disproved for `p = 2` on flat `ℝ⁴` in
  `Counterexamples.lean`). Adding `\eqref{E-cond1}` repairs Theorem 5.1 for all `p`, while
  Corollary 5.1 and Corollary 5.2 (`p = 1`) hold unconditionally as stated.
-/

public section

open Bundle CovariantDerivative FiberBundle Manifold TauCeti TauCeti.Manifold VectorField
open scoped ContDiff Manifold Topology

noncomputable section

namespace Papers.arxiv_2306_03062

namespace MetricWeakParaF

section GeneralWeakParaC

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {p : ℕ} (S : MetricWeakParaF I M p)

/-! ### 1. Proposition 5.1 (`\eqref{6.1}`–`\eqref{6.1c}`) -/

/-- Eq. `\eqref{6.1a}` (`main.tex:1071`): on a weak almost para-`C`-structure,
`2 g((∇_X f) Y, Z) = -g([f, f](Y, Z), f X) + N^(5)(X, Y, Z)`. -/
theorem covDerivF_of_isWeakAlmostParaC (hAC : S.IsWeakAlmostParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF X Y x) (Z x) =
      -S.metric x (S.nijenhuis Y Z x) (S.f x (X x)) + S.N5 X Y Z x := by
  obtain ⟨hdPhi, hdEta⟩ := S.isWeakAlmostParaC_iff.mp hAC
  rw [S.proposition_2_2 ((hX x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp)),
    S.isClosedPhi_def.mp hdPhi hX (S.contMDiff_f_apply hY) (S.contMDiff_f_apply hZ) x,
    S.isClosedPhi_def.mp hdPhi hX hY hZ x,
    S.N1_eq_nijenhuis_of_isWeakAlmostParaC hAC hY hZ x]
  have hsum : (∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x))) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      rw [S.N2_eq_zero_of_isWeakAlmostParaC hAC i hY hZ x,
        S.isClosedEta_def.mp hdEta i (S.contMDiff_f_apply hY) hX x,
        S.isClosedEta_def.mp hdEta i (S.contMDiff_f_apply hZ) hX x]
      ring
  rw [hsum]
  ring

/-- Proposition 5.1, eq. `\eqref{6.1}`: on a weak para-`C`-structure,
`2 g((∇_X f) Y, Z) = N^(5)(X, Y, Z)`. -/
theorem covDerivF_eq_N5_of_isWeakParaC (hWC : S.IsWeakParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF X Y x) (Z x) = S.N5 X Y Z x := by
  obtain ⟨hN, hAC⟩ := S.isWeakParaC_iff.mp hWC
  have hnij : S.nijenhuis Y Z x = 0 := by
    rw [← S.N1_eq_nijenhuis_of_isWeakAlmostParaC hAC hY hZ x]
    exact S.isNormal_def.mp hN hY hZ x
  rw [S.covDerivF_of_isWeakAlmostParaC hAC hX hY hZ x, hnij, map_zero, zero_apply]
  ring

/-- Proposition 5.1, eq. `\eqref{6.1b}`: cyclic vanishing
`N^(5)(X, Y, Z) + N^(5)(Y, Z, X) + N^(5)(Z, X, Y) = 0` on a weak para-`C`-structure. -/
theorem N5_cyclic_sum_eq_zero_of_isWeakParaC (hWC : S.IsWeakParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.N5 X Y Z x + S.N5 Y Z X x + S.N5 Z X Y x = 0 := by
  obtain ⟨_, hAC⟩ := S.isWeakParaC_iff.mp hWC
  obtain ⟨hdPhi, _⟩ := S.isWeakAlmostParaC_iff.mp hAC
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hZat : MDiffAt (T% Z) x := (hZ x).mdifferentiableAt (by simp)
  have hd := S.three_dPhi_eq_covDerivF hXat hYat hZat
  rw [S.isClosedPhi_def.mp hdPhi hX hY hZ x, mul_zero] at hd
  have h1 := S.covDerivF_eq_N5_of_isWeakParaC hWC hX hZ hY x
  have h2 := S.covDerivF_eq_N5_of_isWeakParaC hWC hY hX hZ x
  have h3 := S.covDerivF_eq_N5_of_isWeakParaC hWC hZ hY hX x
  rw [S.N5_skew] at h1
  rw [S.N5_skew] at h2
  rw [S.N5_skew] at h3
  linarith

private lemma N5_f_alt_sum_eq_zero_of_isWeakParaC (hWC : S.IsWeakParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.N5 (fun y ↦ S.f y (X y)) Y Z x + S.N5 (fun y ↦ S.f y (Y y)) Z X x -
      S.N5 (fun y ↦ S.f y (Z y)) X Y x = 0 := by
  obtain ⟨hN, hAC⟩ := S.isWeakParaC_iff.mp hWC
  have hXat : MDiffAt (T% X) x := (hX x).mdifferentiableAt (by simp)
  have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hfX := S.contMDiff_f_apply hX
  have hfY := S.contMDiff_f_apply hY
  have hfZ := S.contMDiff_f_apply hZ
  have hnij0 : 2 * S.metric x (S.nijenhuis X Y x) (Z x) = 0 := by
    rw [← S.N1_eq_nijenhuis_of_isWeakAlmostParaC hAC hX hY x,
      S.isNormal_def.mp hN hX hY x, map_zero, zero_apply, mul_zero]
  rw [S.nijenhuis_eq_covDerivF hXat hYat, map_sub, sub_apply, map_sub, sub_apply,
    map_sub, sub_apply, S.metric_f_left, S.metric_f_left] at hnij0
  have h1 := S.covDerivF_eq_N5_of_isWeakParaC hWC hY hX hfZ x
  have h2 := S.covDerivF_eq_N5_of_isWeakParaC hWC hfY hX hZ x
  have h3 := S.covDerivF_eq_N5_of_isWeakParaC hWC hX hY hfZ x
  have h4 := S.covDerivF_eq_N5_of_isWeakParaC hWC hfX hY hZ x
  rw [S.N5_skew] at h2
  have hcyc := S.N5_cyclic_sum_eq_zero_of_isWeakParaC hWC hX hY hfZ x
  rw [S.N5_skew (X := Y) (Y := X) (Z := fun y ↦ S.f y (Z y))] at hcyc
  linarith

/-- On any weak para-`C`-structure, `N^(5)(f X, Y, Z) = 0`. -/
theorem N5_f_left_eq_zero_of_isWeakParaC (hWC : S.IsWeakParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.N5 (fun y ↦ S.f y (X y)) Y Z x = 0 := by
  have h1 := S.N5_f_alt_sum_eq_zero_of_isWeakParaC hWC hX hY hZ x
  have h2 := S.N5_f_alt_sum_eq_zero_of_isWeakParaC hWC hZ hX hY x
  linarith

/-- Proposition 5.1, eq. `\eqref{6.1c}`:
`N^(5)(f X, Y, Z) + N^(5)(f Y, Z, X) + N^(5)(f Z, X, Y) = 0` on a weak para-`C`-structure. -/
theorem N5_f_cyclic_sum_eq_zero_of_isWeakParaC (hWC : S.IsWeakParaC)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.N5 (fun y ↦ S.f y (X y)) Y Z x + S.N5 (fun y ↦ S.f y (Y y)) Z X x +
      S.N5 (fun y ↦ S.f y (Z y)) X Y x = 0 := by
  rw [S.N5_f_left_eq_zero_of_isWeakParaC hWC hX hY hZ x,
    S.N5_f_left_eq_zero_of_isWeakParaC hWC hY hZ hX x,
    S.N5_f_left_eq_zero_of_isWeakParaC hWC hZ hX hY x]
  ring

/-- On any weak para-`C`-manifold (`[T2Space M]`), `∇_u ξ_i = 0` for all `i`, `x`, `u`
(`main.tex:1042`). -/
theorem cov_xi_all_eq_zero_of_isWeakParaC [T2Space M] (hWC : S.IsWeakParaC)
    (i : Fin p) (x : M) (u : TangentSpace I x) :
    S.cov (S.ξ i) x u = 0 := by
  obtain ⟨hN, hAC⟩ := S.isWeakParaC_iff.mp hWC
  obtain ⟨_, hdEta⟩ := S.isWeakAlmostParaC_iff.mp hAC
  have hmem_img : S.cov (S.ξ i) x u ∈ S.imgDist x := by
    rw [S.mem_imgDist_iff]
    intro k
    rw [← S.metric_apply_ξ]
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have h := S.two_mul_dEta_eq_cov i ((hX x).mdifferentiableAt (by simp))
      (S.mdifferentiableAt_ξ k x)
    rw [S.isClosedEta_def.mp hdEta i hX (S.contMDiff_ξ k) x,
      S.cov_xi_eq_zero_of_isWeakAlmostParaC hAC k i x, map_zero, zero_apply, hXu] at h
    linarith
  have hmem_ker : S.cov (S.ξ i) x u ∈ S.kerDist x := by
    rw [S.mem_kerDist_iff]
    refine (S.metric.nondegenerate x).1 _ fun w ↦ ?_
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    obtain ⟨W, hW, hWw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
    have h61 := S.covDerivF_eq_N5_of_isWeakParaC hWC hX (S.contMDiff_ξ i) hW x
    rw [S.covDerivF_xi, map_neg, neg_apply, S.N5_xi_mid, S.N3_eq_zero_of_isNormal hN i hW x,
      map_zero, zero_apply, hXu, hWw] at h61
    change S.metric x (S.f x (S.cov (S.ξ i) x u)) w = 0
    linarith
  exact Submodule.disjoint_def.mp (S.isCompl_imgDist_kerDist x).disjoint _ hmem_img hmem_ker

/-- Proposition 5.1, final assertion (`main.tex:1062`):
`g(∇_X ξ_i, Q Z) = -(1 / 2) N^(5)(X, ξ_i, f Z)` on any weak para-`C`-manifold. -/
theorem metric_cov_xi_Q_eq_neg_half_N5_of_isWeakParaC [T2Space M] (hWC : S.IsWeakParaC)
    (i : Fin p) {X Z : Π y : M, TangentSpace I y}
    (hZ : CMDiff ∞ (T% Z)) (x : M) :
    S.metric x (S.cov (S.ξ i) x (X x)) (S.Q x (Z x)) =
      -(1 / 2 : ℝ) * S.N5 X (S.ξ i) (fun y ↦ S.f y (Z y)) x := by
  obtain ⟨hN, _⟩ := S.isWeakParaC_iff.mp hWC
  rw [S.cov_xi_all_eq_zero_of_isWeakParaC hWC i x (X x), map_zero, zero_apply,
    S.N5_xi_mid, S.N3_eq_zero_of_isNormal hN i (S.contMDiff_f_apply hZ) x,
    map_zero, zero_apply, mul_zero]

/-- **Proposition 5.1**: Full bundle of identities (`\eqref{6.1}`, `\eqref{6.1b}`, `\eqref{6.1c}`,
and `main.tex:1062`) on a weak para-`C`-manifold. -/
theorem proposition_5_1 [T2Space M] (hWC : S.IsWeakParaC) :
    (∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      2 * S.metric x (S.covDerivF X Y x) (Z x) = S.N5 X Y Z x) ∧
    (∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      0 = S.N5 X Y Z x + S.N5 Y Z X x + S.N5 Z X Y x) ∧
    (∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      0 = S.N5 (fun y ↦ S.f y (X y)) Y Z x + S.N5 (fun y ↦ S.f y (Y y)) Z X x +
        S.N5 (fun y ↦ S.f y (Z y)) X Y x) ∧
    (∀ (i : Fin p) ⦃X Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Z) → ∀ x : M,
      S.metric x (S.cov (S.ξ i) x (X x)) (S.Q x (Z x)) =
        -(1 / 2 : ℝ) * S.N5 X (S.ξ i) (fun y ↦ S.f y (Z y)) x) :=
  ⟨fun _ _ _ hX hY hZ x ↦ S.covDerivF_eq_N5_of_isWeakParaC hWC hX hY hZ x,
   fun _ _ _ hX hY hZ x ↦ (S.N5_cyclic_sum_eq_zero_of_isWeakParaC hWC hX hY hZ x).symm,
   fun _ _ _ hX hY hZ x ↦ (S.N5_f_cyclic_sum_eq_zero_of_isWeakParaC hWC hX hY hZ x).symm,
   fun i _ _ _ hZ x ↦ S.metric_cov_xi_Q_eq_neg_half_N5_of_isWeakParaC hWC i hZ x⟩

/-! ### 2. Parallelism of `f`, Repaired Theorem 5.1, Corollary 5.1, and Corollary 5.2 -/

/-- When `∇f = 0`, `[f, f](X, Y) = 0` for all smooth vector fields `X, Y`. -/
theorem nijenhuis_eq_zero_of_isParallelF (hpar : S.IsParallelF)
    {X Y : Π y : M, TangentSpace I y} (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (x : M) :
    S.nijenhuis X Y x = 0 := by
  have hp := S.isParallelF_def.mp hpar
  rw [S.nijenhuis_eq_covDerivF ((hX x).mdifferentiableAt (by simp))
      ((hY x).mdifferentiableAt (by simp)),
    hp hY hX x, hp (S.contMDiff_f_apply hY) hX x,
    hp hX hY x, hp (S.contMDiff_f_apply hX) hY x, map_zero]
  abel

/-- When `∇f = 0`, `dΦ = 0` (`IsClosedPhi`). -/
theorem isClosedPhi_of_isParallelF (hpar : S.IsParallelF) : S.IsClosedPhi := by
  rw [S.isClosedPhi_def]
  intro X Y Z hX hY hZ x
  have hp := S.isParallelF_def.mp hpar
  have h3 := S.three_dPhi_eq_covDerivF ((hX x).mdifferentiableAt (by simp))
    ((hY x).mdifferentiableAt (by simp)) ((hZ x).mdifferentiableAt (by simp))
  rw [hp hX hZ x, hp hY hX x, hp hZ hY x] at h3
  simp only [map_zero, zero_apply] at h3
  linarith

/-- **Theorem 5.1 (`\label{thm6.2D}`, repaired with `\eqref{E-cond1}`)**: A metric weak
para-`f`-structure with `∇f = 0`, `[ξ_i, ξ_j]^⊥ = 0` (`\eqref{E-xi31}`), and
`∇_{f X} ξ_i = f (∇_X ξ_i)` (`\eqref{E-cond1}`) is a weak para-`C`-structure with `N^(5) = 0`. -/
theorem theorem_5_1_repaired [T2Space M] (hpar : S.IsParallelF)
    (hbr : ∀ (i j : Fin p) (x : M), S.vertProj x (mlieBracket I (S.ξ i) (S.ξ j) x) = 0)
    (hcond : ∀ (i : Fin p) ⦃X : Π y : M, TangentSpace I y⦄, CMDiff ∞ (T% X) → ∀ x : M,
      S.cov (S.ξ i) x (S.f x (X x)) = S.f x (S.cov (S.ξ i) x (X x))) :
    S.IsWeakParaC ∧
      ∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        S.N5 X Y Z x = 0 := by
  have hp := S.isParallelF_def.mp hpar
  have hdPhi : S.IsClosedPhi := S.isClosedPhi_of_isParallelF hpar
  have hf_cov_xi : ∀ (i : Fin p) (x : M) (u : TangentSpace I x),
      S.f x (S.cov (S.ξ i) x u) = 0 := fun i x u ↦ by
    obtain ⟨X, hX, hXu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
    have h0 := hp hX (S.contMDiff_ξ i) x
    rw [S.covDerivF_xi, hXu, neg_eq_zero] at h0
    exact h0
  have hcov_f : ∀ (i : Fin p) {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) → ∀ x : M,
      S.cov (S.ξ i) x (S.f x (Y x)) = 0 := fun i {Y} hY x ↦ by
    rw [hcond i hY x, hf_cov_xi]
  have hdEta_f_xi : ∀ (i j : Fin p) {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) → ∀ x : M,
      S.dEta i (fun y ↦ S.f y (Y y)) (S.ξ j) x = 0 := fun i j {Y} hY x ↦ by
    have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
    have h := S.two_mul_dEta_eq_cov i (S.mdifferentiableAt_f_apply hYat)
      (S.mdifferentiableAt_ξ j x)
    rw [hcov_f i hY x, map_zero, zero_apply, S.metric_f_right, hf_cov_xi i x (S.ξ j x),
      map_zero, zero_apply] at h
    linarith
  have hN2_xi : ∀ (i j : Fin p) {Y : Π y : M, TangentSpace I y}, CMDiff ∞ (T% Y) → ∀ x : M,
      S.N2 i Y (S.ξ j) x = 0 := fun i j {Y} hY x ↦ by
    have hf0 : (fun y ↦ S.f y (S.ξ j y)) = (0 : Π y : M, TangentSpace I y) :=
      funext fun y ↦ S.f_ξ y j
    have hd0 : S.dEta i (fun y ↦ S.f y (S.ξ j y)) Y x = 0 := by
      rw [hf0, dEta_def, Pi.zero_apply, map_zero, mlieBracket_zero_left, Pi.zero_apply, map_zero]
      have hz : (fun y : M ↦ (0 : ℝ)) = fun _ ↦ 0 := rfl
      simp [mvfderiv_const]
    rw [S.N2_eq_two_dEta, hdEta_f_xi i j hY x, hd0]
    ring
  have hdEta_f_any : ∀ (j : Fin p) {X Y : Π y : M, TangentSpace I y},
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → ∀ x : M,
      S.dEta j (fun y ↦ S.f y (Y y)) X x = 0 := fun j {X Y} hX hY x ↦ by
    have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
    have hp22 := S.proposition_2_2 ((hX x).mdifferentiableAt (by simp)) hYat
      (S.mdifferentiableAt_ξ j x)
    rw [hp hX hY x, map_zero, zero_apply,
      S.isClosedPhi_def.mp hdPhi hX (S.contMDiff_f_apply hY)
        (S.contMDiff_f_apply (S.contMDiff_ξ j)) x,
      S.isClosedPhi_def.mp hdPhi hX hY (S.contMDiff_ξ j) x] at hp22
    have hN1_orth : S.metric x (S.N1 Y (S.ξ j) x) (S.f x (X x)) = 0 := by
      rw [N1_def, S.nijenhuis_eq_zero_of_isParallelF hpar hY (S.contMDiff_ξ j) x, zero_sub,
        map_neg, neg_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
      rw [Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_f, mul_zero], neg_zero]
    have hN3_0 : S.N3 j Y x = 0 := by
      rw [S.N3_eq_covDerivF_sub j hYat, hp (S.contMDiff_ξ j) hY x, hcond j hY x]
      abel
    have hN5_0 : S.N5 X Y (S.ξ j) x = 0 := by
      rw [S.N5_xi_right, hN3_0, map_zero, zero_apply, neg_zero]
    have hf0 : (fun y ↦ S.f y (S.ξ j y)) = (0 : Π y : M, TangentSpace I y) :=
      funext fun y ↦ S.f_ξ y j
    have hd0 : ∀ i : Fin p, S.dEta i (fun y ↦ S.f y (S.ξ j y)) X x = 0 := fun i ↦ by
      rw [hf0, dEta_def, Pi.zero_apply, map_zero, mlieBracket_zero_left, Pi.zero_apply, map_zero]
      simp [mvfderiv_const]
    have hsum : (∑ i : Fin p, (S.N2 i Y (S.ξ j) x * S.η i x (X x) +
        2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (S.ξ j x) -
        2 * S.dEta i (fun y ↦ S.f y (S.ξ j y)) X x * S.η i x (Y x))) =
        2 * S.dEta j (fun y ↦ S.f y (Y y)) X x := by
      have hterm : ∀ i : Fin p,
          S.N2 i Y (S.ξ j) x * S.η i x (X x) +
            2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (S.ξ j x) -
            2 * S.dEta i (fun y ↦ S.f y (S.ξ j y)) X x * S.η i x (Y x) =
          if i = j then 2 * S.dEta i (fun y ↦ S.f y (Y y)) X x else 0 := fun i ↦ by
        rw [hN2_xi i j hY x, hd0 i, S.η_apply_ξ]
        split_ifs <;> ring
      simp_rw [hterm]
      simp
    rw [hN1_orth, hsum, hN5_0] at hp22
    linarith
  have hdEta_xi_xi : ∀ (j a b : Fin p) (x : M), S.dEta j (S.ξ b) (S.ξ a) x = 0 :=
    fun j a b x ↦ by
      have hv := congrArg (S.η j x) (hbr a b x)
      rw [vertProj_apply, map_sum, map_zero] at hv
      have hLHS : (∑ k : Fin p, S.η j x (S.η k x (mlieBracket I (S.ξ a) (S.ξ b) x) • S.ξ k x)) =
          S.η j x (mlieBracket I (S.ξ a) (S.ξ b) x) := by simp [map_smul, S.η_apply_ξ]
      rw [hLHS] at hv
      have h2 := S.two_dEta_xi_xi j a b x
      rw [S.metric_apply_ξ, hv] at h2
      linarith
  have hdEta : S.IsClosedEta := by
    rw [S.isClosedEta_def]
    intro j U V hU hV x
    let B : LinearMap.BilinForm ℝ (TangentSpace I x) :=
      (S.metric x).toBilinForm.compLeft (S.cov (S.ξ j) x).toLinearMap -
        ((S.metric x).toBilinForm.compLeft (S.cov (S.ξ j) x).toLinearMap).flip
    have hB_apply : ∀ u v : TangentSpace I x,
        B u v = S.metric x (S.cov (S.ξ j) x u) v - S.metric x (S.cov (S.ξ j) x v) u :=
      fun _ _ ↦ rfl
    have hB_skew : ∀ u v : TangentSpace I x, B v u = -B u v := fun u v ↦ by
      simp only [hB_apply]; ring
    have hB_f_left : ∀ w v : TangentSpace I x, B (S.f x w) v = 0 := fun w v ↦ by
      obtain ⟨Y, hY, hYw⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ w
      obtain ⟨X, hX, hXv⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ v
      have h2 := S.two_mul_dEta_eq_cov j
        (S.mdifferentiableAt_f_apply ((hY x).mdifferentiableAt (by simp)))
        ((hX x).mdifferentiableAt (by simp))
      rw [hdEta_f_any j hX hY x, mul_zero, hYw, hXv] at h2
      rw [hB_apply]
      exact h2.symm
    have hB_xi_xi : ∀ a b : Fin p, B (S.ξ b x) (S.ξ a x) = 0 := fun a b ↦ by
      have h2 := S.two_mul_dEta_eq_cov j (S.mdifferentiableAt_ξ b x) (S.mdifferentiableAt_ξ a x)
      rw [hdEta_xi_xi j a b x, mul_zero] at h2
      rw [hB_apply]
      exact h2.symm
    have hB_zero : ∀ u v : TangentSpace I x, B u v = 0 := fun u v ↦ by
      obtain ⟨wu, hwu⟩ := S.mem_range_f_of_forall_η_eq_zero x fun k ↦ S.η_horizProj x k u
      obtain ⟨wv, hwv⟩ := S.mem_range_f_of_forall_η_eq_zero x fun k ↦ S.η_horizProj x k v
      rw [← S.horizProj_add_vertProj x u, ← hwu, map_add, LinearMap.add_apply,
        hB_f_left wu v, zero_add,
        ← S.horizProj_add_vertProj x v, ← hwv, map_add,
        hB_skew (S.f x wv) (S.vertProj x u), hB_f_left wv (S.vertProj x u), neg_zero, zero_add,
        vertProj_apply, vertProj_apply, map_sum]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      rw [map_smul, map_sum, LinearMap.sum_apply]
      refine smul_eq_zero_of_right _ (Finset.sum_eq_zero fun a _ ↦ ?_)
      rw [map_smul, LinearMap.smul_apply, hB_xi_xi b a, smul_zero]
    have h2 := S.two_mul_dEta_eq_cov j ((hU x).mdifferentiableAt (by simp))
      ((hV x).mdifferentiableAt (by simp))
    rw [← hB_apply, hB_zero (U x) (V x)] at h2
    linarith
  have hN : S.IsNormal := by
    rw [S.isNormal_def]
    intro X Y hX hY x
    rw [N1_def, S.nijenhuis_eq_zero_of_isParallelF hpar hX hY x,
      Finset.sum_eq_zero fun i _ ↦ by
        rw [S.isClosedEta_def.mp hdEta i hX hY x, mul_zero, zero_smul],
      sub_zero]
  have hWC : S.IsWeakParaC := S.isWeakParaC_iff.mpr ⟨hN, S.isWeakAlmostParaC_iff.mpr ⟨hdPhi, hdEta⟩⟩
  refine ⟨hWC, fun X Y Z hX hY hZ x ↦ ?_⟩
  rw [← S.covDerivF_eq_N5_of_isWeakParaC hWC hX hY hZ x, hp hX hY x, map_zero, zero_apply,
    mul_zero]

/-- **Corollary 5.1**: A normal metric weak para-`f`-structure with `∇f = 0` is a weak
para-`C`-structure with `N^(5) = 0`. -/
theorem corollary_5_1 (hN : S.IsNormal) (hpar : S.IsParallelF) :
    S.IsWeakParaC ∧
      ∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        S.N5 X Y Z x = 0 := by
  have hdPhi : S.IsClosedPhi := S.isClosedPhi_of_isParallelF hpar
  have hdEta : S.IsClosedEta := by
    rw [S.isClosedEta_def]
    intro i X Y hX hY x
    have h0 := congrArg (S.η i x) (S.isNormal_def.mp hN hX hY x)
    rw [N1_def, S.nijenhuis_eq_zero_of_isParallelF hpar hX hY x, zero_sub, map_neg, map_sum,
      map_zero] at h0
    have hsum : (∑ j : Fin p, S.η i x ((2 * S.dEta j X Y x) • S.ξ j x)) =
        2 * S.dEta i X Y x := by simp [map_smul, S.η_apply_ξ]
    rw [hsum] at h0
    linarith
  have hWC : S.IsWeakParaC := S.isWeakParaC_iff.mpr ⟨hN, S.isWeakAlmostParaC_iff.mpr ⟨hdPhi, hdEta⟩⟩
  refine ⟨hWC, fun X Y Z hX hY hZ x ↦ ?_⟩
  rw [← S.covDerivF_eq_N5_of_isWeakParaC hWC hX hY hZ x,
    S.isParallelF_def.mp hpar hX hY x, map_zero, zero_apply, mul_zero]

/-- **Corollary 5.2**: For `p = 1`, any metric weak almost paracontact structure `(S₁)` with
`∇f = 0` is unconditionally a weak para-cosymplectic (`IsWeakParaC`) structure with `N^(5) = 0`. -/
theorem corollary_5_2 [T2Space M] {S₁ : MetricWeakParaF I M 1} (hpar : S₁.IsParallelF) :
    S₁.IsWeakParaC ∧
      ∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
        S₁.N5 X Y Z x = 0 := by
  refine S₁.theorem_5_1_repaired hpar (fun i j x ↦ ?_) (fun i X _ x ↦ ?_)
  · have hij : i = j := Subsingleton.elim i j
    subst hij
    rw [S₁.mlieBracket_eq_cov_sub (S₁.mdifferentiableAt_ξ i x) (S₁.mdifferentiableAt_ξ i x),
      sub_self, map_zero]
  · have hcov_zero : ∀ u : TangentSpace I x, S₁.cov (S₁.ξ i) x u = 0 := fun u ↦ by
      have hker : S₁.cov (S₁.ξ i) x u ∈ S₁.kerDist x := by
        rw [S₁.mem_kerDist_iff]
        obtain ⟨W, hW, hWu⟩ := FiberBundle.exists_contMDiff_section_eq I E ∞ u
        have h0 := S₁.isParallelF_def.mp hpar hW (S₁.contMDiff_ξ i) x
        rw [S₁.covDerivF_xi, hWu, neg_eq_zero] at h0
        exact h0
      have himg : S₁.cov (S₁.ξ i) x u ∈ S₁.imgDist x := by
        rw [S₁.mem_imgDist_iff]
        intro k
        have hki : k = i := Subsingleton.elim k i
        subst hki
        rw [← S₁.metric_apply_ξ]
        have hm := S₁.isMetricCompatible.mvfderiv_eq (S₁.mdifferentiableAt_ξ k x)
          (S₁.mdifferentiableAt_ξ k x) u
        have hconst : (fun y ↦ S₁.metric y (S₁.ξ k y) (S₁.ξ k y)) = fun _ ↦ (1 : ℝ) :=
          funext fun y ↦ by rw [S₁.metric_ξ_ξ]; simp
        rw [hconst, mvfderiv_const, zero_apply, S₁.metric.apply_comm x (S₁.ξ k x)] at hm
        linarith
      exact Submodule.disjoint_def.mp (S₁.isCompl_imgDist_kerDist x).disjoint _ himg hker
    rw [hcov_zero, hcov_zero, map_zero]

end GeneralWeakParaC

end MetricWeakParaF

/-! ### 3. Example 5.1 (`main.tex:1152-1168`): Concrete Weak Para-`C`-Manifolds on `ℝ² × ℝ^p` -/

section Example51

/-- Helper: on `EuclideanSpace ℝ (Fin k)`, any constant `ContMDiffNondegenerateMetric` has
Levi-Civita connection agreeing with `fderiv ℝ Y x v` on differentiable vector fields `Y`. -/
theorem leviCivitaConnection_const_metric_eq_fderiv {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (g : ContMDiffNondegenerateMetric (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
      (M := EuclideanSpace ℝ (Fin k)))
    (hg : ∀ x (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x), g x u v = B u v)
    {Y : Π y : EuclideanSpace ℝ (Fin k), TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y}
    {x : EuclideanSpace ℝ (Fin k)} (hY : MDiffAt (T% Y) x)
    (v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x) :
    g.leviCivitaConnection Y x v = fderiv ℝ Y x v := by
  let cov0 := CovariantDerivative.leviCivitaConnection 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
    (EuclideanSpace ℝ (Fin k))
  have hcompat : g.IsMetricCompatible cov0 := by
    rw [ContMDiffNondegenerateMetric.isMetricCompatible_def]
    intro z U V hU hV w
    have hfU : DifferentiableAt ℝ U z := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hU
    have hfV : DifferentiableAt ℝ V z := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hV
    have hd := (B.isBoundedBilinearMap.hasFDerivAt (p := (U z, V z))).comp z
      (hfU.hasFDerivAt.prodMk hfV.hasFDerivAt)
    have hU' := leviCivitaConnection_eq_fderiv_model_space (x := z) hfU w
    have hV' := leviCivitaConnection_eq_fderiv_model_space (x := z) hfV w
    have hfun : (fun y ↦ g y (U y) (V y)) =
        (fun q : EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin k) ↦ B q.1 q.2) ∘
          fun y ↦ (U y, V y) := funext fun y ↦ hg y (U y) (V y)
    rw [mvfderiv_eq_fderiv, hfun, hd.fderiv]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      IsBoundedBilinearMap.deriv_apply, hg]
    change B (U z) (fderiv ℝ V z w) + B (fderiv ℝ U z w) (V z) =
      B (cov0 U z w) (V z) + B (U z) (cov0 V z w)
    change cov0 U z w = fderiv ℝ U z w at hU'
    change cov0 V z w = fderiv ℝ V z w at hV'
    rw [hU', hV', add_comm]
  have hLC0 : g.IsLeviCivitaConnection cov0 := ⟨hcompat, torsion_leviCivitaConnection_eq_zero _⟩
  have hfY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hY
  exact (g.isLeviCivitaConnection_leviCivitaConnection.uniqueness hLC0 hY v).trans
    (leviCivitaConnection_eq_fderiv_model_space (x := x) hfY v)

/-- Helper constructing a constant `ContMDiffNondegenerateMetric` on `EuclideanSpace ℝ (Fin k)`
from a symmetric nondegenerate continuous bilinear form `B`. -/
def constNondegenerateMetric {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (hsym : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin k))) (M := EuclideanSpace ℝ (Fin k)) where
  toContMDiffSection :=
    ⟨fun _ ↦ B, by
      refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
        (F₁ := EuclideanSpace ℝ (Fin k)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
        (F₂ := EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
        (W := fun x ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x →L[ℝ] ℝ)
        (c := fun _ ↦ B) fun a x _ hx₂ ↦ ?_
      ext u v
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space]
      let L : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x →L[ℝ] ℝ := B u
      change ((trivializationAt (EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
          (fun y ↦ TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y →L[ℝ] ℝ) a).continuousLinearMapAt
        ℝ x L) v = _
      rw [Trivialization.continuousLinearMapAt_apply, Trivialization.coe_linearMapAt_of_mem _ hx₂]
      dsimp only; rw [hom_trivializationAt_apply]
      simp only [ContinuousLinearMap.inCoordinates, ContinuousLinearMap.comp_apply,
        TangentBundle.symmL_model_space, Trivial.fiberBundle_trivializationAt',
        Trivial.continuousLinearMapAt_trivialization, ContinuousLinearMap.id_apply]
      rfl⟩
  symm _ := hsym
  nondegenerate _ := hnd

/-- Pointwise evaluation of `constNondegenerateMetric B hsym hnd`. -/
@[simp, grind =] theorem constNondegenerateMetric_apply {k : ℕ}
    (B : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k) →L[ℝ] ℝ)
    (hsym : B.toBilinForm.IsSymm) (hnd : B.toBilinForm.Nondegenerate)
    (x : EuclideanSpace ℝ (Fin k))
    (u v : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) x) :
    constNondegenerateMetric B hsym hnd x u v = B u v := by rfl

/-- Helper proving smoothness of a constant endomorphism section `fun _ ↦ A` on
`EuclideanSpace ℝ (Fin k)`. -/
theorem contMDiff_const_endSection {k : ℕ}
    (A : EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k)) :
    ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin k))
      (𝓘(ℝ, EuclideanSpace ℝ (Fin k)).prod
        𝓘(ℝ, EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))) ∞
      (fun x : EuclideanSpace ℝ (Fin k) ↦
        TotalSpace.mk' (EuclideanSpace ℝ (Fin k) →L[ℝ] EuclideanSpace ℝ (Fin k))
          (E := fun y : EuclideanSpace ℝ (Fin k) ↦
            TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y →L[ℝ]
              TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)) y) x A) := by
  refine TauCeti.contMDiff_hom_bundle_of_inCoordinates_eq_const
    (F₁ := EuclideanSpace ℝ (Fin k)) (V := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
    (F₂ := EuclideanSpace ℝ (Fin k)) (W := TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin k)))
    (c := fun _ ↦ A) fun a x _ _ ↦ ?_
  refine ContinuousLinearMap.ext fun v ↦ ?_
  simp only [ContinuousLinearMap.inCoordinates, TangentBundle.symmL_model_space,
    TangentBundle.continuousLinearMapAt_model_space]
  rfl

private lemma euclideanBasisFun_ofLp {k : ℕ} (j m : Fin k) :
    (EuclideanSpace.basisFun (Fin k) ℝ j).ofLp m = if m = j then 1 else 0 := by
  rw [EuclideanSpace.basisFun_apply, PiLp.single_apply]

private lemma ite_true_of_eq {α : Type*} [DecidableEq α] {β : Type*} {a b : α}
    (h : a = b) (x y : β) : (if a = b then x else y) = x := by
  subst h; simp

private lemma ite_false_of_ne {α : Type*} [DecidableEq α] {β : Type*} {a b : α}
    (h : a ≠ b) (x y : β) : (if a = b then x else y) = y := by
  simp [h]

private lemma ofLp_finset_sum {α : Type*} {k : ℕ} (s : Finset α)
    (v : α → EuclideanSpace ℝ (Fin k)) (m : Fin k) :
    (∑ a ∈ s, v a).ofLp m = ∑ a ∈ s, (v a).ofLp m := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t ha ih =>
    rw [Finset.sum_cons, Finset.sum_cons, PiLp.add_apply, ih]

private def i0 (p : ℕ) : Fin (2 + p) := ⟨0, by omega⟩
private def i1 (p : ℕ) : Fin (2 + p) := ⟨1, by omega⟩
private def iChar (p : ℕ) (i : Fin p) : Fin (2 + p) := ⟨2 + i.1, by omega⟩

private lemma i0_ne_i1 (p : ℕ) : i0 p ≠ i1 p := by
  intro h; have := congrArg Fin.val h; dsimp [i0, i1] at this; omega
private lemma i0_ne_iChar (p : ℕ) (i : Fin p) : i0 p ≠ iChar p i := by
  intro h; have := congrArg Fin.val h; dsimp [i0, iChar] at this; omega
private lemma i1_ne_iChar (p : ℕ) (i : Fin p) : i1 p ≠ iChar p i := by
  intro h; have := congrArg Fin.val h; dsimp [i1, iChar] at this; omega
private lemma iChar_inj (p : ℕ) {i j : Fin p} (h : iChar p i = iChar p j) : i = j := by
  have := congrArg Fin.val h; dsimp [iChar] at this; ext; omega

private def example5_1BilinCLM (p : ℕ) :
    EuclideanSpace ℝ (Fin (2 + p)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + p)) →L[ℝ] ℝ :=
  (EuclideanSpace.proj (i0 p)).smulRight (EuclideanSpace.proj (i0 p)) -
    (EuclideanSpace.proj (i1 p)).smulRight (EuclideanSpace.proj (i1 p)) +
    ∑ i : Fin p, (EuclideanSpace.proj (iChar p i)).smulRight (EuclideanSpace.proj (iChar p i))

private lemma example5_1BilinCLM_apply (p : ℕ) (u v : EuclideanSpace ℝ (Fin (2 + p))) :
    example5_1BilinCLM p u v =
      u.ofLp (i0 p) * v.ofLp (i0 p) - u.ofLp (i1 p) * v.ofLp (i1 p) +
        ∑ i : Fin p, u.ofLp (iChar p i) * v.ofLp (iChar p i) := by
  dsimp [example5_1BilinCLM]
  rw [add_apply, sub_apply, add_apply, sub_apply, sum_apply, sum_apply]
  rfl

private lemma example5_1BilinCLM_isSymm (p : ℕ) : (example5_1BilinCLM p).toBilinForm.IsSymm :=
  ⟨fun u v ↦ by
    change example5_1BilinCLM p u v = example5_1BilinCLM p v u
    simp only [example5_1BilinCLM_apply, mul_comm]⟩

private lemma example5_1BilinCLM_nondegenerate (p : ℕ) :
    (example5_1BilinCLM p).toBilinForm.Nondegenerate := by
  let b := EuclideanSpace.basisFun (Fin (2 + p)) ℝ
  have hsep : ∀ u : EuclideanSpace ℝ (Fin (2 + p)),
      (∀ v, (example5_1BilinCLM p).toBilinForm u v = 0) → u = 0 := by
    intro u hu
    refine PiLp.ext fun ⟨k, hk⟩ ↦ ?_
    by_cases hk0 : k = 0
    · subst hk0
      have h := hu (b (i0 p))
      change example5_1BilinCLM p u (b (i0 p)) = 0 at h
      rw [example5_1BilinCLM_apply, euclideanBasisFun_ofLp, ite_true_of_eq rfl,
        euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_i1 p).symm,
        Finset.sum_eq_zero fun i _ ↦ by
          rw [euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p i).symm, mul_zero]] at h
      change u.ofLp (i0 p) = 0
      linarith
    · by_cases hk1 : k = 1
      · subst hk1
        have h := hu (b (i1 p))
        change example5_1BilinCLM p u (b (i1 p)) = 0 at h
        rw [example5_1BilinCLM_apply, euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_i1 p),
          euclideanBasisFun_ofLp, ite_true_of_eq rfl,
          Finset.sum_eq_zero fun i _ ↦ by
            rw [euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p i).symm, mul_zero]] at h
        change u.ofLp (i1 p) = 0
        linarith
      · let idx : Fin p := ⟨k - 2, by omega⟩
        have hidx_eq : iChar p idx = ⟨k, hk⟩ := by ext; dsimp [iChar, idx]; omega
        have h := hu (b (iChar p idx))
        change example5_1BilinCLM p u (b (iChar p idx)) = 0 at h
        rw [example5_1BilinCLM_apply, euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p idx),
          euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p idx)] at h
        have hsum : (∑ i : Fin p, u.ofLp (iChar p i) * (b (iChar p idx)).ofLp (iChar p i)) =
            u.ofLp (iChar p idx) := by
          have hterm : ∀ i : Fin p, u.ofLp (iChar p i) * (b (iChar p idx)).ofLp (iChar p i) =
              if i = idx then u.ofLp (iChar p idx) else 0 := fun i ↦ by
            rw [euclideanBasisFun_ofLp]
            split_ifs with h1 h2 h2
            · rw [h2]; ring
            · exact absurd (iChar_inj p h1) h2
            · subst h2; exact absurd rfl h1
            · ring
          simp_rw [hterm]
          simp
        rw [hsum, hidx_eq] at h
        change u.ofLp ⟨k, hk⟩ = 0
        linarith
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(example5_1BilinCLM_isSymm p).eq]; exact hv u⟩

private def example5_1FCLM (p : ℕ) (μ : ℝ) :
    EuclideanSpace ℝ (Fin (2 + p)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + p)) :=
  μ • ((EuclideanSpace.proj (i1 p)).smulRight (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)) +
    (EuclideanSpace.proj (i0 p)).smulRight (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p)))

private def example5_1QCLM (p : ℕ) (μ : ℝ) :
    EuclideanSpace ℝ (Fin (2 + p)) →L[ℝ] EuclideanSpace ℝ (Fin (2 + p)) :=
  (μ ^ 2) • ((EuclideanSpace.proj (i0 p)).smulRight
      (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)) +
    (EuclideanSpace.proj (i1 p)).smulRight (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p))) +
    ∑ i : Fin p, (EuclideanSpace.proj (iChar p i)).smulRight
      (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p i))

private lemma example5_1FCLM_i0 (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    (example5_1FCLM p μ u).ofLp (i0 p) = μ * u.ofLp (i1 p) := by
  change μ * (u.ofLp (i1 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)).ofLp (i0 p) +
    u.ofLp (i0 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p)).ofLp (i0 p)) = _
  rw [euclideanBasisFun_ofLp, ite_true_of_eq rfl, euclideanBasisFun_ofLp,
    ite_false_of_ne (i0_ne_i1 p)]
  ring

private lemma example5_1FCLM_i1 (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    (example5_1FCLM p μ u).ofLp (i1 p) = μ * u.ofLp (i0 p) := by
  change μ * (u.ofLp (i1 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)).ofLp (i1 p) +
    u.ofLp (i0 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p)).ofLp (i1 p)) = _
  rw [euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_i1 p).symm, euclideanBasisFun_ofLp,
    ite_true_of_eq rfl]
  ring

private lemma example5_1FCLM_iChar (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p)))
    (i : Fin p) :
    (example5_1FCLM p μ u).ofLp (iChar p i) = 0 := by
  change μ * (u.ofLp (i1 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)).ofLp (iChar p i) +
    u.ofLp (i0 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p)).ofLp (iChar p i)) = 0
  rw [euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p i).symm,
    euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p i).symm]
  ring

private lemma example5_1QCLM_ofLp (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p)))
    (m : Fin (2 + p)) :
    (example5_1QCLM p μ u).ofLp m =
      μ ^ 2 * (u.ofLp (i0 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i0 p)).ofLp m +
        u.ofLp (i1 p) * (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (i1 p)).ofLp m) +
      ∑ i : Fin p, u.ofLp (iChar p i) *
        (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p i)).ofLp m := by
  dsimp [example5_1QCLM]
  rw [add_apply, PiLp.add_apply, sum_apply, ofLp_finset_sum]
  rfl

private lemma example5_1QCLM_i0 (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    (example5_1QCLM p μ u).ofLp (i0 p) = μ ^ 2 * u.ofLp (i0 p) := by
  rw [example5_1QCLM_ofLp, euclideanBasisFun_ofLp, ite_true_of_eq rfl,
    euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_i1 p),
    Finset.sum_eq_zero fun i _ ↦ by
      rw [euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p i), mul_zero]]
  ring

private lemma example5_1QCLM_i1 (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    (example5_1QCLM p μ u).ofLp (i1 p) = μ ^ 2 * u.ofLp (i1 p) := by
  rw [example5_1QCLM_ofLp, euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_i1 p).symm,
    euclideanBasisFun_ofLp, ite_true_of_eq rfl,
    Finset.sum_eq_zero fun i _ ↦ by
      rw [euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p i), mul_zero]]
  ring

private lemma example5_1QCLM_iChar (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p)))
    (i : Fin p) :
    (example5_1QCLM p μ u).ofLp (iChar p i) = u.ofLp (iChar p i) := by
  rw [example5_1QCLM_ofLp, euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p i).symm,
    euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p i).symm]
  have hsum : (∑ j : Fin p, u.ofLp (iChar p j) *
      (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p j)).ofLp (iChar p i)) =
      u.ofLp (iChar p i) := by
    have hterm : ∀ j : Fin p, u.ofLp (iChar p j) *
        (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p j)).ofLp (iChar p i) =
        if j = i then u.ofLp (iChar p i) else 0 := fun j ↦ by
      rw [euclideanBasisFun_ofLp]
      split_ifs with h1 h2 h2
      · rw [h2]; ring
      · exact absurd (iChar_inj p h1.symm) h2
      · subst h2; exact absurd rfl h1
      · ring
    simp_rw [hterm]
    simp
  rw [hsum]
  ring

private lemma example5_1_ext {p : ℕ} {u v : EuclideanSpace ℝ (Fin (2 + p))}
    (h0 : u.ofLp (i0 p) = v.ofLp (i0 p))
    (h1 : u.ofLp (i1 p) = v.ofLp (i1 p))
    (hc : ∀ i : Fin p, u.ofLp (iChar p i) = v.ofLp (iChar p i)) : u = v := by
  refine PiLp.ext fun ⟨k, hk⟩ ↦ ?_
  by_cases hk0 : k = 0
  · subst hk0; exact h0
  · by_cases hk1 : k = 1
    · subst hk1; exact h1
    · let idx : Fin p := ⟨k - 2, by omega⟩
      have hidx : iChar p idx = ⟨k, hk⟩ := by ext; dsimp [iChar, idx]; omega
      simpa [hidx] using hc idx

private lemma example5_1_Q_bijective (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) :
    Function.Bijective (example5_1QCLM p μ) := by
  refine Function.bijective_iff_has_inverse.mpr
    ⟨example5_1QCLM p μ⁻¹, fun u ↦ ?_, fun u ↦ ?_⟩
  · refine example5_1_ext ?_ ?_ fun i ↦ ?_
    · rw [example5_1QCLM_i0, example5_1QCLM_i0, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hμ)]
    · rw [example5_1QCLM_i1, example5_1QCLM_i1, inv_pow, inv_mul_cancel_left₀ (pow_ne_zero 2 hμ)]
    · rw [example5_1QCLM_iChar, example5_1QCLM_iChar]
  · refine example5_1_ext ?_ ?_ fun i ↦ ?_
    · rw [example5_1QCLM_i0, example5_1QCLM_i0, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hμ)]
    · rw [example5_1QCLM_i1, example5_1QCLM_i1, inv_pow, mul_inv_cancel_left₀ (pow_ne_zero 2 hμ)]
    · rw [example5_1QCLM_iChar, example5_1QCLM_iChar]

private lemma example5_1_f_cube (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    example5_1FCLM p μ (example5_1FCLM p μ (example5_1FCLM p μ u)) =
      example5_1FCLM p μ (example5_1QCLM p μ u) := by
  refine example5_1_ext ?_ ?_ fun i ↦ ?_
  · rw [example5_1FCLM_i0, example5_1FCLM_i1, example5_1FCLM_i0, example5_1FCLM_i0,
      example5_1QCLM_i1]; ring
  · rw [example5_1FCLM_i1, example5_1FCLM_i0, example5_1FCLM_i1, example5_1FCLM_i1,
      example5_1QCLM_i0]; ring
  · rw [example5_1FCLM_iChar, example5_1FCLM_iChar]

private lemma example5_1_Q_ker (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) (u : EuclideanSpace ℝ (Fin (2 + p)))
    (hu : example5_1FCLM p μ u = 0) : example5_1QCLM p μ u = u := by
  have hf0 := example5_1FCLM_i0 p μ u
  have hf1 := example5_1FCLM_i1 p μ u
  rw [hu, PiLp.zero_apply] at hf0 hf1
  have hu1 : u.ofLp (i1 p) = 0 := (mul_eq_zero.mp hf0.symm).resolve_left hμ
  have hu0 : u.ofLp (i0 p) = 0 := (mul_eq_zero.mp hf1.symm).resolve_left hμ
  refine example5_1_ext ?_ ?_ fun i ↦ example5_1QCLM_iChar p μ u i
  · rw [example5_1QCLM_i0, hu0, mul_zero]
  · rw [example5_1QCLM_i1, hu1, mul_zero]

private lemma example5_1_f_sq (p : ℕ) (μ : ℝ) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    example5_1FCLM p μ (example5_1FCLM p μ u) =
      example5_1QCLM p μ u - ∑ i : Fin p, u.ofLp (iChar p i) •
        EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p i) := by
  refine example5_1_ext ?_ ?_ fun i ↦ ?_
  · rw [example5_1FCLM_i0, example5_1FCLM_i1, PiLp.sub_apply, example5_1QCLM_i0,
      ofLp_finset_sum, Finset.sum_eq_zero fun j _ ↦ by
        rw [PiLp.smul_apply, euclideanBasisFun_ofLp, ite_false_of_ne (i0_ne_iChar p j), smul_zero]]
    ring
  · rw [example5_1FCLM_i1, example5_1FCLM_i0, PiLp.sub_apply, example5_1QCLM_i1,
      ofLp_finset_sum, Finset.sum_eq_zero fun j _ ↦ by
        rw [PiLp.smul_apply, euclideanBasisFun_ofLp, ite_false_of_ne (i1_ne_iChar p j), smul_zero]]
    ring
  · rw [example5_1FCLM_iChar, PiLp.sub_apply, example5_1QCLM_iChar, ofLp_finset_sum]
    have hsum : (∑ j : Fin p, (u.ofLp (iChar p j) •
        EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p j)).ofLp (iChar p i)) =
        u.ofLp (iChar p i) := by
      have hterm : ∀ j : Fin p, (u.ofLp (iChar p j) •
          EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p j)).ofLp (iChar p i) =
          if j = i then u.ofLp (iChar p i) else 0 := fun j ↦ by
        rw [PiLp.smul_apply, smul_eq_mul, euclideanBasisFun_ofLp]
        split_ifs with h1 h2 h2
        · rw [h2]; ring
        · exact absurd (iChar_inj p h1.symm) h2
        · subst h2; exact absurd rfl h1
        · ring
      simp_rw [hterm]
      simp
    rw [hsum, sub_self]

private lemma example5_1_η_ξ (p : ℕ) (i j : Fin p) :
    (EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p j)).ofLp (iChar p i) =
      if i = j then 1 else 0 := by
  rw [euclideanBasisFun_ofLp]
  split_ifs with h1 h2 h2
  · rfl
  · exact absurd (iChar_inj p h1) h2
  · subst h2; exact absurd rfl h1
  · rfl

private lemma example5_1_metric_f_f (p : ℕ) (μ : ℝ) (u v : EuclideanSpace ℝ (Fin (2 + p))) :
    example5_1BilinCLM p (example5_1FCLM p μ u) (example5_1FCLM p μ v) =
      -example5_1BilinCLM p u (example5_1QCLM p μ v) +
        ∑ i : Fin p, u.ofLp (iChar p i) * v.ofLp (iChar p i) := by
  rw [example5_1BilinCLM_apply, example5_1BilinCLM_apply,
    example5_1FCLM_i0, example5_1FCLM_i0, example5_1FCLM_i1, example5_1FCLM_i1,
    example5_1QCLM_i0, example5_1QCLM_i1,
    Finset.sum_eq_zero fun i _ ↦ by rw [example5_1FCLM_iChar, zero_mul]]
  have hsum : (∑ i : Fin p, u.ofLp (iChar p i) * (example5_1QCLM p μ v).ofLp (iChar p i)) =
      ∑ i : Fin p, u.ofLp (iChar p i) * v.ofLp (iChar p i) :=
    Finset.sum_congr rfl fun i _ ↦ by rw [example5_1QCLM_iChar]
  rw [hsum]
  ring

private def example5_1Metric (p : ℕ) :
    ContMDiffNondegenerateMetric
      (I := 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p)))) (M := EuclideanSpace ℝ (Fin (2 + p))) :=
  constNondegenerateMetric (example5_1BilinCLM p)
    (example5_1BilinCLM_isSymm p) (example5_1BilinCLM_nondegenerate p)

/-- **Example 5.1 (`main.tex:1152-1168`)**: Concrete metric weak para-`f`-structure on
`ℝ² × ℝ^p ≃ EuclideanSpace ℝ (Fin (2 + p))` with eigenvalue parameter `μ ≠ 0` (`Q = μ² id` on
`ℝ²` and `Q = id` on `ℝ^p`). -/
def example5_1 (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) :
    MetricWeakParaF 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p)))
      (EuclideanSpace ℝ (Fin (2 + p))) p where
  metric := example5_1Metric p
  fCLM _ := example5_1FCLM p μ
  QCLM _ := example5_1QCLM p μ
  ξ i _ := EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p i)
  η i _ := (EuclideanSpace.proj (iChar p i)).toLinearMap
  contMDiff_f := contMDiff_const_endSection (example5_1FCLM p μ)
  contMDiff_Q := contMDiff_const_endSection (example5_1QCLM p μ)
  contMDiff_ξ _ := (contMDiff_vectorSpace_iff_contDiff (n := ∞)).2 contDiff_const
  Q_bijective _ := example5_1_Q_bijective p μ hμ
  f_cube _ u := example5_1_f_cube p μ u
  Q_ker _ u hu := example5_1_Q_ker p μ hμ u hu
  f_sq _ u := example5_1_f_sq p μ u
  η_ξ _ i j := example5_1_η_ξ p i j
  metric_f_f _ u v := example5_1_metric_f_f p μ u v

/-- Evaluation of `η^i` on `example5_1 p μ hμ`. -/
theorem example5_1_η_apply (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) (i : Fin p)
    (x : EuclideanSpace ℝ (Fin (2 + p))) (u : EuclideanSpace ℝ (Fin (2 + p))) :
    (example5_1 p μ hμ).η i x u = u.ofLp ⟨2 + i.1, Nat.add_lt_add_left i.isLt 2⟩ := by rfl

/-- Zero-th coordinate of `Q` on `example5_1 p μ hμ`. -/
theorem example5_1_Q_zero_coord (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (2 + p)))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p))) x) :
    ((example5_1 p μ hμ).Q x u : EuclideanSpace ℝ (Fin (2 + p))).ofLp
        ⟨0, Nat.add_pos_left Nat.zero_lt_two p⟩ =
      μ ^ 2 * (u : EuclideanSpace ℝ (Fin (2 + p))).ofLp
        ⟨0, Nat.add_pos_left Nat.zero_lt_two p⟩ := by
  let uE : EuclideanSpace ℝ (Fin (2 + p)) := u
  have hQ : ((example5_1 p μ hμ).Q x u : EuclideanSpace ℝ (Fin (2 + p))) =
      example5_1QCLM p μ uE :=
    (example5_1 p μ hμ).Q_apply x u
  rw [hQ]
  exact example5_1QCLM_i0 p μ uE

/-- Coordinate evaluation of `f` on `example5_1 p μ hμ`. -/
theorem example5_1_f_coords (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (2 + p)))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p))) x) :
    let uE : EuclideanSpace ℝ (Fin (2 + p)) := u
    let fE : EuclideanSpace ℝ (Fin (2 + p)) := (example5_1 p μ hμ).f x u
    fE.ofLp ⟨0, by omega⟩ = μ * uE.ofLp ⟨1, by omega⟩ ∧
    fE.ofLp ⟨1, by omega⟩ = μ * uE.ofLp ⟨0, by omega⟩ ∧
    ∀ i : Fin p, fE.ofLp ⟨2 + i.1, by omega⟩ = 0 := by
  let uE : EuclideanSpace ℝ (Fin (2 + p)) := u
  have hf : ((example5_1 p μ hμ).f x u : EuclideanSpace ℝ (Fin (2 + p))) =
      example5_1FCLM p μ uE :=
    (example5_1 p μ hμ).f_apply x u
  refine ⟨?_, ?_, fun i ↦ ?_⟩ <;> rw [hf]
  · exact example5_1FCLM_i0 p μ uE
  · exact example5_1FCLM_i1 p μ uE
  · exact example5_1FCLM_iChar p μ uE i

/-- Coordinate evaluation of `Q` on `example5_1 p μ hμ`. -/
theorem example5_1_Q_coords (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0)
    (x : EuclideanSpace ℝ (Fin (2 + p)))
    (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p))) x) :
    let uE : EuclideanSpace ℝ (Fin (2 + p)) := u
    let qE : EuclideanSpace ℝ (Fin (2 + p)) := (example5_1 p μ hμ).Q x u
    qE.ofLp ⟨0, by omega⟩ = μ ^ 2 * uE.ofLp ⟨0, by omega⟩ ∧
    qE.ofLp ⟨1, by omega⟩ = μ ^ 2 * uE.ofLp ⟨1, by omega⟩ ∧
    ∀ i : Fin p, qE.ofLp ⟨2 + i.1, by omega⟩ = uE.ofLp ⟨2 + i.1, by omega⟩ := by
  let uE : EuclideanSpace ℝ (Fin (2 + p)) := u
  have hQ : ((example5_1 p μ hμ).Q x u : EuclideanSpace ℝ (Fin (2 + p))) =
      example5_1QCLM p μ uE :=
    (example5_1 p μ hμ).Q_apply x u
  refine ⟨?_, ?_, fun i ↦ ?_⟩ <;> rw [hQ]
  · exact example5_1QCLM_i0 p μ uE
  · exact example5_1QCLM_i1 p μ uE
  · exact example5_1QCLM_iChar p μ uE i

/-- Example 5.1 satisfies `∇f = 0` (`IsParallelF`). -/
theorem isParallelF_example5_1 (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) :
    (example5_1 p μ hμ).IsParallelF := by
  rw [MetricWeakParaF.isParallelF_def]
  intro X Y _ hY x
  have hYat : MDiffAt (T% Y) x := (hY x).mdifferentiableAt (by simp)
  have hfYat : MDiffAt (T% fun y ↦ (example5_1 p μ hμ).f y (Y y)) x :=
    (example5_1 p μ hμ).mdifferentiableAt_f_apply hYat
  have hdY : DifferentiableAt ℝ Y x := mdifferentiableAt_vectorSpace_iff_differentiableAt.1 hYat
  let Xx : EuclideanSpace ℝ (Fin (2 + p)) := X x
  have h1 : (example5_1 p μ hμ).cov (fun y ↦ (example5_1 p μ hμ).f y (Y y)) x (X x) =
      fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (2 + p)) ↦ example5_1FCLM p μ (Y y)) x Xx := by
    rw [MetricWeakParaF.cov_def]
    have hcov := leviCivitaConnection_const_metric_eq_fderiv (example5_1BilinCLM p)
      (example5_1Metric p) (constNondegenerateMetric_apply _ _ _) hfYat (X x)
    have hfeq : (fun y : EuclideanSpace ℝ (Fin (2 + p)) ↦
        ((example5_1 p μ hμ).f y (Y y) : EuclideanSpace ℝ (Fin (2 + p)))) =
        fun y ↦ example5_1FCLM p μ (Y y) :=
      funext fun y ↦ (example5_1 p μ hμ).f_apply y (Y y)
    exact hcov.trans (congrArg (fun g ↦ fderiv ℝ g x Xx) hfeq)
  have h2 : (example5_1 p μ hμ).f x ((example5_1 p μ hμ).cov Y x (X x)) =
      example5_1FCLM p μ (fderiv ℝ Y x Xx) := by
    rw [(example5_1 p μ hμ).f_apply, MetricWeakParaF.cov_def]
    exact congrArg (example5_1FCLM p μ)
      (leviCivitaConnection_const_metric_eq_fderiv (example5_1BilinCLM p)
        (example5_1Metric p) (constNondegenerateMetric_apply _ _ _) hYat (X x))
  have hfderiv : fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (2 + p)) ↦
      example5_1FCLM p μ (Y y)) x Xx = example5_1FCLM p μ (fderiv ℝ Y x Xx) :=
    DFunLike.congr_fun ((example5_1FCLM p μ).hasFDerivAt.comp x hdY.hasFDerivAt).fderiv Xx
  exact ((example5_1 p μ hμ).covDerivF_def X Y x).trans
    (sub_eq_zero.mpr (h1.trans (hfderiv.trans h2.symm)))

/-- Example 5.1 is a weak para-`C`-structure (`IsWeakParaC`) with `N^(5) = 0` for every `p : ℕ`
and `μ ≠ 0` (constructed via `theorem_5_1_repaired`, matching `main.tex:1167`). -/
theorem isWeakParaC_example5_1 (p : ℕ) (μ : ℝ) (hμ : μ ≠ 0) :
    (example5_1 p μ hμ).IsWeakParaC ∧
      ∀ ⦃X Y Z : Π y : EuclideanSpace ℝ (Fin (2 + p)),
          TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p))) y⦄,
        CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) →
        ∀ x : EuclideanSpace ℝ (Fin (2 + p)), (example5_1 p μ hμ).N5 X Y Z x = 0 := by
  refine (example5_1 p μ hμ).theorem_5_1_repaired (isParallelF_example5_1 p μ hμ)
    (fun i j x ↦ ?_) (fun i X _ x ↦ ?_)
  · have hbr : mlieBracket 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + p)))
        ((example5_1 p μ hμ).ξ i) ((example5_1 p μ hμ).ξ j) x = 0 :=
      mlieBracket_const_model_space _ _ x
    rw [hbr, map_zero]
  · have hcov : ∀ v, (example5_1 p μ hμ).cov ((example5_1 p μ hμ).ξ i) x v = 0 := fun v ↦ by
      rw [MetricWeakParaF.cov_def]
      have hc := leviCivitaConnection_const_metric_eq_fderiv (example5_1BilinCLM p)
        (example5_1Metric p) (constNondegenerateMetric_apply _ _ _)
        ((example5_1 p μ hμ).mdifferentiableAt_ξ i x) v
      have hf0 : fderiv ℝ (fun _ : EuclideanSpace ℝ (Fin (2 + p)) ↦
          EuclideanSpace.basisFun (Fin (2 + p)) ℝ (iChar p i)) x v = 0 :=
        DFunLike.congr_fun (hasFDerivAt_const _ x).fderiv v
      exact hc.trans hf0
    rw [hcov, hcov, map_zero]

/-- Concrete non-classical (`Q ≠ id`, corank `p = 2`, dimension `4`) witness for `IsWeakParaC`,
`IsWeakAlmostParaC`, `IsWeakParaK`, `IsNormal`, `IsClosedPhi`, `IsClosedEta`,
`IsTotallyGeodesicDist`, and `IsRiemannianFoliation`. -/
theorem example5_1_nonclassical_witness :
    let S := example5_1 2 2 two_ne_zero
    S.IsParallelF ∧
    S.IsWeakParaC ∧
    S.IsWeakAlmostParaC ∧
    S.IsWeakParaK ∧
    S.IsNormal ∧
    S.IsClosedPhi ∧
    S.IsClosedEta ∧
    S.IsTotallyGeodesicDist S.kerDist ∧
    S.IsRiemannianFoliation ∧
    ∃ (x : EuclideanSpace ℝ (Fin (2 + 2)))
      (u : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2))) x), S.Q x u ≠ u := by
  intro S
  let b0E : EuclideanSpace ℝ (Fin (2 + 2)) := EuclideanSpace.basisFun (Fin (2 + 2)) ℝ (i0 2)
  let b0 : TangentSpace 𝓘(ℝ, EuclideanSpace ℝ (Fin (2 + 2)))
      (0 : EuclideanSpace ℝ (Fin (2 + 2))) := b0E
  have hpar : S.IsParallelF := isParallelF_example5_1 2 2 two_ne_zero
  have hWC : S.IsWeakParaC := (isWeakParaC_example5_1 2 2 two_ne_zero).1
  obtain ⟨hN, hAC⟩ := S.isWeakParaC_iff.mp hWC
  obtain ⟨hdPhi, hdEta⟩ := S.isWeakAlmostParaC_iff.mp hAC
  have hWK : S.IsWeakParaK := S.isWeakParaK_iff.mpr ⟨hN, hdPhi⟩
  have ht21 := S.theorem_2_1 hWK
  refine ⟨hpar, hWC, hAC, hWK, hN, hdPhi, hdEta, ht21.2.2.2.1, ht21.2.2.2.2.1, 0, b0, ?_⟩
  intro heq
  have h0 : (example5_1QCLM 2 2 b0E).ofLp (i0 2) = b0E.ofLp (i0 2) :=
    congrArg (fun w : EuclideanSpace ℝ (Fin (2 + 2)) ↦ w.ofLp (i0 2))
      ((S.Q_apply 0 b0).symm.trans heq)
  rw [example5_1QCLM_i0 2 2 b0E, euclideanBasisFun_ofLp, ite_true_of_eq rfl] at h0
  norm_num at h0

end Example51

end Papers.arxiv_2306_03062
