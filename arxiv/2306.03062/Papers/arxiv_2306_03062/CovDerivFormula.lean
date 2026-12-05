module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   Vladimir Rovenski, "Geometry of a weak para-$f$-structure", arXiv:2306.03062 (v1),
   https://arxiv.org/abs/2306.03062. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2306_03062.Geometry

import TauCeti.Geometry.Manifold.VectorBundle.Section.Extension
import TauCeti.Geometry.Manifold.VectorField.LieBracket

/-!
# Covariant Derivative Formula for `f` and the Tensor `N^(5)` (Section 2, Part 2)

Proposition 2.2 (`\label{lem6.1}`, eq. `\eqref{3.1}`), skew-symmetry and `C^∞`-tensoriality of
the repaired tensor `N^(5)`, Remark 2.1 (`\eqref{KK}`), and Corollary 2.1 (`\label{cor3.1}`,
eqs. `\eqref{3.1A}`, `\eqref{3.1AA}`, `\eqref{6.1e}`) from Vladimir Rovenski, *Geometry of a weak
para-`f`-structure* (`arXiv:2306.03062`).

## Main declarations

- `MetricWeakParaF.metric_eq_neg_Phi_f_add_sum_sub_Qtilde`: eq. `\eqref{XZ}`.
- `MetricWeakParaF.Phi_f_f`: `Φ(f u, f v) = -Φ(u, v) + g(f u, Q̃ v)`.
- `MetricWeakParaF.proposition_2_2`: Proposition 2.2 (`\label{lem6.1}`, eq. `\eqref{3.1}`).
- `MetricWeakParaF.N5_skew`, `MetricWeakParaF.N5_congr_of_apply_eq`,
  `MetricWeakParaF.N5_smul_first`, `MetricWeakParaF.N5_smul_second`,
  `MetricWeakParaF.N5_smul_third`: skew-symmetry and full `C^∞`-tensoriality of `N^(5)`.
- `MetricWeakParaF.N5_xi_mid`, `MetricWeakParaF.N5_xi_right`, `MetricWeakParaF.N5_xi_left`,
  `MetricWeakParaF.N5_xi_left_eq_metric_lieDerivEnd_Qtilde`,
  `MetricWeakParaF.N5_xi_left_xi_right`, `MetricWeakParaF.N5_xi_left_xi_mid`: Remark 2.1.
- `MetricWeakParaF.corollary_2_1_covDerivF`, `MetricWeakParaF.corollary_2_1_covDerivF_xi`,
  `MetricWeakParaF.corollary_2_1`: Corollary 2.1.

## Source correspondence

- `main.tex` (`arXiv:2306.03062`), Section 2:
  Proposition 2.2, Remark 2.1 (`\eqref{KK}`), Corollary 2.1.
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

/-! ### 1. Algebraic Identities (`\eqref{XZ}` and `Φ(f u, f v)`) -/

omit [FiniteDimensional ℝ E] in
/-- Eq. `\eqref{XZ}` (`main.tex:636`):
`g(u, v) = -Φ(f u, v) + ∑ i, η^i(u) η^i(v) - g(u, Q̃ v)`. -/
theorem metric_eq_neg_Phi_f_add_sum_sub_Qtilde (x : M) (u v : TangentSpace I x) :
    S.metric x u v =
      -S.Phi x (S.f x u) v + (∑ i : Fin p, S.η i x u * S.η i x v) -
        S.metric x u (S.Qtilde x v) := by
  have h := S.metric_f_f' x u v
  rw [Phi_def, Qtilde_apply, map_sub]
  linarith

omit [FiniteDimensional ℝ E] in
/-- Key `Q̃`-correction identity: `Φ(f u, f v) = -Φ(u, v) + g(f u, Q̃ v)`. -/
theorem Phi_f_f (x : M) (u v : TangentSpace I x) :
    S.Phi x (S.f x u) (S.f x v) = -S.Phi x u v + S.metric x (S.f x u) (S.Qtilde x v) := by
  rw [Phi_def, Phi_def, S.f_apply_f, map_sub, map_sum, Qtilde_apply, map_sub]
  have hsum : (∑ i : Fin p, S.metric x (S.f x u) (S.η i x v • S.ξ i x)) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by rw [map_smul, smul_eq_mul, S.metric_apply_ξ, S.η_f, mul_zero]
  rw [hsum, sub_zero, S.metric_f_left x u v]
  ring

/-! ### 2. Proposition 2.2 (`\label{lem6.1}`, Eq. `\eqref{3.1}`) -/

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_Phi_f_f {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    mvfderiv I (fun y ↦ S.Phi y (S.f y (Y y)) (S.f y (Z y))) x (X x) =
      -mvfderiv I (fun y ↦ S.Phi y (Y y) (Z y)) x (X x) +
        mvfderiv I (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) x (X x) := by
  have hfun : (fun y ↦ S.Phi y (S.f y (Y y)) (S.f y (Z y))) =
      -(fun y ↦ S.Phi y (Y y) (Z y)) +
        (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) :=
    funext fun y ↦ S.Phi_f_f y (Y y) (Z y)
  have h1 : MDiffAt (fun y ↦ S.Phi y (Y y) (Z y)) x := by
    simp_rw [Phi_def]; exact S.metric.mdifferentiableAt_apply hY (S.mdifferentiableAt_f_apply hZ)
  have h2 : MDiffAt (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) x :=
    S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_f_apply hY)
      (S.mdifferentiableAt_Qtilde_apply hZ)
  rw [hfun, mvfderiv_add h1.neg h2, mvfderiv_neg]
  simp only [add_apply, neg_apply]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
private theorem mvfderiv_finset_sum {α : Type*} (s : Finset α) (φ : α → M → ℝ) {x : M}
    (hφ : ∀ i ∈ s, MDiffAt (φ i) x) (w : TangentSpace I x) :
    MDiffAt (fun y ↦ ∑ i ∈ s, φ i y) x ∧
      mvfderiv I (fun y ↦ ∑ i ∈ s, φ i y) x w = ∑ i ∈ s, mvfderiv I (φ i) x w := by
  induction s using Finset.cons_induction with
  | empty =>
    simp only [Finset.sum_empty]
    exact ⟨mdifferentiableAt_const, by rw [mvfderiv_const, zero_apply]⟩
  | cons a t ha ih =>
    obtain ⟨hmd_t, hmv_t⟩ := ih (fun i hi ↦ hφ i (Finset.mem_cons_of_mem hi))
    have hmd_a : MDiffAt (φ a) x := hφ a (Finset.mem_cons_self a t)
    have hfun : (fun y ↦ ∑ i ∈ Finset.cons a t ha, φ i y) = φ a + fun y ↦ ∑ i ∈ t, φ i y :=
      funext fun y ↦ Finset.sum_cons ha
    rw [hfun]
    refine ⟨hmd_a.add hmd_t, ?_⟩
    rw [mvfderiv_add hmd_a hmd_t, add_apply, Finset.sum_cons, hmv_t]

omit [FiniteDimensional ℝ E] in
private theorem mvfderiv_metric_expand {U V : Π y : M, TangentSpace I y} {x : M}
    (hU : MDiffAt (T% U) x) (hV : MDiffAt (T% V) x) (w : TangentSpace I x) :
    mvfderiv I (fun y ↦ S.metric y (U y) (V y)) x w =
      -mvfderiv I (fun y ↦ S.Phi y (S.f y (U y)) (V y)) x w +
        (∑ i : Fin p, (mvfderiv I (fun y ↦ S.η i y (U y)) x w * S.η i x (V x) +
          S.η i x (U x) * mvfderiv I (fun y ↦ S.η i y (V y)) x w)) -
        mvfderiv I (fun y ↦ S.metric y (U y) (S.Qtilde y (V y))) x w := by
  have hfun : (fun y ↦ S.metric y (U y) (V y)) =
      (-(fun y ↦ S.Phi y (S.f y (U y)) (V y)) +
        fun y ↦ ∑ i : Fin p, S.η i y (U y) * S.η i y (V y)) -
        (fun y ↦ S.metric y (U y) (S.Qtilde y (V y))) :=
    funext fun y ↦ S.metric_eq_neg_Phi_f_add_sum_sub_Qtilde y (U y) (V y)
  have h1 : MDiffAt (fun y ↦ S.Phi y (S.f y (U y)) (V y)) x := by
    simp_rw [Phi_def]
    exact S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_f_apply hU)
      (S.mdifferentiableAt_f_apply hV)
  have hprod : ∀ i : Fin p, MDiffAt (fun y ↦ S.η i y (U y) * S.η i y (V y)) x := fun i ↦
    (S.mdifferentiableAt_η_apply i hU).mul (S.mdifferentiableAt_η_apply i hV)
  obtain ⟨h2, hmv_sum⟩ := mvfderiv_finset_sum Finset.univ
    (fun i y ↦ S.η i y (U y) * S.η i y (V y)) (fun i _ ↦ hprod i) w
  have h3 : MDiffAt (fun y ↦ S.metric y (U y) (S.Qtilde y (V y))) x :=
    S.metric.mdifferentiableAt_apply hU (S.mdifferentiableAt_Qtilde_apply hV)
  rw [hfun, mvfderiv_sub (h1.neg.add h2) h3, sub_apply, mvfderiv_add h1.neg h2, add_apply,
    mvfderiv_neg, neg_apply, hmv_sum]
  congr 1; congr 1
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change mvfderiv I ((fun y ↦ S.η i y (U y)) * (fun y ↦ S.η i y (V y))) x w = _
  rw [mvfderiv_mul (S.mdifferentiableAt_η_apply i hU) (S.mdifferentiableAt_η_apply i hV),
    add_apply, smul_apply, smul_apply, smul_eq_mul, smul_eq_mul]
  ring

/-- **Proposition 2.2 (`\label{lem6.1}`, eq. `\eqref{3.1}`)**: Covariant derivative formula for
`f` on any metric weak para-`f`-manifold (with the repaired tensor `N^(5)`). -/
theorem proposition_2_2 {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    2 * S.metric x (S.covDerivF X Y x) (Z x) =
      -3 * S.dPhi X (fun y ↦ S.f y (Y y)) (fun y ↦ S.f y (Z y)) x - 3 * S.dPhi X Y Z x -
        S.metric x (S.N1 Y Z x) (S.f x (X x)) +
        ∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
          2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
          2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x)) +
        S.N5 X Y Z x := by
  have hfY := S.mdifferentiableAt_f_apply hY
  have hfZ := S.mdifferentiableAt_f_apply hZ
  have hLHS : 2 * S.metric x (S.covDerivF X Y x) (Z x) =
      S.metric.koszul X (fun y ↦ S.f y (Y y)) Z x +
        S.metric.koszul X Y (fun y ↦ S.f y (Z y)) x := by
    rw [covDerivF_def, map_sub, sub_apply, S.metric_f_left,
      ← S.metric.two_apply_leviCivitaConnection_eq_koszul hX hfY hZ,
      ← S.metric.two_apply_leviCivitaConnection_eq_koszul hX hY hfZ, ← cov_def]
    ring
  rw [hLHS, S.metric.koszul_apply, S.metric.koszul_apply]
  have hXcancel : mvfderiv I (fun y ↦ S.metric y (S.f y (Y y)) (Z y)) x (X x) +
      mvfderiv I (fun y ↦ S.metric y (Y y) (S.f y (Z y))) x (X x) = 0 := by
    have hfun : (fun y ↦ S.metric y (S.f y (Y y)) (Z y)) =
        -(fun y ↦ S.metric y (Y y) (S.f y (Z y))) := funext fun y ↦ S.metric_f_left y (Y y) (Z y)
    rw [hfun, mvfderiv_neg, neg_apply]; ring
  have hZPhi : mvfderiv I (fun y ↦ S.metric y (X y) (S.f y (Y y))) x (Z x) =
      mvfderiv I (fun y ↦ S.Phi y (X y) (Y y)) x (Z x) := by
    simp_rw [Phi_def]
  have hYPhi : mvfderiv I (fun y ↦ S.metric y (S.f y (Z y)) (X y)) x (Y x) =
      -mvfderiv I (fun y ↦ S.Phi y (Z y) (X y)) x (Y x) := by
    have hfun : (fun y ↦ S.metric y (S.f y (Z y)) (X y)) =
        -(fun y ↦ S.Phi y (Z y) (X y)) := funext fun y ↦ by
      rw [Pi.neg_apply, Phi_def, S.metric_f_left]
    rw [hfun, mvfderiv_neg, neg_apply]
  have hXZ := S.mvfderiv_metric_expand hX hZ (S.f x (Y x))
  have hXY := S.mvfderiv_metric_expand hX hY (S.f x (Z x))
  have hZ_X : mvfderiv I (fun y ↦ S.metric y (Z y) (X y)) x (S.f x (Y x)) =
      mvfderiv I (fun y ↦ S.metric y (X y) (Z y)) x (S.f x (Y x)) := by
    have hfun : (fun y ↦ S.metric y (Z y) (X y)) = fun y ↦ S.metric y (X y) (Z y) :=
      funext fun y ↦ S.metric.apply_comm y (Z y) (X y)
    rw [hfun]
  have hX_fY : mvfderiv I (fun y ↦ S.Phi y (S.f y (X y)) (Z y)) x (S.f x (Y x)) =
      mvfderiv I (fun y ↦ S.Phi y (S.f y (Z y)) (X y)) x (S.f x (Y x)) := by
    have hfun : (fun y ↦ S.Phi y (S.f y (X y)) (Z y)) =
        fun y ↦ S.Phi y (S.f y (Z y)) (X y) := funext fun y ↦ by
      rw [Phi_def, Phi_def, S.metric.apply_comm]
    rw [hfun]
  have hX_fZ : mvfderiv I (fun y ↦ S.Phi y (S.f y (X y)) (Y y)) x (S.f x (Z x)) =
      -mvfderiv I (fun y ↦ S.Phi y (X y) (S.f y (Y y))) x (S.f x (Z x)) := by
    have hfun : (fun y ↦ S.Phi y (S.f y (X y)) (Y y)) =
        -(fun y ↦ S.Phi y (X y) (S.f y (Y y))) := funext fun y ↦ by
      rw [Pi.neg_apply, Phi_def, Phi_def, S.metric_f_left]
    rw [hfun, mvfderiv_neg, neg_apply]
  have hPhi_fX_Z : S.Phi x (S.f x (mlieBracket I X (fun y ↦ S.f y (Y y)) x)) (Z x) =
      -S.Phi x (mlieBracket I X (fun y ↦ S.f y (Y y)) x) (S.f x (Z x)) := by
    rw [Phi_def, Phi_def, S.metric_f_left]
  have hb1 := S.metric_eq_neg_Phi_f_add_sum_sub_Qtilde x
    (mlieBracket I X (fun y ↦ S.f y (Y y)) x) (Z x)
  have hb2 := S.metric_eq_neg_Phi_f_add_sum_sub_Qtilde x
    (mlieBracket I (fun y ↦ S.f y (Y y)) Z x) (X x)
  have hb3 := S.metric_eq_neg_Phi_f_add_sum_sub_Qtilde x
    (mlieBracket I X (fun y ↦ S.f y (Z y)) x) (Y x)
  have hb4 := S.metric_eq_neg_Phi_f_add_sum_sub_Qtilde x
    (mlieBracket I Y (fun y ↦ S.f y (Z y)) x) (X x)
  have hN1_exp : S.metric x (S.N1 Y Z x) (S.f x (X x)) =
      S.Phi x (mlieBracket I Y Z x) (X x) -
        S.metric x (S.f x (mlieBracket I Y Z x)) (S.Qtilde x (X x)) +
        S.Phi x (mlieBracket I (fun y ↦ S.f y (Y y)) (fun y ↦ S.f y (Z y)) x) (X x) -
        S.Phi x (S.f x (mlieBracket I (fun y ↦ S.f y (Y y)) Z x)) (X x) -
        S.Phi x (S.f x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x)) (X x) := by
    rw [N1_def, nijenhuis_def, map_sub, sub_apply, map_sub, sub_apply, map_sub, sub_apply,
      map_add, add_apply, map_sum, FunLike.coe_sum, Finset.sum_apply]
    have hsum0 : (∑ i : Fin p, S.metric x ((2 * S.dEta i Y Z x) • S.ξ i x) (S.f x (X x))) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by
        rw [map_smul, smul_apply, smul_eq_mul, S.metric_ξ_apply, S.η_f, mul_zero]
    have hf2 : S.metric x (S.f x (S.f x (mlieBracket I Y Z x))) (S.f x (X x)) =
        S.Phi x (mlieBracket I Y Z x) (X x) -
          S.metric x (S.f x (mlieBracket I Y Z x)) (S.Qtilde x (X x)) := by
      rw [S.metric_f_f', Phi_def]
      have hs : (∑ i : Fin p, S.η i x (S.f x (mlieBracket I Y Z x)) * S.η i x (X x)) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ by rw [S.η_f, zero_mul]
      rw [hs, add_zero, S.Qtilde_apply, map_sub, S.metric_f_left x (mlieBracket I Y Z x) (X x)]
      ring
    rw [hsum0, sub_zero, hf2, ← Phi_def, ← Phi_def, ← Phi_def]
  have hPhi_f_f := S.mvfderiv_Phi_f_f hY hZ (X := X)
  have hN2_sum : ∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x)) =
      ∑ i : Fin p, (mvfderiv I (fun y ↦ S.η i y (Z y)) x (S.f x (Y x)) * S.η i x (X x) -
        S.η i x (mlieBracket I (fun y ↦ S.f y (Y y)) Z x) * S.η i x (X x) -
        mvfderiv I (fun y ↦ S.η i y (Y y)) x (S.f x (Z x)) * S.η i x (X x) +
        S.η i x (mlieBracket I (fun y ↦ S.f y (Z y)) Y x) * S.η i x (X x) +
        mvfderiv I (fun y ↦ S.η i y (X y)) x (S.f x (Y x)) * S.η i x (Z x) -
        S.η i x (mlieBracket I (fun y ↦ S.f y (Y y)) X x) * S.η i x (Z x) -
        mvfderiv I (fun y ↦ S.η i y (X y)) x (S.f x (Z x)) * S.η i x (Y x) +
        S.η i x (mlieBracket I (fun y ↦ S.f y (Z y)) X x) * S.η i x (Y x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hzY : (fun y ↦ S.η i y (S.f y (Y y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_f y i (Y y)
    have hzZ : (fun y ↦ S.η i y (S.f y (Z y))) = fun _ ↦ (0 : ℝ) := funext fun y ↦ S.η_f y i (Z y)
    rw [N2_def, lieDerivEta_def, lieDerivEta_def, dEta_def, dEta_def, hzY, hzZ,
      mvfderiv_const, zero_apply]
    ring
  have hsum_combine :
      (∑ i : Fin p, (mvfderiv I (fun y ↦ S.η i y (X y)) x (S.f x (Y x)) * S.η i x (Z x) +
          S.η i x (X x) * mvfderiv I (fun y ↦ S.η i y (Z y)) x (S.f x (Y x)))) -
        (∑ i : Fin p, (mvfderiv I (fun y ↦ S.η i y (X y)) x (S.f x (Z x)) * S.η i x (Y x) +
          S.η i x (X x) * mvfderiv I (fun y ↦ S.η i y (Y y)) x (S.f x (Z x)))) +
        (∑ i : Fin p, S.η i x (mlieBracket I X (fun y ↦ S.f y (Y y)) x) * S.η i x (Z x)) -
        (∑ i : Fin p, S.η i x (mlieBracket I (fun y ↦ S.f y (Y y)) Z x) * S.η i x (X x)) -
        (∑ i : Fin p, S.η i x (mlieBracket I X (fun y ↦ S.f y (Z y)) x) * S.η i x (Y x)) -
        (∑ i : Fin p, S.η i x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x) * S.η i x (X x)) =
      ∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
        2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
        2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x)) := by
    rw [hN2_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mlieBracket_swap_apply (V := X) (W := fun y ↦ S.f y (Y y)),
      mlieBracket_swap_apply (V := X) (W := fun y ↦ S.f y (Z y)),
      mlieBracket_swap_apply (V := Y) (W := fun y ↦ S.f y (Z y)),
      map_neg, map_neg, map_neg]
    ring
  rw [dPhi_def, dPhi_def, hPhi_f_f, N5_def, N5Paper_def, hN1_exp, ← hsum_combine,
    hZ_X, hXZ, hXY, hX_fY, hX_fZ, hZPhi, hYPhi, hb1, hb2, hb3, hb4, hPhi_fX_Z]
  have hbr_sw1 : S.Phi x (S.f x (mlieBracket I X (fun y ↦ S.f y (Z y)) x)) (Y x) =
      S.Phi x (mlieBracket I (fun y ↦ S.f y (Z y)) X x) (S.f x (Y x)) := by
    rw [mlieBracket_swap_apply (V := fun y ↦ S.f y (Z y)), Phi_def, Phi_def,
      map_neg, neg_apply, S.metric_f_left]
  have hbr_sw4 : S.metric x (mlieBracket I X Z x) (S.f x (Y x)) =
      -S.Phi x (mlieBracket I Z X x) (Y x) := by
    rw [mlieBracket_swap_apply (V := X), Phi_def, map_neg, neg_apply]
  have hbr_sw5 : S.metric x (mlieBracket I X Y x) (S.f x (Z x)) =
      S.Phi x (mlieBracket I X Y x) (Z x) := by rw [Phi_def]
  have hbr_sw6 : S.metric x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x -
      mlieBracket I Z (fun y ↦ S.f y (Y y)) x - S.f x (mlieBracket I Y Z x)) (S.Qtilde x (X x)) =
      S.metric x (mlieBracket I Y (fun y ↦ S.f y (Z y)) x) (S.Qtilde x (X x)) +
        S.metric x (mlieBracket I (fun y ↦ S.f y (Y y)) Z x) (S.Qtilde x (X x)) -
        S.metric x (S.f x (mlieBracket I Y Z x)) (S.Qtilde x (X x)) := by
    rw [mlieBracket_swap_apply (V := Z) (W := fun y ↦ S.f y (Y y))]
    simp only [map_sub, map_neg, sub_apply, neg_apply]; ring
  rw [hbr_sw1, hbr_sw4, hbr_sw5, hbr_sw6]
  linarith

/-! ### 3. Skew-Symmetry and `C^∞`-Tensoriality of `N^(5)` -/

omit [FiniteDimensional ℝ E] in
/-- Skew-symmetry of `N^(5)` in its last two arguments: `N^(5)(X, Z, Y) = -N^(5)(X, Y, Z)`. -/
theorem N5_skew {X Y Z : Π y : M, TangentSpace I y} {x : M} :
    S.N5 X Z Y x = -S.N5 X Y Z x := by
  have hpair : (fun y ↦ S.metric y (S.f y (Z y)) (S.Qtilde y (Y y))) =
      -(fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) := funext fun y ↦ by
    rw [Pi.neg_apply, S.metric_f_left, ← S.Qtilde_f_comm, ← S.metric_Qtilde_left,
      S.metric.apply_comm]
  rw [N5_def, N5_def, N5Paper_def, N5Paper_def, hpair, mvfderiv_neg, neg_apply,
    mlieBracket_swap_apply (V := Z) (W := Y)]
  simp only [map_neg, map_sub, neg_apply, sub_apply]
  ring

/-- Pointwise tensoriality of `N^(5)`: `N^(5)(X, Y, Z)` at `x` depends only on `X x`, `Y x`,
and `Z x`. -/
theorem N5_congr_of_apply_eq {X X' Y Y' Z Z' : Π y : M, TangentSpace I y} {x : M}
    (hX : MDiffAt (T% X) x) (hX' : MDiffAt (T% X') x)
    (hY : MDiffAt (T% Y) x) (hY' : MDiffAt (T% Y') x)
    (hZ : MDiffAt (T% Z) x) (hZ' : MDiffAt (T% Z') x)
    (hxX : X x = X' x) (hxY : Y x = Y' x) (hxZ : Z x = Z' x) :
    S.N5 X Y Z x = S.N5 X' Y' Z' x := by
  have hp1 := S.proposition_2_2 hX hY hZ
  have hp2 := S.proposition_2_2 hX' hY' hZ'
  have hcov : S.covDerivF X Y x = S.covDerivF X' Y' x := by
    rw [S.covDerivF_eq_tensor hY, S.covDerivF_eq_tensor hY', hxX, hxY]
  have hdPhi1 : 3 * S.dPhi X Y Z x = 3 * S.dPhi X' Y' Z' x := by
    rw [← S.mextDeriv_PhiForm_eq_three_mul_dPhi hX hY hZ,
      ← S.mextDeriv_PhiForm_eq_three_mul_dPhi hX' hY' hZ', hxX, hxY, hxZ]
  have hdPhi2 : 3 * S.dPhi X (fun y ↦ S.f y (Y y)) (fun y ↦ S.f y (Z y)) x =
      3 * S.dPhi X' (fun y ↦ S.f y (Y' y)) (fun y ↦ S.f y (Z' y)) x := by
    rw [← S.mextDeriv_PhiForm_eq_three_mul_dPhi hX (S.mdifferentiableAt_f_apply hY)
        (S.mdifferentiableAt_f_apply hZ),
      ← S.mextDeriv_PhiForm_eq_three_mul_dPhi hX' (S.mdifferentiableAt_f_apply hY')
        (S.mdifferentiableAt_f_apply hZ'), hxX, hxY, hxZ]
  have hdEta : ∀ (i : Fin p) {A A' B B' : Π y : M, TangentSpace I y},
      MDiffAt (T% A) x → MDiffAt (T% A') x → MDiffAt (T% B) x → MDiffAt (T% B') x →
      A x = A' x → B x = B' x → 2 * S.dEta i A B x = 2 * S.dEta i A' B' x :=
    fun i {_ _ _ _} hA hA' hB hB' eA eB ↦ by
      rw [← S.mextDeriv_etaForm_eq_two_mul_dEta i hA hB,
        ← S.mextDeriv_etaForm_eq_two_mul_dEta i hA' hB', eA, eB]
  have hN1 : S.N1 Y Z x = S.N1 Y' Z' x := by
    rw [N1_def, N1_def, S.nijenhuis_eq_covDerivF hY hZ, S.nijenhuis_eq_covDerivF hY' hZ',
      S.covDerivF_eq_tensor (X := Z) hY,
      S.covDerivF_eq_tensor (X := fun y ↦ S.f y (Z y)) hY,
      S.covDerivF_eq_tensor (X := Y) hZ,
      S.covDerivF_eq_tensor (X := fun y ↦ S.f y (Y y)) hZ,
      S.covDerivF_eq_tensor (X := Z') hY',
      S.covDerivF_eq_tensor (X := fun y ↦ S.f y (Z' y)) hY',
      S.covDerivF_eq_tensor (X := Y') hZ',
      S.covDerivF_eq_tensor (X := fun y ↦ S.f y (Y' y)) hZ',
      hxY, hxZ]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [hdEta i hY hY' hZ hZ' hxY hxZ]
  have hsum : (∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x))) =
      ∑ i : Fin p, (S.N2 i Y' Z' x * S.η i x (X' x) +
        2 * S.dEta i (fun y ↦ S.f y (Y' y)) X' x * S.η i x (Z' x) -
        2 * S.dEta i (fun y ↦ S.f y (Z' y)) X' x * S.η i x (Y' x)) := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.N2_eq_two_dEta, S.N2_eq_two_dEta,
      hdEta i (S.mdifferentiableAt_f_apply hY) (S.mdifferentiableAt_f_apply hY') hZ hZ'
        (congrArg (S.f x) hxY) hxZ,
      hdEta i (S.mdifferentiableAt_f_apply hZ) (S.mdifferentiableAt_f_apply hZ') hY hY'
        (congrArg (S.f x) hxZ) hxY,
      hdEta i (S.mdifferentiableAt_f_apply hY) (S.mdifferentiableAt_f_apply hY') hX hX'
        (congrArg (S.f x) hxY) hxX,
      hdEta i (S.mdifferentiableAt_f_apply hZ) (S.mdifferentiableAt_f_apply hZ') hX hX'
        (congrArg (S.f x) hxZ) hxX, hxX, hxY, hxZ]
  rw [hsum, hcov, hN1, hxX, hxZ] at hp1
  linarith

/-- `C^∞`-linearity of `N^(5)` in its first argument: `N^(5)(φ • X, Y, Z) = φ • N^(5)(X, Y, Z)`. -/
theorem N5_smul_first {φ : M → ℝ} {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hφ : MDiffAt φ x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    S.N5 (φ • X) Y Z x = φ x * S.N5 X Y Z x := by
  have h1 : S.N5 (φ • X) Y Z x = S.N5 (φ x • X) Y Z x :=
    S.N5_congr_of_apply_eq (hφ.smul_section hX)
      ((mdifferentiableAt_const (c := φ x)).smul_section hX)
      hY hY hZ hZ rfl rfl rfl
  rw [h1, N5_def, N5_def, N5Paper_def, N5Paper_def]
  have hsc (W : Π y : M, TangentSpace I y) :
      (fun y ↦ S.metric y ((φ x • X) y) (S.Qtilde y (W y))) =
        fun y ↦ φ x • S.metric y (X y) (S.Qtilde y (W y)) :=
    funext fun y ↦ by simp [Pi.smul_apply, map_smul, smul_apply]
  have hbr (W : Π y : M, TangentSpace I y) :
      mlieBracket I (φ x • X) W x = φ x • mlieBracket I X W x :=
    mlieBracket_const_smul_left hX
  rw [hsc Y, hsc Z, mvfderiv_const_smul (S.metric.mdifferentiableAt_apply hX
      (S.mdifferentiableAt_Qtilde_apply hY)),
    mvfderiv_const_smul (S.metric.mdifferentiableAt_apply hX
      (S.mdifferentiableAt_Qtilde_apply hZ)),
    hbr (fun y ↦ S.f y (Z y)), hbr (fun y ↦ S.f y (Y y))]
  simp only [Pi.smul_apply, smul_apply, map_smul, smul_eq_mul]
  ring

/-- `C^∞`-linearity of `N^(5)` in its second argument: `N^(5)(X, φ • Y, Z) = φ • N^(5)(X, Y, Z)`. -/
theorem N5_smul_second {φ : M → ℝ} {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hφ : MDiffAt φ x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    S.N5 X (φ • Y) Z x = φ x * S.N5 X Y Z x := by
  have h1 : S.N5 X (φ • Y) Z x = S.N5 X (φ x • Y) Z x :=
    S.N5_congr_of_apply_eq hX hX (hφ.smul_section hY)
      ((mdifferentiableAt_const (c := φ x)).smul_section hY)
      hZ hZ rfl rfl rfl
  rw [h1, N5_def, N5_def, N5Paper_def, N5Paper_def]
  have hfY : (fun y ↦ S.f y ((φ x • Y) y)) = φ x • (fun y ↦ S.f y (Y y)) :=
    funext fun y ↦ by simp [Pi.smul_apply, map_smul]
  have hsc1 : (fun y ↦ S.metric y (X y) (S.Qtilde y ((φ x • Y) y))) =
      fun y ↦ φ x • S.metric y (X y) (S.Qtilde y (Y y)) :=
    funext fun y ↦ by simp [Pi.smul_apply, map_smul]
  have hsc2 : (fun y ↦ S.metric y (S.f y ((φ x • Y) y)) (S.Qtilde y (Z y))) =
      fun y ↦ φ x • S.metric y (S.f y (Y y)) (S.Qtilde y (Z y)) :=
    funext fun y ↦ by simp [Pi.smul_apply, map_smul, smul_apply]
  rw [hfY, hsc1, hsc2,
    mvfderiv_const_smul (S.metric.mdifferentiableAt_apply hX
      (S.mdifferentiableAt_Qtilde_apply hY)),
    mvfderiv_const_smul (S.metric.mdifferentiableAt_apply (S.mdifferentiableAt_f_apply hY)
      (S.mdifferentiableAt_Qtilde_apply hZ)),
    mlieBracket_const_smul_right (S.mdifferentiableAt_f_apply hY),
    mlieBracket_const_smul_left hY,
    mlieBracket_const_smul_right (S.mdifferentiableAt_f_apply hY),
    mlieBracket_const_smul_left hY]
  simp only [Pi.smul_apply, smul_apply, map_smul, map_sub, sub_apply, smul_eq_mul]
  ring

/-- `C^∞`-linearity of `N^(5)` in its third argument: `N^(5)(X, Y, φ • Z) = φ • N^(5)(X, Y, Z)`. -/
theorem N5_smul_third {φ : M → ℝ} {X Y Z : Π y : M, TangentSpace I y} {x : M}
    (hφ : MDiffAt φ x) (hX : MDiffAt (T% X) x) (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x) :
    S.N5 X Y (φ • Z) x = φ x * S.N5 X Y Z x := by
  rw [← neg_inj, ← S.N5_skew, S.N5_smul_second hφ hX hZ hY, S.N5_skew]
  ring

/-! ### 4. Remark 2.1 (`\eqref{KK}`) -/

omit [FiniteDimensional ℝ E] in
/-- Remark 2.1, part 1 (`\eqref{KK}`): `N^(5)(X, ξ_i, Z) = g(N^(3)_i(Z), Q̃ X)`. -/
theorem N5_xi_mid (X Z : Π y : M, TangentSpace I y) (i : Fin p) (x : M) :
    S.N5 X (S.ξ i) Z x = S.metric x (S.N3 i Z x) (S.Qtilde x (X x)) := by
  have hz1 : (fun y ↦ S.metric y (X y) (S.Qtilde y (S.ξ i y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.Qtilde_ξ, map_zero]
  have hz2 : (fun y ↦ S.metric y (S.f y (S.ξ i y)) (S.Qtilde y (Z y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.f_ξ, map_zero, zero_apply]
  have hfξ : (fun y ↦ S.f y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ S.f_ξ y i
  rw [N5_def, N5Paper_def, hz1, hz2, hfξ, mvfderiv_const, S.f_ξ, S.Qtilde_ξ,
    mlieBracket_zero_right, mlieBracket_zero_right, Pi.zero_apply, N3_def]
  simp only [map_sub, map_zero, zero_apply, sub_zero, add_zero, zero_add]

omit [FiniteDimensional ℝ E] in
/-- Remark 2.1, part 2 (`\eqref{KK}`): `N^(5)(X, Z, ξ_i) = -g(N^(3)_i(Z), Q̃ X)`. -/
theorem N5_xi_right (X Z : Π y : M, TangentSpace I y) (i : Fin p) (x : M) :
    S.N5 X Z (S.ξ i) x = -S.metric x (S.N3 i Z x) (S.Qtilde x (X x)) := by
  have hz1 : (fun y ↦ S.metric y (X y) (S.Qtilde y (S.ξ i y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.Qtilde_ξ, map_zero]
  have hz2 : (fun y ↦ S.metric y (S.f y (Z y)) (S.Qtilde y (S.ξ i y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.Qtilde_ξ, map_zero]
  have hfξ : (fun y ↦ S.f y (S.ξ i y)) = (0 : Π y : M, TangentSpace I y) :=
    funext fun y ↦ S.f_ξ y i
  rw [N5_def, N5Paper_def, hz1, hz2, hfξ, mvfderiv_const, S.f_ξ, S.Qtilde_ξ,
    mlieBracket_zero_right, mlieBracket_zero_right, Pi.zero_apply, N3_def,
    mlieBracket_swap_apply (V := Z) (W := S.ξ i)]
  simp only [map_neg, map_sub, map_zero, zero_apply, zero_sub, sub_zero, add_zero, neg_apply,
    sub_apply]
  ring

omit [FiniteDimensional ℝ E] in
/-- Remark 2.1, part 3 (repaired `\eqref{KK}`):
`N^(5)(ξ_i, Y, Z) = g([ξ_i, f Z], Q̃ Y) - g([ξ_i, f Y], Q̃ Z) + ξ_i(g(f Y, Q̃ Z))`. -/
theorem N5_xi_left (i : Fin p) (Y Z : Π y : M, TangentSpace I y) (x : M) :
    S.N5 (S.ξ i) Y Z x =
      S.metric x (mlieBracket I (S.ξ i) (fun y ↦ S.f y (Z y)) x) (S.Qtilde x (Y x)) -
        S.metric x (mlieBracket I (S.ξ i) (fun y ↦ S.f y (Y y)) x) (S.Qtilde x (Z x)) +
        mvfderiv I (fun y ↦ S.metric y (S.f y (Y y)) (S.Qtilde y (Z y))) x (S.ξ i x) := by
  have hz1 : (fun y ↦ S.metric y (S.ξ i y) (S.Qtilde y (Y y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.metric_ξ_apply, S.η_Qtilde]
  have hz2 : (fun y ↦ S.metric y (S.ξ i y) (S.Qtilde y (Z y))) = fun _ ↦ (0 : ℝ) :=
    funext fun y ↦ by rw [S.metric_ξ_apply, S.η_Qtilde]
  rw [N5_def, N5Paper_def, hz1, hz2, mvfderiv_const, S.Qtilde_ξ]
  simp only [zero_apply, map_zero, sub_zero, zero_add, add_zero]

/-- When `ξ_i` is Killing and `N^(3)_i = 0`, `N^(5)(ξ_i, Y, Z) = g(f Y, (𝓛_{ξ_i} Q̃) Z)`. -/
theorem N5_xi_left_eq_metric_lieDerivEnd_Qtilde (i : Fin p)
    (hKill : S.metric.IsKillingField S.cov (S.ξ i))
    {Y Z : Π y : M, TangentSpace I y} {x : M}
    (hY : MDiffAt (T% Y) x) (hZ : MDiffAt (T% Z) x)
    (hN3Y : S.N3 i Y x = 0) (hN3Z : S.N3 i Z x = 0) :
    S.N5 (S.ξ i) Y Z x = S.metric x (S.f x (Y x)) (lieDerivEnd I S.Qtilde (S.ξ i) Z x) := by
  have hLg := S.isLeviCivitaConnection.lieDerivMetric_eq_mvfderiv
    (S.mdifferentiableAt_ξ i x) (S.mdifferentiableAt_f_apply hY)
    (S.mdifferentiableAt_Qtilde_apply hZ)
  have hKill_x := (S.metric.isKillingField_iff S.cov (S.ξ i)).mp hKill x
  rw [hKill_x, LinearMap.zero_apply, LinearMap.zero_apply] at hLg
  have hbrY : mlieBracket I (S.ξ i) (fun y ↦ S.f y (Y y)) x =
      S.f x (mlieBracket I (S.ξ i) Y x) := by
    rw [N3_def] at hN3Y; exact sub_eq_zero.mp hN3Y
  have hbrZ : mlieBracket I (S.ξ i) (fun y ↦ S.f y (Z y)) x =
      S.f x (mlieBracket I (S.ξ i) Z x) := by
    rw [N3_def] at hN3Z; exact sub_eq_zero.mp hN3Z
  rw [S.N5_xi_left, lieDerivEnd_def, map_sub, hbrZ]
  have h1 : S.metric x (S.f x (mlieBracket I (S.ξ i) Z x)) (S.Qtilde x (Y x)) =
      -S.metric x (S.f x (Y x)) (S.Qtilde x (mlieBracket I (S.ξ i) Z x)) := by
    rw [S.metric_f_left, ← S.Qtilde_f_comm, ← S.metric_Qtilde_left, S.metric.apply_comm]
  rw [h1]
  linarith

omit [FiniteDimensional ℝ E] in
/-- Remark 2.1, part 4 (`\eqref{KK}`): `N^(5)(ξ_i, Y, ξ_j) = 0`. -/
theorem N5_xi_left_xi_right (i j : Fin p) (Y : Π y : M, TangentSpace I y) (x : M) :
    S.N5 (S.ξ i) Y (S.ξ j) x = 0 := by
  rw [S.N5_xi_right, S.Qtilde_ξ, map_zero, neg_zero]

omit [FiniteDimensional ℝ E] in
/-- Remark 2.1, part 5 (`\eqref{KK}`): `N^(5)(ξ_i, ξ_j, Y) = 0`. -/
theorem N5_xi_left_xi_mid (i j : Fin p) (Y : Π y : M, TangentSpace I y) (x : M) :
    S.N5 (S.ξ i) (S.ξ j) Y x = 0 := by
  rw [S.N5_xi_mid, S.Qtilde_ξ, map_zero]

/-! ### 5. Corollary 2.1 -/

section Corollary21

variable [T2Space M]

/-- Corollary 2.1, eq. `\eqref{3.1A}`: covariant derivative formula on a weak almost
para-`S`-manifold (`[NeZero p]`). -/
theorem corollary_2_1_covDerivF [NeZero p] (hS : S.IsWeakAlmostParaS)
    {X Y Z : Π y : M, TangentSpace I y}
    (hX : CMDiff ∞ (T% X)) (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF X Y x) (Z x) =
      -S.metric x (S.N1 Y Z x) (S.f x (X x)) +
        2 * S.metric x (S.f x (X x)) (S.f x (Y x)) * S.barEta x (Z x) -
        2 * S.metric x (S.f x (X x)) (S.f x (Z x)) * S.barEta x (Y x) +
        S.N5 X Y Z x := by
  have hdPhi := S.isClosedPhi_def.mp (S.isClosedPhi_of_isWeakAlmostParaS hS (0 : Fin p))
  have hS' := S.isWeakAlmostParaS_def.mp hS
  rw [S.proposition_2_2 ((hX x).mdifferentiableAt (by simp)) ((hY x).mdifferentiableAt (by simp))
      ((hZ x).mdifferentiableAt (by simp)),
    hdPhi hX (S.contMDiff_f_apply hY) (S.contMDiff_f_apply hZ) x, hdPhi hX hY hZ x]
  have hsum : (∑ i : Fin p, (S.N2 i Y Z x * S.η i x (X x) +
      2 * S.dEta i (fun y ↦ S.f y (Y y)) X x * S.η i x (Z x) -
      2 * S.dEta i (fun y ↦ S.f y (Z y)) X x * S.η i x (Y x))) =
      2 * S.metric x (S.f x (X x)) (S.f x (Y x)) * S.barEta x (Z x) -
        2 * S.metric x (S.f x (X x)) (S.f x (Z x)) * S.barEta x (Y x) := by
    rw [barEta_def, barEta_def, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [S.N2_eq_zero_of_isWeakAlmostParaS hS i hY hZ x, hS' i (S.contMDiff_f_apply hY) hX x,
      hS' i (S.contMDiff_f_apply hZ) hX x, Phi_def, Phi_def,
      S.metric.apply_comm x (S.f x (Y x)) (S.f x (X x)),
      S.metric.apply_comm x (S.f x (Z x)) (S.f x (X x))]
    ring
  rw [hsum]; ring

/-- Corollary 2.1, eq. `\eqref{3.1AA}`: `2 g((∇_{ξ_i} f) Y, Z) = N^(5)(ξ_i, Y, Z)` on any weak
almost para-`S`-manifold. -/
theorem corollary_2_1_covDerivF_xi (hS : S.IsWeakAlmostParaS) (i : Fin p)
    {Y Z : Π y : M, TangentSpace I y} (hY : CMDiff ∞ (T% Y)) (hZ : CMDiff ∞ (T% Z)) (x : M) :
    2 * S.metric x (S.covDerivF (S.ξ i) Y x) (Z x) = S.N5 (S.ξ i) Y Z x := by
  have : NeZero p := ⟨Fin.pos i |>.ne'⟩
  rw [S.corollary_2_1_covDerivF hS (S.contMDiff_ξ i) hY hZ x, S.f_ξ]
  simp

/-- **Corollary 2.1**: On a weak almost para-`S`-manifold (`[NeZero p]`),
eqs. `\eqref{3.1A}`, `\eqref{3.1AA}`, and `\eqref{6.1e}` hold, and `ker f` is tangent to a totally
geodesic foliation with flat leaves (`K(ξ_i, ξ_j) = 0`). -/
theorem corollary_2_1 [NeZero p] (hS : S.IsWeakAlmostParaS) :
    let _ := S.contMDiffCovariantDerivative
    (∀ ⦃X Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% X) → CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      2 * S.metric x (S.covDerivF X Y x) (Z x) =
        -S.metric x (S.N1 Y Z x) (S.f x (X x)) +
          2 * S.metric x (S.f x (X x)) (S.f x (Y x)) * S.barEta x (Z x) -
          2 * S.metric x (S.f x (X x)) (S.f x (Z x)) * S.barEta x (Y x) +
          S.N5 X Y Z x) ∧
    (∀ (i : Fin p) ⦃Y Z : Π y : M, TangentSpace I y⦄,
      CMDiff ∞ (T% Y) → CMDiff ∞ (T% Z) → ∀ x : M,
      2 * S.metric x (S.covDerivF (S.ξ i) Y x) (Z x) = S.N5 (S.ξ i) Y Z x) ∧
    (∀ (i j : Fin p) (x : M), S.cov (S.ξ j) x (S.ξ i x) = 0) ∧
    IsInvolutiveDistribution I S.kerDist ∧
    S.IsTotallyGeodesicDist S.kerDist ∧
    (∀ (i j : Fin p) (x : M), S.metric.sectionalCurvature S.cov x (S.ξ i x) (S.ξ j x) = 0) := by
  let _ := S.contMDiffCovariantDerivative
  have hcov := S.cov_xi_eq_zero_of_isWeakAlmostParaS hS
  have hinv : IsInvolutiveDistribution I S.kerDist :=
    S.isInvolutiveDistribution_kerDist_of_mlieBracket_xi_mem fun i j x ↦ by
      rw [S.mlieBracket_xi_eq_zero_of_isWeakAlmostParaS hS]; exact Submodule.zero_mem _
  have htg : S.IsTotallyGeodesicDist S.kerDist :=
    S.isTotallyGeodesicDist_kerDist_of_cov_xi_add_eq_zero fun i j x ↦ by
      rw [hcov i j x, hcov j i x, add_zero]
  exact ⟨fun _ _ _ hX hY hZ x ↦ S.corollary_2_1_covDerivF hS hX hY hZ x,
    fun i _ _ hY hZ x ↦ S.corollary_2_1_covDerivF_xi hS i hY hZ x,
    hcov, hinv, htg, S.sectionalCurvature_xi_eq_zero hcov⟩

end Corollary21

end MetricWeakParaF

end Papers.arxiv_2306_03062
