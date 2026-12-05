module

/- Source paper attribution (adapted work):
   Adapted from: V. A. Goloveshkin, A. G. Kudryavtsev, N. N. Myagkov,
   "Solutions of the (3 + 1) dimensional Charney-Obukhov equation for the ocean,
   Part I: case of ``separation'' of variables", arXiv:2305.11893 (v1),
   https://arxiv.org/abs/2305.11893v1. Copyright (c) 2023 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import Papers.arxiv_2305_11893.Defs
public import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Quasi-Geostrophic Potential-Vorticity Transport Form of the Charney–Obukhov Equation

Equivalence of the three-dimensional Laplacian with the sum of pure second coordinate
derivatives (`laplacian_eq_sum_coordinateDeriv`), equivalence at $C^3$ points of the
(3 + 1)-dimensional nonlinear Charney–Obukhov operator `charneyObukhovOp` with its Laplacian
quasi-geostrophic potential-vorticity transport form (`charneyObukhovOp_eq_qgpv_transport`),
openness of traveling-wave preimage domains (`isOpen_travelingWaveDomain`), and horizontal
coordinate-shift invariance (`coordinateDeriv_shift_zero_apply`), from
V. A. Goloveshkin, A. G. Kudryavtsev, and N. N. Myagkov, *Solutions of the (3 + 1) dimensional
Charney-Obukhov equation for the ocean, Part I: case of ``separation'' of variables*
(`arXiv:2305.11893v1`).

## Main declarations

- `Papers.arxiv_2305_11893.laplacian_eq_sum_coordinateDeriv`: identity
  `Δ f w = ∑ i : Fin d, TauCeti.coordinateDeriv [i, i] f w` at $C^2$ points.
- `Papers.arxiv_2305_11893.charneyObukhovOp_eq_qgpv_transport`: QGPV transport
  reformulation of `charneyObukhovOp` at $C^3$ points.
- `Papers.arxiv_2305_11893.isOpen_travelingWaveDomain`: openness of
  `travelingWaveDomain V Ω` for open `Ω ⊆ ℝ²`.
- `Papers.arxiv_2305_11893.coordinateDeriv_shift_zero_apply`: shift invariance of `∂₀` under
  `(q₀, q₁) ↦ (q₀ - V t, q₁)`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2305.11893v1`):
- `\label{eq1}` (lines 57–78): `Papers.arxiv_2305_11893.charneyObukhovOp_eq_qgpv_transport`.
- Traveling-wave coordinates (`\label{eq32}`, lines 376–380):
  `Papers.arxiv_2305_11893.isOpen_travelingWaveDomain`,
  `Papers.arxiv_2305_11893.coordinateDeriv_shift_zero_apply`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_11893

open Filter InnerProductSpace Laplacian Set TauCeti.PDE Topology
open scoped ContDiff

/-! ### 1. Laplacian Coordinate Expansion and QGPV Transport Equivalence -/

section QGPVTransport

/-- At every $C^2$ point `w`, the Euclidean Laplacian `Δ f w` equals the sum of pure second
coordinate derivatives `∑ i : Fin d, TauCeti.coordinateDeriv [i, i] f w`. -/
public theorem laplacian_eq_sum_coordinateDeriv {d : ℕ} {f : EuclideanSpace ℝ (Fin d) → ℝ}
    {w : EuclideanSpace ℝ (Fin d)} (hf : ContDiffAt ℝ 2 f w) :
    Δ f w = ∑ i : Fin d, TauCeti.coordinateDeriv [i, i] f w := by
  have hdf : DifferentiableAt ℝ (fderiv ℝ f) w :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [TauCeti.laplacian_eq_sum_fderiv_fderiv_apply (EuclideanSpace.basisFun (Fin d) ℝ) hdf]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hb : EuclideanSpace.basisFun (Fin d) ℝ i = EuclideanSpace.single i 1 := by
    ext j; simp [EuclideanSpace.basisFun_apply]
  have h1 : TauCeti.coordinateDeriv [i] f =
      fun y ↦ fderiv ℝ f y (EuclideanSpace.single i 1) :=
    funext fun y ↦ by rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
  rw [TauCeti.coordinateDeriv_cons, h1, hb]

private lemma d3_apply_comm_last {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p x₀)
    (u v z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x₀ u v z = fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x₀ u z v := by
  have hp2 : ContDiffAt ℝ 2 (fderiv ℝ p) x₀ := hp.fderiv_right (m := 2) (by norm_num)
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) x₀ :=
    (hp2.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hev : (fun y ↦ fderiv ℝ (fderiv ℝ p) y v z) =ᶠ[𝓝 x₀]
      fun y ↦ fderiv ℝ (fderiv ℝ p) y z v := by
    filter_upwards [hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞)] with y hy
    exact ((hy.of_le (by norm_num : (2 : ℕ∞ω) ≤ 3)).isSymmSndFDerivAt (by simp)).eq v z
  have hL : ∀ a b : ℝ × EuclideanSpace ℝ (Fin 3),
      fderiv ℝ (fun y ↦ fderiv ℝ (fderiv ℝ p) y a b) x₀ u =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x₀ u a b := fun a b ↦ by
    have h1 := ((hfd2.hasFDerivAt.clm_apply (hasFDerivAt_const a x₀)).clm_apply
      (hasFDerivAt_const b x₀)).fderiv
    simpa using congrArg (fun M : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ ↦ M u) h1
  rw [← hL v z, ← hL z v, hev.fderiv_eq]

private lemma d3_apply_comm_first {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ}
    {x₀ : ℝ × EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p x₀)
    (u v z : ℝ × EuclideanSpace ℝ (Fin 3)) :
    fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x₀ u v z = fderiv ℝ (fderiv ℝ (fderiv ℝ p)) x₀ v u z := by
  have hp2 : ContDiffAt ℝ 2 (fderiv ℝ p) x₀ := hp.fderiv_right (m := 2) (by norm_num)
  exact congrArg (fun M : (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] ℝ ↦ M z)
    ((hp2.isSymmSndFDerivAt (by simp)).eq u v)

private lemma hasFDerivAt_spaceSlice {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hp : DifferentiableAt ℝ p (s, q)) :
    HasFDerivAt (fun r : EuclideanSpace ℝ (Fin 3) ↦ p (s, r))
      ((fderiv ℝ p (s, q)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) q := by
  simpa only [Function.comp_def] using hp.hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)

private lemma coordinateDeriv_spaceSlice_two {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {s : ℝ}
    {q : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 2 p (s, q)) (i j : Fin 3) :
    TauCeti.coordinateDeriv [i, j] (fun r ↦ p (s, r)) q =
      fderiv ℝ (fderiv ℝ p) (s, q) (0, EuclideanSpace.single i 1)
        (0, EuclideanSpace.single j 1) := by
  have hev_fd : ∀ᶠ y in 𝓝 (s, q), DifferentiableAt ℝ p y :=
    (hp.eventually (by norm_num : (2 : ℕ∞ω) ≠ ∞)).mono fun _ hy ↦
      hy.differentiableAt (by norm_num)
  have hev : TauCeti.coordinateDeriv [j] (fun r ↦ p (s, r)) =ᶠ[𝓝 q]
      fun r ↦ fderiv ℝ p (s, r) (0, EuclideanSpace.single j 1) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev_fd]
      with r hr
    have hr' : DifferentiableAt ℝ p (s, r) := hr
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]
    simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.inr_apply] using
      congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single j 1))
        (hasFDerivAt_spaceSlice hr').fderiv
  have hfd_p : DifferentiableAt ℝ (fderiv ℝ p) (s, q) :=
    (hp.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have hd := ((hfd_p.hasFDerivAt.comp q (hasFDerivAt_prodMk_right s q)).clm_apply
    (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) q)).fderiv
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq]
  simpa [Function.comp_def] using
    congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) hd

private lemma coordinateDeriv_spaceSlice_three {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p (t, w)) (k i j : Fin 3) :
    TauCeti.coordinateDeriv [k, i, j] (fun r ↦ p (t, r)) w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single k 1)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single j 1) := by
  have hev2 : ∀ᶠ y in 𝓝 (t, w), ContDiffAt ℝ 2 p y :=
    (hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞)).mono fun _ hy ↦ hy.of_le (by norm_num)
  have hev : TauCeti.coordinateDeriv [i, j] (fun r ↦ p (t, r)) =ᶠ[𝓝 w]
      fun r ↦ fderiv ℝ (fderiv ℝ p) (t, r) (0, EuclideanSpace.single i 1)
        (0, EuclideanSpace.single j 1) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev2]
      with r hr
    exact coordinateDeriv_spaceSlice_two hr i j
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) :=
    ((hp.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd := (((hfd2.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).clm_apply
    (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) w)).clm_apply
      (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single j (1 : ℝ)) w)).fderiv
  rw [TauCeti.coordinateDeriv_cons, hev.fderiv_eq]
  simpa [Function.comp_def] using
    congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single k 1)) hd

private lemma coordinateDeriv_deriv_time_two {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p (t, w)) (i : Fin 3) :
    TauCeti.coordinateDeriv [i, i] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w =
      fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single i 1)
        (0, EuclideanSpace.single i 1) (1, 0) := by
  have hev3 : ∀ᶠ y in 𝓝 (t, w), ContDiffAt ℝ 3 p y :=
    hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞)
  have hev_p : ∀ᶠ q in 𝓝 w, DifferentiableAt ℝ p (t, q) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev3]
      with q hq
    exact hq.differentiableAt (by norm_num)
  have hev_fd : ∀ᶠ q in 𝓝 w, DifferentiableAt ℝ (fderiv ℝ p) (t, q) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually hev3]
      with q hq
    exact (hq.fderiv_right (m := 2) (by norm_num)).differentiableAt (by norm_num)
  have hev0 : (fun q ↦ deriv (fun s ↦ p (s, q)) t) =ᶠ[𝓝 w]
      fun q ↦ fderiv ℝ p (t, q) (1, 0) := by
    filter_upwards [hev_p] with q hq
    have hdt : HasDerivAt (fun s ↦ p (s, q)) (fderiv ℝ p (t, q) (1, 0)) t := by
      simpa only [Function.comp_def, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.inl_apply] using
        (hq.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t q)).hasDerivAt
    exact hdt.deriv
  have hev1 : TauCeti.coordinateDeriv [i] (fun q ↦ deriv (fun s ↦ p (s, q)) t) =ᶠ[𝓝 w]
      fun q ↦ fderiv ℝ (fderiv ℝ p) (t, q) (0, EuclideanSpace.single i 1) (1, 0) := by
    filter_upwards [hev0.eventuallyEq_nhds, hev_fd] with q hq0 hqfd
    have hd1 := ((hqfd.hasFDerivAt.comp q (hasFDerivAt_prodMk_right t q)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) q)).fderiv
    rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hq0.fderiv_eq]
    simpa [Function.comp_def] using
      congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) hd1
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) :=
    ((hp.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hd2 := (((hfd2.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)).clm_apply
    (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) w)).clm_apply
      (hasFDerivAt_const ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 3))) w)).fderiv
  rw [TauCeti.coordinateDeriv_cons, hev1.fderiv_eq]
  simpa [Function.comp_def] using
    congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single i 1)) hd2

private lemma deriv_laplacian_eq_sum_d3 {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p (t, w)) :
    deriv (fun s ↦ Δ (fun q ↦ p (s, q)) w) t =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (1, 0)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
  have hev2 : ∀ᶠ s in 𝓝 t, ContDiffAt ℝ 2 p (s, w) := by
    filter_upwards [(continuous_id.prodMk continuous_const).continuousAt.eventually
      (hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞))] with s hs
    exact hs.of_le (by norm_num)
  have hev_lap : (fun s ↦ Δ (fun q ↦ p (s, q)) w) =ᶠ[𝓝 t]
      fun s ↦ ∑ i : Fin 3, fderiv ℝ (fderiv ℝ p) (s, w)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    filter_upwards [hev2] with s hs
    have hcs : ContDiffAt ℝ 2 (fun q ↦ p (s, q)) w :=
      hs.comp w (contDiffAt_const.prodMk contDiffAt_id)
    rw [laplacian_eq_sum_coordinateDeriv hcs]
    exact Finset.sum_congr rfl fun i _ ↦ coordinateDeriv_spaceSlice_two hs i i
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) :=
    ((hp.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hsum : HasDerivAt (fun s ↦ ∑ i : Fin 3, fderiv ℝ (fderiv ℝ p) (s, w)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1))
      (∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (1, 0)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1)) t := by
    have hcomp : HasFDerivAt (fun s : ℝ ↦ fderiv ℝ (fderiv ℝ p) (s, w))
        ((fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w)).comp
          (ContinuousLinearMap.inl ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) t :=
      hfd2.hasFDerivAt.comp t (hasFDerivAt_prodMk_left t w)
    refine HasDerivAt.fun_sum fun i _ ↦ ?_
    have hi :=
      (hcomp.clm_apply (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) t)).clm_apply
        (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) t)
    simpa [Function.comp_def] using hi.hasDerivAt
  rw [hev_lap.deriv_eq, hsum.deriv]

private lemma coordinateDeriv_laplacian_eq_sum_d3 {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ}
    {w : EuclideanSpace ℝ (Fin 3)} (hp : ContDiffAt ℝ 3 p (t, w)) (j : Fin 3) :
    TauCeti.coordinateDeriv [j] (fun q ↦ Δ (fun r ↦ p (t, r)) q) w =
      ∑ i : Fin 3, fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single j 1)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
  have hev2 : ∀ᶠ q in 𝓝 w, ContDiffAt ℝ 2 p (t, q) := by
    filter_upwards [(continuous_const.prodMk continuous_id).continuousAt.eventually
      (hp.eventually (by norm_num : (3 : ℕ∞ω) ≠ ∞))] with q hq
    exact hq.of_le (by norm_num)
  have hev_lap : (fun q ↦ Δ (fun r ↦ p (t, r)) q) =ᶠ[𝓝 w]
      fun q ↦ ∑ i : Fin 3, fderiv ℝ (fderiv ℝ p) (t, q)
        (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := by
    filter_upwards [hev2] with q hq
    have hcq : ContDiffAt ℝ 2 (fun r ↦ p (t, r)) q :=
      hq.comp q (contDiffAt_const.prodMk contDiffAt_id)
    rw [laplacian_eq_sum_coordinateDeriv hcq]
    exact Finset.sum_congr rfl fun i _ ↦ coordinateDeriv_spaceSlice_two hq i i
  have hfd2 : DifferentiableAt ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) :=
    ((hp.fderiv_right (m := 2) (by norm_num)).fderiv_right (m := 1)
      (by norm_num)).differentiableAt one_ne_zero
  have hcomp : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin 3) ↦ fderiv ℝ (fderiv ℝ p) (t, q))
      ((fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w)).comp
        (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 3)))) w :=
    hfd2.hasFDerivAt.comp w (hasFDerivAt_prodMk_right t w)
  have hsum := (HasFDerivAt.fun_sum (u := (Finset.univ : Finset (Fin 3))) fun i _ ↦
    (hcomp.clm_apply
      (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) w)).clm_apply
        (hasFDerivAt_const ((0 : ℝ), EuclideanSpace.single i (1 : ℝ)) w)).fderiv
  rw [TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hev_lap.fderiv_eq]
  simpa [Function.comp_def, sum_apply] using
    congrArg (fun M : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ ↦ M (EuclideanSpace.single j 1)) hsum

/-- At every $C^3$ point `(t, w)`, the Charney–Obukhov operator agrees with the three-dimensional
Laplacian quasi-geostrophic potential-vorticity transport form. -/
public theorem charneyObukhovOp_eq_qgpv_transport {β : ℝ}
    {p : ℝ × EuclideanSpace ℝ (Fin 3) → ℝ} {t : ℝ} {w : EuclideanSpace ℝ (Fin 3)}
    (hp : ContDiffAt ℝ 3 p (t, w)) :
    charneyObukhovOp β p t w =
      deriv (fun s ↦ Δ (fun q ↦ p (s, q)) w) t +
        TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [1] (fun q ↦ Δ (fun r ↦ p (t, r)) q) w -
        TauCeti.coordinateDeriv [1] (fun q ↦ p (t, q)) w *
          TauCeti.coordinateDeriv [0] (fun q ↦ Δ (fun r ↦ p (t, r)) q) w +
        β * TauCeti.coordinateDeriv [0] (fun q ↦ p (t, q)) w := by
  have ht_eq : TauCeti.coordinateDeriv [0, 0] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
      TauCeti.coordinateDeriv [1, 1] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w +
      TauCeti.coordinateDeriv [2, 2] (fun q ↦ deriv (fun s ↦ p (s, q)) t) w =
      deriv (fun s ↦ Δ (fun q ↦ p (s, q)) w) t := by
    rw [deriv_laplacian_eq_sum_d3 hp, Fin.sum_univ_three]
    simp only [coordinateDeriv_deriv_time_two hp]
    have hsw : ∀ i : Fin 3,
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single i 1)
          (0, EuclideanSpace.single i 1) (1, 0) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (1, 0)
          (0, EuclideanSpace.single i 1) (0, EuclideanSpace.single i 1) := fun i ↦ by
      rw [d3_apply_comm_last hp, d3_apply_comm_first hp]
    rw [hsw 0, hsw 1, hsw 2, add_assoc]
  have hy_eq : TauCeti.coordinateDeriv [1, 0, 0] (fun q ↦ p (t, q)) w +
      TauCeti.coordinateDeriv [1, 1, 1] (fun q ↦ p (t, q)) w +
      TauCeti.coordinateDeriv [2, 2, 1] (fun q ↦ p (t, q)) w =
      TauCeti.coordinateDeriv [1] (fun q ↦ Δ (fun r ↦ p (t, r)) q) w := by
    rw [coordinateDeriv_laplacian_eq_sum_d3 hp 1, Fin.sum_univ_three]
    simp only [coordinateDeriv_spaceSlice_three hp]
    have h21 : fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 2 1)
          (0, EuclideanSpace.single 2 1) (0, EuclideanSpace.single 1 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 1 1)
          (0, EuclideanSpace.single 2 1) (0, EuclideanSpace.single 2 1) := by
      rw [d3_apply_comm_last hp, d3_apply_comm_first hp]
    rw [h21, add_assoc]
  have hx_eq : TauCeti.coordinateDeriv [0, 0, 0] (fun q ↦ p (t, q)) w +
      TauCeti.coordinateDeriv [1, 1, 0] (fun q ↦ p (t, q)) w +
      TauCeti.coordinateDeriv [2, 2, 0] (fun q ↦ p (t, q)) w =
      TauCeti.coordinateDeriv [0] (fun q ↦ Δ (fun r ↦ p (t, r)) q) w := by
    rw [coordinateDeriv_laplacian_eq_sum_d3 hp 0, Fin.sum_univ_three]
    simp only [coordinateDeriv_spaceSlice_three hp]
    have h10 : fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 1 1)
          (0, EuclideanSpace.single 1 1) (0, EuclideanSpace.single 0 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 0 1)
          (0, EuclideanSpace.single 1 1) (0, EuclideanSpace.single 1 1) := by
      rw [d3_apply_comm_last hp, d3_apply_comm_first hp]
    have h20 : fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 2 1)
          (0, EuclideanSpace.single 2 1) (0, EuclideanSpace.single 0 1) =
        fderiv ℝ (fderiv ℝ (fderiv ℝ p)) (t, w) (0, EuclideanSpace.single 0 1)
          (0, EuclideanSpace.single 2 1) (0, EuclideanSpace.single 2 1) := by
      rw [d3_apply_comm_last hp, d3_apply_comm_first hp]
    rw [h10, h20, add_assoc]
  rw [charneyObukhovOp_apply, ht_eq, hy_eq, hx_eq]

end QGPVTransport

/-! ### 2. Traveling-Wave Domain Openness and Coordinate-Shift Invariance -/

section TravelingWaveDomain

private def slabHorizL : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := slabHoriz
  map_add' := slabHoriz_add
  map_smul' := slabHoriz_smul
  cont := continuous_fst.comp slabHomeomorph.symm.continuous

private def twMapL (V : ℝ) :
    (ℝ × EuclideanSpace ℝ (Fin 3)) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  slabHorizL.comp (ContinuousLinearMap.snd ℝ ℝ (EuclideanSpace ℝ (Fin 3))) -
    ContinuousLinearMap.smulRight (ContinuousLinearMap.fst ℝ ℝ (EuclideanSpace ℝ (Fin 3)))
      (V • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))

private lemma twMapL_apply (V : ℝ) (q : ℝ × EuclideanSpace ℝ (Fin 3)) :
    twMapL V q = WithLp.toLp 2 ![q.2 0 - V * q.1, q.2 1] := by
  have h0 : slabHorizL q.2 = slabHoriz q.2 := rfl
  ext i; fin_cases i
  · simp [twMapL, h0]; ring
  · simp [twMapL, h0]

/-- The traveling-wave preimage domain `travelingWaveDomain V Ω` is open whenever `Ω` is open. -/
public theorem isOpen_travelingWaveDomain (V : ℝ) {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ : IsOpen Ω) : IsOpen (travelingWaveDomain V Ω) := by
  have hpre : travelingWaveDomain V Ω = (twMapL V) ⁻¹' Ω := by
    ext q; simp [mem_travelingWaveDomain, twMapL_apply]
  rw [hpre]
  exact hΩ.preimage (twMapL V).continuous

/-- Shift-invariance of `∂₀` under the traveling-wave coordinate `q ↦ (q₀ - V t, q₁)`. -/
public theorem coordinateDeriv_shift_zero_apply {F : EuclideanSpace ℝ (Fin 2) → ℝ} (V t : ℝ)
    (w : EuclideanSpace ℝ (Fin 3))
    (hF : DifferentiableAt ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1])) :
    TauCeti.coordinateDeriv [0]
        (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (WithLp.toLp 2 ![q 0 - V * t, q 1]))
        (WithLp.toLp 2 ![w 0, w 1]) =
      TauCeti.coordinateDeriv [0] F (WithLp.toLp 2 ![w 0 - V * t, w 1]) := by
  let shift : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ q + (-V * t) • EuclideanSpace.single 0 1
  have heq : (fun q : EuclideanSpace ℝ (Fin 2) ↦ F (WithLp.toLp 2 ![q 0 - V * t, q 1])) =
      fun q ↦ F (shift q) := by
    funext q; congr 1; ext i; fin_cases i
    · simp [shift]; ring
    · simp [shift]
  have hsh0 : shift (WithLp.toLp 2 ![w 0, w 1]) = WithLp.toLp 2 ![w 0 - V * t, w 1] := by
    ext i; fin_cases i
    · simp [shift]; ring
    · simp [shift]
  have hd : HasFDerivAt shift (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2)))
      (WithLp.toLp 2 ![w 0, w 1]) :=
    (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))).hasFDerivAt.add_const
      ((-V * t) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hF' : HasFDerivAt F (fderiv ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
      (shift (WithLp.toLp 2 ![w 0, w 1])) := by
    rw [hsh0]; exact hF.hasFDerivAt
  have hcomp : HasFDerivAt (fun q ↦ F (shift q)) (fderiv ℝ F (WithLp.toLp 2 ![w 0 - V * t, w 1]))
      (WithLp.toLp 2 ![w 0, w 1]) := by
    simpa only [Function.comp_def, ContinuousLinearMap.comp_id] using hF'.comp _ hd
  rw [heq, TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil, hcomp.fderiv,
    TauCeti.coordinateDeriv_cons, TauCeti.coordinateDeriv_nil]

end TravelingWaveDomain

end Papers.arxiv_2305_11893
