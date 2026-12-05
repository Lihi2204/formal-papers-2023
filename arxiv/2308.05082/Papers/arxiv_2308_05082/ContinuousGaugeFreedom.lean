module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Christian Offen, Sina Ober-Blöbaum, "Learning of discrete models of variational PDEs from data",
arXiv:2308.05082v2, https://arxiv.org/abs/2308.05082v2, DOI: https://doi.org/10.1063/5.0172287.
Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Papers.arxiv_2308_05082.ContinuousAction
public import Papers.arxiv_2308_05082.ContinuousWaveAndHamiltonian

import Mathlib.Analysis.Calculus.ContDiff.Comp
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

/-!
# Continuous Variational Gauge Freedom

This module formalizes the continuous variational gauge freedom theory from Appendix A.1
(`Appendix.tex` lines 5–12, `rem:GaugeFreedom`) and its specialization to the 2D nonlinear wave
equation (`waveBoxLagrangian`).

## Main declarations

* `Papers.arxiv_2308_05082.boxBoundaryFlux`,
  `Papers.arxiv_2308_05082.boxBoundaryFlux_congr_boundary`: codimension-1 boundary face flux
  depending solely on `u` restricted to the box boundary.
* `Papers.arxiv_2308_05082.totalDivergenceLagrangian`,
  `Papers.arxiv_2308_05082.totalDivergenceLagrangian_eval`,
  `Papers.arxiv_2308_05082.boxAction_totalDivergenceLagrangian`,
  `Papers.arxiv_2308_05082.boxAction_add_totalDivergenceLagrangian`,
  `Papers.arxiv_2308_05082.isBoxActionStationary_add_totalDivergenceLagrangian_iff`,
  `Papers.arxiv_2308_05082.boxEulerLagrange_totalDivergenceLagrangian_eq_zero`,
  `Papers.arxiv_2308_05082.boxEulerLagrange_add_totalDivergenceLagrangian`: 1-jet total
  divergence gauge Lagrangian, divergence-theorem action shift, stationarity invariance, and
  pointwise Euler--Lagrange annihilation/invariance.
* `Papers.arxiv_2308_05082.isBoxActionStationary_waveBoxLagrangian_add_gauge_iff`,
  `Papers.arxiv_2308_05082.totalDivergenceLagrangian_nonzero_flux_witness`: wave-equation gauge
  invariance and explicit nonzero boundary-flux witness on `[0, 1]^2`.

## Source correspondence

* `Appendix.tex`: Section A.1, `rem:GaugeFreedom` (lines 5–12).

## Formalization Notes

None.
-/

@[expose] public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped Topology ContDiff BigOperators

namespace Papers.arxiv_2308_05082

/-! ### 1. Continuous Boundary Flux and Total-Divergence Gauge Freedom -/

section BoundaryFlux

variable {n : ℕ} {E : Type*}

/-- Boundary face flux of `x ↦ F(x, u(x))` across the codimension-1 faces of `[a, b]`. -/
noncomputable def boxBoundaryFlux (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) : ℝ :=
  ∑ j : Fin (n + 1),
    ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        F j (Fin.insertNth j (b j) y, u (Fin.insertNth j (b j) y))) -
      ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
        F j (Fin.insertNth j (a j) y, u (Fin.insertNth j (a j) y)))

theorem boxBoundaryFlux_def (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) :
    boxBoundaryFlux F u a b =
      ∑ j : Fin (n + 1),
        ((∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
            F j (Fin.insertNth j (b j) y, u (Fin.insertNth j (b j) y))) -
          ∫ y in Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j),
            F j (Fin.insertNth j (a j) y, u (Fin.insertNth j (a j) y))) := rfl

private lemma insertNth_mem_boundary {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    {j : Fin (n + 1)} {c : ℝ} (hc : c = a j ∨ c = b j)
    {y : Fin n → ℝ} (hy : y ∈ Set.Icc (a ∘ Fin.succAbove j) (b ∘ Fin.succAbove j)) :
    Fin.insertNth j c y ∈ Set.Icc a b \ openBox a b := by
  refine ⟨⟨Pi.le_def.mpr ((Fin.forall_iff_succAbove (p := j)).mpr ⟨?_, fun m ↦ ?_⟩),
      Pi.le_def.mpr ((Fin.forall_iff_succAbove (p := j)).mpr ⟨?_, fun m ↦ ?_⟩)⟩, fun hopen ↦ ?_⟩
  · rw [Fin.insertNth_apply_same]; exact hc.elim (fun h ↦ h.ge) (fun h ↦ h ▸ hle j)
  · rw [Fin.insertNth_apply_succAbove]; exact hy.1 m
  · rw [Fin.insertNth_apply_same]; exact hc.elim (fun h ↦ h ▸ hle j) (fun h ↦ h.le)
  · rw [Fin.insertNth_apply_succAbove]; exact hy.2 m
  · rw [openBox_def] at hopen
    have hj := hopen j (Set.mem_univ j)
    rw [Fin.insertNth_apply_same] at hj
    exact hc.elim (fun h ↦ lt_irrefl (a j) (h ▸ hj.1)) (fun h ↦ lt_irrefl (b j) (h ▸ hj.2))

/-- When `a ≤ b`, `boxBoundaryFlux F u a b` depends only on `u` restricted to
`[a, b] \ openBox a b`. -/
theorem boxBoundaryFlux_congr_boundary (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    {u₁ u₂ : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hbd : ∀ x ∈ Set.Icc a b \ openBox a b, u₁ x = u₂ x) :
    boxBoundaryFlux F u₁ a b = boxBoundaryFlux F u₂ a b := by
  rw [boxBoundaryFlux_def, boxBoundaryFlux_def]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg₂ Sub.sub
    (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [hbd _ (insertNth_mem_boundary hle (Or.inr rfl) hy)])
    (setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
      rw [hbd _ (insertNth_mem_boundary hle (Or.inl rfl) hy)])

end BoundaryFlux

section ContinuousGaugeFreedom

variable {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The 1-jet total-divergence Lagrangian density `∇_x F(x, y, w) = ∑ j, DF_j(x, y)(e_j, w_j)`
associated to a family `F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ`. -/
noncomputable def totalDivergenceLagrangian (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (x : Fin (n + 1) → ℝ) (y : E) (w : Fin (n + 1) → E) : ℝ :=
  ∑ j : Fin (n + 1), fderiv ℝ (F j) (x, y) (Pi.single j 1, w j)

theorem totalDivergenceLagrangian_def (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (x : Fin (n + 1) → ℝ) (y : E) (w : Fin (n + 1) → E) :
    totalDivergenceLagrangian F x y w =
      ∑ j : Fin (n + 1), fderiv ℝ (F j) (x, y) (Pi.single j 1, w j) := rfl

@[simp]
theorem totalDivergenceLagrangian_zero (x : Fin (n + 1) → ℝ) (y : E) (w : Fin (n + 1) → E) :
    totalDivergenceLagrangian (0 : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ) x y w = 0 := by
  rw [totalDivergenceLagrangian_def]
  refine Finset.sum_eq_zero fun j _ ↦ ?_
  have hz : (0 : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ) j = fun _ ↦ 0 := rfl
  rw [hz, (hasFDerivAt_const (0 : ℝ) (x, y)).fderiv, zero_apply]

private lemma gradCoord_apply (u : (Fin (n + 1) → ℝ) → E) (x : Fin (n + 1) → ℝ)
    (j : Fin (n + 1)) : gradCoord u x j = fderiv ℝ u x (Pi.single j 1) := by
  simp only [gradCoord_def, partialDerivCoord_def]

private lemma contDiffAt_gradCoord {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    {m : ℕ} (hu : ContDiffAt ℝ (m + 1) u x) : ContDiffAt ℝ m (gradCoord u) x := by
  rw [show gradCoord u = fun z j ↦ fderiv ℝ u z (Pi.single j 1) from
    funext fun z ↦ funext fun j ↦ gradCoord_apply u z j, contDiffAt_pi]
  exact fun j ↦ (hu.fderiv_right (m := m) (by norm_cast)).clm_apply contDiffAt_const

private lemma hasFDerivAt_comp_graph {G : ((Fin (n + 1) → ℝ) × E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hG : DifferentiableAt ℝ G (x, u x)) (hu : DifferentiableAt ℝ u x) :
    HasFDerivAt (fun z ↦ G (z, u z))
      ((fderiv ℝ G (x, u x)).comp
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod (fderiv ℝ u x))) x :=
  hG.hasFDerivAt.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt)

/-- Evaluating `totalDivergenceLagrangian F` along `(x, u x, gradCoord u x)` for `u` differentiable
at `x` yields the coordinate divergence `∑ j, ∂_{x_j} (F_j(x, u(x)))`. -/
theorem totalDivergenceLagrangian_eval {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hF : ∀ j : Fin (n + 1), DifferentiableAt ℝ (F j) (x, u x)) (hu : DifferentiableAt ℝ u x) :
    totalDivergenceLagrangian F x (u x) (gradCoord u x) =
      ∑ j : Fin (n + 1), partialDerivCoord (fun z ↦ F j (z, u z)) j x := by
  rw [totalDivergenceLagrangian_def]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [partialDerivCoord_def, (hasFDerivAt_comp_graph (hF j) hu).fderiv,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, gradCoord_apply]

private lemma continuousOn_totalDivergenceLagrangian_eval
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ}
    (hF : ∀ j : Fin (n + 1), ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 (F j) (x, u x))
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) :
    ContinuousOn (fun x ↦ totalDivergenceLagrangian F x (u x) (gradCoord u x)) (Set.Icc a b) := by
  rw [show (fun x ↦ totalDivergenceLagrangian F x (u x) (gradCoord u x)) =
      fun x ↦ ∑ j : Fin (n + 1),
        fderiv ℝ (F j) (x, u x) (Pi.single j 1, fderiv ℝ u x (Pi.single j 1)) from by
    ext x; simp only [totalDivergenceLagrangian_def, gradCoord_apply]]
  intro x hx; classical
  refine Finset.induction_on Finset.univ (by simpa using continuousWithinAt_const) ?_
  intro j s hj ih; simp only [Finset.sum_insert hj]; refine ContinuousWithinAt.add ?_ ih
  have hdF : ContinuousWithinAt (fun z ↦ fderiv ℝ (F j) (z, u z)) (Set.Icc a b) x :=
    Tendsto.comp (g := fderiv ℝ (F j)) (f := fun z ↦ (z, u z))
      (((hF j x hx).fderiv_right (m := 0) le_rfl).continuousAt)
      ((continuousWithinAt_id (s := Set.Icc a b) (x := x)).prodMk
        (hu x hx).continuousAt.continuousWithinAt)
  exact hdF.clm_apply (continuousWithinAt_const.prodMk
    (((hu x hx).fderiv_right (m := 0) le_rfl).continuousAt.clm_apply
      continuousAt_const).continuousWithinAt)

/-- By the divergence theorem on `[a, b]` (`a ≤ b`), `boxAction (totalDivergenceLagrangian F) u a b`
equals the boundary face flux `boxBoundaryFlux F u a b`. -/
theorem boxAction_totalDivergenceLagrangian {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hF : ∀ j : Fin (n + 1), ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 (F j) (x, u x))
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x) :
    boxAction (totalDivergenceLagrangian F) u a b = boxBoundaryFlux F u a b := by
  let g : Fin (n + 1) → (Fin (n + 1) → ℝ) → ℝ := fun j x ↦ F j (x, u x)
  let g' : Fin (n + 1) → (Fin (n + 1) → ℝ) → (Fin (n + 1) → ℝ) →L[ℝ] ℝ := fun j x ↦
    (fderiv ℝ (F j) (x, u x)).comp
      ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod (fderiv ℝ u x))
  have hgc : ∀ j : Fin (n + 1), ContinuousOn (g j) (Set.Icc a b) := fun j x hx ↦
    Tendsto.comp (g := F j) (f := fun z ↦ (z, u z)) (hF j x hx).continuousAt
      ((continuousWithinAt_id (s := Set.Icc a b) (x := x)).prodMk
        (hu x hx).continuousAt.continuousWithinAt)
  have hgd : ∀ x ∈ (Set.pi Set.univ fun i ↦ Set.Ioo (a i) (b i)) \ ∅,
      ∀ j : Fin (n + 1), HasFDerivAt (g j) (g' j x) x := fun x hx j ↦ by
    have hxm : x ∈ Set.Icc a b := openBox_subset_Icc a b (by simpa [openBox_def] using hx.1)
    exact hasFDerivAt_comp_graph ((hF j x hxm).differentiableAt one_ne_zero)
      ((hu x hxm).differentiableAt one_ne_zero)
  have hsum_eq : (fun x ↦ ∑ j : Fin (n + 1), g' j x (Pi.single j 1)) =
      fun x ↦ totalDivergenceLagrangian F x (u x) (gradCoord u x) := by
    ext x; simp only [g', totalDivergenceLagrangian_def, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, gradCoord_apply]
  rw [boxAction_def, boxBoundaryFlux_def, ← hsum_eq]
  exact MeasureTheory.integral_divergence_of_hasFDerivAt_off_countable' a b hle g g' ∅
    countable_empty hgc hgd
    (hsum_eq.symm ▸ (continuousOn_totalDivergenceLagrangian_eval hF hu).integrableOn_Icc)

/-- Adding `totalDivergenceLagrangian F` to an integrable Lagrangian `L` on `[a, b]` (`a ≤ b`)
shifts `boxAction` by `boxBoundaryFlux F u a b`. -/
theorem boxAction_add_totalDivergenceLagrangian
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ}
    {u : (Fin (n + 1) → ℝ) → E} {a b : Fin (n + 1) → ℝ} (hle : a ≤ b)
    (hF : ∀ j : Fin (n + 1), ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 (F j) (x, u x))
    (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 u x)
    (hL_int : IntegrableOn (fun x ↦ L x (u x) (gradCoord u x)) (Set.Icc a b)) :
    boxAction (fun x y w ↦ L x y w + totalDivergenceLagrangian F x y w) u a b =
      boxAction L u a b + boxBoundaryFlux F u a b := by
  have hdiv_int : IntegrableOn
      (fun x ↦ totalDivergenceLagrangian F x (u x) (gradCoord u x)) (Set.Icc a b) :=
    (continuousOn_totalDivergenceLagrangian_eval hF hu).integrableOn_Icc
  have hflux := boxAction_totalDivergenceLagrangian hle hF hu
  rw [boxAction_def] at hflux ⊢
  rw [integral_add hL_int hdiv_int, hflux, ← boxAction_def]

/-- Stationarity of `boxAction` with respect to boundary-vanishing `C^2` variations is invariant
under adding `totalDivergenceLagrangian F` for any `C^1` gauge vector `F` and continuous `L`. -/
theorem isBoxActionStationary_add_totalDivergenceLagrangian_iff
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : Continuous (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ} (hF : ∀ j : Fin (n + 1), ContDiff ℝ 1 (F j))
    (u : (Fin (n + 1) → ℝ) → E) (a b : Fin (n + 1) → ℝ) :
    IsBoxActionStationary (fun x y w ↦ L x y w + totalDivergenceLagrangian F x y w) u a b ↔
      IsBoxActionStationary L u a b := by
  have hshift : ∀ (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) (η : (Fin (n + 1) → ℝ) → E),
      ContDiff ℝ 2 η → (∀ x ∈ Set.Icc a b \ openBox a b, η x = 0) → ∃ c : ℝ, ∀ s : ℝ,
        boxAction (fun x y w ↦ L x y w + totalDivergenceLagrangian F x y w)
          (fun x ↦ u x + s • η x) a b = boxAction L (fun x ↦ u x + s • η x) a b + c := by
    intro hu η hη hη_bd
    by_cases hle : a ≤ b
    · refine ⟨boxBoundaryFlux F u a b, fun s ↦ ?_⟩
      let us : (Fin (n + 1) → ℝ) → E := fun x ↦ u x + s • η x
      have hus1 : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 1 us x := fun x hx ↦
        ((hu x hx).add (hη.contDiffAt.const_smul s)).of_le one_le_two
      have hus_c : ContinuousOn us (Set.Icc a b) := fun x hx ↦
        (hus1 x hx).continuousAt.continuousWithinAt
      have hgu_c : ContinuousOn (gradCoord us) (Set.Icc a b) := fun x hx ↦
        (contDiffAt_gradCoord (m := 0) (hus1 x hx)).continuousAt.continuousWithinAt
      have hLs_int : IntegrableOn (fun x ↦ L x (us x) (gradCoord us x)) (Set.Icc a b) :=
        (hL.comp_continuousOn (continuousOn_id.prodMk (hus_c.prodMk hgu_c))).integrableOn_Icc
      rw [boxAction_add_totalDivergenceLagrangian (L := L) hle
          (fun j _ _ ↦ (hF j).contDiffAt) hus1 hLs_int,
        boxBoundaryFlux_congr_boundary (u₂ := u) F hle fun x hx ↦ by simp [us, hη_bd x hx]]
    · exact ⟨0, fun s ↦ by simp [boxAction_def, Set.Icc_eq_empty hle]⟩
  constructor <;> intro hstat <;> refine ⟨hstat.contDiffAt, fun η hη hη_bd ↦ ?_⟩ <;>
    obtain ⟨c, hc⟩ := hshift hstat.contDiffAt η hη hη_bd
  · have hd := hstat.hasDerivAt η hη hη_bd; simp_rw [hc] at hd; simpa using hd.sub_const c
  · simp_rw [hc]; simpa using (hstat.hasDerivAt η hη hη_bd).add_const c

private lemma hasFDerivAt_totalDivergenceLagrangian_thd
    (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (z : Fin (n + 1) → ℝ) (y : E) (w₀ : Fin (n + 1) → E) :
    HasFDerivAt (fun w : Fin (n + 1) → E ↦ totalDivergenceLagrangian F z y w)
      (∑ k : Fin (n + 1),
        ((fderiv ℝ (F k) (z, y)).comp (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)).comp
          (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ E) k)) w₀ := by
  let projE (k : Fin (n + 1)) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n + 1) ↦ E) k
  let B (k : Fin (n + 1)) :=
    (fderiv ℝ (F k) (z, y)).comp (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)
  rw [show (fun w : Fin (n + 1) → E ↦ totalDivergenceLagrangian F z y w) =
      fun w ↦ ∑ k ∈ (Finset.univ : Finset (Fin (n + 1))),
        fderiv ℝ (F k) (z, y) (Pi.single k 1, w k) from
      funext fun w ↦ totalDivergenceLagrangian_def F z y w]
  refine HasFDerivAt.fun_sum fun k _ ↦ ?_
  rw [show (fun w : Fin (n + 1) → E ↦ fderiv ℝ (F k) (z, y) (Pi.single k 1, w k)) =
      fun w ↦ fderiv ℝ (F k) (z, y) (Pi.single k 1, 0) + ((B k).comp (projE k)) w from by
    ext w
    rw [show ((Pi.single k (1 : ℝ), w k) : (Fin (n + 1) → ℝ) × E) =
        (Pi.single k 1, 0) + (0, w k) from by ext <;> simp, map_add]; rfl]
  exact ((B k).comp (projE k)).hasFDerivAt.const_add _

private lemma boxMomentum_totalDivergenceLagrangian_eq
    (F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ)
    (u : (Fin (n + 1) → ℝ) → E) (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ) :
    boxMomentum (totalDivergenceLagrangian F) u j z =
      (fderiv ℝ (F j) (z, u z)).comp (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E) := by
  rw [boxMomentum_def, (hasFDerivAt_totalDivergenceLagrangian_thd F z (u z) (gradCoord u z)).fderiv]
  apply ContinuousLinearMap.ext; intro v
  simp only [ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, ContinuousLinearMap.single_apply]
  rw [Finset.sum_eq_single j]
  · simp only [Pi.single_eq_same]
  · exact fun k _ hkj ↦ by rw [Pi.single_eq_of_ne (M := fun _ ↦ E) hkj, map_zero, map_zero]
  · exact fun hj ↦ absurd (Finset.mem_univ j) hj

private lemma hasFDerivAt_boxMomentum_totalDivergenceLagrangian
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ} (hF : ∀ j : Fin (n + 1), ContDiff ℝ 2 (F j))
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ}
    (hu : DifferentiableAt ℝ u x) (j : Fin (n + 1)) :
    let postInr := (ContinuousLinearMap.compL ℝ E ((Fin (n + 1) → ℝ) × E) ℝ).flip
      (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E)
    HasFDerivAt (boxMomentum (totalDivergenceLagrangian F) u j)
      (postInr.comp ((fderiv ℝ (fderiv ℝ (F j)) (x, u x)).comp
        ((ContinuousLinearMap.id ℝ (Fin (n + 1) → ℝ)).prod (fderiv ℝ u x)))) x := by
  intro postInr
  rw [show boxMomentum (totalDivergenceLagrangian F) u j =
      fun z ↦ postInr (fderiv ℝ (F j) (z, u z)) from
      funext fun z ↦ boxMomentum_totalDivergenceLagrangian_eq F u j z]
  have hdF := ((((hF j).contDiffAt (x := (x, u x))).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  exact postInr.hasFDerivAt.comp x (hdF.comp x ((hasFDerivAt_id x).prodMk hu.hasFDerivAt))

private lemma hasFDerivAt_totalDivergenceLagrangian_snd
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ} (hF : ∀ j : Fin (n + 1), ContDiff ℝ 2 (F j))
    (x : Fin (n + 1) → ℝ) (y₀ : E) (w : Fin (n + 1) → E) :
    HasFDerivAt (fun y : E ↦ totalDivergenceLagrangian F x y w)
      (∑ j : Fin (n + 1),
        (ContinuousLinearMap.apply ℝ ℝ ((Pi.single j (1 : ℝ), w j) : (Fin (n + 1) → ℝ) × E)).comp
          ((fderiv ℝ (fderiv ℝ (F j)) (x, y₀)).comp
            (ContinuousLinearMap.inr ℝ (Fin (n + 1) → ℝ) E))) y₀ := by
  rw [show (fun y : E ↦ totalDivergenceLagrangian F x y w) =
      fun y ↦ ∑ j ∈ (Finset.univ : Finset (Fin (n + 1))),
        fderiv ℝ (F j) (x, y) (Pi.single j 1, w j) from
      funext fun y ↦ totalDivergenceLagrangian_def F x y w]
  refine HasFDerivAt.fun_sum fun j _ ↦ ?_
  let ev := ContinuousLinearMap.apply ℝ ℝ ((Pi.single j (1 : ℝ), w j) : (Fin (n + 1) → ℝ) × E)
  have hdF := ((((hF j).contDiffAt (x := (x, y₀))).fderiv_right (m := 1) le_rfl).differentiableAt
    one_ne_zero).hasFDerivAt
  exact ev.hasFDerivAt.comp y₀ (hdF.comp y₀ ((hasFDerivAt_const x y₀).prodMk (hasFDerivAt_id y₀)))

/-- The Euler--Lagrange operator identically annihilates every `C^2` total-divergence Lagrangian
`totalDivergenceLagrangian F` along any `C^2` field `u` (`EL(∇_x F) = 0`), by symmetry of the
second Fréchet derivative of each `F_j`. -/
theorem boxEulerLagrange_totalDivergenceLagrangian_eq_zero
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ} (hF : ∀ j : Fin (n + 1), ContDiff ℝ 2 (F j))
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    boxEulerLagrange (totalDivergenceLagrangian F) u x = 0 := by
  have hud : DifferentiableAt ℝ u x := hu.differentiableAt two_ne_zero
  rw [boxEulerLagrange_def, boxForce_def,
    (hasFDerivAt_totalDivergenceLagrangian_snd hF x (u x) (gradCoord u x)).fderiv]
  apply ContinuousLinearMap.ext; intro v
  simp only [sub_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, ContinuousLinearMap.inr_apply, zero_apply]
  rw [sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [(hasFDerivAt_boxMomentum_totalDivergenceLagrangian hF hud j).fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.compL_apply, ContinuousLinearMap.inr_apply,
    ContinuousLinearMap.prod_apply, ContinuousLinearMap.id_apply, ← gradCoord_apply u x j]
  exact ((hF j).contDiffAt.isSymmSndFDerivAt (by simp)).eq (0, v) (Pi.single j 1, gradCoord u x j)

/-- Pointwise gauge invariance of the Euler--Lagrange operator: adding `totalDivergenceLagrangian F`
for `C^2` `F` to a `C^2` Lagrangian `L` leaves `boxEulerLagrange` unchanged. -/
theorem boxEulerLagrange_add_totalDivergenceLagrangian
    {L : (Fin (n + 1) → ℝ) → E → (Fin (n + 1) → E) → ℝ}
    (hL : ContDiff ℝ 2
      (fun z : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) ↦ L z.1 z.2.1 z.2.2))
    {F : Fin (n + 1) → ((Fin (n + 1) → ℝ) × E) → ℝ} (hF : ∀ j : Fin (n + 1), ContDiff ℝ 2 (F j))
    {u : (Fin (n + 1) → ℝ) → E} {x : Fin (n + 1) → ℝ} (hu : ContDiffAt ℝ 2 u x) :
    boxEulerLagrange (fun z y w ↦ L z y w + totalDivergenceLagrangian F z y w) u x =
      boxEulerLagrange L u x := by
  let L_unc : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → ℝ := fun z ↦ L z.1 z.2.1 z.2.2
  let Ldiv := totalDivergenceLagrangian F
  have hLd : Differentiable ℝ L_unc := hL.differentiable two_ne_zero
  have hLy_d : DifferentiableAt ℝ (fun y : E ↦ L_unc (x, y, gradCoord u x)) (u x) := by fun_prop
  have hFy_d := (hasFDerivAt_totalDivergenceLagrangian_snd hF x (u x)
    (gradCoord u x)).differentiableAt
  have hforce_add : boxForce (fun z y w ↦ L z y w + Ldiv z y w) u x =
      boxForce L u x + boxForce Ldiv u x := by
    rw [boxForce_def, boxForce_def, boxForce_def]
    exact (hLy_d.hasFDerivAt.fun_add hFy_d.hasFDerivAt).fderiv
  have hmom_add : ∀ (j : Fin (n + 1)) (z : Fin (n + 1) → ℝ),
      boxMomentum (fun z' y w ↦ L z' y w + Ldiv z' y w) u j z =
        boxMomentum L u j z + boxMomentum Ldiv u j z := fun j z ↦ by
    have hLw_d : DifferentiableAt ℝ (fun w ↦ L_unc (z, u z, w)) (gradCoord u z) := by fun_prop
    have hFw_d := (hasFDerivAt_totalDivergenceLagrangian_thd F z (u z)
      (gradCoord u z)).differentiableAt
    rw [boxMomentum_def, boxMomentum_def, boxMomentum_def,
      (hLw_d.hasFDerivAt.fun_add hFw_d.hasFDerivAt).fderiv, ContinuousLinearMap.add_comp]
  have hLm_diff : ∀ j : Fin (n + 1), DifferentiableAt ℝ (boxMomentum L u j) x := fun j ↦ by
    let U : (Fin (n + 1) → ℝ) × E × (Fin (n + 1) → E) → (Fin (n + 1) → E) →L[ℝ] ℝ :=
      fun z ↦ fderiv ℝ (fun w : Fin (n + 1) → E ↦ L z.1 z.2.1 w) z.2.2
    let sL := (ContinuousLinearMap.compL ℝ E (Fin (n + 1) → E) ℝ).flip
      (ContinuousLinearMap.single ℝ (fun _ : Fin (n + 1) ↦ E) j)
    have hU : ContDiff ℝ 1 U :=
      ContDiff.fderiv (hL.comp (contDiff_fst.fst.prodMk (contDiff_fst.snd.fst.prodMk contDiff_snd)))
        contDiff_snd.snd le_rfl
    have hmap : ContDiffAt ℝ 1 (fun y ↦ (y, u y, gradCoord u y)) x :=
      contDiffAt_id.prodMk ((hu.of_le one_le_two).prodMk (contDiffAt_gradCoord (m := 1) hu))
    rw [show boxMomentum L u j = fun y ↦ sL (U (y, u y, gradCoord u y)) from
        funext fun y ↦ boxMomentum_def L u j y]
    exact (sL.contDiff.contDiffAt.comp x (hU.contDiffAt.comp x hmap)).differentiableAt one_ne_zero
  have hFm_diff : ∀ j : Fin (n + 1), DifferentiableAt ℝ (boxMomentum Ldiv u j) x := fun j ↦
    (hasFDerivAt_boxMomentum_totalDivergenceLagrangian hF
      (hu.differentiableAt two_ne_zero) j).differentiableAt
  have hsum : (∑ j : Fin (n + 1),
      fderiv ℝ (boxMomentum (fun z y w ↦ L z y w + Ldiv z y w) u j) x (Pi.single j 1)) =
      (∑ j : Fin (n + 1), fderiv ℝ (boxMomentum L u j) x (Pi.single j 1)) +
        ∑ j : Fin (n + 1), fderiv ℝ (boxMomentum Ldiv u j) x (Pi.single j 1) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [show boxMomentum (fun z y w ↦ L z y w + Ldiv z y w) u j =
        fun z ↦ boxMomentum L u j z + boxMomentum Ldiv u j z from funext (hmom_add j),
      ((hLm_diff j).hasFDerivAt.fun_add (hFm_diff j).hasFDerivAt).fderiv, add_apply]
  have hel0 := boxEulerLagrange_totalDivergenceLagrangian_eq_zero hF hu
  rw [boxEulerLagrange_def, sub_eq_zero] at hel0
  rw [boxEulerLagrange_def, hforce_add, hsum, ← hel0, boxEulerLagrange_def]; abel

end ContinuousGaugeFreedom

/-! ### 2. Wave-Equation Gauge Invariance and Non-Zero Flux Witness -/

section WaveGaugeBenchmarks

/-- Gauge invariance of the 2D continuous nonlinear wave equation: for any `C^2` potential `V` and
`C^1` spacetime-field vector `F`, `waveBoxLagrangian V + totalDivergenceLagrangian F` has the same
stationary solutions (`u_{tt} - u_{xx} + V'(u) = 0`) on `openBox a b` as `waveBoxLagrangian V`. -/
theorem isBoxActionStationary_waveBoxLagrangian_add_gauge_iff {V : ℝ → ℝ} (hV : ContDiff ℝ 2 V)
    {F : Fin 2 → ((Fin 2 → ℝ) × ℝ) → ℝ} (hF : ∀ j : Fin 2, ContDiff ℝ 1 (F j))
    {u : (Fin 2 → ℝ) → ℝ} {a b : Fin 2 → ℝ} (hu : ∀ x ∈ Set.Icc a b, ContDiffAt ℝ 2 u x) :
    IsBoxActionStationary
        (fun x y w ↦ waveBoxLagrangian V x y w + totalDivergenceLagrangian F x y w) u a b ↔
      ∀ x ∈ openBox a b,
        fderiv ℝ (partialDerivCoord u 0) x (Pi.single 0 1) -
          fderiv ℝ (partialDerivCoord u 1) x (Pi.single 1 1) + deriv V (u x) = 0 := by
  have hVc : Continuous V := hV.continuous
  have hL_cont : Continuous
      (fun z : (Fin 2 → ℝ) × ℝ × (Fin 2 → ℝ) ↦ waveBoxLagrangian V z.1 z.2.1 z.2.2) := by
    simp only [waveBoxLagrangian_def]; fun_prop
  rw [isBoxActionStationary_add_totalDivergenceLagrangian_iff hL_cont hF,
    isBoxActionStationary_waveBoxLagrangian_iff hV hu]

/-- Explicit 2D non-vacuity witness: for `F = (x_0 u, u^2)` and `u(t, x) = t + 1` on `[0, 1]^2`,
the boundary flux `boxBoundaryFlux F u 0 1` equals `2` (nonzero action shift), while
`boxEulerLagrange (totalDivergenceLagrangian F) u` vanishes identically. -/
theorem totalDivergenceLagrangian_nonzero_flux_witness :
    let F : Fin 2 → ((Fin 2 → ℝ) × ℝ) → ℝ := fun j p ↦ if j = 0 then p.1 0 * p.2 else p.2 ^ 2
    let u : (Fin 2 → ℝ) → ℝ := fun x ↦ x 0 + 1
    boxBoundaryFlux F u 0 1 = 2 ∧
      (∀ x : Fin 2 → ℝ, boxEulerLagrange (totalDivergenceLagrangian F) u x = 0) := by
  intro F u
  have hF2 : ∀ j : Fin 2, ContDiff ℝ 2 (F j) := fun j ↦ by fin_cases j <;> dsimp [F] <;> fun_prop
  have hu2 : ContDiff ℝ 2 u := by dsimp [u]; fun_prop
  refine ⟨?_, fun x ↦ boxEulerLagrange_totalDivergenceLagrangian_eq_zero hF2 hu2.contDiffAt⟩
  rw [boxBoundaryFlux_def, Fin.sum_univ_two]
  have hface1 :
      (∫ y in Set.Icc ((0 : Fin 2 → ℝ) ∘ Fin.succAbove 1) ((1 : Fin 2 → ℝ) ∘ Fin.succAbove 1),
          F 1 (Fin.insertNth 1 1 y, u (Fin.insertNth 1 1 y))) -
        ∫ y in Set.Icc ((0 : Fin 2 → ℝ) ∘ Fin.succAbove 1) ((1 : Fin 2 → ℝ) ∘ Fin.succAbove 1),
          F 1 (Fin.insertNth 1 0 y, u (Fin.insertNth 1 0 y)) = 0 := by
    rw [show (fun y : Fin 1 → ℝ ↦ F 1 (Fin.insertNth 1 1 y, u (Fin.insertNth 1 1 y))) =
        fun y ↦ F 1 (Fin.insertNth 1 0 y, u (Fin.insertNth 1 0 y)) from funext fun _ ↦ rfl,
      sub_self]
  have hfront0 : (fun y : Fin 1 → ℝ ↦ F 0 (Fin.insertNth 0 1 y, u (Fin.insertNth 0 1 y))) =
      fun _ ↦ (2 : ℝ) := funext fun _ ↦ by change (1 : ℝ) * ((1 : ℝ) + 1) = 2; norm_num
  have hback0 : (fun y : Fin 1 → ℝ ↦ F 0 (Fin.insertNth 0 0 y, u (Fin.insertNth 0 0 y))) =
      fun _ ↦ (0 : ℝ) := funext fun _ ↦ by change (0 : ℝ) * ((0 : ℝ) + 1) = 0; norm_num
  have hle01 : (0 : Fin 1 → ℝ) ≤ (1 : Fin 1 → ℝ) := fun _ ↦ zero_le_one
  simp only [Pi.zero_apply, Pi.one_apply] at hface1 ⊢
  rw [hface1, add_zero, hfront0, hback0,
    show ((0 : Fin 2 → ℝ) ∘ Fin.succAbove 0) = (0 : Fin 1 → ℝ) from rfl,
    show ((1 : Fin 2 → ℝ) ∘ Fin.succAbove 0) = (1 : Fin 1 → ℝ) from rfl,
    setIntegral_const, setIntegral_const, Measure.real_def, Real.volume_Icc_pi_toReal hle01]
  simp

end WaveGaugeBenchmarks

end Papers.arxiv_2308_05082
