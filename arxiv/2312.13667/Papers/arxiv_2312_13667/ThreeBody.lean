module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miloslav Znojil, "Calogero-like model
   without rearrangement symmetry", arXiv:2312.13667 (v1), https://arxiv.org/abs/2312.13667,
   DOI: https://doi.org/10.3390/sym16010027. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_13667.ThreeBodyPolar
public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.LinearIndependent.Basic

import Mathlib.Analysis.Calculus.ContDiff.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Three-Body Single-Chamber Spectrum, `Remark 3`, and `Theorem 4` (`Sections 3.3–3.5`)

Formalization of Sections 3.3–3.5 of M. Znojil, *Calogero-like model without rearrangement symmetry*
(`arXiv:2312.13667v1`), building on `ThreeBodyJacobi` and `ThreeBodyPolar`:

1. `Papers.arxiv_2312_13667.threeBodyChamberEigenfun` and
   `calogeroOperatorApply_threeBodyChamberEigenfun`: single-chamber 3-body eigenfunctions `Eq. (17)`
   and exact eigenvalue equations for `C > -1/4`, plus `linearIndependent_threeBodyChamberEigenfun`
   establishing the six-fold global degeneracy (`Eq. (16)`–`(17)`).
2. `Papers.arxiv_2312_13667.threeWallPotential`, `literalPrintedThreeWallPotential`,
   `literal_eq18_mismatch_counterexample`, and `remark_three_wall_couplings_break_angular_reduction`
   (`Remark 3`, `Eq. (18)`): three independent wall couplings `(Z₁, Z₂, Z₃)`
   break the `9 C_eff / sin^2(3φ)` separation whenever `Z₁, Z₂, Z₃` are not all equal, and the
   literal printed `Eq. (18)` omits the factor `4` on the oblique barriers `(√3 Y ± X)^{-2}`.
3. `Papers.arxiv_2312_13667.threeBodyAsymOperatorApply`,
   `theorem_four_threeBody_asymmetric_solvable` (`Theorem 4`, `Eq. (19)`–`(20)`),
   `threeBody_complete_unfolding`, and `threeBody_bipartite_coloring_asymmetric`: exact
   solvability of the 6-parameter asymmetric 3-body Calogero Hamiltonian, complete unfolding for
   injective couplings, and bipartite 2-coloring with all barriers left-right asymmetric.
-/

public section

namespace Papers.arxiv_2312_13667

open scoped BigOperators Topology
open Filter MeasureTheory Set

/-! ### Private Algebraic and Calculus Helpers -/

private lemma sq_sqrt_three : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)

private lemma sin_three_mul_eq_factors (φ : ℝ) :
    Real.sin (3 * φ) =
      Real.sin φ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) *
        (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by
  have h3 := sq_sqrt_three
  have hsc := Real.sin_sq_add_cos_sq φ
  rw [Real.sin_three_mul]
  calc 3 * Real.sin φ - 4 * Real.sin φ ^ 3
      = Real.sin φ * (3 * (Real.sin φ ^ 2 + Real.cos φ ^ 2) - 4 * Real.sin φ ^ 2) := by
          rw [hsc]; ring
    _ = Real.sin φ * (Real.sqrt 3 ^ 2 * Real.cos φ ^ 2 - Real.sin φ ^ 2) := by rw [h3]; ring
    _ = Real.sin φ * (Real.sqrt 3 * Real.cos φ - Real.sin φ) *
          (Real.sqrt 3 * Real.cos φ + Real.sin φ) := by ring

private lemma contDiffAt_abs_of_ne_zero {α : Type*} [NormedAddCommGroup α] [NormedSpace ℝ α]
    {f : α → ℝ} {x₀ : α} (hf : ContDiffAt ℝ 2 f x₀) (hne : f x₀ ≠ 0) :
    ContDiffAt ℝ 2 (fun x => |f x|) x₀ := by
  rcases lt_or_gt_of_ne hne with hneg | hpos
  · have hev : (fun x => |f x|) =ᶠ[𝓝 x₀] fun x => -f x :=
      (hf.continuousAt.eventually (gt_mem_nhds hneg)).mono fun _ hx => abs_of_neg hx
    exact hf.neg.congr_of_eventuallyEq hev
  · have hev : (fun x => |f x|) =ᶠ[𝓝 x₀] f :=
      (hf.continuousAt.eventually (lt_mem_nhds hpos)).mono fun _ hx => abs_of_pos hx
    exact hf.congr_of_eventuallyEq hev

private lemma exists_not_isRoot_of_nonconst_continuous {s : Set ℝ} (hs : IsPreconnected s)
    {g : ℝ → ℝ} (hg : ContinuousOn g s) {a b : ℝ} (ha : a ∈ s) (hb : b ∈ s) (hab : g a ≠ g b)
    {P : Polynomial ℝ} (hP : P ≠ 0) :
    ∃ x ∈ s, P.eval (g x) ≠ 0 := by
  have hconn : IsPreconnected (g '' s) := hs.image g hg
  have hsub : Set.Ioo (min (g a) (g b)) (max (g a) (g b)) ⊆ g '' s :=
    Set.Ioo_subset_Icc_self.trans
      (hconn.ordConnected.uIcc_subset (Set.mem_image_of_mem g ha) (Set.mem_image_of_mem g hb))
  have hinf : (g '' s).Infinite := (Set.Ioo_infinite (min_lt_max.mpr hab)).mono hsub
  obtain ⟨y, hy_img, hy_nroot⟩ := (hinf.sdiff (Polynomial.finite_setOfPred_isRoot hP)).nonempty
  obtain ⟨x, hx, rfl⟩ := hy_img
  exact ⟨x, hx, hy_nroot⟩

private lemma chamber_jacobi_invariants {a : Equiv.Perm (Fin 3)} {x : Fin 3 → ℝ}
    (hx : x ∈ openWeylChamber a) :
    0 < (jacobiThree x).2.1 ^ 2 + (jacobiThree x).2.2 ^ 2 ∧
      (jacobiThree x).2.1 ≠ 0 ∧
      Real.sqrt 3 * (jacobiThree x).2.2 - (jacobiThree x).2.1 ≠ 0 ∧
      Real.sqrt 3 * (jacobiThree x).2.2 + (jacobiThree x).2.1 ≠ 0 := by
  have hinj := injective_of_mem_openWeylChamber hx
  have h01 : x 0 - x 1 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have h02 : x 0 - x 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have h12 : x 1 - x 2 ≠ 0 := sub_ne_zero.mpr fun h => absurd (hinj h) (by decide)
  have hX : (jacobiThree x).2.1 ≠ 0 := fun h => h01 (by rw [jacobiThree_sub_zero_one, h, mul_zero])
  have hm : Real.sqrt 3 * (jacobiThree x).2.2 - (jacobiThree x).2.1 ≠ 0 :=
    fun h => h12 (by rw [jacobiThree_sub_one_two, h, zero_div])
  have hp : Real.sqrt 3 * (jacobiThree x).2.2 + (jacobiThree x).2.1 ≠ 0 :=
    fun h => h02 (by rw [jacobiThree_sub_zero_two, h, zero_div])
  exact ⟨by positivity, hX, hm, hp⟩

/-! ### 1. Single-Chamber 3-Body Eigenfunctions and Six-Fold Degeneracy (`Eq. (16)`–`(17)`) -/

-- Polar-coordinate factorization of `sin(3φ)` across the three collision lines (`Figure 4`).
private lemma polar_three_angle_sin_eq {ρ φ : ℝ} :
    ρ ^ 3 * Real.sin (3 * φ) =
      (ρ * Real.sin φ) *
        ((Real.sqrt 3 * (ρ * Real.cos φ) - ρ * Real.sin φ) *
         (Real.sqrt 3 * (ρ * Real.cos φ) + ρ * Real.sin φ)) := by
  rw [sin_three_mul_eq_factors]; ring

/-- Single-chamber 3-body eigenfunction `Φ_{n,k}^a(x)` supported exclusively on
`openWeylChamber a` (`Eq. (17)`). -/
noncomputable def threeBodyChamberEigenfun (ω C : ℝ) (a : Equiv.Perm (Fin 3)) (n k : ℕ) :
    (Fin 3 → ℝ) → ℝ :=
  Set.indicator (openWeylChamber a) fun x =>
    let X := (jacobiThree x).2.1
    let Y := (jacobiThree x).2.2
    let ρ := Real.sqrt (X ^ 2 + Y ^ 2)
    threeBodyRadialEigenfun ω C n k ρ *
      (|X * (3 * Y ^ 2 - X ^ 2)| / ρ ^ 3) ^ (angularParam C + 1) *
      (Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k).eval
        (Y * (Y ^ 2 - 3 * X ^ 2) / ρ ^ 3)

theorem threeBodyChamberEigenfun_eq_zero_of_notMem (ω C : ℝ) {a : Equiv.Perm (Fin 3)}
    (n k : ℕ) {x : Fin 3 → ℝ} (hx : x ∉ openWeylChamber a) :
    threeBodyChamberEigenfun ω C a n k x = 0 :=
  Set.indicator_of_notMem hx _

theorem threeBodyChamberEigenfun_polar (ω C : ℝ) {a : Equiv.Perm (Fin 3)} (n k : ℕ)
    {x : Fin 3 → ℝ} (hx : x ∈ openWeylChamber a) {ρ φ : ℝ} (hρ : 0 < ρ)
    (hX : (jacobiThree x).2.1 = ρ * Real.sin φ)
    (hY : (jacobiThree x).2.2 = ρ * Real.cos φ) :
    threeBodyChamberEigenfun ω C a n k x =
      threeBodyRadialEigenfun ω C n k ρ * angularEigenfun3 C k φ := by
  have hsc := Real.sin_sq_add_cos_sq φ
  have hρ_eq : Real.sqrt ((jacobiThree x).2.1 ^ 2 + (jacobiThree x).2.2 ^ 2) = ρ := by
    rw [hX, hY, show (ρ * Real.sin φ) ^ 2 + (ρ * Real.cos φ) ^ 2 = ρ ^ 2 by
      linear_combination ρ ^ 2 * hsc, Real.sqrt_sq hρ.le]
  have hsin_eq :
      |(jacobiThree x).2.1 * (3 * (jacobiThree x).2.2 ^ 2 - (jacobiThree x).2.1 ^ 2)| / ρ ^ 3 =
        |Real.sin (3 * φ)| := by
    have halg : (jacobiThree x).2.1 * (3 * (jacobiThree x).2.2 ^ 2 - (jacobiThree x).2.1 ^ 2) =
        ρ ^ 3 * Real.sin (3 * φ) := by
      rw [hX, hY, Real.sin_three_mul]; linear_combination 3 * ρ ^ 3 * Real.sin φ * hsc
    rw [halg, abs_mul, abs_of_pos (pow_pos hρ 3), mul_div_cancel_left₀ _ (pow_ne_zero 3 hρ.ne')]
  have hcos_eq :
      (jacobiThree x).2.2 * ((jacobiThree x).2.2 ^ 2 - 3 * (jacobiThree x).2.1 ^ 2) / ρ ^ 3 =
        Real.cos (3 * φ) := by
    have halg : (jacobiThree x).2.2 * ((jacobiThree x).2.2 ^ 2 - 3 * (jacobiThree x).2.1 ^ 2) =
        ρ ^ 3 * Real.cos (3 * φ) := by
      rw [hX, hY, Real.cos_three_mul]; linear_combination -3 * ρ ^ 3 * Real.cos φ * hsc
    rw [halg, mul_div_cancel_left₀ _ (pow_ne_zero 3 hρ.ne')]
  rw [angularEigenfun3_def]
  simp only [threeBodyChamberEigenfun, Set.indicator_of_mem hx, hρ_eq, hsin_eq, hcos_eq]
  ring

/-- Ground-state single-chamber eigenfunction `Φ_{0,0}^a(x)` is strictly positive everywhere on
`openWeylChamber a`. -/
theorem threeBodyChamberEigenfun_ground_pos (ω C : ℝ) {a : Equiv.Perm (Fin 3)} {x : Fin 3 → ℝ}
    (hx : x ∈ openWeylChamber a) :
    0 < threeBodyChamberEigenfun ω C a 0 0 x := by
  obtain ⟨hsum_pos, hX, hm, hp⟩ := chamber_jacobi_invariants hx
  have h3 : (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
  have hnum :
      (jacobiThree x).2.1 * (3 * (jacobiThree x).2.2 ^ 2 - (jacobiThree x).2.1 ^ 2) ≠ 0 := by
    have hfac : (jacobiThree x).2.1 * (3 * (jacobiThree x).2.2 ^ 2 - (jacobiThree x).2.1 ^ 2) =
        (jacobiThree x).2.1 * (Real.sqrt 3 * (jacobiThree x).2.2 - (jacobiThree x).2.1) *
          (Real.sqrt 3 * (jacobiThree x).2.2 + (jacobiThree x).2.1) := by
      linear_combination (jacobiThree x).2.1 * (jacobiThree x).2.2 ^ 2 * h3
    rw [hfac]; exact mul_ne_zero (mul_ne_zero hX hm) hp
  have hρ_pos := Real.sqrt_pos.mpr hsum_pos
  simp only [threeBodyChamberEigenfun, Set.indicator_of_mem hx,
    Polynomial.gegenbauerPoly_zero, Polynomial.eval_one, mul_one]
  rw [threeBodyRadialEigenfun_def]
  simp only [Polynomial.genLaguerre_zero, Polynomial.eval_one, mul_one]
  exact mul_pos (mul_pos (Real.rpow_pos_of_pos hρ_pos _) (Real.exp_pos _))
    (Real.rpow_pos_of_pos (div_pos (abs_pos.mpr hnum) (pow_pos hρ_pos 3)) _)

/-- Exact 3-body Calogero eigenvalue equation `Eq. (16)`–`(17)` on every open Weyl chamber
`openWeylChamber a` for `C > -1/4`. -/
theorem calogeroOperatorApply_threeBodyChamberEigenfun (ω C : ℝ) (hC : -(1 / 4 : ℝ) < C)
    (a : Equiv.Perm (Fin 3)) (n k : ℕ) {x : Fin 3 → ℝ} (hx : x ∈ openWeylChamber a) :
    calogeroOperatorApply ω C (threeBodyChamberEigenfun ω C a n k) x =
      threeBodyEnergy ω C n k * threeBodyChamberEigenfun ω C a n k x := by
  have hnhds : openWeylChamber a ∈ 𝓝 x := (isOpen_openWeylChamber a).mem_nhds hx
  let R_fn := threeBodyRadialEigenfun ω C n k
  let A_fn := angularEigenfun3 C k
  let F : ℝ → ℝ → ℝ := fun X Y =>
    let ρ := Real.sqrt (X ^ 2 + Y ^ 2)
    R_fn ρ * (|X * (3 * Y ^ 2 - X ^ 2)| / ρ ^ 3) ^ (angularParam C + 1) *
      (Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k).eval (Y * (Y ^ 2 - 3 * X ^ 2) / ρ ^ 3)
  let uncons : (Fin 3 → ℝ) → ℝ := fun y =>
    (fun _ => (1 : ℝ)) (jacobiThree y).1 * F (jacobiThree y).2.1 (jacobiThree y).2.2
  have hgerm : threeBodyChamberEigenfun ω C a n k =ᶠ[𝓝 x] uncons :=
    Filter.Eventually.mono hnhds fun y hy => by
      have hy' : y ∈ openWeylChamber a := hy
      simp only [threeBodyChamberEigenfun, Set.indicator_of_mem hy', uncons, F, R_fn, one_mul]
  have hlap_eq :
      coordLaplacian (threeBodyChamberEigenfun ω C a n k) x = coordLaplacian uncons x := by
    rw [coordLaplacian_def, coordLaplacian_def]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcont : Continuous (fun t => Function.update x m t) :=
      continuous_pi fun j => by
        by_cases hjm : j = m
        · subst hjm
          have hid_upd : (fun t => Function.update x j t j) = id :=
            funext fun t => Function.update_self j t x
          rw [hid_upd]; exact continuous_id
        · simp [hjm, continuous_const]
    have hct : Tendsto (fun t => Function.update x m t) (𝓝 (x m)) (𝓝 x) := by
      have h1 : ContinuousAt (fun t => Function.update x m t) (x m) := hcont.continuousAt
      simpa only [ContinuousAt, Function.update_eq_self] using h1
    have hupd_ev :
        (fun t => threeBodyChamberEigenfun ω C a n k (Function.update x m t)) =ᶠ[𝓝 (x m)]
          (fun t => uncons (Function.update x m t)) :=
      hgerm.comp_tendsto hct
    exact Filter.EventuallyEq.iteratedDeriv_eq 2 hupd_ev
  set X₀ := (jacobiThree x).2.1; set Y₀ := (jacobiThree x).2.2
  obtain ⟨hsum_pos, hX₀, hm₀, hp₀⟩ := chamber_jacobi_invariants hx
  obtain ⟨U, φ, hU_open, hU_mem, hU_polar, hU_deriv⟩ := exists_local_polar_chart_of_fst_ne_zero hX₀
  have hF_polar : ∀ p ∈ U, F p.1 p.2 = R_fn (Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) * A_fn (φ p) := by
    intro p hp
    obtain ⟨hρp, hpX, hpY⟩ := hU_polar p hp
    have hsc := Real.sin_sq_add_cos_sq (φ p)
    set ρp := Real.sqrt (p.1 ^ 2 + p.2 ^ 2)
    have hsin_eq : |p.1 * (3 * p.2 ^ 2 - p.1 ^ 2)| / ρp ^ 3 = |Real.sin (3 * φ p)| := by
      have halg : p.1 * (3 * p.2 ^ 2 - p.1 ^ 2) = ρp ^ 3 * Real.sin (3 * φ p) := by
        rw [hpX, hpY, Real.sin_three_mul]; linear_combination 3 * ρp ^ 3 * Real.sin (φ p) * hsc
      rw [halg, abs_mul, abs_of_pos (pow_pos hρp 3), mul_div_cancel_left₀ _ (pow_ne_zero 3 hρp.ne')]
    have hcos_eq : p.2 * (p.2 ^ 2 - 3 * p.1 ^ 2) / ρp ^ 3 = Real.cos (3 * φ p) := by
      have halg : p.2 * (p.2 ^ 2 - 3 * p.1 ^ 2) = ρp ^ 3 * Real.cos (3 * φ p) := by
        rw [hpX, hpY, Real.cos_three_mul]; linear_combination -3 * ρp ^ 3 * Real.cos (φ p) * hsc
      rw [halg, mul_div_cancel_left₀ _ (pow_ne_zero 3 hρp.ne')]
    dsimp only [F, A_fn]; rw [angularEigenfun3_def, hsin_eq, hcos_eq]; ring
  set ρ₀ := Real.sqrt (X₀ ^ 2 + Y₀ ^ 2); set φ₀ := φ (X₀, Y₀)
  obtain ⟨hρ₀, hX₀_pol, hY₀_pol⟩ := hU_polar (X₀, Y₀) hU_mem
  have hsin3_ne : Real.sin (3 * φ₀) ≠ 0 := by
    intro h0; have hprod := polar_three_angle_sin_eq (ρ := ρ₀) (φ := φ₀)
    rw [h0, mul_zero, ← hX₀_pol, ← hY₀_pol] at hprod
    exact mul_ne_zero hX₀ (mul_ne_zero hm₀ hp₀) hprod.symm
  have hpoly_cd : ∀ (P : Polynomial ℝ) (z : ℝ), ContDiffAt ℝ 2 (fun t => P.eval t) z :=
    fun P z => by
    simpa using (P.contDiff_aeval (𝕜 := ℝ) (n := 2)).contDiffAt
  have hR_cd : ContDiffAt ℝ 2 R_fn ρ₀ :=
    ((ContDiffAt.rpow_const_of_ne contDiffAt_id hρ₀.ne').mul
      ((contDiffAt_const.mul (contDiffAt_id.pow 2)).div_const 2).exp).mul
      ((hpoly_cd _ _).comp ρ₀ (contDiffAt_const.mul (contDiffAt_id.pow 2)))
  have hA_cd : ContDiffAt ℝ 2 A_fn φ₀ :=
    (ContDiffAt.rpow_const_of_ne
      (contDiffAt_abs_of_ne_zero
        (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)).contDiffAt
        hsin3_ne) (abs_ne_zero.mpr hsin3_ne)).mul
      ((hpoly_cd _ _).comp φ₀
        (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)).contDiffAt)
  have hF_cd : ContDiffAt ℝ 2 (Function.uncurry F) (X₀, Y₀) := by
    have hρ_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) (X₀, Y₀) := by
      have h1 : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) ^ (1 / 2 : ℝ)) (X₀, Y₀) :=
        ((contDiffAt_fst.pow 2).add (contDiffAt_snd.pow 2)).rpow_const_of_ne hsum_pos.ne'
      simpa only [← Real.sqrt_eq_rpow] using h1
    have hnum_ne : X₀ * (3 * Y₀ ^ 2 - X₀ ^ 2) ≠ 0 := by
      have h3 := sq_sqrt_three
      have hprod : ρ₀ ^ 3 * Real.sin (3 * φ₀) =
          X₀ * ((Real.sqrt 3 * Y₀ - X₀) * (Real.sqrt 3 * Y₀ + X₀)) := by
        have hp0 := polar_three_angle_sin_eq (ρ := ρ₀) (φ := φ₀)
        rw [← hX₀_pol, ← hY₀_pol] at hp0
        exact hp0
      have hnum_eq : X₀ * (3 * Y₀ ^ 2 - X₀ ^ 2) = ρ₀ ^ 3 * Real.sin (3 * φ₀) := by
        rw [hprod]
        calc X₀ * (3 * Y₀ ^ 2 - X₀ ^ 2) = X₀ * (Real.sqrt 3 ^ 2 * Y₀ ^ 2 - X₀ ^ 2) := by rw [h3]
          _ = X₀ * ((Real.sqrt 3 * Y₀ - X₀) * (Real.sqrt 3 * Y₀ + X₀)) := by ring
      rw [hnum_eq]
      exact mul_ne_zero (pow_ne_zero 3 hρ₀.ne') hsin3_ne
    have hq_cd : ContDiffAt ℝ 2 (fun p : ℝ × ℝ => p.1 * (3 * p.2 ^ 2 - p.1 ^ 2)) (X₀, Y₀) :=
      contDiffAt_fst.mul ((contDiffAt_const.mul (contDiffAt_snd.pow 2)).sub (contDiffAt_fst.pow 2))
    exact ((hR_cd.comp (X₀, Y₀) hρ_cd).mul
      (ContDiffAt.rpow_const_of_ne ((contDiffAt_abs_of_ne_zero hq_cd hnum_ne).div (hρ_cd.pow 3)
        (pow_ne_zero 3 hρ₀.ne'))
        (div_pos (abs_pos.mpr hnum_ne) (pow_pos hρ₀ 3)).ne')).mul
      ((hpoly_cd _ _).comp (X₀, Y₀) ((contDiffAt_snd.mul ((contDiffAt_snd.pow 2).sub
        (contDiffAt_const.mul (contDiffAt_fst.pow 2)))).div (hρ_cd.pow 3) (pow_ne_zero 3 hρ₀.ne')))
  have hpolar_lap := laplacian2D_polar_prod hX₀ hU_open hU_mem hU_deriv hF_polar hR_cd hA_cd
  have hρ₀_ne := hρ₀.ne'
  have hpot := reducedThreeBodyPotential_polar ω C hρ₀_ne hsin3_ne
  rw [← hX₀_pol, ← hY₀_pol] at hpot
  have hrad := radialCalogero3_eigen_eq ω C n k hρ₀
  have hang := angularCalogeroOp3_angularEigenfun3 hC.le k hsin3_ne
  rw [angularCalogeroOp3_def] at hang
  have h_param :
      9 * ((k : ℝ) + angularParam C + 1) ^ 2 =
        (3 * (k : ℝ) + 3 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 3 / 2) ^ 2 := by
    rw [angularParam_def]
    have hsqrt : Real.sqrt (1 / 4 + C) = (1 / 2 : ℝ) * Real.sqrt (1 + 4 * C) := by
      have hid : 1 + 4 * C = 4 * (1 / 4 + C) := by ring
      have h4 : Real.sqrt 4 = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      rw [hid, Real.sqrt_mul (by norm_num), h4]; ring
    rw [hsqrt]; ring
  have hang_mul :
      -(1 / ρ₀ ^ 2) * R_fn ρ₀ * iteratedDeriv 2 A_fn φ₀ +
        9 * C / (ρ₀ ^ 2 * Real.sin (3 * φ₀) ^ 2) * (R_fn ρ₀ * A_fn φ₀) =
      (1 / ρ₀ ^ 2) * R_fn ρ₀ *
        ((3 * (k : ℝ) + 3 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 3 / 2) ^ 2 * A_fn φ₀) := by
    have h1 := congrArg (fun z => (1 / ρ₀ ^ 2) * R_fn ρ₀ * z) hang
    rw [h_param] at h1; field_simp [hρ₀_ne, hsin3_ne] at h1 ⊢; linear_combination h1
  have h_uncons : uncons = fun y => 1 * F (jacobiThree y).2.1 (jacobiThree y).2.2 := rfl
  have h_op_eq : calogeroOperatorApply ω C (threeBodyChamberEigenfun ω C a n k) x =
      calogeroOperatorApply ω C uncons x := by
    rw [calogeroOperatorApply_def, calogeroOperatorApply_def, hlap_eq, hgerm.self_of_nhds]
  rw [h_op_eq, h_uncons, calogeroOperatorApply_three_jacobi_sep ω C (Φ := fun _ => 1) (φ := F)
    contDiffAt_const (by simp [iteratedDeriv_const]) hF_cd, hgerm.self_of_nhds]
  change 1 * (-iteratedDeriv 2 (fun t => F t Y₀) X₀ - iteratedDeriv 2 (fun t => F X₀ t) Y₀ +
      reducedThreeBodyPotential ω C X₀ Y₀ * F X₀ Y₀) =
    threeBodyEnergy ω C n k * (1 * F X₀ Y₀)
  have hF_xy0 : F X₀ Y₀ = R_fn ρ₀ * A_fn φ₀ := hF_polar (X₀, Y₀) hU_mem
  have hpot_xy0 : reducedThreeBodyPotential ω C X₀ Y₀ =
      (3 / 8 : ℝ) * ω ^ 2 * ρ₀ ^ 2 + 9 * C / (ρ₀ ^ 2 * Real.sin (3 * φ₀) ^ 2) := hpot
  have hpolar_lap' :
      iteratedDeriv 2 (fun t => F t Y₀) X₀ + iteratedDeriv 2 (fun t => F X₀ t) Y₀ =
        (iteratedDeriv 2 R_fn ρ₀ + (1 / ρ₀) * deriv R_fn ρ₀) * A_fn φ₀ +
          (1 / ρ₀ ^ 2) * R_fn ρ₀ * iteratedDeriv 2 A_fn φ₀ := hpolar_lap
  have hrad' :
      -iteratedDeriv 2 R_fn ρ₀ - (1 / ρ₀) * deriv R_fn ρ₀ +
        ((3 * (k : ℝ) + 3 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 3 / 2) ^ 2 / ρ₀ ^ 2 +
          (3 / 8 : ℝ) * ω ^ 2 * ρ₀ ^ 2) * R_fn ρ₀ =
        threeBodyEnergy ω C n k * R_fn ρ₀ := hrad
  rw [hpot_xy0, hF_xy0]
  linear_combination
    -1 * hpolar_lap' + (congrArg (fun z => z * A_fn φ₀) hrad') + hang_mul

/-- Non-vanishing of every single-chamber eigenfunction `Φ_{n,k}^a` inside `openWeylChamber a`
for `C > -1/4`. -/
theorem exists_threeBodyChamberEigenfun_ne_zero (ω C : ℝ) (hC : -(1 / 4 : ℝ) < C)
    (a : Equiv.Perm (Fin 3)) (n k : ℕ) :
    ∃ x ∈ openWeylChamber a, threeBodyChamberEigenfun ω C a n k x ≠ 0 := by
  obtain ⟨x₀, hx₀⟩ := openWeylChamber_nonempty a
  obtain ⟨_, hX₀, hm₀, hp₀⟩ := chamber_jacobi_invariants hx₀
  obtain ⟨U, φ, _, hU_mem, hU_polar, _⟩ := exists_local_polar_chart_of_fst_ne_zero hX₀
  set ρ₀ := Real.sqrt ((jacobiThree x₀).2.1 ^ 2 + (jacobiThree x₀).2.2 ^ 2)
  set φ₀ := φ ((jacobiThree x₀).2.1, (jacobiThree x₀).2.2)
  obtain ⟨hρ₀, hX₀_pol, hY₀_pol⟩ := hU_polar _ hU_mem
  have hsin3_ne : Real.sin (3 * φ₀) ≠ 0 := by
    intro h0; have hprod := polar_three_angle_sin_eq (ρ := ρ₀) (φ := φ₀)
    rw [h0, mul_zero, ← hX₀_pol, ← hY₀_pol] at hprod
    exact mul_ne_zero hX₀ (mul_ne_zero hm₀ hp₀) hprod.symm
  have hP_ne : Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k ≠ 0 := fun h0 => by
    have hpos := Polynomial.eval_one_gegenbauerPoly_pos
      (show 0 < angularParam C + 1 by linarith [angularParam_gt_neg_half hC]) k
    rw [h0, Polynomial.eval_zero] at hpos; exact lt_irrefl 0 hpos
  let μ := 3 * (k : ℝ) + 3 * ((1 / 2 : ℝ) * Real.sqrt (1 + 4 * C)) + 3 / 2
  have hμ_pos : 0 < μ := by
    have hs := Real.sqrt_pos.mpr (show 0 < 1 + 4 * C by linarith); dsimp [μ]; positivity
  let map_pol : ℝ × ℝ → Fin 3 → ℝ := fun p =>
    invJacobiThree (jacobiThree x₀).1 (p.1 * Real.sin p.2) (p.1 * Real.cos p.2)
  have hmap0 : map_pol (ρ₀, φ₀) = x₀ := by
    dsimp [map_pol]; rw [← hX₀_pol, ← hY₀_pol, invJacobiThree_jacobiThree]
  have hmap_cont : Continuous map_pol := continuous_pi fun i => by
    fin_cases i <;> dsimp only [map_pol]
    · simp_rw [show ∀ h, (⟨0, h⟩ : Fin 3) = 0 from fun _ => rfl, invJacobiThree_zero]
      fun_prop
    · simp_rw [show ∀ h, (⟨1, h⟩ : Fin 3) = 1 from fun _ => rfl, invJacobiThree_one]
      fun_prop
    · simp_rw [show ∀ h, (⟨2, h⟩ : Fin 3) = 2 from fun _ => rfl, invJacobiThree_two]
      fun_prop
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp ((isOpen_openWeylChamber a).preimage hmap_cont)
    (ρ₀, φ₀) (by simp [hmap0, hx₀])
  let δ := min (ε / 4) (ρ₀ / 2)
  have hδ : 0 < δ := lt_min (by linarith) (half_pos hρ₀)
  have hθ_ex : ∃ θ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
      (Polynomial.gegenbauerPoly ℝ (angularParam C + 1) k).eval (Real.cos (3 * θ)) ≠ 0 := by
    have hnonconst : ∃ θ₁ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ), ∃ θ₂ ∈ Set.Ioo (φ₀ - δ) (φ₀ + δ),
        Real.cos (3 * θ₁) ≠ Real.cos (3 * θ₂) := by
      by_contra hall; push Not at hall
      have hconst : (fun θ => Real.cos (3 * θ)) =ᶠ[𝓝 φ₀] fun _ => Real.cos (3 * φ₀) :=
        Filter.Eventually.mono
          (Ioo_mem_nhds (by linarith : φ₀ - δ < φ₀) (by linarith : φ₀ < φ₀ + δ))
          fun θ hθ => hall θ hθ φ₀ ⟨by linarith, by linarith⟩
      have hd1 : HasDerivAt (fun θ => Real.cos (3 * θ)) (-3 * Real.sin (3 * φ₀)) φ₀ := by
        refine ((Real.hasDerivAt_cos (3 * φ₀)).comp φ₀
          ((hasDerivAt_id φ₀).const_mul 3)).congr_deriv ?_
        ring
      exact mul_ne_zero (by norm_num) hsin3_ne
        (hd1.unique ((hasDerivAt_const φ₀ (Real.cos (3 * φ₀))).congr_of_eventuallyEq hconst))
    obtain ⟨θ₁, hθ₁, θ₂, hθ₂, hne12⟩ := hnonconst
    exact exists_not_isRoot_of_nonconst_continuous isPreconnected_Ioo
      (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
      hθ₁ hθ₂ hne12 hP_ne
  obtain ⟨θ, hθ_Ioo, hP_eval⟩ := hθ_ex
  have hr_ex : ∃ r ∈ Set.Ioo (ρ₀ - δ) (ρ₀ + δ),
      (Polynomial.genLaguerre ℝ μ n).eval (Real.sqrt (3 / 8) * ω * r ^ 2) ≠ 0 := by
    by_cases hω : ω = 0
    · refine ⟨ρ₀, ⟨by linarith, by linarith⟩, ?_⟩
      simp only [hω, mul_zero, zero_mul, Polynomial.eval_zero_genLaguerre]
      have hcho_pos : ∀ m : ℕ, 0 < Ring.choose (μ + (m : ℝ)) m := by
        intro m; induction m with
        | zero => simp
        | succ m ih =>
          have hrel := Ring.choose_smul_choose (μ + ((m + 1 : ℕ) : ℝ)) (Nat.le_add_left 1 m)
          rw [Nat.choose_one_right, nsmul_eq_mul, Ring.choose_one_right, Nat.add_sub_cancel] at hrel
          have hsub : μ + ((m + 1 : ℕ) : ℝ) - ((1 : ℕ) : ℝ) = μ + (m : ℝ) := by push_cast; ring
          rw [hsub] at hrel
          have hm1 : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
          have hprod : 0 < (μ + ((m + 1 : ℕ) : ℝ)) * Ring.choose (μ + (m : ℝ)) m := by positivity
          nlinarith
      exact (hcho_pos n).ne'
    · have hβ : Real.sqrt (3 / 8) * ω ≠ 0 := mul_ne_zero (by positivity) hω
      exact exists_not_isRoot_of_nonconst_continuous isPreconnected_Ioo
        (continuous_const.mul (continuous_id.pow 2)).continuousOn
        (a := ρ₀) (b := ρ₀ + δ / 2)
        ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
        (fun h => by
          dsimp only [Function.comp_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at h
          have hsq := (mul_eq_mul_left_iff.mp h).resolve_right hβ
          nlinarith)
        (Polynomial.genLaguerre_ne_zero ℝ μ n)
  obtain ⟨r, hr_Ioo, hL_eval⟩ := hr_ex
  have hmem_ch : map_pol (r, θ) ∈ openWeylChamber a := by
    refine hball ?_
    rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq, max_lt_iff]
    have hr1 := hr_Ioo.1; have hr2 := hr_Ioo.2
    have hθ1 := hθ_Ioo.1; have hθ2 := hθ_Ioo.2
    have hδ_le : δ ≤ ε / 4 := min_le_left _ _
    exact ⟨abs_lt.mpr ⟨by linarith, by linarith⟩, abs_lt.mpr ⟨by linarith, by linarith⟩⟩
  have hr_pos : 0 < r := by
    have hr1 := hr_Ioo.1; have hδ_le : δ ≤ ρ₀ / 2 := min_le_right _ _; linarith
  have hJ := jacobiThree_invJacobiThree (jacobiThree x₀).1 (r * Real.sin θ) (r * Real.cos θ)
  have hX_eq : (jacobiThree (map_pol (r, θ))).2.1 = r * Real.sin θ := congrArg (fun p => p.2.1) hJ
  have hY_eq : (jacobiThree (map_pol (r, θ))).2.2 = r * Real.cos θ := congrArg (fun p => p.2.2) hJ
  obtain ⟨_, hX_ne, hm_ne, hp_ne⟩ := chamber_jacobi_invariants hmem_ch
  have hsin3_θ : Real.sin (3 * θ) ≠ 0 := by
    intro h0; have hprod := polar_three_angle_sin_eq (ρ := r) (φ := θ)
    rw [h0, mul_zero, ← hX_eq, ← hY_eq] at hprod
    exact mul_ne_zero hX_ne (mul_ne_zero hm_ne hp_ne) hprod.symm
  refine ⟨map_pol (r, θ), hmem_ch, ?_⟩
  rw [threeBodyChamberEigenfun_polar ω C n k hmem_ch hr_pos hX_eq hY_eq,
    threeBodyRadialEigenfun_def, angularEigenfun3_def]
  dsimp only
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (Real.rpow_pos_of_pos hr_pos _).ne'
    (Real.exp_pos _).ne') hL_eval)
    (mul_ne_zero (Real.rpow_pos_of_pos (abs_pos.mpr hsin3_θ) _).ne' hP_eval)

private lemma linearIndependent_threeBodyChamberEigenfun_of_family (ω : ℝ)
    (C : Equiv.Perm (Fin 3) → ℝ) (hC : ∀ a : Equiv.Perm (Fin 3), -(1 / 4 : ℝ) < C a)
    (n k : ℕ) :
    LinearIndependent ℝ (fun a : Equiv.Perm (Fin 3) => threeBodyChamberEigenfun ω (C a) a n k) := by
  rw [Fintype.linearIndependent_iff]
  intro c hsum a
  obtain ⟨x, hx, hne⟩ := exists_threeBodyChamberEigenfun_ne_zero ω (C a) (hC a) a n k
  have hev := congrFun hsum x
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hev
  rw [Finset.sum_eq_single a] at hev
  · exact (mul_eq_zero.mp hev).resolve_right hne
  · intro b _ hba
    rw [threeBodyChamberEigenfun_eq_zero_of_notMem ω (C b) n k
      (Set.disjoint_left.mp (disjoint_openWeylChamber hba.symm) hx), mul_zero]
  · intro ha; exact absurd (Finset.mem_univ a) ha

/-- Six-fold global degeneracy of the symmetric 3-body Calogero spectrum (`Eq. (16)`–`(17)`):
for any `C > -1/4` and `(n, k)`, the six single-chamber eigenfunctions `a ↦ Φ_{n,k}^a`
(`a : Equiv.Perm (Fin 3)`) are linearly independent over `ℝ` with the same energy `E_{n,k}`. -/
theorem linearIndependent_threeBodyChamberEigenfun (ω C : ℝ) (hC : -(1 / 4 : ℝ) < C)
    (n k : ℕ) :
    LinearIndependent ℝ (fun a : Equiv.Perm (Fin 3) => threeBodyChamberEigenfun ω C a n k) :=
  linearIndependent_threeBodyChamberEigenfun_of_family ω (fun _ => C) (fun _ => hC) n k

/-! ### 2. `Remark 3`: Three Wall Couplings Break Angular Separation -/

/-- Three-parameter wall-coupling potential `Eq. (18)` (with exact factors `4` on the two oblique
barriers `(√3 Y ± X)^{-2}`). -/
@[expose] noncomputable def threeWallPotential (ω Z₁ Z₂ Z₃ X Y : ℝ) : ℝ :=
  (3 / 8 : ℝ) * ω ^ 2 * (X ^ 2 + Y ^ 2) + Z₃ / X ^ 2 +
    4 * Z₁ / (Real.sqrt 3 * Y - X) ^ 2 + 4 * Z₂ / (Real.sqrt 3 * Y + X) ^ 2

theorem threeWallPotential_eq_reduced_of_all_eq (ω C X Y : ℝ) :
    threeWallPotential ω C C C X Y = reducedThreeBodyPotential ω C X Y :=
  rfl

/-- Literal printed expression in `Eq. (18)` of `Calogarar.tex`, inheriting the
missing factor `4` on the oblique barriers `(√3 Y ± X)^{-2}` from `Eq. (14)`. -/
@[expose] noncomputable def literalPrintedThreeWallPotential (ω Z₁ Z₂ Z₃ X Y : ℝ) : ℝ :=
  (3 / 8 : ℝ) * ω ^ 2 * (X ^ 2 + Y ^ 2) + Z₃ / X ^ 2 +
    Z₁ / (Real.sqrt 3 * Y - X) ^ 2 + Z₂ / (Real.sqrt 3 * Y + X) ^ 2

/-- Counterexample showing that the literal printed `Eq. (18)` disagrees with the normalized
three-wall potential `threeWallPotential` even at `(Z₁, Z₂, Z₃) = (1, 1, 1)` and
`(X, Y) = (1, 0)`. -/
theorem literal_eq18_mismatch_counterexample (ω : ℝ) :
    threeWallPotential ω 1 1 1 1 0 ≠ literalPrintedThreeWallPotential ω 1 1 1 1 0 := by
  simp only [threeWallPotential, literalPrintedThreeWallPotential]
  intro h
  norm_num at h
  linarith

/-- Even when `Z₁ = Z₂ = Z₃ = 1`, the literal printed `Eq. (18)` expression (without factors `4`)
fails to reduce to `9 C_eff / sin^2(3φ)` on the unit circle. -/
theorem literal_eq18_no_symmetric_reduction (ω : ℝ) :
    ¬ ∃ C_eff : ℝ, ∀ φ : ℝ, Real.sin (3 * φ) ≠ 0 →
      literalPrintedThreeWallPotential ω 1 1 1 (Real.sin φ) (Real.cos φ) - (3 / 8 : ℝ) * ω ^ 2 =
        9 * C_eff / Real.sin (3 * φ) ^ 2 := by
  rintro ⟨C_eff, hC⟩
  have h3 := sq_sqrt_three
  have hsin_pi2 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; ring
  have h1 := hC (Real.pi / 6) (by
    rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero)
  have h2 := hC (Real.pi / 2) (by rw [hsin_pi2]; norm_num)
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  rw [hsin_pi2] at h2
  simp only [literalPrintedThreeWallPotential, Real.sin_pi_div_six, Real.cos_pi_div_six,
    Real.sin_pi_div_two, Real.cos_pi_div_two] at h1 h2
  have hs3 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    calc Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 2 := by ring
      _ = 3 / 2 := by rw [h3]
  have hid1 : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    calc (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 := by rw [h3]; norm_num
  rw [hid1, show Real.sqrt 3 * (Real.sqrt 3 / 2) - 1 / 2 = 1 by linarith,
    show Real.sqrt 3 * (Real.sqrt 3 / 2) + 1 / 2 = 2 by linarith] at h1
  norm_num at h1 h2
  linarith

/-- **`Remark 3` (`\label{mezilemma}`, `Eq. (18)`)**: If `(Z₁, Z₂, Z₃)` are not all equal, no
effective coupling `C_eff` represents the angular potential of `threeWallPotential` on the unit
circle as `9 C_eff / sin^2(3φ)`. -/
theorem remark_three_wall_couplings_break_angular_reduction (ω Z₁ Z₂ Z₃ : ℝ)
    (hne : ¬ (Z₁ = Z₂ ∧ Z₂ = Z₃)) :
    ¬ ∃ C_eff : ℝ, ∀ φ : ℝ, Real.sin (3 * φ) ≠ 0 →
      threeWallPotential ω Z₁ Z₂ Z₃ (Real.sin φ) (Real.cos φ) - (3 / 8 : ℝ) * ω ^ 2 =
        9 * C_eff / Real.sin (3 * φ) ^ 2 := by
  rintro ⟨C_eff, hC⟩
  have h3 := sq_sqrt_three
  have hsin_pi2 : Real.sin (3 * (Real.pi / 2)) = -1 := by
    rw [show 3 * (Real.pi / 2) = Real.pi + Real.pi / 2 by ring, Real.sin_add,
      Real.sin_pi, Real.cos_pi, Real.sin_pi_div_two]; ring
  have hsin_5pi2 : Real.sin (3 * (5 * Real.pi / 6)) = 1 := by
    rw [show 3 * (5 * Real.pi / 6) = 2 * Real.pi + Real.pi / 2 by ring,
      Real.sin_add, Real.sin_two_pi, Real.cos_two_pi, Real.sin_pi_div_two]; ring
  have h1 := hC (Real.pi / 6) (by
    rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two]; exact one_ne_zero)
  have h2 := hC (Real.pi / 2) (by rw [hsin_pi2]; norm_num)
  have h3' := hC (5 * Real.pi / 6) (by rw [hsin_5pi2]; exact one_ne_zero)
  rw [show 3 * (Real.pi / 6) = Real.pi / 2 by ring, Real.sin_pi_div_two] at h1
  rw [hsin_pi2] at h2; rw [hsin_5pi2] at h3'
  simp only [threeWallPotential, Real.sin_pi_div_six, Real.cos_pi_div_six, Real.sin_pi_div_two,
    Real.cos_pi_div_two] at h1 h2
  have hs5 : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hc5 : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  simp only [threeWallPotential, hs5, hc5] at h3'
  have hs3 : Real.sqrt 3 * (Real.sqrt 3 / 2) = 3 / 2 := by
    calc Real.sqrt 3 * (Real.sqrt 3 / 2) = Real.sqrt 3 ^ 2 / 2 := by ring
      _ = 3 / 2 := by rw [h3]
  have hid1 : (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 := by
    calc (1 / 2 : ℝ) ^ 2 + (Real.sqrt 3 / 2) ^ 2 = 1 / 4 + Real.sqrt 3 ^ 2 / 4 := by ring
      _ = 1 := by rw [h3]; norm_num
  have hid2 : (1 / 2 : ℝ) ^ 2 + (-(Real.sqrt 3 / 2)) ^ 2 = 1 := by linarith
  rw [hid1, show Real.sqrt 3 * (Real.sqrt 3 / 2) - 1 / 2 = 1 by linarith,
    show Real.sqrt 3 * (Real.sqrt 3 / 2) + 1 / 2 = 2 by linarith] at h1
  rw [hid2, show Real.sqrt 3 * (-(Real.sqrt 3 / 2)) - 1 / 2 = -2 by linarith,
    show Real.sqrt 3 * (-(Real.sqrt 3 / 2)) + 1 / 2 = -1 by linarith] at h3'
  norm_num at h1 h2 h3'
  exact hne ⟨by linarith, by linarith⟩

/-! ### 3. `Theorem 4`: Exact Solvability of the 6-Parameter Asymmetric Model -/

/-- Six-parameter Weyl-chamber-dependent 3-body Calogero differential operator
`H^{(3)}(ω, \vec{C}) = ⨁_a H^{(3)}(ω, C_a)` (`Eq. (19)`–`(20)`). -/
@[expose] noncomputable def threeBodyAsymOperatorApply (ω : ℝ)
    (C : Equiv.Perm (Fin 3) → ℝ) (ψ : (Fin 3 → ℝ) → ℝ) (x : Fin 3 → ℝ) : ℝ :=
  asymmetricCalogeroOperatorApply (A := 3) ω C ψ x

/-- **`Theorem 4` (`\label{3theo}`, `Eq. (19)`–`(20)`)**: For arbitrary six chamber couplings
`C : Equiv.Perm (Fin 3) → ℝ` with `C a > -1/4`, the direct-sum 3-body Hamiltonian
`threeBodyAsymOperatorApply ω C` is exactly solvable on every open Weyl chamber
`openWeylChamber a`. -/
theorem theorem_four_threeBody_asymmetric_solvable (ω : ℝ) (C : Equiv.Perm (Fin 3) → ℝ)
    (hC : ∀ a : Equiv.Perm (Fin 3), -(1 / 4 : ℝ) < C a) :
    (∀ (a : Equiv.Perm (Fin 3)) (n k : ℕ) {x : Fin 3 → ℝ},
      x ∈ openWeylChamber a →
      threeBodyAsymOperatorApply ω C (threeBodyChamberEigenfun ω (C a) a n k) x =
        threeBodyEnergy ω (C a) n k * threeBodyChamberEigenfun ω (C a) a n k x) ∧
    (∀ (a b : Equiv.Perm (Fin 3)) (n k : ℕ) {x : Fin 3 → ℝ},
      a ≠ b → x ∈ openWeylChamber b →
      threeBodyChamberEigenfun ω (C a) a n k x = 0) ∧
    (∀ n k : ℕ,
      LinearIndependent ℝ
        (fun a : Equiv.Perm (Fin 3) => threeBodyChamberEigenfun ω (C a) a n k)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a n k x hx
    rw [threeBodyAsymOperatorApply, asymmetricCalogeroOperatorApply_eq_on_chamber ω C _ hx]
    exact calogeroOperatorApply_threeBodyChamberEigenfun ω (C a) (hC a) a n k hx
  · intro a b n k x hab hxb
    exact threeBodyChamberEigenfun_eq_zero_of_notMem ω (C a) n k
      (Set.disjoint_left.mp (disjoint_openWeylChamber hab.symm) hxb)
  · intro n k
    exact linearIndependent_threeBodyChamberEigenfun_of_family ω C hC n k

/-- Complete unfolding of the six-fold global degeneracy when `ω ≠ 0` and the six chamber
couplings `a ↦ C a` are pairwise distinct on `(-1/4, ∞)`. -/
theorem threeBody_complete_unfolding {ω : ℝ} (hω : ω ≠ 0) {C : Equiv.Perm (Fin 3) → ℝ}
    (hC : ∀ a : Equiv.Perm (Fin 3), -(1 / 4 : ℝ) < C a) (hinj : Function.Injective C)
    (n k : ℕ) :
    Function.Injective (fun a : Equiv.Perm (Fin 3) => threeBodyEnergy ω (C a) n k) := by
  intro a b hab
  dsimp only at hab
  rw [threeBodyEnergy_def, threeBodyEnergy_def] at hab
  have hsqrt : Real.sqrt (1 + 4 * C a) = Real.sqrt (1 + 4 * C b) := by
    have h1 := (mul_eq_mul_left_iff.mp hab).resolve_right (mul_ne_zero (by positivity) hω)
    linarith
  have hsq : 1 + 4 * C a = 1 + 4 * C b := by
    calc 1 + 4 * C a = Real.sqrt (1 + 4 * C a) ^ 2 := (Real.sq_sqrt (by linarith [hC a])).symm
      _ = Real.sqrt (1 + 4 * C b) ^ 2 := by rw [hsqrt]
      _ = 1 + 4 * C b := Real.sq_sqrt (by linarith [hC b])
  exact hinj (by linarith)

/-- Bipartite 2-coloring of the six 3-body Weyl chambers by permutation parity (`Section 3.3`),
assigning `C_even` to even permutations (`{123}, {231}, {312}`) and `C_odd` to odd
permutations (`{213}, {321}, {132}`). -/
@[expose] def threeBodyParityColoring (C_even C_odd : ℝ) (a : Equiv.Perm (Fin 3)) : ℝ :=
  if Equiv.Perm.sign a = 1 then C_even else C_odd

/-- In the bipartite 2-coloring with `C_even ≠ C_odd`, every transposition wall between adjacent
chambers `a` and `a * Equiv.swap i j` (`i ≠ j`) is left-right asymmetric, while three-fold
degeneracy persists within each parity class. -/
theorem threeBody_bipartite_coloring_asymmetric {C_even C_odd : ℝ} (hne : C_even ≠ C_odd)
    (a : Equiv.Perm (Fin 3)) {i j : Fin 3} (hij : i ≠ j) :
    threeBodyParityColoring C_even C_odd a ≠
      threeBodyParityColoring C_even C_odd (a * Equiv.swap i j) := by
  simp only [threeBodyParityColoring, map_mul, Equiv.Perm.sign_swap hij]
  rcases Int.units_eq_one_or (Equiv.Perm.sign a) with ha | ha
  · simp [ha, hne]
  · simp [ha, hne.symm]

end Papers.arxiv_2312_13667
