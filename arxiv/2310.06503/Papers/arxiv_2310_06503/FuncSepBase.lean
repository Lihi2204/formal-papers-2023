module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: G. Polychrou, "Functional separation
   solutions of the Sinh-Gordon type equations", arXiv:2310.06503 (v4),
   https://arxiv.org/abs/2310.06503, DOI: https://doi.org/10.4153/S0008439525100799. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_06503.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Functional Separation Equivalence and Fourth-Order Jet Compatibility

Foundational Definition 1 equivalence between additive functional separation
`f(w(x, y)) = A(x) + B(y)` and mixed-partial compatibility `w_xy = F(w) w_x w_y` (`F = -f'' / f'`),
together with third- and fourth-order compatibility derivations for the general nonlinear PDE
`w_xx - δ^2 w_yy = Q(w)` in Section 2 of Polychrou (`arXiv:2310.06503v4`), proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2310_06503.isFuncSepCompatible_of_isFuncSepAdditive`,
  `Papers.arxiv_2310_06503.isFuncSepAdditive_of_isFuncSepCompatible`,
  `Papers.arxiv_2310_06503.exists_isFuncSepAdditive_of_isFuncSepCompatible`:
  equivalence between additive functional separation and mixed-partial compatibility on open
  rectangles.
* `Papers.arxiv_2310_06503.funcSep_mixedPartial_two_one`,
  `Papers.arxiv_2310_06503.funcSep_partialSnd_mixedPartial`:
  third-order derivatives of `w_xy = F(w) w_x w_y`.
* `Papers.arxiv_2310_06503.funcSep_nonlinearWave_fourthOrder_compatibility`:
  fourth-order compatibility equation `w_xxyx = w_xxxy` for `IsNonlinearWaveSol Ω δ Q w`.
* `Papers.arxiv_2310_06503.funcSep_nonlinearWave_profile_odes_at`:
  decoupling of `\label{FandQ}` (`3 Q F' + 2 Q F^2 + Q' F = Q''`) and `\label{EquationF}`
  (`F'' + 2 F' F = 0`) at any level `u` admitting two non-characteristic points with distinct
  jet values `w_x^2 - unitImagSign δ * w_y^2`.

## Source correspondence

* `Functionally_separation.tex` (`arXiv:2310.06503v4`):
  * Definition 1 (lines 74–84): `isFuncSepCompatible_of_isFuncSepAdditive`,
    `isFuncSepAdditive_of_isFuncSepCompatible`, `exists_isFuncSepAdditive_of_isFuncSepCompatible`.
  * Section 2 (lines 273–311):
    `funcSep_mixedPartial_two_one`, `funcSep_partialSnd_mixedPartial`,
    `funcSep_nonlinearWave_fourthOrder_compatibility`,
    `funcSep_nonlinearWave_profile_odes_at`.
-/

public section

namespace Papers.arxiv_2310_06503

open Filter PlanarPDE Set
open scoped ContDiff Topology

/-! ### 1. Equivalence of Additive and Mixed-Partial Functional Separation -/

private lemma differentiableAt_of_contDiffOn {U : Set ℝ} {n : WithTop ℕ∞} {f : ℝ → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ n f U) (hn : 1 ≤ n) {u : ℝ} (hu : u ∈ U) :
    DifferentiableAt ℝ f u :=
  (hf.contDiffAt (hU.mem_nhds hu)).differentiableAt (ne_of_gt (lt_of_lt_of_le zero_lt_one hn))

private lemma deriv_deriv_eq_iteratedDeriv_two (f : ℝ → ℝ) (u : ℝ) :
    deriv (deriv f) u = iteratedDeriv 2 f u := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]

private lemma differentiableAt_comp_fst {g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (w p)) (hw : DifferentiableAt ℝ (fun x ↦ w (x, p.2)) p.1) :
    DifferentiableAt ℝ (fun x ↦ g (w (x, p.2))) p.1 :=
  DifferentiableAt.comp p.1 hg hw

private lemma differentiableAt_comp_snd {g : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hg : DifferentiableAt ℝ g (w p)) (hw : DifferentiableAt ℝ (fun y ↦ w (p.1, y)) p.2) :
    DifferentiableAt ℝ (fun y ↦ g (w (p.1, y))) p.2 :=
  DifferentiableAt.comp p.2 hg hw

private lemma partialFst_partialFst_eq (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialFst (partialFst w) p = iteratedPartialFst 2 w p := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedPartialFst_succ', iteratedPartialFst_one]

private lemma partialSnd_partialSnd_eq (w : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    partialSnd (partialSnd w) p = iteratedPartialSnd 2 w p := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedPartialSnd_succ', iteratedPartialSnd_one]

/-- Forward direction of Definition 1 (`Functionally_separation.tex:74–84`): any `C^2` function `w`
satisfying additive functional separation `f(w(x, y)) = A(x) + B(y)` on an open planar domain `Ω`
satisfies mixed-partial compatibility `w_xy = F(w) w_x w_y` with `F = funcSepProfile f = -f'' / f'`,
requiring no regularity assumptions on `A` or `B`. -/
theorem isFuncSepCompatible_of_isFuncSepAdditive {Ω : Set (ℝ × ℝ)} {U : Set ℝ}
    {f A B : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hsep : IsFuncSepAdditive Ω U f A B w) :
    IsFuncSepCompatible Ω (funcSepProfile f) w := by
  rw [isFuncSepAdditive_iff] at hsep
  rcases hsep with ⟨hw, hf, hf', _hinj, hwU, hadd⟩
  rw [isFuncSepCompatible_iff]
  refine ⟨hw, fun p hp ↦ ?_⟩
  let g : ℝ × ℝ → ℝ := fun q ↦ f (w q)
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hfst_g : ∀ q ∈ Ω, partialFst g q = deriv f (w q) * partialFst w q := fun q hq ↦
    partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hf (by norm_num) (hwU hq))
      (hw.differentiableAt_fst hΩ (by norm_num) hq)
  obtain ⟨U₁, U₂, hU₁, hU₂, hp₁, hp₂, hprod⟩ := isOpen_prod_iff.mp hΩ p.1 p.2 hp
  have hconst_y : ∀ y ∈ U₂, partialFst g (p.1, y) = partialFst g p := by
    intro y hy
    have hev : (fun x ↦ g (x, y)) =ᶠ[𝓝 p.1] fun x ↦ g (x, p.2) + (B y - B p.2) := by
      filter_upwards [hU₁.mem_nhds hp₁] with x hx
      change f (w (x, y)) = f (w (x, p.2)) + (B y - B p.2)
      rw [hadd (x, y) (hprod (mk_mem_prod hx hy)), hadd (x, p.2) (hprod (mk_mem_prod hx hp₂))]; ring
    rw [partialFst_def, hev.deriv_eq, deriv_add_const, ← partialFst_def]
  have hzero : partialSnd (partialFst g) p = 0 := by
    have hev2 : (fun y ↦ partialFst g (p.1, y)) =ᶠ[𝓝 p.2] fun _ ↦ partialFst g p := by
      filter_upwards [hU₂.mem_nhds hp₂] with y hy using hconst_y y hy
    rw [partialSnd_def, hev2.deriv_eq, deriv_const]
  have hexpand : partialSnd (partialFst g) p =
      iteratedDeriv 2 f (w p) * partialSnd w p * partialFst w p +
        deriv f (w p) * mixedPartial 1 1 w p := by
    rw [partialSnd_congrOn hΩ hp hfst_g,
      partialSnd_mul
        (differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hf1 le_rfl (hwU hp))
          (hw.differentiableAt_snd hΩ (by norm_num) hp))
        ((hw.partialFst hΩ).differentiableAt_snd hΩ le_rfl hp),
      partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hf1 le_rfl (hwU hp))
        (hw.differentiableAt_snd hΩ (by norm_num) hp),
      deriv_deriv_eq_iteratedDeriv_two,
      ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hw hp, ← mixedPartial_one_one]
  rw [hzero] at hexpand
  have hfp : deriv f (w p) ≠ 0 := hf' (w p) (hwU hp)
  rw [funcSepProfile_apply]; field_simp [hfp]; linear_combination -hexpand

/-- Explicit converse of Definition 1 on open rectangles (`Functionally_separation.tex:74–84`):
if `w` satisfies `IsFuncSepCompatible (I ×ˢ J) F w` on an open rectangle `I ×ˢ J` and `f` is an
injective `C^2` transformation on `U` with `f' ≠ 0` and `funcSepProfile f = F` on `U`, then
`f(w(x, y)) = A(x) + B(y)` holds on `I ×ˢ J` with `A(x) = f(w(x, y₀))` and
`B(y) = f(w(x₀, y)) - f(w(x₀, y₀))`. -/
theorem isFuncSepAdditive_of_isFuncSepCompatible {I J U : Set ℝ} {F f : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hU : IsOpen U) (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hf : ContDiffOn ℝ 2 f U) (hf' : ∀ u ∈ U, deriv f u ≠ 0) (hinj : Set.InjOn f U)
    (hprofile : ∀ u ∈ U, funcSepProfile f u = F u)
    (hcomp : IsFuncSepCompatible (I ×ˢ J) F w) (hwU : MapsTo w (I ×ˢ J) U) :
    IsFuncSepAdditive (I ×ˢ J) U f (fun x ↦ f (w (x, y₀)))
      (fun y ↦ f (w (x₀, y)) - f (w (x₀, y₀))) w := by
  rw [isFuncSepCompatible_iff] at hcomp
  rcases hcomp with ⟨hw, hwxy⟩
  rw [isFuncSepAdditive_iff]
  refine ⟨hw, hf, hf', hinj, hwU, ?_⟩
  have hIJ : IsOpen (I ×ˢ J) := hI.prod hJ
  let g : ℝ × ℝ → ℝ := fun q ↦ f (w q)
  have hg2 : ContDiffOn ℝ 2 g (I ×ˢ J) := hf.comp hw hwU
  have hf1 : ContDiffOn ℝ 1 (deriv f) U := hf.deriv_of_isOpen hU (by norm_num)
  have hsnd_g : ∀ q ∈ I ×ˢ J, partialSnd g q = deriv f (w q) * partialSnd w q := fun q hq ↦
    partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hf (by norm_num) (hwU hq))
      (hw.differentiableAt_snd hIJ (by norm_num) hq)
  have hmixed_g : ∀ q ∈ I ×ˢ J, partialFst (partialSnd g) q = 0 := by
    intro q hq
    rw [partialFst_congrOn hIJ hq hsnd_g,
      partialFst_mul
        (differentiableAt_comp_fst (differentiableAt_of_contDiffOn hU hf1 le_rfl (hwU hq))
          (hw.differentiableAt_fst hIJ (by norm_num) hq))
        ((hw.partialSnd hIJ).differentiableAt_fst hIJ le_rfl hq),
      partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hf1 le_rfl (hwU hq))
        (hw.differentiableAt_fst hIJ (by norm_num) hq),
      deriv_deriv_eq_iteratedDeriv_two, ← mixedPartial_one_one, hwxy q hq]
    have hprof := hprofile (w q) (hwU hq)
    rw [funcSepProfile_apply] at hprof
    have hfp : deriv f (w q) ≠ 0 := hf' (w q) (hwU hq)
    have hfpp : iteratedDeriv 2 f (w q) = -F (w q) * deriv f (w q) := by
      field_simp [hfp] at hprof; linear_combination -hprof
    rw [hfpp]; ring
  have hgy_const : ∀ x ∈ I, ∀ y ∈ J, partialSnd g (x, y) = partialSnd g (x₀, y) := fun x hx y hy ↦
    eq_of_partialFst_eq_zero hI hIc hJ (hg2.partialSnd hIJ) hmixed_g hx hx₀ hy
  let H : ℝ × ℝ → ℝ := fun q ↦ g q - g (x₀, q.2)
  have hH1 : ContDiffOn ℝ 1 H (I ×ˢ J) :=
    (hg2.sub (hg2.comp (contDiffOn_const.prodMk contDiffOn_snd) (fun _ hq ↦ ⟨hx₀, hq.2⟩))).of_le
      (by norm_num)
  have hHy_zero : ∀ q ∈ I ×ˢ J, partialSnd H q = 0 := by
    intro q hq
    have hdx₀ : DifferentiableAt ℝ (fun y ↦ g (x₀, y)) q.2 :=
      hg2.differentiableAt_snd hIJ (by norm_num) (p := (x₀, q.2)) ⟨hx₀, hq.2⟩
    change partialSnd (fun r ↦ g r - g (x₀, r.2)) q = 0
    rw [partialSnd_sub (hg2.differentiableAt_snd hIJ (by norm_num) hq) hdx₀]
    change partialSnd g q - partialSnd g (x₀, q.2) = 0
    rw [show q = (q.1, q.2) from rfl, hgy_const q.1 hq.1 q.2 hq.2, sub_self]
  intro p hp
  have hHeq : H (p.1, p.2) = H (p.1, y₀) :=
    eq_of_partialSnd_eq_zero hI hJ hJc hH1 hHy_zero hp.1 hp.2 hy₀
  change g (p.1, p.2) = g (p.1, y₀) + (g (x₀, p.2) - g (x₀, y₀))
  linear_combination hHeq

/-- Existential converse of Definition 1 on open rectangles (`Functionally_separation.tex:74–84`),
packaging `C^2` factor functions `A` on `I` and `B` on `J`. -/
theorem exists_isFuncSepAdditive_of_isFuncSepCompatible {I J U : Set ℝ} {F f : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} {x₀ y₀ : ℝ} (hI : IsOpen I) (hIc : Convex ℝ I) (hJ : IsOpen J)
    (hJc : Convex ℝ J) (hU : IsOpen U) (hx₀ : x₀ ∈ I) (hy₀ : y₀ ∈ J)
    (hf : ContDiffOn ℝ 2 f U) (hf' : ∀ u ∈ U, deriv f u ≠ 0) (hinj : Set.InjOn f U)
    (hprofile : ∀ u ∈ U, funcSepProfile f u = F u)
    (hcomp : IsFuncSepCompatible (I ×ˢ J) F w) (hwU : MapsTo w (I ×ˢ J) U) :
    ∃ A B : ℝ → ℝ, ContDiffOn ℝ 2 A I ∧ ContDiffOn ℝ 2 B J ∧
      IsFuncSepAdditive (I ×ˢ J) U f A B w := by
  have hw : ContDiffOn ℝ 2 w (I ×ˢ J) := (isFuncSepCompatible_iff _ _ _).mp hcomp |>.1
  have hg2 : ContDiffOn ℝ 2 (fun q ↦ f (w q)) (I ×ˢ J) := hf.comp hw hwU
  exact ⟨_, _, hg2.comp (contDiffOn_id.prodMk contDiffOn_const) (fun _ hx ↦ ⟨hx, hy₀⟩),
    (hg2.comp (contDiffOn_const.prodMk contDiffOn_id) (fun _ hy ↦ ⟨hx₀, hy⟩)).sub contDiffOn_const,
    isFuncSepAdditive_of_isFuncSepCompatible hI hIc hJ hJc hU hx₀ hy₀ hf hf' hinj hprofile
      hcomp hwU⟩

/-! ### 2. Third- and Fourth-Order Jet Compatibility for `w_xx - δ^2 w_yy = Q(w)` -/

/-- Third-order `x`-derivative of the compatibility equation (`Functionally_separation.tex:281`):
`w_xxy = (F'(w) + F(w)^2) w_x^2 w_y + F(w) w_xx w_y`. -/
theorem funcSep_mixedPartial_two_one {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {F : ℝ → ℝ} {w : ℝ × ℝ → ℝ}
    (hΩ : IsOpen Ω) (hU : IsOpen U) (hw3 : ContDiffOn ℝ 3 w Ω) (hF1 : ContDiffOn ℝ 1 F U)
    (hwU : MapsTo w Ω U) (hcomp : IsFuncSepCompatible Ω F w) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    mixedPartial 2 1 w p =
      (deriv F (w p) + F (w p) ^ 2) * partialFst w p ^ 2 * partialSnd w p +
        F (w p) * iteratedPartialFst 2 w p * partialSnd w p := by
  have hwxy := (isFuncSepCompatible_iff Ω F w).mp hcomp |>.2
  have hw3_21 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) w Ω := hw3
  have hdfF := differentiableAt_comp_fst (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
    (hw3.differentiableAt_fst hΩ (by norm_num) hp)
  have hdf_wx := (hw3_21.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp
  have hdf_wy := (hw3_21.partialSnd hΩ).differentiableAt_fst hΩ (by norm_num) hp
  rw [show (2 : ℕ) = 1 + 1 from rfl, mixedPartial_succ_left, partialFst_congrOn hΩ hp hwxy,
    partialFst_mul (hdfF.mul hdf_wx) hdf_wy, partialFst_mul hdfF hdf_wx,
    partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
      (hw3.differentiableAt_fst hΩ (by norm_num) hp),
    partialFst_partialFst_eq, ← mixedPartial_one_one, hwxy p hp]
  ring

/-- Third-order `y`-derivative of the compatibility equation (`Functionally_separation.tex:283`):
`(w_xy)_y = (F'(w) + F(w)^2) w_x w_y^2 + F(w) w_x w_yy`. -/
theorem funcSep_partialSnd_mixedPartial {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {F : ℝ → ℝ}
    {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U) (hw3 : ContDiffOn ℝ 3 w Ω)
    (hF1 : ContDiffOn ℝ 1 F U) (hwU : MapsTo w Ω U) (hcomp : IsFuncSepCompatible Ω F w)
    {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialSnd (mixedPartial 1 1 w) p =
      (deriv F (w p) + F (w p) ^ 2) * partialFst w p * partialSnd w p ^ 2 +
        F (w p) * partialFst w p * iteratedPartialSnd 2 w p := by
  have hwxy := (isFuncSepCompatible_iff Ω F w).mp hcomp |>.2
  have hw3_21 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + 1) w Ω := hw3
  have hdfF := differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
    (hw3.differentiableAt_snd hΩ (by norm_num) hp)
  have hdf_wx := (hw3_21.partialFst hΩ).differentiableAt_snd hΩ (by norm_num) hp
  have hdf_wy := (hw3_21.partialSnd hΩ).differentiableAt_snd hΩ (by norm_num) hp
  rw [partialSnd_congrOn hΩ hp hwxy,
    partialSnd_mul (hdfF.mul hdf_wx) hdf_wy, partialSnd_mul hdfF hdf_wx,
    partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
      (hw3.differentiableAt_snd hΩ (by norm_num) hp),
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ (hw3.of_le (by norm_num)) hp,
    ← mixedPartial_one_one, hwxy p hp, partialSnd_partialSnd_eq]
  ring

/-- **Fourth-order compatibility equation for `w_xx - δ^2 w_yy = Q(w)`**
(`Functionally_separation.tex:285–311`): for any `C^4` solution `w` of `IsNonlinearWaveSol Ω δ Q w`
compatible with `w_xy = F(w) w_x w_y`, the mixed-partial identity `w_xxyx = w_xxxy` yields
`w_x w_y ((3 Q F' + 2 Q F^2 + Q' F - Q'') + (F'' + 2 F F') (w_x^2 - δ^2 w_y^2)) = 0`. -/
theorem funcSep_nonlinearWave_fourthOrder_compatibility {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ : ℂ}
    {F Q : ℝ → ℝ} {w : ℝ × ℝ → ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U) (hwU : MapsTo w Ω U)
    (hQ2 : ContDiffOn ℝ 2 Q U) (hsol : IsNonlinearWaveSol Ω δ Q w)
    (hcomp : IsFuncSepCompatible Ω F w) {p : ℝ × ℝ} (hp : p ∈ Ω) :
    partialFst w p * partialSnd w p *
      (F (w p) * deriv Q (w p) + 2 * F (w p) ^ 2 * Q (w p) + 3 * deriv F (w p) * Q (w p) -
        iteratedDeriv 2 Q (w p) +
        (iteratedDeriv 2 F (w p) + 2 * F (w p) * deriv F (w p)) *
          (partialFst w p ^ 2 - unitImagSign δ * partialSnd w p ^ 2)) = 0 := by
  set σ := unitImagSign δ
  have hpde : ∀ q ∈ Ω, iteratedPartialFst 2 w q - σ * iteratedPartialSnd 2 w q = Q (w q) :=
    fun q hq ↦ by simpa [σ, boxOp_apply] using ((isNonlinearWaveSol_iff Ω δ Q w).mp hsol).2 q hq
  have hwxy := (isFuncSepCompatible_iff Ω F w).mp hcomp |>.2
  have hw3 : ContDiffOn ℝ 3 w Ω := hw4.of_le (by norm_num)
  have hw2 : ContDiffOn ℝ 2 w Ω := hw4.of_le (by norm_num)
  have hF1 : ContDiffOn ℝ 1 F U := hF2.of_le (by norm_num)
  have hF'1 : ContDiffOn ℝ 1 (deriv F) U := hF2.deriv_of_isOpen hU (by norm_num)
  have hQ1 : ContDiffOn ℝ 1 Q U := hQ2.of_le (by norm_num)
  have hQ'1 : ContDiffOn ℝ 1 (deriv Q) U := hQ2.deriv_of_isOpen hU (by norm_num)
  have hw4_31 : ContDiffOn ℝ ((3 : WithTop ℕ∞) + 1) w Ω := hw4
  have hw4_22 : ContDiffOn ℝ ((2 : WithTop ℕ∞) + (2 : ℕ)) w Ω := hw4
  have hwxx : ∀ q ∈ Ω, iteratedPartialFst 2 w q = σ * iteratedPartialSnd 2 w q + Q (w q) :=
    fun q hq ↦ by linear_combination hpde q hq
  have hwxxx : ∀ q ∈ Ω, iteratedPartialFst 3 w q =
      σ * ((deriv F (w q) + F (w q) ^ 2) * partialFst w q * partialSnd w q ^ 2 +
        F (w q) * partialFst w q * iteratedPartialSnd 2 w q) +
        deriv Q (w q) * partialFst w q := by
    intro q hq
    have hd_wyy := (hw4_22.iteratedPartialSnd 2 hΩ).differentiableAt_fst hΩ (by norm_num) hq
    have hd_Qw := differentiableAt_comp_fst (differentiableAt_of_contDiffOn hU hQ1 le_rfl (hwU hq))
      (hw4.differentiableAt_fst hΩ (by norm_num) hq)
    have hstep : iteratedPartialFst 3 w q =
        σ * partialFst (iteratedPartialSnd 2 w) q + deriv Q (w q) * partialFst w q := by
      rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedPartialFst_succ,
        partialFst_congrOn hΩ hq hwxx, partialFst_add (hd_wyy.const_mul σ) hd_Qw,
        show (fun r : ℝ × ℝ ↦ σ * iteratedPartialSnd 2 w r) =
          (fun r ↦ σ • iteratedPartialSnd 2 w r) from rfl,
        partialFst_const_smul, smul_eq_mul,
        partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hQ1 le_rfl (hwU hq))
          (hw4.differentiableAt_fst hΩ (by norm_num) hq)]
    have hcomm_yyx : partialFst (iteratedPartialSnd 2 w) q =
        partialSnd (mixedPartial 1 1 w) q := by
      rw [partialFst_iteratedPartialSnd hΩ (show ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) w Ω
          from hw3) hq, ← partialSnd_partialSnd_eq]
      refine partialSnd_congrOn hΩ hq fun r hr ↦ ?_
      rw [mixedPartial_one_one, partialFst_partialSnd_eq_partialSnd_partialFst hΩ hw2 hr]
    rw [hstep, hcomm_yyx, funcSep_partialSnd_mixedPartial hΩ hU hw3 hF1 hwU hcomp hq]
  have hwyyy : σ * iteratedPartialSnd 3 w p =
      mixedPartial 2 1 w p - deriv Q (w p) * partialSnd w p := by
    have hd_wyy := (hw4_22.iteratedPartialSnd 2 hΩ).differentiableAt_snd hΩ (by norm_num) hp
    have hd_Qw := differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hQ1 le_rfl (hwU hp))
      (hw4.differentiableAt_snd hΩ (by norm_num) hp)
    have hstep : partialSnd (iteratedPartialFst 2 w) p =
        σ * iteratedPartialSnd 3 w p + deriv Q (w p) * partialSnd w p := by
      rw [partialSnd_congrOn hΩ hp hwxx, partialSnd_add (hd_wyy.const_mul σ) hd_Qw,
        show (fun r : ℝ × ℝ ↦ σ * iteratedPartialSnd 2 w r) =
          (fun r ↦ σ • iteratedPartialSnd 2 w r) from rfl,
        partialSnd_const_smul, smul_eq_mul, ← iteratedPartialSnd_succ 2 w p,
        partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hQ1 le_rfl (hwU hp))
          (hw4.differentiableAt_snd hΩ (by norm_num) hp)]
    have hcomm_xxy : mixedPartial 2 1 w p = partialSnd (iteratedPartialFst 2 w) p := by
      rw [mixedPartial_comm hΩ (show ContDiffOn ℝ ((2 + 1 : ℕ) : WithTop ℕ∞) w Ω from hw3) hp,
        iteratedPartialSnd_one]
    rw [hcomm_xxy, hstep]; ring
  have hwx_x := (hw4_31.partialFst hΩ).differentiableAt_fst hΩ (by norm_num) hp
  have hwy_x := (hw4_31.partialSnd hΩ).differentiableAt_fst hΩ (by norm_num) hp
  have hwxx_x := (hw4_22.iteratedPartialFst 2 hΩ).differentiableAt_fst hΩ (by norm_num) hp
  have hwx_y := (hw4_31.partialFst hΩ).differentiableAt_snd hΩ (by norm_num) hp
  have hwy_y := (hw4_31.partialSnd hΩ).differentiableAt_snd hΩ (by norm_num) hp
  have hwyy_y := (hw4_22.iteratedPartialSnd 2 hΩ).differentiableAt_snd hΩ (by norm_num) hp
  have hF_x := differentiableAt_comp_fst (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
    (hw4.differentiableAt_fst hΩ (by norm_num) hp)
  have hF'_x := differentiableAt_comp_fst (differentiableAt_of_contDiffOn hU hF'1 le_rfl (hwU hp))
    (hw4.differentiableAt_fst hΩ (by norm_num) hp)
  have hF_y := differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
    (hw4.differentiableAt_snd hΩ (by norm_num) hp)
  have hF'_y := differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hF'1 le_rfl (hwU hp))
    (hw4.differentiableAt_snd hΩ (by norm_num) hp)
  have hQ'_y := differentiableAt_comp_snd (differentiableAt_of_contDiffOn hU hQ'1 le_rfl (hwU hp))
    (hw4.differentiableAt_snd hΩ (by norm_num) hp)
  have hwxxy_on : ∀ q ∈ Ω, mixedPartial 2 1 w q =
      (deriv F (w q) + F (w q) ^ 2) * partialFst w q ^ 2 * partialSnd w q +
        F (w q) * iteratedPartialFst 2 w q * partialSnd w q :=
    fun q hq ↦ funcSep_mixedPartial_two_one hΩ hU hw3 hF1 hwU hcomp hq
  have h4_eq : partialFst (mixedPartial 2 1 w) p - partialSnd (iteratedPartialFst 3 w) p = 0 := by
    rw [sub_eq_zero, ← mixedPartial_succ_left 2 1 w p,
      mixedPartial_comm hΩ (show ContDiffOn ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) w Ω from hw4) hp,
      iteratedPartialSnd_one]
  have hterm1 := (((hF'_y.add (hF_y.pow 2)).mul hwx_y).mul (hwy_y.pow 2)).add
    ((hF_y.mul hwx_y).mul hwyy_y)
  rw [partialFst_congrOn hΩ hp hwxxy_on,
    partialFst_add (((hF'_x.add (hF_x.pow 2)).mul (hwx_x.pow 2)).mul hwy_x)
      ((hF_x.mul hwxx_x).mul hwy_x),
    partialFst_mul ((hF'_x.add (hF_x.pow 2)).mul (hwx_x.pow 2)) hwy_x,
    partialFst_mul (hF'_x.add (hF_x.pow 2)) (hwx_x.pow 2),
    partialFst_add hF'_x (hF_x.pow 2), partialFst_pow 2 hF_x, partialFst_pow 2 hwx_x,
    partialFst_mul (hF_x.mul hwxx_x) hwy_x, partialFst_mul hF_x hwxx_x,
    partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hF'1 le_rfl (hwU hp))
      (hw4.differentiableAt_fst hΩ (by norm_num) hp),
    partialFst_comp_scalar (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
      (hw4.differentiableAt_fst hΩ (by norm_num) hp),
    partialSnd_congrOn hΩ hp hwxxx, partialSnd_add (hterm1.const_mul σ) (hQ'_y.mul hwx_y),
    show (fun r : ℝ × ℝ ↦ σ *
      ((deriv F (w r) + F (w r) ^ 2) * partialFst w r * partialSnd w r ^ 2 +
        F (w r) * partialFst w r * iteratedPartialSnd 2 w r)) =
      (fun r ↦ σ • ((deriv F (w r) + F (w r) ^ 2) * partialFst w r * partialSnd w r ^ 2 +
        F (w r) * partialFst w r * iteratedPartialSnd 2 w r)) from rfl,
    partialSnd_const_smul, smul_eq_mul,
    partialSnd_add (((hF'_y.add (hF_y.pow 2)).mul hwx_y).mul (hwy_y.pow 2))
      ((hF_y.mul hwx_y).mul hwyy_y),
    partialSnd_mul ((hF'_y.add (hF_y.pow 2)).mul hwx_y) (hwy_y.pow 2),
    partialSnd_mul (hF'_y.add (hF_y.pow 2)) hwx_y,
    partialSnd_add hF'_y (hF_y.pow 2), partialSnd_pow 2 hF_y, partialSnd_pow 2 hwy_y,
    partialSnd_mul (hF_y.mul hwx_y) hwyy_y, partialSnd_mul hF_y hwx_y,
    partialSnd_mul hQ'_y hwx_y,
    partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hF'1 le_rfl (hwU hp))
      (hw4.differentiableAt_snd hΩ (by norm_num) hp),
    partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hF1 le_rfl (hwU hp))
      (hw4.differentiableAt_snd hΩ (by norm_num) hp),
    partialSnd_comp_scalar (differentiableAt_of_contDiffOn hU hQ'1 le_rfl (hwU hp))
      (hw4.differentiableAt_snd hΩ (by norm_num) hp),
    deriv_deriv_eq_iteratedDeriv_two, deriv_deriv_eq_iteratedDeriv_two,
    partialFst_partialFst_eq, partialSnd_partialSnd_eq,
    ← iteratedPartialFst_succ 2 w, ← iteratedPartialSnd_succ 2 w,
    show (2 + 1 : ℕ) = 3 from rfl,
    ← partialFst_partialSnd_eq_partialSnd_partialFst hΩ hw2 hp, ← mixedPartial_one_one,
    hwxxx p hp, hwxx p hp, hwxy p hp] at h4_eq
  linear_combination
    h4_eq + F (w p) * partialFst w p * hwyyy + F (w p) * partialFst w p * hwxxy_on p hp +
      F (w p) * partialFst w p * (F (w p) * partialSnd w p * hwxx p hp)

/-- Decoupling of `\label{FandQ}` and `\label{EquationF}` (`Functionally_separation.tex:306–311`)
at any level `u ∈ U` admitting two non-characteristic points `p₁, p₂ ∈ Ω` with `w p₁ = w p₂ = u`
and distinct jet values `w_x^2 - unitImagSign δ * w_y^2`. -/
theorem funcSep_nonlinearWave_profile_odes_at {Ω : Set (ℝ × ℝ)} {U : Set ℝ} {δ : ℂ}
    {F Q : ℝ → ℝ} {w : ℝ × ℝ → ℝ} {u : ℝ} (hΩ : IsOpen Ω) (hU : IsOpen U)
    (hw4 : ContDiffOn ℝ 4 w Ω) (hF2 : ContDiffOn ℝ 2 F U) (hwU : MapsTo w Ω U)
    (hQ2 : ContDiffOn ℝ 2 Q U) (hsol : IsNonlinearWaveSol Ω δ Q w)
    (hcomp : IsFuncSepCompatible Ω F w) {p₁ p₂ : ℝ × ℝ} (hp₁ : p₁ ∈ Ω) (hp₂ : p₂ ∈ Ω)
    (hw₁ : w p₁ = u) (hw₂ : w p₂ = u)
    (hgrad₁ : partialFst w p₁ * partialSnd w p₁ ≠ 0)
    (hgrad₂ : partialFst w p₂ * partialSnd w p₂ ≠ 0)
    (hjet : partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2 ≠
      partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2) :
    3 * Q u * deriv F u + 2 * Q u * F u ^ 2 + deriv Q u * F u = iteratedDeriv 2 Q u ∧
      iteratedDeriv 2 F u + 2 * F u * deriv F u = 0 := by
  have hc₁ := funcSep_nonlinearWave_fourthOrder_compatibility
    hΩ hU hw4 hF2 hwU hQ2 hsol hcomp hp₁
  have hc₂ := funcSep_nonlinearWave_fourthOrder_compatibility
    hΩ hU hw4 hF2 hwU hQ2 hsol hcomp hp₂
  rw [hw₁] at hc₁; rw [hw₂] at hc₂
  have hlin₁ := (mul_eq_zero.mp hc₁).resolve_left hgrad₁
  have hlin₂ := (mul_eq_zero.mp hc₂).resolve_left hgrad₂
  have h2nd : iteratedDeriv 2 F u + 2 * F u * deriv F u = 0 :=
    (mul_eq_zero.mp (by linear_combination hlin₁ - hlin₂ :
      (iteratedDeriv 2 F u + 2 * F u * deriv F u) *
        ((partialFst w p₁ ^ 2 - unitImagSign δ * partialSnd w p₁ ^ 2) -
          (partialFst w p₂ ^ 2 - unitImagSign δ * partialSnd w p₂ ^ 2)) = 0)).resolve_right
      (sub_ne_zero.mpr hjet)
  rw [h2nd, zero_mul, add_zero] at hlin₁
  refine ⟨by linear_combination hlin₁, h2nd⟩

end Papers.arxiv_2310_06503
