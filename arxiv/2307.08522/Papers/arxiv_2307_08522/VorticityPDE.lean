module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchao He, Yongli Song, Yonghui Xia,
   "Constant vorticity two-layer water flows in the \beta-plane approximation with centripetal
   forces", arXiv:2307.08522 (v2), https://arxiv.org/abs/2307.08522. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08522.Defs

import Mathlib.Analysis.Calculus.FDeriv.Symmetric

/-!
# Section 2: Governing Equations, Modified Pressure, and Vorticity Reduction

Formalization of Section 2 (Eqs. (2.1)–(2.5)) of `arXiv:2307.08522v2`:
coordinate forms of the 3D incompressible Euler equations in the $\beta$-plane approximation with
Coriolis and centripetal forces, equivalence with the transformed system via the modified pressure
$\widetilde{P} = P + \rho (\frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z)$, and curl reduction under
constant vorticity $\nabla \times u = \Lambda$ to the first-order linear PDE system.

## Main declarations

* `Papers.«arxiv-2307.08522».isBetaPlaneEulerOn_iff_coords`
* `Papers.«arxiv-2307.08522».isTransformedBetaPlaneEulerOn_iff_coords`
* `Papers.«arxiv-2307.08522».hasConstantVorticityOn_iff_coords`
* `Papers.«arxiv-2307.08522».isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn`
* `Papers.«arxiv-2307.08522».IsTransformedBetaPlaneEulerOn.isLinearizedVorticityPDEOn`
* `Papers.«arxiv-2307.08522».IsBetaPlaneEulerOn.isLinearizedVorticityPDEOn`

## Source correspondence

* Eq. (2.1) and Eq. (2.2) (`arXiv:2307.08522v2`, Section 2):
  `Papers.«arxiv-2307.08522».isBetaPlaneEulerOn_iff_coords`.
* Modified pressure transformation and Eq. (2.3) (`arXiv:2307.08522v2`, Section 2):
  `Papers.«arxiv-2307.08522».isTransformedBetaPlaneEulerOn_iff_coords`,
  `Papers.«arxiv-2307.08522».isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn`.
* Eq. (2.4) and Eq. (2.5) (`arXiv:2307.08522v2`, Section 2):
  `Papers.«arxiv-2307.08522».hasConstantVorticityOn_iff_coords`,
  `Papers.«arxiv-2307.08522».IsTransformedBetaPlaneEulerOn.isLinearizedVorticityPDEOn`,
  `Papers.«arxiv-2307.08522».IsBetaPlaneEulerOn.isLinearizedVorticityPDEOn`.

## Formalization notes

* The unnumbered modified-pressure display preceding Eq. (2.3) (`arXiv:2307.08522v2`)
  contains opposite signs on the centripetal and gravitational potential terms;
  `Papers.«arxiv-2307.08522».isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn` uses the
  corrected `modifiedPressure` defined in `Papers/arxiv-2307.08522/Defs.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2307_08522

open EuclideanSpace IncompressibleNavierStokes Metric Set TauCeti.PDE
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### Private vector-calculus and potential-derivative helpers -/

private lemma grad_apply_eq_fderiv_single (f : Vec3 → ℝ) (p : Vec3) (i : Fin 3) :
    ∇ f p i = fderiv ℝ f p (single i 1) := by
  have h : ∇ f p i = ⟪∇ f p, single i 1⟫ := by
    rw [PiLp.inner_apply, Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [hji]
    · intro hi; exact (hi (Finset.mem_univ i)).elim
  rw [h, inner_gradient_left]

private lemma spatialConvection_coord_sum (a b : Vec3 → Vec3) (p : Vec3) (i : Fin 3) :
    spatialConvection a b p i =
      ∑ j : Fin 3, a p j * fderiv ℝ (fun q ↦ b q i) p (single j 1) := by
  rw [spatialConvection_apply, PiLp.inner_apply]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [RCLike.inner_apply, conj_trivial, grad_apply_eq_fderiv_single, mul_comm]

private lemma coord_diffAt {w : Vec3 → Vec3} {p : Vec3} (hw : DifferentiableAt ℝ w p)
    (i : Fin 3) : DifferentiableAt ℝ (fun q ↦ w q i) p :=
  (proj i : Vec3 →L[ℝ] ℝ).differentiableAt.comp p hw

private lemma vecCurl_add_at {f g : Vec3 → Vec3} {p : Vec3}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    vecCurl (fun q ↦ f q + g q) p = vecCurl f p + vecCurl g p := by
  ext m; simp only [vecCurl_apply, PiLp.add_apply]
  rw [fderiv_fun_add (coord_diffAt hf _) (coord_diffAt hg _),
    fderiv_fun_add (coord_diffAt hf _) (coord_diffAt hg _)]
  simp only [add_apply]; ring

private lemma vecCurl_smul_at (c : ℝ) (f : Vec3 → Vec3) (p : Vec3) :
    vecCurl (fun q ↦ c • f q) p = c • vecCurl f p := by
  ext m; simp only [vecCurl_apply, PiLp.smul_apply, smul_eq_mul]
  have h1 : (fun q ↦ c * f q (curlIndexPair m).2) = c • (fun q ↦ f q (curlIndexPair m).2) := rfl
  have h2 : (fun q ↦ c * f q (curlIndexPair m).1) = c • (fun q ↦ f q (curlIndexPair m).1) := rfl
  rw [h1, h2, fderiv_const_smul_field, fderiv_const_smul_field]
  simp only [Pi.smul_apply, smul_apply, smul_eq_mul]; ring

private lemma vecCurl_congr_nhds {f g : Vec3 → Vec3} {p : Vec3} (hfg : f =ᶠ[𝓝 p] g) :
    vecCurl f p = vecCurl g p := by
  ext m; simp only [vecCurl_apply]
  have h1 : (fun q ↦ f q (curlIndexPair m).2) =ᶠ[𝓝 p] fun q ↦ g q (curlIndexPair m).2 :=
    hfg.mono fun q hq ↦ congr_fun (congr_arg WithLp.ofLp hq) _
  have h2 : (fun q ↦ f q (curlIndexPair m).1) =ᶠ[𝓝 p] fun q ↦ g q (curlIndexPair m).1 :=
    hfg.mono fun q hq ↦ congr_fun (congr_arg WithLp.ofLp hq) _
  rw [h1.fderiv_eq, h2.fderiv_eq]

private lemma snd_fderiv_symm_at {φ : Vec3 → ℝ} {p : Vec3} (hφ : ContDiffAt ℝ 2 φ p)
    (i j : Fin 3) :
    fderiv ℝ (fun q ↦ fderiv ℝ φ q (single j 1)) p (single i 1) =
      fderiv ℝ (fun q ↦ fderiv ℝ φ q (single i 1)) p (single j 1) := by
  have hf' : DifferentiableAt ℝ (fderiv ℝ φ) p :=
    (hφ.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [fderiv_clm_apply hf' (differentiableAt_const _),
    fderiv_clm_apply hf' (differentiableAt_const _)]
  simpa using hφ.isSymmSndFDerivAt (by simp) (single i 1) (single j 1)

private lemma vecCurl_gradient_zero_at {φ : Vec3 → ℝ} {p : Vec3} (hφ : ContDiffAt ℝ 2 φ p) :
    vecCurl (∇ φ) p = 0 := by
  ext m; rw [vecCurl_apply, PiLp.zero_apply]; simp_rw [grad_apply_eq_fderiv_single]
  rw [snd_fderiv_symm_at hφ (curlIndexPair m).1 (curlIndexPair m).2, sub_self]

private lemma deriv_fderiv_comm_at {u : Vec3 → ℝ → Vec3} {p : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, t)) (k i : Fin 3) :
    HasDerivAt (fun s ↦ fderiv ℝ (fun q ↦ u q s k) p (single i 1))
      (fderiv ℝ (fun q ↦ deriv (fun s ↦ u q s) t k) p (single i 1)) t := by
  let g : Vec3 × ℝ → ℝ := fun w ↦ Function.uncurry u w k
  let ei : Vec3 × ℝ := (single i (1 : ℝ), (0 : ℝ))
  let et : Vec3 × ℝ := ((0 : Vec3), (1 : ℝ))
  have hg : ContDiffAt ℝ 2 g (p, t) := (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp (p, t) hu
  have hg_ev : ∀ᶠ w in 𝓝 (p, t), DifferentiableAt ℝ (Function.uncurry u) w :=
    (hu.eventually (by simp)).mono fun w hw ↦ hw.differentiableAt (by norm_num)
  have hgs_ev : ∀ᶠ s in 𝓝 t, DifferentiableAt ℝ g (p, s) :=
    ((continuousAt_const.prodMk continuousAt_id).eventually hg_ev).mono fun s hs ↦
      (proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (p, s) hs
  have hgy_ev : ∀ᶠ q in 𝓝 p, DifferentiableAt ℝ (Function.uncurry u) (q, t) :=
    (continuousAt_id.prodMk continuousAt_const).eventually hg_ev
  have hfg' : DifferentiableAt ℝ (fderiv ℝ g) (p, t) :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  have htime_eq : (fun s ↦ fderiv ℝ (fun q ↦ u q s k) p (single i 1)) =ᶠ[𝓝 t]
      fun s ↦ fderiv ℝ g (p, s) ei :=
    hgs_ev.mono fun s hs ↦ by
      have hcomp := hs.hasFDerivAt.comp p (hasFDerivAt_prodMk_left (𝕜 := ℝ) p s)
      have hfn : g ∘ (fun q : Vec3 ↦ (q, s)) = fun q : Vec3 ↦ u q s k := rfl
      rw [hfn] at hcomp; dsimp only; rw [hcomp.fderiv]; rfl
  have hhd_rhs : HasDerivAt (fun s ↦ fderiv ℝ g (p, s) ei)
      (fderiv ℝ (fderiv ℝ g) (p, t) et ei) t := by
    have h2 : HasDerivAt (fun s : ℝ ↦ (p, s)) et t :=
      (hasDerivAt_const t p).prodMk (hasDerivAt_id t)
    have h3 := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const ei (p, t))).comp_hasDerivAt t h2
    have hfn : (fun w ↦ fderiv ℝ g w ei) ∘ (fun s : ℝ ↦ (p, s)) =
        fun s ↦ fderiv ℝ g (p, s) ei := rfl
    rw [hfn] at h3; simpa using h3
  have hspace_eq : (fun q ↦ deriv (fun s ↦ u q s) t k) =ᶠ[𝓝 p]
      fun q ↦ fderiv ℝ g (q, t) et :=
    hgy_ev.mono fun q hq ↦ by
      dsimp only
      have hcurve : HasDerivAt (fun s : ℝ ↦ (q, s)) et t :=
        (hasDerivAt_const t q).prodMk (hasDerivAt_id t)
      have hu_q : HasDerivAt (fun s ↦ u q s) (fderiv ℝ (Function.uncurry u) (q, t) et) t :=
        hq.hasFDerivAt.comp_hasDerivAt t hcurve
      have hg_q : HasDerivAt (fun s ↦ g (q, s)) (fderiv ℝ g (q, t) et) t :=
        ((proj k : Vec3 →L[ℝ] ℝ).differentiableAt.comp (q, t) hq).hasFDerivAt.comp_hasDerivAt
          t hcurve
      have hproj : HasDerivAt (fun s ↦ u q s k)
          ((proj k : Vec3 →L[ℝ] ℝ) (fderiv ℝ (Function.uncurry u) (q, t) et)) t :=
        (proj k : Vec3 →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t hu_q
      rw [hu_q.deriv]; exact hproj.unique hg_q
  have hfderiv_q : fderiv ℝ (fun q ↦ deriv (fun s ↦ u q s) t k) p (single i 1) =
      fderiv ℝ (fderiv ℝ g) (p, t) ei et := by
    rw [hspace_eq.fderiv_eq]
    have hcomp := (hfg'.hasFDerivAt.clm_apply (hasFDerivAt_const et (p, t))).comp p
      (hasFDerivAt_prodMk_left (𝕜 := ℝ) p t)
    have hfn : (fun w ↦ fderiv ℝ g w et) ∘ (fun q : Vec3 ↦ (q, t)) =
        fun q : Vec3 ↦ fderiv ℝ g (q, t) et := rfl
    rw [hfn] at hcomp; rw [hcomp.fderiv]; simp [ei, et]
  rw [hfderiv_q, ← hg.isSymmSndFDerivAt (by simp) et ei]
  exact hhd_rhs.congr_of_eventuallyEq htime_eq

private lemma deriv_vecCurl_comm_at {u : Vec3 → ℝ → Vec3} {p : Vec3} {t : ℝ}
    (hu : ContDiffAt ℝ 2 (Function.uncurry u) (p, t)) :
    deriv (fun s ↦ vecCurl (fun q ↦ u q s) p) t =
      vecCurl (fun q ↦ deriv (fun s ↦ u q s) t) p := by
  have hcomp : ∀ m : Fin 3, HasDerivAt (fun s ↦ vecCurl (fun q ↦ u q s) p m)
      (vecCurl (fun q ↦ deriv (fun s ↦ u q s) t) p m) t := fun m ↦ by
    simpa only [vecCurl_apply] using
      (deriv_fderiv_comm_at hu (curlIndexPair m).2 (curlIndexPair m).1).fun_sub
        (deriv_fderiv_comm_at hu (curlIndexPair m).1 (curlIndexPair m).2)
  have hsum := HasDerivAt.fun_sum (u := Finset.univ) fun m _ ↦
    (hcomp m).smul_const (single m (1 : ℝ))
  have hlhs : (fun s ↦ ∑ m : Fin 3, vecCurl (fun q ↦ u q s) p m • single m (1 : ℝ)) =
      fun s ↦ vecCurl (fun q ↦ u q s) p := by ext s i; simp [Pi.single_apply]
  have hrhs : (∑ m : Fin 3, vecCurl (fun q ↦ deriv (fun s ↦ u q s) t) p m • single m (1 : ℝ)) =
      vecCurl (fun q ↦ deriv (fun s ↦ u q s) t) p := by ext i; simp [Pi.single_apply]
  rw [hlhs, hrhs] at hsum; exact hsum.deriv

private lemma vecCurl_spatialConvection_self_at {u : Vec3 → Vec3} {p : Vec3}
    (hu : ContDiffAt ℝ 2 u p) (hdiv : spatialDiv u p = 0) :
    vecCurl (spatialConvection u u) p =
      spatialConvection u (vecCurl u) p - spatialConvection (vecCurl u) u p := by
  have hcoord : ∀ k : Fin 3, ContDiffAt ℝ 2 (fun q ↦ u q k) p :=
    fun k ↦ (proj k : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu
  have hdu : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ u q k) p :=
    fun k ↦ (hcoord k).differentiableAt (by norm_num)
  have hD : ∀ k j : Fin 3,
      DifferentiableAt ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r k) q (single j 1)) p := fun k j ↦
    (((hcoord k).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const).differentiableAt
      one_ne_zero
  have hsymm : ∀ k i j : Fin 3,
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r k) q (single j 1)) p (single i 1) =
        fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r k) q (single i 1)) p (single j 1) :=
    fun k i j ↦ snd_fderiv_symm_at (hcoord k) i j
  have hconv_d : ∀ k i : Fin 3, fderiv ℝ (fun q ↦ spatialConvection u u q k) p (single i 1) =
      ∑ j : Fin 3, (fderiv ℝ (fun q ↦ u q j) p (single i 1) *
          fderiv ℝ (fun r ↦ u r k) p (single j 1) +
        u p j * fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r k) q (single j 1)) p (single i 1)) := by
    intro k i
    have hfun : (fun q ↦ spatialConvection u u q k) =
        fun q ↦ ∑ j : Fin 3, u q j * fderiv ℝ (fun r ↦ u r k) q (single j 1) :=
      funext fun q ↦ spatialConvection_coord_sum u u q k
    have hhd : HasFDerivAt (fun q ↦ spatialConvection u u q k)
        (∑ j : Fin 3, (u p j • fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r k) q (single j 1)) p +
          fderiv ℝ (fun r ↦ u r k) p (single j 1) • fderiv ℝ (fun q ↦ u q j) p)) p := by
      rw [hfun]; exact HasFDerivAt.fun_sum fun j _ ↦ (hdu j).hasFDerivAt.mul (hD k j).hasFDerivAt
    rw [hhd.fderiv]
    simp only [FunLike.coe_sum, Finset.sum_apply, add_apply, smul_apply, smul_eq_mul]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  have hcurl_d : ∀ m j : Fin 3, fderiv ℝ (fun q ↦ vecCurl u q m) p (single j 1) =
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r (curlIndexPair m).2) q
          (single (curlIndexPair m).1 1)) p (single j 1) -
      fderiv ℝ (fun q ↦ fderiv ℝ (fun r ↦ u r (curlIndexPair m).1) q
          (single (curlIndexPair m).2 1)) p (single j 1) := fun m j ↦ by
    rw [show (fun q ↦ vecCurl u q m) = fun q ↦
        fderiv ℝ (fun r ↦ u r (curlIndexPair m).2) q (single (curlIndexPair m).1 1) -
        fderiv ℝ (fun r ↦ u r (curlIndexPair m).1) q (single (curlIndexPair m).2 1) from
      funext fun q ↦ vecCurl_apply u q m,
      fderiv_fun_sub (hD (curlIndexPair m).2 (curlIndexPair m).1)
        (hD (curlIndexPair m).1 (curlIndexPair m).2)]; rfl
  have hdiv' : fderiv ℝ (fun q ↦ u q 0) p (single 0 1) +
      fderiv ℝ (fun q ↦ u q 1) p (single 1 1) +
      fderiv ℝ (fun q ↦ u q 2) p (single 2 1) = 0 := by
    simpa only [spatialDiv_apply, Fin.sum_univ_three] using hdiv
  ext m
  rw [vecCurl_apply, PiLp.sub_apply, hconv_d, hconv_d,
    spatialConvection_coord_sum, spatialConvection_coord_sum]
  simp_rw [hcurl_d]
  fin_cases m
  · simp only [Fin.zero_eta, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 2 1 0, hsymm 2 1 1, hsymm 2 1 2, hsymm 1 2 0, hsymm 1 2 1, hsymm 1 2 2]
    linear_combination (fderiv ℝ (fun q ↦ u q 2) p (single 1 1) -
      fderiv ℝ (fun q ↦ u q 1) p (single 2 1)) * hdiv'
  · simp only [Fin.mk_one, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 0 2 0, hsymm 0 2 1, hsymm 0 2 2, hsymm 2 0 0, hsymm 2 0 1, hsymm 2 0 2]
    linear_combination (fderiv ℝ (fun q ↦ u q 0) p (single 2 1) -
      fderiv ℝ (fun q ↦ u q 2) p (single 0 1)) * hdiv'
  · simp only [Fin.reduceFinMk, curlIndexPair_zero, curlIndexPair_one, curlIndexPair_two,
      Fin.sum_univ_three, vecCurl_apply]
    rw [hsymm 1 0 0, hsymm 1 0 1, hsymm 1 0 2, hsymm 0 1 0, hsymm 0 1 1, hsymm 0 1 2]
    linear_combination (fderiv ℝ (fun q ↦ u q 1) p (single 0 1) -
      fderiv ℝ (fun q ↦ u q 0) p (single 1 1)) * hdiv'

private lemma hydrostaticPotential_contDiff (Ω R g ρ : ℝ) :
    ContDiff ℝ ⊤ (fun p : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2)) := by
  have hp1 : ContDiff ℝ ⊤ (fun p : Vec3 ↦ p 1) := (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  have hp2 : ContDiff ℝ ⊤ (fun p : Vec3 ↦ p 2) := (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff
  exact contDiff_const.mul ((contDiff_const.mul (hp1.pow 2)).sub (contDiff_const.mul hp2))

private lemma hydrostaticPotential_fderiv_single (Ω R g ρ : ℝ) (p : Vec3) (i : Fin 3) :
    fderiv ℝ (fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2)) p
      (single i 1) =
      if i = 0 then 0 else if i = 1 then ρ * Ω ^ 2 * p 1 else -(ρ * (Ω ^ 2 * R - g)) := by
  have hp1 : HasFDerivAt (fun q : Vec3 ↦ q 1) (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have hp2 : HasFDerivAt (fun q : Vec3 ↦ q 2) (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ) p :=
    (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt
  have h1 : HasFDerivAt (fun q : Vec3 ↦ Ω ^ 2 / 2 * (q 1 * q 1))
      ((Ω ^ 2 / 2) • (p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ))) p :=
    (hp1.mul hp1).const_mul (Ω ^ 2 / 2)
  have h2 : HasFDerivAt (fun q : Vec3 ↦ (Ω ^ 2 * R - g) * q 2)
      ((Ω ^ 2 * R - g) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ)) p :=
    hp2.const_mul (Ω ^ 2 * R - g)
  have h : HasFDerivAt (fun y : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (y 1 * y 1) - (Ω ^ 2 * R - g) * y 2))
      (ρ • ((Ω ^ 2 / 2) • (p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ) +
        p 1 • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) -
        (Ω ^ 2 * R - g) • (proj (2 : Fin 3) : Vec3 →L[ℝ] ℝ))) p :=
    (h1.sub h2).const_mul ρ
  have hfn : (fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2)) =
      fun y ↦ ρ * (Ω ^ 2 / 2 * (y 1 * y 1) - (Ω ^ 2 * R - g) * y 2) := by
    ext q; ring
  rw [hfn, h.fderiv]
  fin_cases i <;> simp <;> ring

private lemma modifiedPressure_fderiv_single {Ω R g ρ : ℝ} {P : Vec3 → ℝ → ℝ} {p : Vec3} {t : ℝ}
    (hP : DifferentiableAt ℝ (fun q ↦ P q t) p) (i : Fin 3) :
    fderiv ℝ (fun q ↦ modifiedPressure Ω R g ρ P q t) p (single i 1) =
      fderiv ℝ (fun q ↦ P q t) p (single i 1) +
        (if i = 0 then 0 else if i = 1 then ρ * Ω ^ 2 * p 1 else -(ρ * (Ω ^ 2 * R - g))) := by
  have hfn : (fun q ↦ modifiedPressure Ω R g ρ P q t) =
      (fun q ↦ P q t) +
        fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2) := by
    ext q; simp [modifiedPressure_def]
  have hpot_diff : DifferentiableAt ℝ
      (fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2)) p :=
    (hydrostaticPotential_contDiff Ω R g ρ).differentiable (by simp) p
  rw [hfn, fderiv_add hP hpot_diff, add_apply, hydrostaticPotential_fderiv_single]

private lemma vecCurl_coriolis_at (Ω β : ℝ) {u : Vec3 → Vec3} {p : Vec3}
    (hu : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ u q k) p) :
    vecCurl (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q)) p 0 =
      -2 * Ω * fderiv ℝ (fun q ↦ u q 0) p (single 1 1) -
        β * p 1 * fderiv ℝ (fun q ↦ u q 0) p (single 2 1) ∧
    vecCurl (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q)) p 1 =
      2 * Ω * (fderiv ℝ (fun q ↦ u q 0) p (single 0 1) +
          fderiv ℝ (fun q ↦ u q 2) p (single 2 1)) -
        β * p 1 * fderiv ℝ (fun q ↦ u q 1) p (single 2 1) ∧
    vecCurl (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q)) p 2 =
      β * p 1 * (fderiv ℝ (fun q ↦ u q 0) p (single 0 1) +
          fderiv ℝ (fun q ↦ u q 1) p (single 1 1)) -
        2 * Ω * fderiv ℝ (fun q ↦ u q 2) p (single 1 1) + β * u p 1 := by
  have hq1 : HasFDerivAt (fun q : Vec3 ↦ β * q 1)
      (β • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)) p :=
    (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).hasFDerivAt.const_mul β
  have hc0 : HasFDerivAt (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 0)
      ((2 * Ω) • fderiv ℝ (fun q ↦ u q 2) p -
        ((β * p 1) • fderiv ℝ (fun q ↦ u q 1) p +
          u p 1 • (β • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ)))) p := by
    have hfn : (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 0) =
        fun q ↦ 2 * Ω * u q 2 - β * q 1 * u q 1 := funext fun q ↦ by simp
    rw [hfn]
    exact ((hu 2).hasFDerivAt.const_mul (2 * Ω)).sub (hq1.mul (hu 1).hasFDerivAt)
  have hc1 : HasFDerivAt (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 1)
      ((β * p 1) • fderiv ℝ (fun q ↦ u q 0) p +
        u p 0 • (β • (proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ))) p := by
    have hfn : (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 1) =
        fun q ↦ β * q 1 * u q 0 := funext fun q ↦ by simp
    rw [hfn]
    exact hq1.mul (hu 0).hasFDerivAt
  have hc2 : HasFDerivAt (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 2)
      ((-2 * Ω) • fderiv ℝ (fun q ↦ u q 0) p) p := by
    have hfn : (fun q ↦ crossProduct3D (coriolisVec Ω β q) (u q) 2) =
        fun q ↦ -2 * Ω * u q 0 := funext fun q ↦ by simp
    rw [hfn]
    exact (hu 0).hasFDerivAt.const_mul (-2 * Ω)
  refine ⟨?_, ?_, ?_⟩
  · simp only [vecCurl_apply, curlIndexPair_zero, hc2.fderiv, hc1.fderiv,
      add_apply, smul_apply, smul_eq_mul]
    norm_num
  · simp only [vecCurl_apply, curlIndexPair_one, hc0.fderiv, hc2.fderiv,
      sub_apply, add_apply, smul_apply, smul_eq_mul]
    norm_num; ring
  · simp only [vecCurl_apply, curlIndexPair_two, hc1.fderiv, hc0.fderiv,
      sub_apply, add_apply, smul_apply, smul_eq_mul]
    norm_num; ring

/-! ### 1. Coordinate expansions of governing equations and constant vorticity -/

section CoordinateForms

/-- Coordinate form of `IsBetaPlaneEulerOn` (Eq. (2.1) and Eq. (2.2) in
`arXiv:2307.08522v2`): componentwise momentum equations with Coriolis and centripetal-gravity terms
and the incompressibility condition $u_x + v_y + w_z = 0$. -/
theorem isBetaPlaneEulerOn_iff_coords {Ω β R g ρ : ℝ} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} :
    IsBetaPlaneEulerOn Ω β R g ρ I D vel P ↔
      0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t,
          fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ P p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        (deriv (fun s ↦ vel p s) t 0 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) +
          2 * Ω * vel p t 2 - β * p 1 * vel p t 1 =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 0 1))) ∧
        (deriv (fun s ↦ vel p s) t 1 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) +
          β * p 1 * vel p t 0 + Ω ^ 2 * p 1 =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 1 1))) ∧
        (deriv (fun s ↦ vel p s) t 2 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) -
          2 * Ω * vel p t 0 - Ω ^ 2 * R =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 2 1)) - g) := by
  rw [isBetaPlaneEulerOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun p _ ↦ by simp only [spatialDiv_apply, Fin.sum_univ_three])
      (forall₂_congr fun t _ ↦ forall₂_congr fun p _ ↦ and_congr_right fun _ ↦ ?_)
  rw [PiLp.ext_iff]
  simp only [PiLp.add_apply, PiLp.sub_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    spatialConvection_coord_sum, Fin.sum_univ_three, crossProduct3D_coriolisVec,
    grad_apply_eq_fderiv_single, Fin.isValue]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  · have := h 0
    simp only [Fin.isValue, Matrix.cons_val_zero, centripetalGravityForce_apply_zero] at this
    linarith
  · have := h 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
      centripetalGravityForce_apply_one] at this
    linarith
  · have := h 2; simp at this; linarith
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero,
        centripetalGravityForce_apply_zero]
      linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero,
        centripetalGravityForce_apply_one]
      linarith
    · simp; linarith

/-- Coordinate form of `IsTransformedBetaPlaneEulerOn` (Eq. (2.3) and Eq. (2.2)
in `arXiv:2307.08522v2`) in terms of the modified pressure $\widetilde{P}$. -/
theorem isTransformedBetaPlaneEulerOn_iff_coords {Ω β ρ : ℝ} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {Ptilde : Vec3 → ℝ → ℝ} :
    IsTransformedBetaPlaneEulerOn Ω β ρ I D vel Ptilde ↔
      0 < ρ ∧
      IsOpen (layerSpacetime I D) ∧
      ContDiffOn ℝ 2 (Function.uncurry vel) (layerSpacetime I D) ∧
      (∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t,
          fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ Ptilde p t) (D t)) ∧
      ∀ t ∈ I, ∀ p ∈ D t,
        DifferentiableAt ℝ (fun s ↦ vel p s) t ∧
        (deriv (fun s ↦ vel p s) t 0 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) +
          2 * Ω * vel p t 2 - β * p 1 * vel p t 1 =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ Ptilde q t) p (single 0 1))) ∧
        (deriv (fun s ↦ vel p s) t 1 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) +
          β * p 1 * vel p t 0 =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ Ptilde q t) p (single 1 1))) ∧
        (deriv (fun s ↦ vel p s) t 2 +
          vel p t 0 * fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) +
          vel p t 1 * fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) +
          vel p t 2 * fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) -
          2 * Ω * vel p t 0 =
            -(ρ⁻¹ * fderiv ℝ (fun q ↦ Ptilde q t) p (single 2 1))) := by
  rw [isTransformedBetaPlaneEulerOn_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦
    and_congr (forall₂_congr fun t _ ↦ and_congr_right fun _ ↦ and_congr_left fun _ ↦
      forall₂_congr fun p _ ↦ by simp only [spatialDiv_apply, Fin.sum_univ_three])
      (forall₂_congr fun t _ ↦ forall₂_congr fun p _ ↦ and_congr_right fun _ ↦ ?_)
  rw [PiLp.ext_iff]
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul,
    spatialConvection_coord_sum, Fin.sum_univ_three, crossProduct3D_coriolisVec,
    grad_apply_eq_fderiv_single, Fin.isValue]
  refine ⟨fun h ↦ ⟨?_, ?_, ?_⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  · have := h 0; simp only [Fin.isValue, Matrix.cons_val_zero] at this; linarith
  · have := h 1
    simp only [Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero] at this
    linarith
  · have := h 2; simp at this; linarith
  · fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]; linarith
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero]; linarith
    · simp; linarith

/-- Coordinate form of `HasConstantVorticityOn` (Eq. (2.4) in `arXiv:2307.08522v2`):
$(w_y - v_z, u_z - w_x, v_x - u_y) = (\Lambda_1, \Lambda_2, \Lambda_3)$. -/
theorem hasConstantVorticityOn_iff_coords {Λ : Vec3} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} :
    HasConstantVorticityOn Λ I D vel ↔
      ∀ t ∈ I, ∀ p ∈ D t,
        (fderiv ℝ (fun q ↦ vel q t 2) p (single 1 1) -
          fderiv ℝ (fun q ↦ vel q t 1) p (single 2 1) = Λ 0) ∧
        (fderiv ℝ (fun q ↦ vel q t 0) p (single 2 1) -
          fderiv ℝ (fun q ↦ vel q t 2) p (single 0 1) = Λ 1) ∧
        (fderiv ℝ (fun q ↦ vel q t 1) p (single 0 1) -
          fderiv ℝ (fun q ↦ vel q t 0) p (single 1 1) = Λ 2) := by
  rw [hasConstantVorticityOn_iff]
  refine forall₂_congr fun t _ ↦ forall₂_congr fun p _ ↦ ?_
  rw [PiLp.ext_iff]
  simp only [vecCurl_apply]
  refine ⟨fun h ↦ ⟨h 0, h 1, h 2⟩, fun ⟨h0, h1, h2⟩ i ↦ ?_⟩
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

end CoordinateForms

/-! ### 2. Modified pressure transformation (Eq. (2.1) ↔ Eq. (2.3)) -/

section ModifiedPressureEquivalence

/-- Under $\rho > 0$, the $\beta$-plane Euler system Eq. (2.1) for $(u, P)$ is
equivalent to the transformed system Eq. (2.3) for $(u, \widetilde{P})$ with modified
pressure $\widetilde{P} = P + \rho (\frac{\Omega^2}{2} y^2 - (\Omega^2 R - g) z)$. -/
theorem isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn {Ω β R g ρ : ℝ} (hρ : 0 < ρ)
    {I : Set ℝ} {D : ℝ → Set Vec3} {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ} :
    IsBetaPlaneEulerOn Ω β R g ρ I D vel P ↔
      IsTransformedBetaPlaneEulerOn Ω β ρ I D vel (modifiedPressure Ω R g ρ P) := by
  rw [isBetaPlaneEulerOn_iff_coords, isTransformedBetaPlaneEulerOn_iff_coords]
  have hpot : ContDiff ℝ 2
      (fun p : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (p 1) ^ 2 - (Ω ^ 2 * R - g) * p 2)) :=
    (hydrostaticPotential_contDiff Ω R g ρ).of_le (by norm_num)
  have hρ_ne : ρ ≠ 0 := hρ.ne'
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨hspace, hmom⟩
    refine ⟨fun t ht ↦ ?_, fun t ht p hp ↦ ?_⟩
    · obtain ⟨hopen, hdiv, hP⟩ := hspace t ht
      refine ⟨hopen, hdiv, ?_⟩
      have hfn : (fun q ↦ modifiedPressure Ω R g ρ P q t) =
          (fun q ↦ P q t) +
            fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2) := by
        ext q; simp [modifiedPressure_def]
      rw [hfn]; exact hP.add hpot.contDiffOn
    · obtain ⟨hopen, _, hP⟩ := hspace t ht
      have hP_diff : DifferentiableAt ℝ (fun q ↦ P q t) p :=
        (hP.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
      obtain ⟨hdt, hm0, hm1, hm2⟩ := hmom t ht p hp
      refine ⟨hdt, ?_, ?_, ?_⟩
      · rw [modifiedPressure_fderiv_single hP_diff 0]; simp [hm0]
      · rw [modifiedPressure_fderiv_single hP_diff 1]
        have hmul : ρ⁻¹ * (fderiv ℝ (fun q ↦ P q t) p (single 1 1) + ρ * Ω ^ 2 * p 1) =
            ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 1 1) + Ω ^ 2 * p 1 := by
          field_simp [hρ_ne]
        simp only [one_ne_zero, ↓reduceIte, hmul]
        linarith
      · rw [modifiedPressure_fderiv_single hP_diff 2]
        have hmul : ρ⁻¹ * (fderiv ℝ (fun q ↦ P q t) p (single 2 1) + -(ρ * (Ω ^ 2 * R - g))) =
            ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 2 1) - (Ω ^ 2 * R - g) := by
          field_simp [hρ_ne]; ring
        simp [hmul]
        linarith
  · rintro ⟨hspace, hmom⟩
    have hspace' : ∀ t ∈ I, IsOpen (D t) ∧
        (∀ p ∈ D t,
          fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
          fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
          fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) = 0) ∧
        ContDiffOn ℝ 2 (fun p ↦ P p t) (D t) := fun t ht ↦ by
      obtain ⟨hopen, hdiv, hPt⟩ := hspace t ht
      refine ⟨hopen, hdiv, ?_⟩
      have hfn : (fun q ↦ P q t) =
          (fun q ↦ modifiedPressure Ω R g ρ P q t) -
            fun q : Vec3 ↦ ρ * (Ω ^ 2 / 2 * (q 1) ^ 2 - (Ω ^ 2 * R - g) * q 2) := by
        ext q; simp [modifiedPressure_def]
      rw [hfn]; exact hPt.sub hpot.contDiffOn
    refine ⟨hspace', fun t ht p hp ↦ ?_⟩
    obtain ⟨hopen, _, hP⟩ := hspace' t ht
    have hP_diff : DifferentiableAt ℝ (fun q ↦ P q t) p :=
      (hP.contDiffAt (hopen.mem_nhds hp)).differentiableAt (by norm_num)
    obtain ⟨hdt, hm0, hm1, hm2⟩ := hmom t ht p hp
    refine ⟨hdt, ?_, ?_, ?_⟩
    · rw [modifiedPressure_fderiv_single hP_diff 0] at hm0
      simp only [Fin.isValue, ↓reduceIte, add_zero] at hm0
      exact hm0
    · rw [modifiedPressure_fderiv_single hP_diff 1] at hm1
      have hmul : ρ⁻¹ * (fderiv ℝ (fun q ↦ P q t) p (single 1 1) + ρ * Ω ^ 2 * p 1) =
          ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 1 1) + Ω ^ 2 * p 1 := by
        field_simp [hρ_ne]
      simp only [one_ne_zero, ↓reduceIte, hmul] at hm1
      linarith
    · rw [modifiedPressure_fderiv_single hP_diff 2] at hm2
      have hmul : ρ⁻¹ * (fderiv ℝ (fun q ↦ P q t) p (single 2 1) + -(ρ * (Ω ^ 2 * R - g))) =
          ρ⁻¹ * fderiv ℝ (fun q ↦ P q t) p (single 2 1) - (Ω ^ 2 * R - g) := by
        field_simp [hρ_ne]; ring
      simp [hmul] at hm2
      linarith

end ModifiedPressureEquivalence

/-! ### 3. Curl reduction to the linearized vorticity PDE (Eq. (2.5)) -/

section CurlReduction

/-- Taking the spatial curl of the transformed $\beta$-plane Euler equations Eq. (2.3)
under incompressibility Eq. (2.2) and constant vorticity $\nabla \times u = \Lambda$
Eq. (2.4) yields the linear first-order PDE system Eq. (2.5):
$L u = 0$, $L v = 0$, $L w - \beta v = 0$ with
$L = \Lambda_1 \partial_x + (2\Omega + \Lambda_2) \partial_y + (\Lambda_3 + \beta y) \partial_z$. -/
theorem IsTransformedBetaPlaneEulerOn.isLinearizedVorticityPDEOn
    {Ω β ρ : ℝ} {Λ : Vec3} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {Ptilde : Vec3 → ℝ → ℝ}
    (hEuler : IsTransformedBetaPlaneEulerOn Ω β ρ I D vel Ptilde)
    (hVort : HasConstantVorticityOn Λ I D vel) :
    IsLinearizedVorticityPDEOn Ω β Λ I D vel := by
  rw [isTransformedBetaPlaneEulerOn_iff] at hEuler
  rw [hasConstantVorticityOn_iff] at hVort
  rw [isLinearizedVorticityPDEOn_iff]
  obtain ⟨_, hOpenST, hu_joint_on, hspace, hmom⟩ := hEuler
  intro t ht p hp
  obtain ⟨hOpenD, hdiv, hP_on⟩ := hspace t ht
  have hpt_mem : (p, t) ∈ layerSpacetime I D := mem_layerSpacetime_iff.mpr ⟨ht, hp⟩
  have hu_joint : ContDiffAt ℝ 2 (Function.uncurry vel) (p, t) :=
    hu_joint_on.contDiffAt (hOpenST.mem_nhds hpt_mem)
  have hu_space_on : ContDiffOn ℝ 2 (fun q ↦ vel q t) (D t) :=
    hu_joint_on.comp (contDiff_id.prodMk contDiff_const).contDiffOn fun _ hq ↦ ⟨ht, hq⟩
  have hu_space : ContDiffAt ℝ 2 (fun q ↦ vel q t) p :=
    hu_space_on.contDiffAt (hOpenD.mem_nhds hp)
  have hP_space : ContDiffAt ℝ 2 (fun q ↦ Ptilde q t) p :=
    hP_on.contDiffAt (hOpenD.mem_nhds hp)
  have hD_nhds : D t ∈ 𝓝 p := hOpenD.mem_nhds hp
  have hcurl_dt : vecCurl (fun q ↦ deriv (fun s ↦ vel q s) t) p = 0 := by
    rw [← deriv_vecCurl_comm_at hu_joint]
    have hslice_open : IsOpen {s : ℝ | (p, s) ∈ layerSpacetime I D} :=
      hOpenST.preimage (continuous_const.prodMk continuous_id)
    have hev : (fun s ↦ vecCurl (fun q ↦ vel q s) p) =ᶠ[𝓝 t] fun _ ↦ Λ := by
      filter_upwards [hslice_open.mem_nhds hpt_mem] with s hs
      rw [mem_layerSpacetime_iff] at hs
      exact hVort s hs.1 p hs.2
    rw [hev.deriv_eq]; simp
  have hcurl_conv : vecCurl (spatialConvection (fun q ↦ vel q t) (fun q ↦ vel q t)) p =
      -spatialConvection (fun _ ↦ Λ) (fun q ↦ vel q t) p := by
    rw [vecCurl_spatialConvection_self_at hu_space (hdiv p hp)]
    have hev_curl : vecCurl (fun q ↦ vel q t) =ᶠ[𝓝 p] fun _ ↦ Λ := by
      filter_upwards [hD_nhds] with q hq
      exact hVort t ht q hq
    have hconv0 : spatialConvection (fun q ↦ vel q t) (vecCurl (fun q ↦ vel q t)) p = 0 := by
      ext i
      rw [spatialConvection_coord_sum, PiLp.zero_apply]
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hcoord_ev : (fun q ↦ vecCurl (fun r ↦ vel r t) q i) =ᶠ[𝓝 p] fun _ ↦ Λ i :=
        hev_curl.mono fun q hq ↦ congr_fun (congr_arg WithLp.ofLp hq) i
      rw [hcoord_ev.fderiv_eq]; simp
    have hconv_curl : spatialConvection (vecCurl (fun q ↦ vel q t)) (fun q ↦ vel q t) p =
        spatialConvection (fun _ ↦ Λ) (fun q ↦ vel q t) p := by
      ext i; simp [spatialConvection_apply, hev_curl.self_of_nhds]
    rw [hconv0, hconv_curl, zero_sub]
  have hgrad_P : vecCurl (fun q ↦ -(ρ⁻¹ • ∇ (fun r ↦ Ptilde r t) q)) p = 0 := by
    have hfn : (fun q ↦ -(ρ⁻¹ • ∇ (fun r ↦ Ptilde r t) q)) =
        fun q ↦ (-ρ⁻¹) • ∇ (fun r ↦ Ptilde r t) q := by
      ext q i; simp only [PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul]; ring
    rw [hfn, vecCurl_smul_at, vecCurl_gradient_zero_at hP_space, smul_zero]
  have hmom_ev : (fun q ↦ deriv (fun s ↦ vel q s) t +
        spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t) q +
        crossProduct3D (coriolisVec Ω β q) (vel q t)) =ᶠ[𝓝 p]
      fun q ↦ -(ρ⁻¹ • ∇ (fun r ↦ Ptilde r t) q) := by
    filter_upwards [hD_nhds] with q hq
    exact (hmom t ht q hq).2
  have hsum_curl : vecCurl (fun q ↦ deriv (fun s ↦ vel q s) t) p +
      vecCurl (spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t)) p +
      vecCurl (fun q ↦ crossProduct3D (coriolisVec Ω β q) (vel q t)) p = 0 := by
    have hu1 : ContDiffAt ℝ 1 (fun q ↦ vel q t) p := hu_space.of_le (by norm_num)
    have hconv_cd : ContDiffAt ℝ 1
        (spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t)) p := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp
        p (contDiffAt_pi.mpr fun i ↦ ?_)
      have hfn : (fun x ↦ ⟪(fun r ↦ vel r t) x,
          ∇ (fun y ↦ ((fun r ↦ vel r t) y).ofLp i) x⟫) =
          fun q ↦ ∑ j : Fin 3, vel q t j *
            fderiv ℝ (fun r ↦ vel r t i) q (single j 1) :=
        funext fun q ↦ spatialConvection_coord_sum (fun r ↦ vel r t) (fun r ↦ vel r t) q i
      rw [hfn]
      refine ContDiffAt.sum fun j _ ↦ ?_
      have h1j : ContDiffAt ℝ 1 (fun q ↦ vel q t j) p :=
        (proj j : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1
      have h2ij : ContDiffAt ℝ 1 (fun q ↦ fderiv ℝ (fun r ↦ vel r t i) q (single j 1)) p :=
        (((proj i : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p
          hu_space).fderiv_right (m := 1) (by norm_num)).clm_apply contDiffAt_const
      exact h1j.mul h2ij
    have hcor_cd : ContDiffAt ℝ 1 (fun q ↦ crossProduct3D (coriolisVec Ω β q) (vel q t)) p := by
      refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp
        p (contDiffAt_pi.mpr fun i ↦ ?_)
      have hcor : ContDiffAt ℝ 1 (coriolisVec Ω β) p := by
        refine (PiLp.continuousLinearEquiv 2 ℝ fun _ : Fin 3 ↦ ℝ).symm.contDiff.contDiffAt.comp
          p (contDiffAt_pi.mpr fun j ↦ ?_)
        fin_cases j
        · exact contDiffAt_const
        · exact contDiffAt_const
        · exact contDiffAt_const.mul ((proj (1 : Fin 3) : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt)
      fin_cases i
      · exact (((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 2 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1)).sub
          (((proj 2 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1))
      · exact (((proj 2 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1)).sub
          (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 2 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1))
      · exact (((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1)).sub
          (((proj 1 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hcor).mul
          ((proj 0 : Vec3 →L[ℝ] ℝ).contDiff.contDiffAt.comp p hu1))
    have hdt_diff : DifferentiableAt ℝ (fun q ↦ deriv (fun s ↦ vel q s) t) p := by
      have hcd_dt : ContDiffAt ℝ 1 (fun q ↦ deriv (fun s ↦ vel q s) t) p := by
        have hfn : (fun q ↦ deriv (fun s ↦ vel q s) t) =ᶠ[𝓝 p]
            fun q ↦ -(ρ⁻¹ • ∇ (fun r ↦ Ptilde r t) q) -
              spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t) q -
              crossProduct3D (coriolisVec Ω β q) (vel q t) := by
          filter_upwards [hD_nhds] with q hq
          have hm := (hmom t ht q hq).2
          ext i; have hmi := congr_arg (fun v : Vec3 ↦ v i) hm
          simp only [PiLp.add_apply, PiLp.sub_apply] at hmi ⊢; linarith
        refine ContDiffAt.congr_of_eventuallyEq ?_ hfn
        have h1 : ContDiffAt ℝ 1 (fun q ↦ -(ρ⁻¹ • ∇ (fun r ↦ Ptilde r t) q)) p :=
          ((hP_space.gradient_right (m := 1) (by norm_num)).const_smul ρ⁻¹).neg
        exact (h1.sub hconv_cd).sub hcor_cd
      exact hcd_dt.differentiableAt one_ne_zero
    have hconv_diff : DifferentiableAt ℝ
        (spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t)) p :=
      hconv_cd.differentiableAt one_ne_zero
    have hcor_diff : DifferentiableAt ℝ
        (fun q ↦ crossProduct3D (coriolisVec Ω β q) (vel q t)) p :=
      hcor_cd.differentiableAt one_ne_zero
    have hadd1 := vecCurl_add_at
      (f := fun q ↦ deriv (fun s ↦ vel q s) t +
        spatialConvection (fun r ↦ vel r t) (fun r ↦ vel r t) q)
      (g := fun q ↦ crossProduct3D (coriolisVec Ω β q) (vel q t))
      (hdt_diff.add hconv_diff) hcor_diff
    have hadd2 := vecCurl_add_at hdt_diff hconv_diff
    rw [← hadd2, ← hadd1, vecCurl_congr_nhds hmom_ev, hgrad_P]
  have hu_coord_diff : ∀ k : Fin 3, DifferentiableAt ℝ (fun q ↦ vel q t k) p :=
    fun k ↦ coord_diffAt (hu_space.differentiableAt (by norm_num)) k
  obtain ⟨hc0, hc1, hc2⟩ := vecCurl_coriolis_at Ω β hu_coord_diff
  have hdiv' : fderiv ℝ (fun q ↦ vel q t 0) p (single 0 1) +
      fderiv ℝ (fun q ↦ vel q t 1) p (single 1 1) +
      fderiv ℝ (fun q ↦ vel q t 2) p (single 2 1) = 0 := by
    simpa only [spatialDiv_apply, Fin.sum_univ_three] using hdiv p hp
  have h0 := congr_arg (fun v : Vec3 ↦ v 0) hsum_curl
  have h1 := congr_arg (fun v : Vec3 ↦ v 1) hsum_curl
  have h2 := congr_arg (fun v : Vec3 ↦ v 2) hsum_curl
  rw [hcurl_dt, hcurl_conv] at h0 h1 h2
  simp only [PiLp.add_apply, PiLp.neg_apply, PiLp.zero_apply,
    spatialConvection_coord_sum, Fin.sum_univ_three] at h0 h1 h2
  rw [hc0] at h0
  rw [hc1] at h1
  rw [hc2] at h2
  refine ⟨?_, ?_, ?_⟩
  · linarith
  · linear_combination -h1 + 2 * Ω * hdiv'
  · linear_combination -h2 + β * p 1 * hdiv'

/-- Taking the spatial curl of the original $\beta$-plane Euler equations Eq. (2.1)
under incompressibility Eq. (2.2) and constant vorticity $\nabla \times u = \Lambda$
Eq. (2.4) yields the linear first-order PDE system Eq. (2.5). -/
theorem IsBetaPlaneEulerOn.isLinearizedVorticityPDEOn
    {Ω β R g ρ : ℝ} {Λ : Vec3} {I : Set ℝ} {D : ℝ → Set Vec3}
    {vel : Vec3 → ℝ → Vec3} {P : Vec3 → ℝ → ℝ}
    (hEuler : IsBetaPlaneEulerOn Ω β R g ρ I D vel P)
    (hVort : HasConstantVorticityOn Λ I D vel) :
    IsLinearizedVorticityPDEOn Ω β Λ I D vel :=
  ((isBetaPlaneEulerOn_iff_isTransformedBetaPlaneEulerOn hEuler.1).mp
    hEuler).isLinearizedVorticityPDEOn hVort

end CurlReduction

end Papers.arxiv_2307_08522
end
