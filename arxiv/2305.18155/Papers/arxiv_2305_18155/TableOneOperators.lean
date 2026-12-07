module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Henkel, Stoimen Stoimenov,
   "Dynamical symmetries in the non-equilibrium dynamics of the directed spherical model",
   arXiv:2305.18155 (v2), https://arxiv.org/abs/2305.18155v2,
   DOI: https://doi.org/10.1016/j.nuclphysb.2023.116379. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_18155.LieRepresentations
public import Papers.arxiv_2305_18155.WardOperators
public import Mathlib.LinearAlgebra.UnitaryGroup
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Matrix.Mul

/-!
# Table 1 Invariant Operators, Coordinate Groups & Continuum Equation (`arXiv:2305.18155v2`)

Formalization of Table 1 (`stoimenov12b_spherical.tex:191-233`), ageing similarity conjugation
(`L307-310`), and the continuum directed spherical equation of motion (`eq. (14)`, `L425-427`) of
Henkel and Stoimenov, *Dynamical symmetries in the non-equilibrium dynamics of the directed
spherical model* (`arXiv:2305.18155v2`, *Nucl. Phys. B* **997**, 116379 (2023)).
All declarations live strictly in `namespace Papers.arxiv_2305_18155`.
-/

public section

noncomputable section

namespace Papers.arxiv_2305_18155

open Complex
open scoped Topology ContDiff

private lemma hasDerivAt_ofReal (x : ℝ) : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 x :=
  (hasDerivAt_id' x).ofReal_comp.congr_deriv ofReal_one

private lemma comp2_deriv {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
    {H : E × F → G} {f : ℝ → E} {g : ℝ → F} {a : E} {b : F} {t : ℝ}
    (hH : DifferentiableAt ℝ H (f t, g t)) (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    deriv (fun x => H (f x, g x)) t = fderiv ℝ H (f t, g t) (a, b) := by
  simpa only [Function.comp_def, ContinuousLinearMap.coe_comp, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.toSpanSingleton_apply, one_smul] using
    (hH.hasFDerivAt.comp t (hf.hasFDerivAt.prodMk hg.hasFDerivAt)).hasDerivAt.deriv

private lemma deriv2_coord {u : ℝ × ℝ → ℂ} (hfd : Differentiable ℝ (fderiv ℝ u)) (t r : ℝ)
    (w : ℝ × ℝ) :
    HasDerivAt (fun s : ℝ => fderiv ℝ u (s, r) w) (fderiv ℝ (fderiv ℝ u) (t, r) (1, 0) w) t ∧
    HasDerivAt (fun x : ℝ => fderiv ℝ u (t, x) w) (fderiv ℝ (fderiv ℝ u) (t, r) (0, 1) w) r := by
  have h1 : HasDerivAt (fun s : ℝ => (s, r)) (1, 0) t :=
    (hasDerivAt_id' t).prodMk (hasDerivAt_const t r)
  have h2 : HasDerivAt (fun x : ℝ => (t, x)) (0, 1) r :=
    (hasDerivAt_const r t).prodMk (hasDerivAt_id' r)
  have hL : HasFDerivAt (fun p : ℝ × ℝ => fderiv ℝ u p w)
      ((ContinuousLinearMap.apply ℝ ℂ w).comp (fderiv ℝ (fderiv ℝ u) (t, r))) (t, r) :=
    (ContinuousLinearMap.apply ℝ ℂ w).hasFDerivAt.comp (t, r) (hfd (t, r)).hasFDerivAt
  have ht1 := hL.comp_hasDerivAt t h1
  have hr1 := hL.comp_hasDerivAt r h2
  exact ⟨ht1, hr1⟩

section OrthoConformal

/-- Ortho-conformal `(1+1)D` coordinates `(z, \bar{z}) = (t + \mathrm{i} r, t - \mathrm{i} r)`. -/
def orthoCoords (t r : ℝ) : ℂ × ℂ := ((t : ℂ) + I * (r : ℂ), (t : ℂ) - I * (r : ℂ))
@[simp] theorem orthoCoords_fst (t r : ℝ) :
    (orthoCoords t r).1 = (t : ℂ) + I * (r : ℂ) := by unfold orthoCoords; rfl
@[simp] theorem orthoCoords_snd (t r : ℝ) :
    (orthoCoords t r).2 = (t : ℂ) - I * (r : ℂ) := by unfold orthoCoords; rfl
theorem orthoCoords_recover (t r : ℝ) : (orthoCoords t r).1 + (orthoCoords t r).2 = 2 * (t : ℂ) ∧
    (orthoCoords t r).1 - (orthoCoords t r).2 = 2 * I * (r : ℂ) := by
  simp only [orthoCoords_fst, orthoCoords_snd]; exact ⟨by ring, by ring⟩
/-- Ortho-conformal transformation `(z, \bar{z}) \mapsto (f(z), g(\bar{z}))`. -/
def orthoTransform (f g : ℂ → ℂ) (p : ℂ × ℂ) : ℂ × ℂ := (f p.1, g p.2)
theorem orthoTransform_comp (f₂ g₂ f₁ g₁ : ℂ → ℂ) (p : ℂ × ℂ) : orthoTransform f₂ g₂
    (orthoTransform f₁ g₁ p) = orthoTransform (f₂ ∘ f₁) (g₂ ∘ g₁) p := by unfold orthoTransform; rfl
/-- Second time derivative `\partial_t^2 u(t, r)`. -/
def dt2sq (u : ℝ × ℝ → ℂ) (t r : ℝ) : ℂ := deriv (fun s => dt2 u s r) t
theorem dt2sq_def (u : ℝ × ℝ → ℂ) (t r : ℝ) :
    dt2sq u t r = deriv (fun s => dt2 u s r) t := by unfold dt2sq; rfl
/-- Wirtinger derivative `\partial_z = \frac{1}{2}(\partial_t - \mathrm{i} \partial_r)`. -/
def wirtingerDz (u : ℝ × ℝ → ℂ) (t r : ℝ) : ℂ := (1 / 2 : ℂ) * (dt2 u t r - I * dq2 u t r)
theorem wirtingerDz_def (u : ℝ × ℝ → ℂ) (t r : ℝ) :
    wirtingerDz u t r = (1 / 2 : ℂ) * (dt2 u t r - I * dq2 u t r) := by unfold wirtingerDz; rfl
/-- Wirtinger conjugate `\partial_{\bar{z}} = \frac{1}{2}(\partial_t + \mathrm{i} \partial_r)`. -/
def wirtingerDzBar (u : ℝ × ℝ → ℂ) (t r : ℝ) : ℂ := (1 / 2 : ℂ) * (dt2 u t r + I * dq2 u t r)
theorem wirtingerDzBar_def (u : ℝ × ℝ → ℂ) (t r : ℝ) : wirtingerDzBar u t r =
    (1 / 2 : ℂ) * (dt2 u t r + I * dq2 u t r) := by unfold wirtingerDzBar; rfl

/-- Wirtinger chain rule for `(z, \bar{z}) = (t + \mathrm{i} r, t - \mathrm{i} r)`. -/
theorem wirtinger_chain_rule (F : ℂ × ℂ → ℂ) (t r : ℝ) {d₁ d₂ : ℂ}
    (h₁ : HasDerivAt (fun z => F (z, (orthoCoords t r).2)) d₁ (orthoCoords t r).1)
    (h₂ : HasDerivAt (fun w => F ((orthoCoords t r).1, w)) d₂ (orthoCoords t r).2)
    (hF : DifferentiableAt ℝ F (orthoCoords t r)) :
    wirtingerDz (fun p => F (orthoCoords p.1 p.2)) t r = d₁ ∧
    wirtingerDzBar (fun p => F (orthoCoords p.1 p.2)) t r = d₂ := by
  set z := (orthoCoords t r).1; set w := (orthoCoords t r).2
  have hFzw : DifferentiableAt ℝ F (z, w) := hF
  have h10 : ∀ a : ℂ, fderiv ℝ F (z, w) (a, 0) = a * d₁ := fun a => by
    have hx : HasDerivAt (fun x : ℝ => z + (x : ℂ) * a) a 0 := by
      simpa using ((hasDerivAt_ofReal 0).mul_const a).const_add z
    have h0 : (z + ((0 : ℝ) : ℂ) * a, w) = (z, w) := by simp
    have hFd : DifferentiableAt ℝ F (z + ((0 : ℝ) : ℂ) * a, w) := by simpa using hFzw
    have hL := comp2_deriv hFd hx (hasDerivAt_const (0 : ℝ) w); rw [h0] at hL
    have hR := (by simpa using h₁ : HasDerivAt (fun u => F (u, w)) d₁
      (z + ((0 : ℝ) : ℂ) * a)).scomp 0 hx
    simpa [Function.comp_def, smul_eq_mul] using hL.symm.trans hR.deriv
  have h01 : ∀ b : ℂ, fderiv ℝ F (z, w) (0, b) = b * d₂ := fun b => by
    have hy : HasDerivAt (fun x : ℝ => w + (x : ℂ) * b) b 0 := by
      simpa using ((hasDerivAt_ofReal 0).mul_const b).const_add w
    have h0 : (z, w + ((0 : ℝ) : ℂ) * b) = (z, w) := by simp
    have hFd : DifferentiableAt ℝ F (z, w + ((0 : ℝ) : ℂ) * b) := by simpa using hFzw
    have hL := comp2_deriv hFd (hasDerivAt_const (0 : ℝ) z) hy; rw [h0] at hL
    have hR := (by simpa using h₂ : HasDerivAt (fun u => F (z, u)) d₂
      (w + ((0 : ℝ) : ℂ) * b)).scomp 0 hy
    simpa [Function.comp_def, smul_eq_mul] using hL.symm.trans hR.deriv
  have hF' : DifferentiableAt ℝ F ((t : ℂ) + I * (r : ℂ), (t : ℂ) - I * (r : ℂ)) := hF
  have hdt : dt2 (fun p => F (orthoCoords p.1 p.2)) t r = d₁ + d₂ := by
    rw [dt2_def]; simp_rw [orthoCoords]
    rw [comp2_deriv hF' ((hasDerivAt_ofReal t).add_const _) ((hasDerivAt_ofReal t).sub_const _)]
    change fderiv ℝ F (z, w) (1, 1) = d₁ + d₂
    rw [show ((1 : ℂ), (1 : ℂ)) = (1, 0) + (0, 1) by ext <;> simp, map_add, h10 1, h01 1]; ring
  have hdr : dq2 (fun p => F (orthoCoords p.1 p.2)) t r = I * (d₁ - d₂) := by
    rw [dq2_def]; simp_rw [orthoCoords]
    rw [comp2_deriv hF' (((hasDerivAt_ofReal r).const_mul I).const_add _)
      (((hasDerivAt_ofReal r).const_mul I).const_sub _)]
    change fderiv ℝ F (z, w) (I * 1, -(I * 1)) = I * (d₁ - d₂)
    rw [mul_one, show (I, -I) = (I, 0) + (0, -I) by ext <;> simp, map_add, h10 I, h01 (-I)]; ring
  rw [wirtingerDz_def, wirtingerDzBar_def, hdt, hdr]
  exact ⟨by linear_combination -((d₁ - d₂) / 2) * I_sq,
    by linear_combination ((d₁ - d₂) / 2) * I_sq⟩

/-- Ortho-conformal Laplacian
`4 \partial_z \partial_{\bar{z}} u = \partial_t^2 u + \partial_r^2 u`. -/
theorem ortho_laplacian_eq (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 2 u) (t r : ℝ) :
    4 * wirtingerDz (fun p => wirtingerDzBar u p.1 p.2) t r = dt2sq u t r + dq2sq u t r := by
  have hu1 := hu.differentiable (by decide)
  have hfd := (hu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  have hdt_eq : ∀ s x, dt2 u s x = fderiv ℝ u (s, x) (1, 0) := fun s x => by
    rw [dt2_def]; exact comp2_deriv (hu1 (s, x)) (hasDerivAt_id' s) (hasDerivAt_const s x)
  have hdq_eq : ∀ s x, dq2 u s x = fderiv ℝ u (s, x) (0, 1) := fun s x => by
    rw [dq2_def]; exact comp2_deriv (hu1 (s, x)) (hasDerivAt_const x s) (hasDerivAt_id' x)
  have hsymm : fderiv ℝ (fderiv ℝ u) (t, r) (1, 0) (0, 1) =
      fderiv ℝ (fderiv ℝ u) (t, r) (0, 1) (1, 0) :=
    (hu.contDiffAt.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)
  have hdz_t : dt2 (fun p => wirtingerDzBar u p.1 p.2) t r = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ u) (t, r) (1, 0) (1, 0) +
        I * fderiv ℝ (fderiv ℝ u) (t, r) (1, 0) (0, 1)) := by
    rw [dt2_def]; simp_rw [wirtingerDzBar_def, hdt_eq, hdq_eq]
    exact (((deriv2_coord hfd t r (1, 0)).1.add
      ((deriv2_coord hfd t r (0, 1)).1.const_mul I)).const_mul (1 / 2 : ℂ)).deriv
  have hdz_r : dq2 (fun p => wirtingerDzBar u p.1 p.2) t r = (1 / 2 : ℂ) *
      (fderiv ℝ (fderiv ℝ u) (t, r) (0, 1) (1, 0) +
        I * fderiv ℝ (fderiv ℝ u) (t, r) (0, 1) (0, 1)) := by
    rw [dq2_def]; simp_rw [wirtingerDzBar_def, hdt_eq, hdq_eq]
    exact (((deriv2_coord hfd t r (1, 0)).2.add
      ((deriv2_coord hfd t r (0, 1)).2.const_mul I)).const_mul (1 / 2 : ℂ)).deriv
  rw [wirtingerDz_def, hdz_t, hdz_r, hsymm, dt2sq_def, dq2sq_def,
    show (fun s => dt2 u s r) = _ from funext fun s => hdt_eq s r,
    show (fun x => dq2 u t x) = _ from funext fun x => hdq_eq t x,
    (deriv2_coord hfd t r (1, 0)).1.deriv, (deriv2_coord hfd t r (0, 1)).2.deriv]
  linear_combination -fderiv ℝ (fderiv ℝ u) (t, r) (0, 1) (0, 1) * I_sq

end OrthoConformal

section ConformalGalilean

/-- Conformal Galilean map `(t, r) \mapsto (b(t), r \dot{b}(t) + a(t))` (Table 1). -/
def conformalGalileanMap (b a : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (b p.1, p.2 * deriv b p.1 + a p.1)
@[simp] theorem conformalGalileanMap_id (p : ℝ × ℝ) :
    conformalGalileanMap id 0 p = p := by simp [conformalGalileanMap]
/-- Group composition law for conformal Galilean coordinate transformations. -/
theorem conformalGalileanMap_comp {b₁ b₂ a₁ a₂ : ℝ → ℝ} {p : ℝ × ℝ}
    (hb₁ : DifferentiableAt ℝ b₁ p.1) (hb₂ : DifferentiableAt ℝ b₂ (b₁ p.1)) :
    conformalGalileanMap b₂ a₂ (conformalGalileanMap b₁ a₁ p) =
      conformalGalileanMap (b₂ ∘ b₁) (fun t => a₁ t * deriv b₂ (b₁ t) + a₂ (b₁ t)) p := by
  simp only [conformalGalileanMap, Function.comp_apply,
    (hb₂.hasDerivAt.comp p.1 hb₁.hasDerivAt).deriv]; ring
/-- Time-dependent `SO(d)` rotation `(t, \vec{r}) \mapsto (t, \mathscr{R}(t)\vec{r})` (Table 1). -/
def conformalGalileanRotMap {d : ℕ} (R : ℝ → Matrix.specialOrthogonalGroup (Fin d) ℝ)
    (p : ℝ × (Fin d → ℝ)) : ℝ × (Fin d → ℝ) := (p.1, Matrix.mulVec (R p.1).1 p.2)
theorem conformalGalileanRotMap_comp {d : ℕ}
    (R₁ R₂ : ℝ → Matrix.specialOrthogonalGroup (Fin d) ℝ) (p : ℝ × (Fin d → ℝ)) :
    conformalGalileanRotMap R₂ (conformalGalileanRotMap R₁ p) =
      conformalGalileanRotMap (fun t => R₂ t * R₁ t) p := by
  simp only [conformalGalileanRotMap, Submonoid.coe_mul, Matrix.mulVec_mulVec]

end ConformalGalilean

section MetaConformalTable1

/-- Meta-conformal `1D` coordinates `(u, v) = (t, t + \beta r_\parallel)` (Table 1). -/
def mc1DCoords (β : ℝ) (p : ℝ × ℝ) : ℝ × ℝ := (p.1, p.1 + β * p.2)
/-- Inverse map `(u, v) \mapsto (u, (v - u) / \beta)` of meta-conformal `1D` coordinates. -/
def mc1DCoordsInv (β : ℝ) (uv : ℝ × ℝ) : ℝ × ℝ := (uv.1, (uv.2 - uv.1) / β)
theorem mc1DCoordsInv_left {β : ℝ} (hβ : β ≠ 0) (p : ℝ × ℝ) :
    mc1DCoordsInv β (mc1DCoords β p) = p := by ext <;> simp [mc1DCoords, mc1DCoordsInv, hβ]
theorem mc1DCoordsInv_right {β : ℝ} (hβ : β ≠ 0) (uv : ℝ × ℝ) :
    mc1DCoords β (mc1DCoordsInv β uv) = uv := by
  ext <;> simp [mc1DCoords, mc1DCoordsInv]; field_simp [hβ]; ring
/-- Meta-conformal `1D` `v`-reparametrization
`(t, r_\parallel) \mapsto (t, (c(t + \beta r_\parallel) - t) / \beta)`. -/
def mc1DVSpaceTransform (β : ℝ) (c : ℝ → ℝ) (p : ℝ × ℝ) : ℝ × ℝ :=
  mc1DCoordsInv β (p.1, c (p.1 + β * p.2))
theorem mc1DVSpaceTransform_comp {β : ℝ} (hβ : β ≠ 0) (c₁ c₂ : ℝ → ℝ) (p : ℝ × ℝ) :
    mc1DVSpaceTransform β c₂ (mc1DVSpaceTransform β c₁ p) =
      mc1DVSpaceTransform β (c₂ ∘ c₁) p := by
  simp only [mc1DVSpaceTransform, mc1DCoordsInv,
    Function.comp_apply]; congr 2; field_simp [hβ]; ring
/-- Meta-conformal operator
`\mathscr{S}_{mc1D} = \partial_t - \frac{1}{\beta} \partial_{r_\parallel}`. -/
def mc1DSchrodingerOp (β : ℂ) (φ : ℝ × ℝ → ℂ) (t rPar : ℝ) : ℂ :=
  dt2 φ t rPar - (1 / β) * dq2 φ t rPar
theorem mc1DSchrodingerOp_def (β : ℂ) (φ : ℝ × ℝ → ℂ) (t rPar : ℝ) :
    mc1DSchrodingerOp β φ t rPar = dt2 φ t rPar - (1 / β) * dq2 φ t rPar := by
  unfold mc1DSchrodingerOp; rfl

/-- Arbitrary differentiable functions `f(t + \beta r_\parallel)` solve
`\mathscr{S}_{mc1D} f = 0`. -/
theorem mc1DSchrodingerOp_wave_zero {β : ℝ} (hβ : β ≠ 0) (f : ℝ → ℂ) (t rPar : ℝ)
    (hf : DifferentiableAt ℝ f (t + β * rPar)) :
    mc1DSchrodingerOp (β : ℂ) (fun p => f (p.1 + β * p.2)) t rPar = 0 := by
  have hdt : dt2 (fun p => f (p.1 + β * p.2)) t rPar = deriv f (t + β * rPar) := by
    rw [dt2_def]; change deriv (fun s => f (s + β * rPar)) t = _
    simpa [Function.comp_def] using (hf.hasDerivAt.scomp t
      ((hasDerivAt_id' t).add_const (β * rPar))).deriv
  have hdr : dq2 (fun p => f (p.1 + β * p.2)) t rPar = (β : ℂ) * deriv f (t + β * rPar) := by
    rw [dq2_def]; change deriv (fun x => f (t + β * x)) rPar = _
    have hlin : HasDerivAt (fun x => t + β * x) β rPar := by
      simpa using ((hasDerivAt_id' rPar).const_mul β).const_add t
    have hs := (hf.hasDerivAt.scomp rPar hlin).deriv
    simp only [Function.comp_def] at hs
    rw [Complex.real_smul] at hs
    exact hs
  rw [mc1DSchrodingerOp_def, hdt, hdr]; field_simp [ofReal_ne_zero.mpr hβ]; ring

/-- Invariance of `\mathscr{S}_{mc1D}` under `v \mapsto c(v)` (`mc1DVSpaceTransform`). -/
theorem mc1DSchrodingerOp_vTransform_invariant {β : ℝ} (hβ : β ≠ 0) (c : ℝ → ℝ)
    (φ : ℝ × ℝ → ℂ) (t rPar : ℝ) (hc : DifferentiableAt ℝ c (t + β * rPar))
    (hφ : DifferentiableAt ℝ φ (mc1DVSpaceTransform β c (t, rPar))) :
    mc1DSchrodingerOp (β : ℂ) (fun p => φ (mc1DVSpaceTransform β c p)) t rPar =
      mc1DSchrodingerOp (β : ℂ) φ
        (mc1DVSpaceTransform β c (t, rPar)).1 (mc1DVSpaceTransform β c (t, rPar)).2 := by
  set p' := mc1DVSpaceTransform β c (t, rPar)
  have h1t : HasDerivAt (fun s : ℝ => c (s + β * rPar)) (deriv c (t + β * rPar)) t := by
    simpa [Function.comp_def] using hc.hasDerivAt.comp t ((hasDerivAt_id' t).add_const (β * rPar))
  have h1r : HasDerivAt (fun x : ℝ => c (t + β * x)) (deriv c (t + β * rPar) * β) rPar := by
    simpa [Function.comp_def, smul_eq_mul] using hc.hasDerivAt.comp rPar
      (by simpa using ((hasDerivAt_id' rPar).const_mul β).const_add t)
  have hdt_c : dt2 (fun p => φ (mc1DVSpaceTransform β c p)) t rPar =
      fderiv ℝ φ p' (1, (deriv c (t + β * rPar) - 1) / β) := by
    rw [dt2_def]; simp_rw [mc1DVSpaceTransform, mc1DCoordsInv]
    exact comp2_deriv hφ (hasDerivAt_id' t) ((h1t.sub (hasDerivAt_id' t)).div_const β)
  have hdq_c : dq2 (fun p => φ (mc1DVSpaceTransform β c p)) t rPar =
      fderiv ℝ φ p' (0, deriv c (t + β * rPar)) := by
    rw [dq2_def]; simp_rw [mc1DVSpaceTransform, mc1DCoordsInv]
    exact comp2_deriv hφ (hasDerivAt_const rPar t)
      (by simpa [mul_div_cancel_right₀ _ hβ] using (h1r.sub_const t).div_const β)
  have hvec : (1, (deriv c (t + β * rPar) - 1) / β) - (1 / β) • ((0 : ℝ), deriv c (t + β * rPar)) =
      ((1 : ℝ), (0 : ℝ)) - (1 / β) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp; field_simp [hβ]; ring
  have hlin := congrArg (fderiv ℝ φ p') hvec
  simp only [map_sub, map_smul, real_smul, ofReal_div, ofReal_one] at hlin
  rw [mc1DSchrodingerOp_def, mc1DSchrodingerOp_def, hdt_c, hdq_c, dt2_def, dq2_def,
    comp2_deriv hφ (hasDerivAt_id' p'.1) (hasDerivAt_const p'.1 p'.2),
    comp2_deriv hφ (hasDerivAt_const p'.2 p'.1) (hasDerivAt_id' p'.2)]; exact hlin

/-- Meta-conformal `2D` coordinates `(\tau, w, \bar{w})` (Table 1). -/
def mc2DCoords (β : ℝ) (p : ℝ × ℝ × ℝ) : ℝ × ℂ × ℂ :=
  (p.1, (p.1 : ℂ) + (β : ℂ) * ((p.2.1 : ℂ) + I * (p.2.2 : ℂ)),
    (p.1 : ℂ) + (β : ℂ) * ((p.2.1 : ℂ) - I * (p.2.2 : ℂ)))
/-- Meta-conformal `2D` operator
`\mathscr{S}_{mc2D} = \partial_t - \frac{1}{\beta} \partial_{r_\parallel}`. -/
def mc2DSchrodingerOp (β : ℂ) (φ : ℝ × ℝ × ℝ → ℂ) (t rPar rPerp : ℝ) : ℂ :=
  dt3 φ t rPar rPerp - (1 / β) * dq3 φ t rPar rPerp
theorem mc2DSchrodingerOp_def (β : ℂ) (φ : ℝ × ℝ × ℝ → ℂ) (t rPar rPerp : ℝ) :
    mc2DSchrodingerOp β φ t rPar rPerp = dt3 φ t rPar rPerp - (1 / β) * dq3 φ t rPar rPerp := by
  unfold mc2DSchrodingerOp; rfl

/-- Arbitrary differentiable functions `F(w, \bar{w})` solve `\mathscr{S}_{mc2D} F = 0`. -/
theorem mc2DSchrodingerOp_w_wbar_zero {β : ℝ} (hβ : β ≠ 0) (F : ℂ × ℂ → ℂ)
    (t rPar rPerp : ℝ) (hF : DifferentiableAt ℝ F (mc2DCoords β (t, rPar, rPerp)).2) :
    mc2DSchrodingerOp (β : ℂ) (fun p => F (mc2DCoords β p).2) t rPar rPerp = 0 := by
  set ww := (mc2DCoords β (t, rPar, rPerp)).2
  have hF' : DifferentiableAt ℝ F ((t : ℂ) + (β : ℂ) * ((rPar : ℂ) + I * (rPerp : ℂ)),
      (t : ℂ) + (β : ℂ) * ((rPar : ℂ) - I * (rPerp : ℂ))) := hF
  have hdt : dt3 (fun p => F (mc2DCoords β p).2) t rPar rPerp = fderiv ℝ F ww (1, 1) := by
    rw [dt3_def]; simp_rw [mc2DCoords]
    exact comp2_deriv hF' ((hasDerivAt_ofReal t).add_const _) ((hasDerivAt_ofReal t).add_const _)
  have hdr : dq3 (fun p => F (mc2DCoords β p).2) t rPar rPerp =
      (β : ℂ) * fderiv ℝ F ww (1, 1) := by
    have ha : HasDerivAt (fun x : ℝ => (t : ℂ) + (β : ℂ) * ((x : ℂ) + I * (rPerp : ℂ)))
        (β : ℂ) rPar := by
      simpa using (((hasDerivAt_ofReal rPar).add_const _).const_mul (β : ℂ)).const_add (t : ℂ)
    have hb : HasDerivAt (fun x : ℝ => (t : ℂ) + (β : ℂ) * ((x : ℂ) - I * (rPerp : ℂ)))
        (β : ℂ) rPar := by
      simpa using (((hasDerivAt_ofReal rPar).sub_const _).const_mul (β : ℂ)).const_add (t : ℂ)
    rw [dq3_def]; simp_rw [mc2DCoords, comp2_deriv hF' ha hb]
    dsimp only [ww, mc2DCoords]
    simpa [real_smul] using (fderiv ℝ F _).map_smul β ((1 : ℂ), (1 : ℂ))
  rw [mc2DSchrodingerOp_def, hdt, hdr]; field_simp [ofReal_ne_zero.mpr hβ]; ring

end MetaConformalTable1

section SchrodingerVirasoro

/-- `d`-dimensional Schrödinger-Virasoro transformation
`(t, \vec{r}) \mapsto (b(t), \vec{r}\sqrt{\dot{b}(t)} + \vec{a}(t))` (Table 1). -/
def svTransform {d : ℕ} (b : ℝ → ℝ) (a : ℝ → Fin d → ℝ) (p : ℝ × (Fin d → ℝ)) :
    ℝ × (Fin d → ℝ) := (b p.1, fun i => p.2 i * Real.sqrt (deriv b p.1) + a p.1 i)
/-- Group composition law for Schrödinger-Virasoro coordinate transformations. -/
theorem svTransform_comp {d : ℕ} {b₁ b₂ : ℝ → ℝ} {a₁ a₂ : ℝ → Fin d → ℝ}
    {p : ℝ × (Fin d → ℝ)} (hb₁ : DifferentiableAt ℝ b₁ p.1)
    (hb₂ : DifferentiableAt ℝ b₂ (b₁ p.1)) (hd₂ : 0 ≤ deriv b₂ (b₁ p.1)) :
    svTransform b₂ a₂ (svTransform b₁ a₁ p) = svTransform (b₂ ∘ b₁)
      (fun t i => a₁ t i * Real.sqrt (deriv b₂ (b₁ t)) + a₂ (b₁ t) i) p := by
  ext1; · rfl
  · funext i; simp only [svTransform, Function.comp_apply,
      (hb₂.hasDerivAt.comp p.1 hb₁.hasDerivAt).deriv]; rw [Real.sqrt_mul hd₂]; ring
/-- `1D` Schrödinger-Virasoro operator
`\mathscr{S}_{SV} = \partial_t - \frac{1}{2\mathcal{M}} \partial_r^2`. -/
def svSchrodingerOp1D (mass : ℂ) (u : ℝ × ℝ → ℂ) (t r : ℝ) : ℂ :=
  dt2 u t r - (1 / (2 * mass)) * dq2sq u t r
theorem svSchrodingerOp1D_def (mass : ℂ) (u : ℝ × ℝ → ℂ) (t r : ℝ) :
    svSchrodingerOp1D mass u t r = dt2 u t r - (1 / (2 * mass)) * dq2sq u t r := by
  unfold svSchrodingerOp1D; rfl
/-- Spatial Laplacian `\Delta_{\vec{r}} u(t, \vec{r})`. -/
def laplacian {d : ℕ} (u : ℝ × (Fin d → ℝ) → ℂ) (t : ℝ) (r : Fin d → ℝ) : ℂ :=
  ∑ i : Fin d, deriv (fun y => deriv (fun x => u (t, Function.update r i x)) y) (r i)
/-- `d`-dimensional Schrödinger-Virasoro operator
`\mathscr{S}_{SV} = \partial_t - \frac{1}{2\mathcal{M}} \Delta_{\vec{r}}` (Table 1). -/
def svSchrodingerOp {d : ℕ} (mass : ℂ) (u : ℝ × (Fin d → ℝ) → ℂ) (t : ℝ) (r : Fin d → ℝ) : ℂ :=
  deriv (fun s => u (s, r)) t - (1 / (2 * mass)) * laplacian u t r
/-- Fundamental heat/Schrödinger kernel
`K(t, \vec{r}) = t^{-d/2} \exp(-\mathcal{M} |\vec{r}|^2 / (2 t))`. -/
def svHeatKernel (d : ℕ) (mass : ℂ) (t : ℝ) (r : Fin d → ℝ) : ℂ :=
  (t : ℂ) ^ (-(d : ℂ) / 2) * Complex.exp (-(mass * ∑ i : Fin d, (r i : ℂ) ^ 2) / (2 * (t : ℂ)))
theorem svHeatKernel_def (d : ℕ) (mass : ℂ) (t : ℝ) (r : Fin d → ℝ) : svHeatKernel d mass t r =
    (t : ℂ) ^ (-(d : ℂ) / 2) *
      Complex.exp (-(mass * ∑ i : Fin d, (r i : ℂ) ^ 2) / (2 * (t : ℂ))) := by
  unfold svHeatKernel; rfl

private lemma deriv2_gauss_sq (C α : ℂ) (x : ℝ) :
    deriv (fun y : ℝ => deriv (fun z : ℝ => C * Complex.exp (α * (z : ℂ) ^ 2)) y) x =
      (2 * α + 4 * α ^ 2 * (x : ℂ) ^ 2) * (C * Complex.exp (α * (x : ℂ) ^ 2)) := by
  have hd : ∀ y : ℝ, HasDerivAt (fun z : ℝ => C * Complex.exp (α * (z : ℂ) ^ 2))
      (2 * α * (y : ℂ) * (C * Complex.exp (α * (y : ℂ) ^ 2))) y := fun y =>
    ((((hasDerivAt_pow 2 (y : ℂ)).scomp y (hasDerivAt_ofReal y)).const_mul α).cexp.const_mul
      C).congr_deriv (by dsimp only [Function.comp_def]; ring)
  rw [show (fun y : ℝ => deriv (fun z : ℝ => C * Complex.exp (α * (z : ℂ) ^ 2)) y) =
      fun y : ℝ => 2 * α * (y : ℂ) * (C * Complex.exp (α * (y : ℂ) ^ 2)) from
    funext fun y => (hd y).deriv,
    (((hasDerivAt_ofReal x).const_mul (2 * α)).fun_mul (hd x)).deriv]; ring

private lemma deriv_exp_mul {E f : ℝ → ℂ} {c f' : ℂ} {x : ℝ}
    (hE : HasDerivAt E (c * E x) x) (hf : HasDerivAt f f' x) :
    deriv (fun y => E y * f y) x = E x * (c * f x + f') := by rw [(hE.fun_mul hf).deriv]; ring

/-- The fundamental heat/Schrödinger kernel solves `\mathscr{S}_{SV} K = 0` on `t > 0`. -/
theorem svHeatKernel_solves_svSchrodingerOp {d : ℕ} {mass : ℂ} (hmass : mass ≠ 0)
    {t : ℝ} (ht : 0 < t) (r : Fin d → ℝ) :
    svSchrodingerOp mass (fun p => svHeatKernel d mass p.1 p.2) t r = 0 := by
  have ht0 : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  set S : ℂ := ∑ i : Fin d, (r i : ℂ) ^ 2
  have hdt : deriv (fun s => svHeatKernel d mass s r) t =
      (-(d : ℂ) / (2 * (t : ℂ)) + mass * S / (2 * (t : ℂ) ^ 2)) * svHeatKernel d mass t r := by
    have ha : HasDerivAt (fun s : ℝ => -(mass * S) / (2 * (s : ℂ)))
        ((mass * S) / (2 * (t : ℂ) ^ 2)) t := by
      convert (((hasDerivAt_inv ht0).scomp t (hasDerivAt_ofReal t)).const_mul
        (-(mass * S) / 2)) using 1 <;> [ext s; skip] <;>
        · simp only [Function.comp_def, one_smul]; field_simp [ht0]
    rw [show (fun s => svHeatKernel d mass s r) = fun s : ℝ =>
        (s : ℂ) ^ (-(d : ℂ) / 2) * Complex.exp (-(mass * S) / (2 * (s : ℂ))) from
      funext fun s => svHeatKernel_def d mass s r,
      ((ofReal_cpow_hasDerivAt ht (-(d : ℂ) / 2)).fun_mul ha.cexp).deriv, svHeatKernel_def]
    dsimp only [S]; field_simp [ht0]
  have hlap : laplacian (fun p => svHeatKernel d mass p.1 p.2) t r =
      (-(d : ℂ) * mass / (t : ℂ) + mass ^ 2 * S / (t : ℂ) ^ 2) * svHeatKernel d mass t r := by
    rw [laplacian]
    have hterm : ∀ i : Fin d,
        deriv (fun y => deriv (fun x => svHeatKernel d mass t (Function.update r i x)) y) (r i) =
          (-(mass / (t : ℂ)) + mass ^ 2 * (r i : ℂ) ^ 2 / (t : ℂ) ^ 2) *
            svHeatKernel d mass t r := fun i => by
      set Si : ℂ := ∑ j ∈ Finset.univ.erase i, (r j : ℂ) ^ 2
      set Ci : ℂ := (t : ℂ) ^ (-(d : ℂ) / 2) * Complex.exp (-(mass * Si) / (2 * (t : ℂ)))
      have hupd : ∀ x : ℝ, svHeatKernel d mass t (Function.update r i x) =
          Ci * Complex.exp (-(mass / (2 * (t : ℂ))) * (x : ℂ) ^ 2) := fun x => by
        have hsum : ∑ j : Fin d, ((Function.update r i x j : ℝ) : ℂ) ^ 2 = (x : ℂ) ^ 2 + Si := by
          rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i), Function.update_self]
          exact congrArg ((x : ℂ) ^ 2 + ·) (Finset.sum_congr rfl fun j hj => by
            rw [Function.update_of_ne (Finset.mem_erase.mp hj).1])
        rw [svHeatKernel_def, hsum]; dsimp only [Ci]; rw [mul_assoc,
          ← Complex.exp_add]; congr 2; ring
      simp_rw [hupd, deriv2_gauss_sq, ← hupd (r i), Function.update_eq_self]
      field_simp [ht0]; ring
    have hsum2 : ∑ x : Fin d, mass ^ 2 * (r x : ℂ) ^ 2 / (t : ℂ) ^ 2 =
        mass ^ 2 * S / (t : ℂ) ^ 2 := by simp only [S, ← Finset.mul_sum, ← Finset.sum_div]
    simp only [hterm, ← Finset.sum_mul, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hsum2]; ring
  rw [svSchrodingerOp]; dsimp only; rw [hdt, hlap]; field_simp [hmass, ht0]; ring

/-- Galilean-boosted field
`\tilde{u}(t, r) = \exp(\mathcal{M}(v r + \frac{1}{2} v^2 t)) u(t, r + v t)`. -/
def svGalileanBoostField1D (mass : ℂ) (v : ℝ) (u : ℝ × ℝ → ℂ) (t r : ℝ) : ℂ :=
  Complex.exp (mass * ((v : ℂ) * (r : ℂ) + (v : ℂ) ^ 2 * (t : ℂ) / 2)) * u (t, r + v * t)

/-- Galilean covariance of `\mathscr{S}_{SV}` under `r' = r + v t` with Bargmann phase factor. -/
theorem svSchrodingerOp1D_galilean_covariant {mass : ℂ} (hmass : mass ≠ 0) (v : ℝ)
    (u : ℝ × ℝ → ℂ) (hu : ContDiff ℝ 2 u) (t r : ℝ) :
    svSchrodingerOp1D mass (fun p => svGalileanBoostField1D mass v u p.1 p.2) t r =
      Complex.exp (mass * ((v : ℂ) * (r : ℂ) + (v : ℂ) ^ 2 * (t : ℂ) / 2)) *
        svSchrodingerOp1D mass u t (r + v * t) := by
  have hu1 := hu.differentiable (by decide)
  have hfd := (hu.fderiv_right (m := 1) (by decide)).differentiable (by decide)
  set E : ℝ → ℝ → ℂ := fun s x =>
    Complex.exp (mass * ((v : ℂ) * (x : ℂ) + (v : ℂ) ^ 2 * (s : ℂ) / 2))
  set p₀ : ℝ × ℝ := (t, r + v * t)
  have hEt : HasDerivAt (fun s => E s r) ((mass * (v : ℂ) ^ 2 / 2) * E t r) t := by
    convert (((hasDerivAt_ofReal t).const_mul ((v : ℂ) ^ 2 / 2)).const_add
      ((v : ℂ) * (r : ℂ))).const_mul mass |>.cexp using 1 <;> [ext s; skip] <;>
      · dsimp only [E]; ring
  have hEr : ∀ s x, HasDerivAt (fun y => E s y) ((mass * (v : ℂ)) * E s x) x := fun s x =>
    ((((hasDerivAt_ofReal x).const_mul (v : ℂ)).add_const
      ((v : ℂ) ^ 2 * (s : ℂ) / 2)).const_mul mass).cexp.congr_deriv (by dsimp only [E]; ring)
  have hwt : HasDerivAt (fun s => u (s, r + v * s)) (fderiv ℝ u p₀ (1, v)) t := by
    simpa [Function.comp_def] using ((hu1 p₀).hasFDerivAt.comp t
      ((hasDerivAt_id' t).hasFDerivAt.prodMk
        (((hasDerivAt_id' t).const_mul v).const_add r).hasFDerivAt)).hasDerivAt
  have hwr : ∀ x : ℝ, HasDerivAt (fun y => u (t, y + v * t))
      (fderiv ℝ u (t, x + v * t) (0, 1)) x := fun x => by
    simpa [Function.comp_def] using ((hu1 (t, x + v * t)).hasFDerivAt.comp x
      ((hasDerivAt_const x t).hasFDerivAt.prodMk
        ((hasDerivAt_id' x).add_const (v * t)).hasFDerivAt)).hasDerivAt
  have hd_ur : HasDerivAt (fun x : ℝ => fderiv ℝ u (t, x + v * t) (0, 1))
      (fderiv ℝ (fderiv ℝ u) p₀ (0, 1) (0, 1)) r := by
    simpa [Function.comp_def, p₀] using
      (deriv2_coord hfd t (r + v * t) (0, 1)).2.scomp r ((hasDerivAt_id' r).add_const (v * t))
  have hdt_tot : dt2 (fun p => svGalileanBoostField1D mass v u p.1 p.2) t r =
      E t r * ((mass * (v : ℂ) ^ 2 / 2) * u p₀ + fderiv ℝ u p₀ (1, v)) := by
    rw [dt2_def]; exact deriv_exp_mul hEt hwt
  have hdq_all : ∀ x : ℝ, dq2 (fun p => svGalileanBoostField1D mass v u p.1 p.2) t x =
      E t x * (mass * (v : ℂ) * u (t, x + v * t) + fderiv ℝ u (t, x + v * t) (0, 1)) := fun x => by
    rw [dq2_def]; exact deriv_exp_mul (hEr t x) (hwr x)
  have hdq2_tot : dq2sq (fun p => svGalileanBoostField1D mass v u p.1 p.2) t r =
      E t r * (mass ^ 2 * (v : ℂ) ^ 2 * u p₀ + 2 * mass * (v : ℂ) * fderiv ℝ u p₀ (0, 1) +
        fderiv ℝ (fderiv ℝ u) p₀ (0, 1) (0, 1)) := by
    rw [dq2sq_def, funext hdq_all,
      deriv_exp_mul (hEr t r) (((hwr r).const_mul (mass * (v : ℂ))).fun_add hd_ur)]
    dsimp only [p₀]; ring
  have hlin : fderiv ℝ u p₀ (1, v) = fderiv ℝ u p₀ (1, 0) + (v : ℂ) * fderiv ℝ u p₀ (0, 1) := by
    rw [show ((1 : ℝ), v) = (1, 0) + v • ((0 : ℝ), (1 : ℝ)) from by ext <;> simp,
      map_add, map_smul, real_smul]
  have hdt_u : dt2 u t (r + v * t) = fderiv ℝ u p₀ (1, 0) := by
    rw [dt2_def]; exact comp2_deriv (hu1 p₀) (hasDerivAt_id' t) (hasDerivAt_const t _)
  have hdq2_u : dq2sq u t (r + v * t) = fderiv ℝ (fderiv ℝ u) p₀ (0, 1) (0, 1) := by
    have hdq_fun : (fun x => dq2 u t x) = fun x => fderiv ℝ u (t, x) (0, 1) :=
      funext fun x => by
        rw [dq2_def]; exact comp2_deriv (hu1 (t, x)) (hasDerivAt_const x t) (hasDerivAt_id' x)
    rw [dq2sq_def, hdq_fun, (deriv2_coord hfd t (r + v * t) (0, 1)).2.deriv]
  rw [svSchrodingerOp1D_def, svSchrodingerOp1D_def, hdt_tot, hdq2_tot, hlin, hdt_u, hdq2_u]
  dsimp only [E]; field_simp [hmass]; ring

end SchrodingerVirasoro

section MetaSchrodingerVirasoro

/-- Meta-Schrödinger-Virasoro transformation `(t, r_\parallel, \vec{r}_\perp)` (Table 1). -/
def msvTransform (β : ℝ) (b c : ℝ → ℝ) {dPerp : ℕ} (a : ℝ → Fin dPerp → ℝ)
    (p : ℝ × ℝ × (Fin dPerp → ℝ)) : ℝ × ℝ × (Fin dPerp → ℝ) :=
  (b p.1, (c (p.1 + β * p.2.1) - b p.1) / β,
    fun i => p.2.2 i * Real.sqrt (deriv b p.1) + a p.1 i)
/-- Group composition law for meta-Schrödinger-Virasoro coordinate transformations. -/
theorem msvTransform_comp {β : ℝ} (hβ : β ≠ 0) {dPerp : ℕ} {b₁ b₂ c₁ c₂ : ℝ → ℝ}
    {a₁ a₂ : ℝ → Fin dPerp → ℝ} {p : ℝ × ℝ × (Fin dPerp → ℝ)}
    (hb₁ : DifferentiableAt ℝ b₁ p.1) (hb₂ : DifferentiableAt ℝ b₂ (b₁ p.1))
    (hd₂ : 0 ≤ deriv b₂ (b₁ p.1)) :
    msvTransform β b₂ c₂ a₂ (msvTransform β b₁ c₁ a₁ p) =
      msvTransform β (b₂ ∘ b₁) (c₂ ∘ c₁)
        (fun t i => a₁ t i * Real.sqrt (deriv b₂ (b₁ t)) + a₂ (b₁ t) i) p := by
  ext1; · rfl
  · ext1
    · simp only [msvTransform, Function.comp_apply]; congr 2; field_simp [hβ]; ring
    · funext i; simp only [msvTransform, Function.comp_apply,
        (hb₂.hasDerivAt.comp p.1 hb₁.hasDerivAt).deriv]; rw [Real.sqrt_mul hd₂]; ring
/-- Transverse spatial Laplacian `\Delta_{\vec{r}_\perp} \varphi`. -/
def laplacianPerp {dPerp : ℕ} (φ : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ) (t rPar : ℝ)
    (rPerp : Fin dPerp → ℝ) : ℂ :=
  ∑ i : Fin dPerp,
    deriv (fun y => deriv (fun x => φ (t, rPar, Function.update rPerp i x)) y) (rPerp i)
/-- Meta-Schrödinger-Virasoro invariant operator `\mathscr{S}_{MSV}` (Table 1). -/
def msvSchrodingerOp {dPerp : ℕ} (β mass : ℂ) (φ : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ)
    (t rPar : ℝ) (rPerp : Fin dPerp → ℝ) : ℂ :=
  deriv (fun s => φ (s, rPar, rPerp)) t - (1 / β) * deriv (fun x => φ (t, x, rPerp)) rPar -
    (1 / (2 * mass)) * laplacianPerp φ t rPar rPerp
theorem msvSchrodingerOp_def {dPerp : ℕ} (β mass : ℂ) (φ : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ)
    (t rPar : ℝ) (rPerp : Fin dPerp → ℝ) :
    msvSchrodingerOp β mass φ t rPar rPerp = deriv (fun s => φ (s, rPar, rPerp)) t -
      (1 / β) * deriv (fun x => φ (t, x, rPerp)) rPar -
      (1 / (2 * mass)) * laplacianPerp φ t rPar rPerp := by unfold msvSchrodingerOp; rfl

/-- Direct-space ageing similarity conjugation (L309):
`e^{\xi \ln t} \mathscr{S}_{MSV} (e^{-\xi \ln t} \varphi) =
  (\mathscr{S}_{MSV} - \xi / t) \varphi`. -/
theorem ageing_conj_msvSchrodingerOp {dPerp : ℕ} (β mass ξ : ℂ)
    (φ : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ) {t : ℝ} (ht : 0 < t) (rPar : ℝ) (rPerp : Fin dPerp → ℝ)
    (hφt : DifferentiableAt ℝ (fun s => φ (s, rPar, rPerp)) t) :
    Complex.exp (ξ * (Real.log t : ℂ)) *
        msvSchrodingerOp β mass
          (fun (s, x, y) => Complex.exp (-ξ * (Real.log s : ℂ)) * φ (s, x, y)) t rPar rPerp =
      msvSchrodingerOp β mass φ t rPar rPerp - (ξ / (t : ℂ)) * φ (t, rPar, rPerp) := by
  set Eneg : ℝ → ℂ := fun s => Complex.exp (-ξ * (Real.log s : ℂ))
  have hE_prod : Complex.exp (ξ * (Real.log t : ℂ)) * Eneg t = 1 := by
    dsimp only [Eneg]; rw [← Complex.exp_add, neg_mul, add_neg_cancel, Complex.exp_zero]
  have hEneg_deriv : HasDerivAt Eneg (-(ξ / (t : ℂ)) * Eneg t) t := by
    simpa [Eneg] using
      (((Real.hasDerivAt_log ht.ne').ofReal_comp.const_mul (-ξ)).cexp).congr_deriv
        (by push_cast; ring)
  have hdr : deriv (fun x => Eneg t * φ (t, x, rPerp)) rPar =
      Eneg t * deriv (fun x => φ (t, x, rPerp)) rPar := deriv_const_mul_field (Eneg t)
  have hlap : laplacianPerp (fun (s, x, y) => Eneg s * φ (s, x, y)) t rPar rPerp =
      Eneg t * laplacianPerp φ t rPar rPerp := by
    rw [laplacianPerp, laplacianPerp, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by simp_rw [deriv_const_mul_field (Eneg t)]
  rw [msvSchrodingerOp_def, msvSchrodingerOp_def, (hEneg_deriv.fun_mul hφt.hasDerivAt).deriv, hdr,
    hlap]
  linear_combination (deriv (fun s => φ (s, rPar, rPerp)) t - (ξ / (t : ℂ)) * φ (t, rPar, rPerp) -
    (1 / β) * deriv (fun x => φ (t, x, rPerp)) rPar -
    (1 / (2 * mass)) * laplacianPerp φ t rPar rPerp) * hE_prod

/-- Direct-space `1D` meta-Schrödinger operator on `SmoothPosField3`. -/
def msvSchrodingerEnd1D (β mass : ℂ) : Module.End ℂ SmoothPosField3 :=
  dt3End - (1 / β) • dq3End - (1 / (2 * mass)) • dp3sqEnd
/-- Operator-level ageing conjugation on `SmoothPosField3`:
`t^\xi \mathscr{S}_{MSV} t^{-\xi} = \mathscr{S}_{MSV} - \xi / t`. -/
theorem ageingScale3_conj_msvSchrodingerEnd1D (β mass ξ : ℂ) :
    (ageingScale3 ξ : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) ∘ₗ
        msvSchrodingerEnd1D β mass ∘ₗ
        ((ageingScale3 ξ).symm : SmoothPosField3 →ₗ[ℂ] SmoothPosField3) =
      msvSchrodingerEnd1D β mass - ξ • mulInvT3 := by
  ext1 f; ext ⟨⟨t, ht⟩, q, p⟩
  have hcp : (t : ℂ) ^ ξ * (t : ℂ) ^ (-ξ) = 1 := by
    rw [← cpow_add _ _ (ofReal_ne_zero.mpr ht.ne'), add_neg_cancel, cpow_zero]
  have hf_diff : DifferentiableAt ℝ (fun s => extendZero3 f.toFun (s, q, p)) t :=
    ((f.smooth'.contDiffAt (isOpen_posHalfSpace.mem_nhds
      (posHalfSpace_def (ℝ × ℝ) ▸ ⟨ht, trivial⟩))).differentiableAt (by decide)).comp t
      ((hasDerivAt_id' t).differentiableAt.prodMk (differentiableAt_const (q, p)))
  have hext3 : ∀ {g : Set.Ioi (0 : ℝ) × ℝ × ℝ → ℂ} {a : ℝ} (ha : 0 < a) (x y : ℝ),
      extendZero3 g (a, x, y) = g (⟨a, ha⟩, x, y) := fun ha _ _ => extendZeroHalf_pos ha
  have hage_symm : ∀ (a : Set.Ioi (0 : ℝ)) (x y : ℝ),
      (ageingScale3 ξ).symm f (a, x, y) = (a.1 : ℂ) ^ (-ξ) * f (a, x, y) :=
    fun a x y => ageingScaleHalf_symm_apply ξ f (a, x, y)
  have hage_app : ∀ (g : SmoothPosField3) (a : Set.Ioi (0 : ℝ)) (x y : ℝ),
      ageingScale3 ξ g (a, x, y) = (a.1 : ℂ) ^ ξ * g (a, x, y) :=
    fun g a x y => ageingScaleHalf_apply ξ g (a, x, y)
  have hval : ∀ (a : ℝ) (ha : 0 < a) (x y : ℝ),
      extendZero3 ((ageingScale3 ξ).symm f).toFun (a, x, y) =
        (a : ℂ) ^ (-ξ) * extendZero3 f.toFun (a, x, y) := fun a ha x y => by
    rw [hext3 ha, hext3 ha]; exact hage_symm ⟨a, ha⟩ x y
  have hdt : dt3End ((ageingScale3 ξ).symm f) (⟨t, ht⟩, q, p) =
      (-ξ / (t : ℂ) * (t : ℂ) ^ (-ξ)) * f (⟨t, ht⟩, q, p) +
        (t : ℂ) ^ (-ξ) * dt3End f (⟨t, ht⟩, q, p) := by
    have hev : (fun s => extendZero3 ((ageingScale3 ξ).symm f).toFun (s, q, p)) =ᶠ[𝓝 t]
        fun s => (s : ℂ) ^ (-ξ) * extendZero3 f.toFun (s, q, p) := by
      filter_upwards [isOpen_Ioi.eventually_mem ht] with s hs; exact hval s hs q p
    rw [dt3End_apply, dt3_def, hev.deriv_eq,
      ((ofReal_cpow_hasDerivAt ht (-ξ)).fun_mul hf_diff.hasDerivAt).deriv]
    rw [hext3 ht, dt3End_apply, dt3_def]; rfl
  have hdq : dq3End ((ageingScale3 ξ).symm f) (⟨t, ht⟩, q, p) =
      (t : ℂ) ^ (-ξ) * dq3End f (⟨t, ht⟩, q, p) := by
    rw [dq3End_apply, dq3_def, funext fun x => hval t ht x p, deriv_const_mul_field,
      dq3End_apply, dq3_def]
  have hdp2 : dp3sqEnd ((ageingScale3 ξ).symm f) (⟨t, ht⟩, q, p) =
      (t : ℂ) ^ (-ξ) * dp3sqEnd f (⟨t, ht⟩, q, p) := by
    rw [dp3sqEnd_apply, dp3sq_def, show (fun y => dp3 (extendZero3
        ((ageingScale3 ξ).symm f).toFun) t q y) =
        fun y => (t : ℂ) ^ (-ξ) * dp3 (extendZero3 f.toFun) t q y from funext fun y => by
      rw [dp3_def, funext fun z => hval t ht q z, deriv_const_mul_field, dp3_def],
      deriv_const_mul_field, dp3sqEnd_apply, dp3sq_def]
  simp only [LinearMap.comp_apply, LinearEquiv.coe_coe, msvSchrodingerEnd1D,
    LinearMap.sub_apply, sub_apply, LinearMap.smul_apply, smul_apply, smul_eq_mul,
    hage_app, mulInvT3_apply, hdt, hdq, hdp2]
  linear_combination (dt3End f (⟨t, ht⟩, q, p) - (1 / β) * dq3End f (⟨t, ht⟩, q, p) -
    (1 / (2 * mass)) * dp3sqEnd f (⟨t, ht⟩, q, p) - ξ * ((t : ℂ)⁻¹ * f (⟨t, ht⟩, q, p))) * hcp

/-- Continuum directed spherical operator (`eq. (14)`, L426, after dropping
`\partial_\parallel^2`). -/
def sphericalContinuumMSOp {dPerp : ℕ} (v digamma : ℝ)
    (S : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ) (t rPar : ℝ) (rPerp : Fin dPerp → ℝ) : ℂ :=
  deriv (fun s => S (s, rPar, rPerp)) t + 2 * (v : ℂ) * deriv (fun x => S (t, x, rPerp)) rPar -
    laplacianPerp S t rPar rPerp + ((digamma : ℂ) / (2 * (t : ℂ))) * S (t, rPar, rPerp)
/-- Identification of `\overline{\mathscr{S}}_{MSV} = \mathscr{S}_{MSV} - \xi / t` with
`sphericalContinuumMSOp` for `1/\beta = -2 v`, `\mathcal{M} = 1/2`, and `\xi = -\digamma / 2`. -/
theorem msvSchrodingerOp_eq_sphericalContinuumMSOp {dPerp : ℕ} (v digamma : ℝ)
    (S : ℝ × ℝ × (Fin dPerp → ℝ) → ℂ) {t : ℝ} (ht : t ≠ 0) (rPar : ℝ) (rPerp : Fin dPerp → ℝ) :
    msvSchrodingerOp ((-(1 / (2 * v)) : ℝ) : ℂ) (1 / 2 : ℂ) S t rPar rPerp -
        ((-(digamma / 2) : ℝ) : ℂ) / (t : ℂ) * S (t, rPar, rPerp) =
      sphericalContinuumMSOp v digamma S t rPar rPerp := by
  rw [msvSchrodingerOp_def, sphericalContinuumMSOp]; push_cast
  field_simp [ofReal_ne_zero.mpr ht]; ring
/-- Fourier-space relation `Z(t) = \frac{1}{2} \log g(t) \implies Z'(t) = g'(t) / (2 g(t))`. -/
theorem fourier_Z_deriv_eq {g : ℝ → ℝ} {g' t : ℝ} (hg : HasDerivAt g g' t) (hgt : g t ≠ 0) :
    HasDerivAt (fun s => (1 / 2 : ℝ) * Real.log (g s)) (g' / (2 * g t)) t :=
  ((hg.log hgt).const_mul (1 / 2 : ℝ)).congr_deriv (by ring)
/-- For `g(t) = g_\infty t^\digamma`, `Z'(t) = g'(t) / (2 g(t)) = \digamma / (2 t)`. -/
theorem fourier_Z_deriv_rpow {gInf digamma t : ℝ} (hgInf : gInf ≠ 0) (ht : 0 < t) :
    deriv (fun s => (1 / 2 : ℝ) * Real.log (gInf * s ^ digamma)) t = digamma / (2 * t) := by
  have hg := (Real.hasDerivAt_rpow_const (x := t) (p := digamma) (Or.inl ht.ne')).const_mul gInf
  rw [(fourier_Z_deriv_eq hg (mul_ne_zero hgInf (Real.rpow_pos_of_pos ht _).ne')).deriv,
    show t ^ digamma = t * t ^ (digamma - 1) from by
      conv_lhs => rw [show digamma = 1 + (digamma - 1) by ring, Real.rpow_add ht, Real.rpow_one]]
  field_simp [hgInf, ht.ne', (Real.rpow_pos_of_pos ht (digamma - 1)).ne']

/-- Fourier-space verification that `msRespFourier` solves the ageing PDE for `0 < s < t`. -/
theorem msRespFourier_solves_ageing_pde (v digamma : ℝ) {t s : ℝ} (hs : 0 < s) (hst : s < t)
    (q₁ qPerpSq : ℝ) :
    dt2 (fun (a, q) => msRespFourier v digamma a s q qPerpSq) t q₁ +
      (2 * I * (v : ℂ) * (q₁ : ℂ) + (qPerpSq : ℂ) + (digamma : ℂ) / (2 * (t : ℂ))) *
        msRespFourier v digamma t s q₁ qPerpSq = 0 := by
  have ht : 0 < t := hs.trans hst
  have hexp : HasDerivAt
      (fun a : ℝ => Complex.exp (-2 * I * ((v * q₁ * (a - s) : ℝ) : ℂ) -
        ((qPerpSq * (a - s) : ℝ) : ℂ)))
      ((-2 * I * (v : ℂ) * (q₁ : ℂ) - (qPerpSq : ℂ)) *
        Complex.exp (-2 * I * ((v * q₁ * (t - s) : ℝ) : ℂ) -
          ((qPerpSq * (t - s) : ℝ) : ℂ))) t := by
    convert (((hasDerivAt_ofReal t).sub_const (s : ℂ)).const_mul
      (-2 * I * (v : ℂ) * (q₁ : ℂ) - (qPerpSq : ℂ))).cexp using 1 <;> [ext a; skip] <;>
      · push_cast; ring
  have hpow_eq : ∀ a : ℝ, 0 < a → (((s / a) ^ (digamma / 2) : ℝ) : ℂ) =
      (((s ^ (digamma / 2) : ℝ) : ℂ) * (a : ℂ) ^ (-(digamma : ℂ) / 2)) := fun a ha => by
    rw [Real.div_rpow hs.le ha.le, div_eq_mul_inv, ← Real.rpow_neg ha.le, Complex.ofReal_mul,
      Complex.ofReal_cpow ha.le, show -(digamma : ℂ) / 2 = ((-(digamma / 2) : ℝ) : ℂ) by
        push_cast; ring]
  have hpow : HasDerivAt (fun a : ℝ => (((s / a) ^ (digamma / 2) : ℝ) : ℂ))
      (-((digamma : ℂ) / (2 * (t : ℂ))) * (((s / t) ^ (digamma / 2) : ℝ) : ℂ)) t := by
    refine (((ofReal_cpow_hasDerivAt ht (-(digamma : ℂ) / 2)).const_mul
      (((s ^ (digamma / 2) : ℝ) : ℂ))).congr_of_eventuallyEq (by
        filter_upwards [isOpen_Ioi.eventually_mem ht] with a ha; exact hpow_eq a ha)).congr_deriv ?_
    rw [hpow_eq t ht]; ring
  rw [dt2_def]; change deriv (fun a => msRespFourier v digamma a s q₁ qPerpSq) t + _ = 0
  rw [show (fun a => msRespFourier v digamma a s q₁ qPerpSq) =
      fun a => Complex.exp (-2 * I * ((v * q₁ * (a - s) : ℝ) : ℂ) -
        ((qPerpSq * (a - s) : ℝ) : ℂ)) * (((s / a) ^ (digamma / 2) : ℝ) : ℂ) from
      funext fun a => msRespFourier_def v digamma a s q₁ qPerpSq,
    (hexp.fun_mul hpow).deriv, msRespFourier_def]; ring

end MetaSchrodingerVirasoro

end Papers.arxiv_2305_18155

end
