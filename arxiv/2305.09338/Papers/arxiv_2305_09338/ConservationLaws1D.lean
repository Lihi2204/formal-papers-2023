module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Al-Zafar Khan, Mervlyn Moodley,
   Francesco Petruccione, "Soliton Solutions and Conservation Laws for a Self-interacting Scalar
   Field in \(\phi^{4}\) Theory", arXiv:2305.09338 (v1), https://arxiv.org/abs/2305.09338v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_09338.Defs

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Prod

/-!
# Multiplier Method, Determining Equations, and $(1+1)$-Dimensional Conservation Laws

Formalization of Section 4, Table 2, and Appendix C (`\label{TMDM}`, Equations
`(C.1)`–`(C.4)`) of Khan, Moodley, and Petruccione (`arXiv:2305.09338v1`) under standard Lean
axioms. The $(2+1)$-dimensional and $(3+1)$-dimensional conservation laws live in
`Papers.arxiv_2305_09338.ConservationLaws2D` and
`Papers.arxiv_2305_09338.ConservationLaws3D`.

## Main declarations

* `Papers.arxiv_2305_09338.eulerLagrange1D`, `Papers.arxiv_2305_09338.totalDtJet1`,
  `Papers.arxiv_2305_09338.totalDxJet1`: 2nd-order Euler–Lagrange operator and total derivative
  operators on first-order jet space `(x, t, u, ut, ux)`.
* `Papers.arxiv_2305_09338.detEq17_1` – `Papers.arxiv_2305_09338.detEq17_16Repaired`:
  determining equations `(17.1)`–`(17.16)` for `(1+1)`-dimensional $\Phi^4$ multipliers, with
  counterexamples on the general multiplier `(18)` showing that printed Eqs. `(17.14)`–`(17.16)`
  (and naive `(ut, ux)` coefficient splitting) fail because $\Lambda$ depends on `(ut, ux)`.
* `Papers.arxiv_2305_09338.cl1Multiplier` – `Papers.arxiv_2305_09338.clFamily1D_conserved`,
  `Papers.arxiv_2305_09338.clFamily1D_linearIndependent`:
  $(1+1)$-dimensional multipliers and fluxes (Table 2, Eqs. `(16)` and `(18)`), plus a
  counterexample to the printed linear `φ_t` term in $\Sigma_1^{[t]}$ and its quadratic repair.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{16}`, `\label{17.1}`–`\label{17.16}`, `\label{C.4}`.

## Formalization Notes

* Equation `(C.1)` in Appendix C omits the alternating sign `(-1)^r` on the higher-order total
  derivative terms; we use the standard alternating Euler–Lagrange operator.
* Equations `(17.14)`–`(17.15)` contain coefficient/sign typos (`-(m^2 - 3c φ^2) Λ_{φ_t}` and
  `2 Λ_{x φ_t} + (m^2 + 3c φ^2) Λ_φ`), and splitting the `(u_tt, u_xt, u_xx)`-free term into
  `(17.14)`–`(17.16)` treats `Λ` as independent of `(u_t, u_x)`.
* Table 2 (`CL1`): printed $\Sigma_1^{[t]}$ has `+\frac{1}{2} x \phi_t` instead of
  `+\frac{1}{2} x \phi_t^2`.
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Internal Differentiation Helpers on Minkowski Space -/

private theorem diffAt_timeCoord {d : ℕ} (p : MinkowskiSpace d) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace d ↦ q.1) p := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q := by
    funext q
    exact (timeCoordCLM_apply q).symm
  rw [h]
  exact (timeCoordCLM d).differentiableAt

private theorem diffAt_spaceCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace d ↦ q.2 i) p := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q := by
    funext q
    exact (spaceCoordCLM_apply i q).symm
  rw [h]
  exact (spaceCoordCLM i).differentiableAt

private theorem dt_const {d : ℕ} (a : ℝ) (p : MinkowskiSpace d) :
    dt (fun _ ↦ a) p = 0 := by
  rw [dt_apply]
  exact partialDir_const a (timeDir d) p

private theorem dspace_const {d : ℕ} (a : ℝ) (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun _ ↦ a) i p = 0 := by
  rw [dspace_apply]
  exact partialDir_const a (spaceDir i) p

private theorem dt_timeCoord {d : ℕ} (p : MinkowskiSpace d) :
    dt (fun q : MinkowskiSpace d ↦ q.1) p = 1 := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q := by
    funext q
    exact (timeCoordCLM_apply q).symm
  rw [dt_apply, h, partialDir_clm, timeCoordCLM_timeDir]

private theorem dspace_timeCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun q : MinkowskiSpace d ↦ q.1) i p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q := by
    funext q
    exact (timeCoordCLM_apply q).symm
  rw [dspace_apply, h, partialDir_clm, timeCoordCLM_spaceDir]

private theorem dt_spaceCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dt (fun q : MinkowskiSpace d ↦ q.2 i) p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q := by
    funext q
    exact (spaceCoordCLM_apply i q).symm
  rw [dt_apply, h, partialDir_clm, spaceCoordCLM_timeDir]

private theorem dspace_spaceCoord_self {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun q : MinkowskiSpace d ↦ q.2 i) i p = 1 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q := by
    funext q
    exact (spaceCoordCLM_apply i q).symm
  rw [dspace_apply, h, partialDir_clm, spaceCoordCLM_spaceDir]
  simp

private theorem dspace_spaceCoord_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (p : MinkowskiSpace d) :
    dspace (fun q : MinkowskiSpace d ↦ q.2 i) j p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q := by
    funext q
    exact (spaceCoordCLM_apply i q).symm
  rw [dspace_apply, h, partialDir_clm, spaceCoordCLM_spaceDir]
  simp [hij]

private theorem dt_add {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q + g q) p = dt f p + dt g p := by
  rw [dt_apply, dt_apply, dt_apply]
  exact partialDir_add hf hg

private theorem dt_sub {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q - g q) p = dt f p - dt g p := by
  rw [dt_apply, dt_apply, dt_apply]
  exact partialDir_sub hf hg

private theorem dt_neg {d : ℕ} (f : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    dt (fun q ↦ -f q) p = -dt f p := by
  rw [dt_apply, dt_apply]
  exact partialDir_neg f (timeDir d) p

private theorem dt_const_mul {d : ℕ} (a : ℝ) {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) :
    dt (fun q ↦ a * f q) p = a * dt f p := by
  rw [dt_apply, dt_apply]
  exact partialDir_const_mul a f (timeDir d) p hf

private theorem dt_mul {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q * g q) p = dt f p * g p + f p * dt g p := by
  rw [dt_apply, dt_apply, dt_apply]
  exact partialDir_mul hf hg

private theorem dt_pow {d : ℕ} (n : ℕ) {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) :
    dt (fun q ↦ f q ^ n) p = (n : ℝ) * f p ^ (n - 1) * dt f p := by
  rw [dt_apply, dt_apply]
  exact partialDir_pow n hf

private theorem dspace_add {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q + g q) i p = dspace f i p + dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]
  exact partialDir_add hf hg

private theorem dspace_sub {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q - g q) i p = dspace f i p - dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]
  exact partialDir_sub hf hg

private theorem dspace_neg {d : ℕ} (f : MinkowskiSpace d → ℝ) (i : Fin d)
    (p : MinkowskiSpace d) :
    dspace (fun q ↦ -f q) i p = -dspace f i p := by
  rw [dspace_apply, dspace_apply]
  exact partialDir_neg f (spaceDir i) p

private theorem dspace_const_mul {d : ℕ} (a : ℝ) {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ a * f q) i p = a * dspace f i p := by
  rw [dspace_apply, dspace_apply]
  exact partialDir_const_mul a f (spaceDir i) p hf

private theorem dspace_mul {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q * g q) i p = dspace f i p * g p + f p * dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]
  exact partialDir_mul hf hg

private theorem dspace_pow {d : ℕ} (n : ℕ) {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ f q ^ n) i p = (n : ℝ) * f p ^ (n - 1) * dspace f i p := by
  rw [dspace_apply, dspace_apply]
  exact partialDir_pow n hf

private theorem diffAt_monom1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {w f : E → ℝ} {p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q ↦ a * w q * f q) p :=
  ((differentiableAt_const a).mul hw).mul hf

private theorem partialDir_monom1 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {w f : E → ℝ} {v p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) :
    partialDir (fun q ↦ a * w q * f q) v p =
      a * partialDir w v p * f p + a * w p * partialDir f v p := by
  have h1 : (fun q ↦ a * w q * f q) = fun q ↦ a * (w q * f q) := by
    funext q
    ring
  rw [h1, partialDir_const_mul a (fun q ↦ w q * f q) v p (hw.fun_mul hf),
    partialDir_mul hw hf]
  ring

private theorem diffAt_monomPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (k : ℕ) {w f : E → ℝ} {p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) :
    DifferentiableAt ℝ (fun q ↦ a * w q * f q ^ k) p :=
  ((differentiableAt_const a).mul hw).mul (hf.pow k)

private theorem partialDir_monomPow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (k : ℕ) {w f : E → ℝ} {v p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) :
    partialDir (fun q ↦ a * w q * f q ^ k) v p =
      a * partialDir w v p * f p ^ k +
        a * (k : ℝ) * w p * f p ^ (k - 1) * partialDir f v p := by
  have h1 : (fun q ↦ a * w q * f q ^ k) = fun q ↦ a * (w q * f q ^ k) := by
    funext q
    ring
  rw [h1, partialDir_const_mul a (fun q ↦ w q * f q ^ k) v p (hw.fun_mul (hf.fun_pow k)),
    partialDir_mul hw (hf.fun_pow k), partialDir_pow k hf]
  ring

private theorem diffAt_monom2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {w f g : E → ℝ} {p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ a * w q * f q * g q) p :=
  (((differentiableAt_const a).mul hw).mul hf).mul hg

private theorem partialDir_monom2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) {w f g : E → ℝ} {v p : E} (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDir (fun q ↦ a * w q * f q * g q) v p =
      a * partialDir w v p * f p * g p + a * w p * partialDir f v p * g p +
        a * w p * f p * partialDir g v p := by
  have h1 : (fun q ↦ a * w q * f q * g q) = fun q ↦ a * (w q * (f q * g q)) := by
    funext q
    ring
  rw [h1, partialDir_const_mul a (fun q ↦ w q * (f q * g q)) v p
      (hw.fun_mul (hf.fun_mul hg)),
    partialDir_mul hw (hf.fun_mul hg), partialDir_mul hf hg]
  ring

private theorem diffAt_monomPow2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (k : ℕ) {u w f g : E → ℝ} {p : E}
    (hu : DifferentiableAt ℝ u p) (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    DifferentiableAt ℝ (fun q ↦ a * u q * w q * f q ^ k * g q) p :=
  ((((differentiableAt_const a).mul hu).mul hw).mul (hf.pow k)).mul hg

private theorem partialDir_monomPow2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℝ) (k : ℕ) {u w f g : E → ℝ} {v p : E}
    (hu : DifferentiableAt ℝ u p) (hw : DifferentiableAt ℝ w p)
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    partialDir (fun q ↦ a * u q * w q * f q ^ k * g q) v p =
      a * partialDir u v p * w p * f p ^ k * g p +
        a * u p * partialDir w v p * f p ^ k * g p +
        a * (k : ℝ) * u p * w p * f p ^ (k - 1) * partialDir f v p * g p +
        a * u p * w p * f p ^ k * partialDir g v p := by
  have h1 : (fun q ↦ a * u q * w q * f q ^ k * g q) =
      fun q ↦ a * (u q * (w q * (f q ^ k * g q))) := by
    funext q
    ring
  rw [h1, partialDir_const_mul a (fun q ↦ u q * (w q * (f q ^ k * g q))) v p
      (hu.fun_mul (hw.fun_mul ((hf.fun_pow k).fun_mul hg))),
    partialDir_mul hu (hw.fun_mul ((hf.fun_pow k).fun_mul hg)),
    partialDir_mul hw ((hf.fun_pow k).fun_mul hg),
    partialDir_mul (hf.fun_pow k) hg, partialDir_pow k hf]
  ring

private theorem divSpacetime_one_add {σt₁ σt₂ σx₁ σx₂ : MinkowskiSpace 1 → ℝ}
    {p : MinkowskiSpace 1}
    (ht₁ : DifferentiableAt ℝ σt₁ p) (ht₂ : DifferentiableAt ℝ σt₂ p)
    (hx₁ : DifferentiableAt ℝ σx₁ p) (hx₂ : DifferentiableAt ℝ σx₂ p) :
    divSpacetime 1 (fun q ↦ σt₁ q + σt₂ q) (fun _ q ↦ σx₁ q + σx₂ q) p =
      divSpacetime 1 σt₁ (fun _ ↦ σx₁) p + divSpacetime 1 σt₂ (fun _ ↦ σx₂) p := by
  rw [divSpacetime_one, divSpacetime_one, divSpacetime_one, dt_add ht₁ ht₂, dspace_add hx₁ hx₂]
  ring

private theorem divSpacetime_one_const_mul (a : ℝ) {σt σx : MinkowskiSpace 1 → ℝ}
    {p : MinkowskiSpace 1} (ht : DifferentiableAt ℝ σt p) (hx : DifferentiableAt ℝ σx p) :
    divSpacetime 1 (fun q ↦ a * σt q) (fun _ q ↦ a * σx q) p =
      a * divSpacetime 1 σt (fun _ ↦ σx) p := by
  rw [divSpacetime_one, divSpacetime_one, dt_const_mul a ht, dspace_const_mul a hx]
  ring

/-! ### Section 4 (Table 2, Eq. `(16)`): $(1+1)$-Dimensional Conservation Laws -/

/-- First multiplier $\Lambda^{[1]} = x \phi_t + t \phi_x$ in Table 2. -/
noncomputable def cl1Multiplier (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  p.2 0 * dt φ p + p.1 * dspace φ 0 p

theorem cl1Multiplier_def (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl1Multiplier φ p = p.2 0 * dt φ p + p.1 * dspace φ 0 p := by
  rfl

/-- Verbatim printed temporal flux $\Sigma_{1,\text{printed}}^{[t]}$ in Table 2 (row 1), which
prints `+\frac{1}{2} x \phi_t` instead of `+\frac{1}{2} x \phi_t^2`. -/
noncomputable def cl1FluxTPrinted (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ :=
  (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
    p.1 * dt φ p * dspace φ 0 p + (1 / 2 : ℝ) * p.2 0 * dt φ p +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2

theorem cl1FluxTPrinted_def (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl1FluxTPrinted m c φ p =
      (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
        p.1 * dt φ p * dspace φ 0 p + (1 / 2 : ℝ) * p.2 0 * dt φ p +
        (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 := by
  rfl

/-- Repaired temporal flux $\Sigma_1^{[t]}$ in Table 2 (row 1), correcting
`+\frac{1}{2} x \phi_t` to `+\frac{1}{2} x \phi_t^2`. -/
noncomputable def cl1FluxT (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ :=
  (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
    p.1 * dt φ p * dspace φ 0 p + (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2

theorem cl1FluxT_def (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl1FluxT m c φ p =
      (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
        p.1 * dt φ p * dspace φ 0 p + (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 +
        (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 := by
  rfl

/-- Spatial flux $\Sigma_1^{[x]}$ in Table 2 (row 1). -/
noncomputable def cl1FluxX (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ :=
  (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2 -
    (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 - p.2 0 * dt φ p * dspace φ 0 p -
    (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2

theorem cl1FluxX_def (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl1FluxX m c φ p =
      (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2 -
        (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 - p.2 0 * dt φ p * dspace φ 0 p -
        (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 := by
  rfl

theorem cl1FluxTPrinted_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 1 → ℝ := fun q ↦ q.1 ^ 2
    let p : MinkowskiSpace 1 := (0, EuclideanSpace.single 0 1)
    cl1Multiplier φ p * phi4Residual 1 m c φ p ≠
      divSpacetime 1 (cl1FluxTPrinted m c φ) (fun _ ↦ cl1FluxX m c φ) p := by
  intro φ p
  have hφ : ContDiff ℝ 2 φ := by
    have h : φ = fun q : MinkowskiSpace 1 ↦ timeCoordCLM 1 q ^ 2 := by
      funext q
      exact congrArg (· ^ 2) (timeCoordCLM_apply q).symm
    rw [h]
    exact (timeCoordCLM 1).contDiff.pow 2
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have hd : DifferentiableAt ℝ φ p := hφ_at.differentiableAt (by norm_num)
  have hdt : DifferentiableAt ℝ (dt φ) p := differentiableAt_dt hφ_at
  have hdx : DifferentiableAt ℝ (dspace φ 0) p := differentiableAt_dspace hφ_at
  have ht := diffAt_timeCoord p
  have hx := diffAt_spaceCoord (0 : Fin 1) p
  have hdt_val : dt φ p = 0 := by
    have h1 : dt φ p = dt (fun q : MinkowskiSpace 1 ↦ q.1 ^ 2) p := rfl
    rw [h1, dt_pow 2 ht, dt_timeCoord p]
    simp [p]
  have hdx_val : dspace φ 0 p = 0 := by
    have h1 : dspace φ 0 p = dspace (fun q : MinkowskiSpace 1 ↦ q.1 ^ 2) 0 p := rfl
    rw [h1, dspace_pow 2 ht, dspace_timeCoord 0 p]
    simp
  have hdtt_val : dt (dt φ) p = 2 := by
    have hdt_fun : dt φ = fun q : MinkowskiSpace 1 ↦ 2 * q.1 := by
      funext q
      change dt (fun r : MinkowskiSpace 1 ↦ r.1 ^ 2) q = 2 * q.1
      rw [dt_pow 2 (diffAt_timeCoord q), dt_timeCoord q]
      ring
    rw [hdt_fun, dt_const_mul 2 ht, dt_timeCoord p]
    norm_num
  have hLHS : cl1Multiplier φ p * phi4Residual 1 m c φ p = 0 := by
    rw [cl1Multiplier_def, hdt_val, hdx_val]
    ring
  have hdt_flux : dt (cl1FluxTPrinted m c φ) p = 1 := by
    have hfun : cl1FluxTPrinted m c φ = fun q ↦
        (((1 / 4 : ℝ) * c * q.2 0 * φ q ^ 4 + (1 / 2 : ℝ) * m ^ 2 * q.2 0 * φ q ^ 2) +
          (1 * q.1 * dt φ q * dspace φ 0 q)) +
          ((1 / 2 : ℝ) * q.2 0 * dt φ q + (1 / 2 : ℝ) * q.2 0 * dspace φ 0 q ^ 2) := by
      funext q
      rw [cl1FluxTPrinted_def]
      ring
    rw [hfun,
      dt_add (((diffAt_monomPow _ 4 hx hd).fun_add (diffAt_monomPow _ 2 hx hd)).fun_add
        (diffAt_monom2 1 ht hdt hdx))
        ((diffAt_monom1 (1 / 2) hx hdt).fun_add (diffAt_monomPow (1 / 2) 2 hx hdx)),
      dt_add ((diffAt_monomPow _ 4 hx hd).fun_add (diffAt_monomPow _ 2 hx hd))
        (diffAt_monom2 1 ht hdt hdx),
      dt_add (diffAt_monomPow _ 4 hx hd) (diffAt_monomPow _ 2 hx hd),
      dt_add (diffAt_monom1 (1 / 2) hx hdt) (diffAt_monomPow (1 / 2) 2 hx hdx),
      dt_apply, dt_apply, dt_apply, dt_apply, dt_apply,
      partialDir_monomPow _ 4 hx hd, partialDir_monomPow _ 2 hx hd,
      partialDir_monom2 1 ht hdt hdx, partialDir_monom1 (1 / 2) hx hdt,
      partialDir_monomPow (1 / 2) 2 hx hdx]
    simp only [← dt_apply]
    rw [dt_spaceCoord, dt_timeCoord]
    have hφp : φ p = 0 := by simp [φ, p]
    have hxp : p.2 0 = 1 := by simp [p]
    have htp : p.1 = 0 := by simp [p]
    rw [hφp, hdt_val, hdx_val, hdtt_val, hxp, htp]
    ring
  have hdx_flux : dspace (cl1FluxX m c φ) 0 p = 0 := by
    have hfun : cl1FluxX m c φ = fun q ↦
        (((1 / 4 : ℝ) * c * q.1 * φ q ^ 4 + (1 / 2 : ℝ) * m ^ 2 * q.1 * φ q ^ 2) -
          (1 / 2 : ℝ) * q.1 * dt φ q ^ 2) -
          (1 * q.2 0 * dt φ q * dspace φ 0 q + (1 / 2 : ℝ) * q.1 * dspace φ 0 q ^ 2) := by
      funext q
      rw [cl1FluxX_def]
      ring
    rw [hfun,
      dspace_sub (((diffAt_monomPow _ 4 ht hd).fun_add (diffAt_monomPow _ 2 ht hd)).fun_sub
        (diffAt_monomPow (1 / 2) 2 ht hdt))
        ((diffAt_monom2 1 hx hdt hdx).fun_add (diffAt_monomPow (1 / 2) 2 ht hdx)),
      dspace_sub ((diffAt_monomPow _ 4 ht hd).fun_add (diffAt_monomPow _ 2 ht hd))
        (diffAt_monomPow (1 / 2) 2 ht hdt),
      dspace_add (diffAt_monomPow _ 4 ht hd) (diffAt_monomPow _ 2 ht hd),
      dspace_add (diffAt_monom2 1 hx hdt hdx) (diffAt_monomPow (1 / 2) 2 ht hdx),
      dspace_apply, dspace_apply, dspace_apply, dspace_apply, dspace_apply,
      partialDir_monomPow _ 4 ht hd, partialDir_monomPow _ 2 ht hd,
      partialDir_monomPow (1 / 2) 2 ht hdt, partialDir_monom2 1 hx hdt hdx,
      partialDir_monomPow (1 / 2) 2 ht hdx]
    simp only [← dspace_apply]
    rw [dspace_timeCoord, dspace_spaceCoord_self]
    have hφp : φ p = 0 := by simp [φ, p]
    have htp : p.1 = 0 := by simp [p]
    rw [hφp, hdt_val, hdx_val, htp]
    ring
  rw [hLHS, divSpacetime_one, hdt_flux, hdx_flux]
  norm_num

private theorem dt_pow2 {d : ℕ} {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dt (fun q ↦ f q ^ 2) p = 2 * f p * dt f p := by
  simp only [dt_def, partialDir_pow 2 hf]; ring
private theorem dt_pow4 {d : ℕ} {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dt (fun q ↦ f q ^ 4) p = 4 * f p ^ 3 * dt f p := by
  simp only [dt_def, partialDir_pow 4 hf]; ring
private theorem dspace_pow2 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dspace (fun q ↦ f q ^ 2) i p = 2 * f p * dspace f i p := by
  simp only [dspace_def, partialDir_pow 2 hf]; ring
private theorem dspace_pow3 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dspace (fun q ↦ f q ^ 3) i p = 3 * f p ^ 2 * dspace f i p :=
  by simp only [dspace_def, partialDir_pow 3 hf]; ring
private theorem dspace_pow4 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dspace (fun q ↦ f q ^ 4) i p = 4 * f p ^ 3 * dspace f i p :=
  by simp only [dspace_def, partialDir_pow 4 hf]; ring
private theorem contDiff_timeCoord {d : ℕ} : ContDiff ℝ 2 (fun q : MinkowskiSpace d ↦ q.1) :=
  (show (fun q : MinkowskiSpace d ↦ q.1) = timeCoordCLM d from
    funext fun q ↦ (timeCoordCLM_apply q).symm) ▸ (timeCoordCLM d).contDiff
private theorem contDiff_spaceCoord {d : ℕ} (i : Fin d) :
    ContDiff ℝ 2 (fun q : MinkowskiSpace d ↦ q.2 i) :=
  (show (fun q : MinkowskiSpace d ↦ q.2 i) = spaceCoordCLM i from
    funext fun q ↦ (spaceCoordCLM_apply i q).symm) ▸ (spaceCoordCLM i).contDiff
private theorem diffAt_coords_and_derivs_1 {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) : DifferentiableAt ℝ (fun q : MinkowskiSpace 1 ↦ q.1) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 1 ↦ q.2 0) p ∧ DifferentiableAt ℝ φ p ∧
      DifferentiableAt ℝ (dt φ) p ∧ DifferentiableAt ℝ (dspace φ 0) p :=
  ⟨diffAt_timeCoord p, diffAt_spaceCoord 0 p, hφ.differentiableAt (by norm_num),
    differentiableAt_dt hφ, differentiableAt_dspace (i := 0) hφ⟩
private theorem divSpacetime_one_comb3 (a₁ a₂ a₃ : ℝ)
    {σt₁ σt₂ σt₃ σx₁ σx₂ σx₃ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (ht₁ : DifferentiableAt ℝ σt₁ p) (ht₂ : DifferentiableAt ℝ σt₂ p)
    (ht₃ : DifferentiableAt ℝ σt₃ p) (hx₁ : DifferentiableAt ℝ σx₁ p)
    (hx₂ : DifferentiableAt ℝ σx₂ p) (hx₃ : DifferentiableAt ℝ σx₃ p) :
    divSpacetime 1 (fun q ↦ a₁ * σt₁ q + a₂ * σt₂ q + a₃ * σt₃ q)
        (fun _ q ↦ a₁ * σx₁ q + a₂ * σx₂ q + a₃ * σx₃ q) p =
      a₁ * divSpacetime 1 σt₁ (fun _ ↦ σx₁) p + a₂ * divSpacetime 1 σt₂ (fun _ ↦ σx₂) p +
        a₃ * divSpacetime 1 σt₃ (fun _ ↦ σx₃) p := by
  simp (discharger := fun_prop (disch := assumption)) only [divSpacetime_one_add,
    divSpacetime_one_const_mul]
/-- Eq. `(16)` / Table 2 (`CL1`): divergence identity for repaired `cl1FluxT` and `cl1FluxX`. -/
theorem cl1_identity {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) : cl1Multiplier φ p * phi4Residual 1 m c φ p =
      divSpacetime 1 (cl1FluxT m c φ) (fun _ ↦ cl1FluxX m c φ) p := by
  have ⟨ht, hx, h0, hdt, hdx⟩ := diffAt_coords_and_derivs_1 hφ
  rw [cl1Multiplier_def, phi4Residual_def, dalembert_one, divSpacetime_one,
    funext (cl1FluxT_def m c φ), funext (cl1FluxX_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only [dt_add, dt_const_mul, dt_mul,
    dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord, dspace_add, dspace_sub, dspace_const_mul,
    dspace_mul, dspace_pow2, dspace_pow4, dspace_timeCoord, dspace_spaceCoord_self]
  rw [dspace_dt_comm hφ]; ring
theorem cl1_conserved {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 1 m c φ p) :
    divSpacetime 1 (cl1FluxT m c φ) (fun _ ↦ cl1FluxX m c φ) p = 0 := by
  rw [← cl1_identity hφ, (isPhi4Sol_iff 1 m c φ p).mp hsol, mul_zero]
/-- Second multiplier $\Lambda^{[2]} = \phi_x$ in Table 2. -/
noncomputable def cl2Multiplier (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  dspace φ 0 p
theorem cl2Multiplier_def (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl2Multiplier φ p = dspace φ 0 p := by rfl
/-- Temporal flux $\Sigma_2^{[t]} = \phi_t \phi_x$ in Table 2. -/
noncomputable def cl2FluxT (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  dt φ p * dspace φ 0 p
theorem cl2FluxT_def (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl2FluxT φ p = dt φ p * dspace φ 0 p := by rfl
/-- Spatial flux $\Sigma_2^{[x]}$ in Table 2. -/
noncomputable def cl2FluxX (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  (1 / 4) * c * φ p ^ 4 + (1 / 2) * m ^ 2 * φ p ^ 2 - (1 / 2) * dt φ p ^ 2 -
    (1 / 2) * dspace φ 0 p ^ 2
theorem cl2FluxX_def (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl2FluxX m c φ p = (1 / 4) * c * φ p ^ 4 + (1 / 2) * m ^ 2 * φ p ^ 2 -
      (1 / 2) * dt φ p ^ 2 - (1 / 2) * dspace φ 0 p ^ 2 := by rfl
/-- Eq. `(16)` / Table 2 (`CL2`): exact divergence identity for `cl2Multiplier`. -/
theorem cl2_identity {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) : cl2Multiplier φ p * phi4Residual 1 m c φ p =
      divSpacetime 1 (cl2FluxT φ) (fun _ ↦ cl2FluxX m c φ) p := by
  have ⟨_, _, h0, hdt, hdx⟩ := diffAt_coords_and_derivs_1 hφ
  rw [cl2Multiplier_def, phi4Residual_def, dalembert_one, divSpacetime_one,
    funext (cl2FluxT_def φ), funext (cl2FluxX_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only [dt_mul, dspace_add, dspace_sub,
    dspace_const_mul, dspace_pow2, dspace_pow4]; rw [dspace_dt_comm hφ]; ring
theorem cl2_conserved {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 1 m c φ p) :
    divSpacetime 1 (cl2FluxT φ) (fun _ ↦ cl2FluxX m c φ) p = 0 := by
  rw [← cl2_identity hφ, (isPhi4Sol_iff 1 m c φ p).mp hsol, mul_zero]
/-- Third multiplier $\Lambda^{[3]} = \phi_t$ in Table 2. -/
noncomputable def cl3Multiplier (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ := dt φ p
theorem cl3Multiplier_def (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl3Multiplier φ p = dt φ p := by rfl
/-- Temporal flux $\Sigma_3^{[t]}$ in Table 2. -/
noncomputable def cl3FluxT (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  (1 / 2) * dspace φ 0 p ^ 2 + (1 / 4) * c * φ p ^ 4 + (1 / 2) * m ^ 2 * φ p ^ 2 +
    (1 / 2) * dt φ p ^ 2
theorem cl3FluxT_def (m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl3FluxT m c φ p = (1 / 2) * dspace φ 0 p ^ 2 + (1 / 4) * c * φ p ^ 4 +
      (1 / 2) * m ^ 2 * φ p ^ 2 + (1 / 2) * dt φ p ^ 2 := by rfl
/-- Spatial flux $\Sigma_3^{[x]} = -\phi_t \phi_x$ in Table 2. -/
noncomputable def cl3FluxX (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) : ℝ :=
  -dt φ p * dspace φ 0 p
theorem cl3FluxX_def (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    cl3FluxX φ p = -dt φ p * dspace φ 0 p := by rfl
/-- Eq. `(16)` / Table 2 (`CL3`): exact divergence identity for `cl3Multiplier`. -/
theorem cl3_identity {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) : cl3Multiplier φ p * phi4Residual 1 m c φ p =
      divSpacetime 1 (cl3FluxT m c φ) (fun _ ↦ cl3FluxX φ) p := by
  have ⟨_, _, h0, hdt, hdx⟩ := diffAt_coords_and_derivs_1 hφ
  rw [cl3Multiplier_def, phi4Residual_def, dalembert_one, divSpacetime_one,
    funext (cl3FluxT_def m c φ), funext (cl3FluxX_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only [dt_add, dt_const_mul, dt_pow2,
    dt_pow4, dspace_mul, dspace_neg]; rw [dspace_dt_comm hφ]; ring
theorem cl3_conserved {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ} {p : MinkowskiSpace 1}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 1 m c φ p) :
    divSpacetime 1 (cl3FluxT m c φ) (fun _ ↦ cl3FluxX φ) p = 0 := by
  rw [← cl3_identity hφ, (isPhi4Sol_iff 1 m c φ p).mp hsol, mul_zero]
/-- General 3-parameter $(1+1)$-dimensional multiplier of Eq. `(18)`. -/
noncomputable def clFamily1DMultiplier (κ₁ κ₂ κ₃ : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ := (κ₁ * p.2 0 + κ₃) * dt φ p + (κ₁ * p.1 + κ₂) * dspace φ 0 p
theorem clFamily1DMultiplier_def (κ₁ κ₂ κ₃ : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    clFamily1DMultiplier κ₁ κ₂ κ₃ φ p = (κ₁ * p.2 0 + κ₃) * dt φ p +
      (κ₁ * p.1 + κ₂) * dspace φ 0 p := by rfl
theorem clFamily1DMultiplier_eq_comb (κ₁ κ₂ κ₃ : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : clFamily1DMultiplier κ₁ κ₂ κ₃ φ p =
      κ₁ * cl1Multiplier φ p + κ₂ * cl2Multiplier φ p + κ₃ * cl3Multiplier φ p := by
  rw [clFamily1DMultiplier_def, cl1Multiplier_def, cl2Multiplier_def, cl3Multiplier_def]; ring
/-- General 3-parameter temporal flux for Eq. `(18)`. -/
noncomputable def clFamily1DFluxT (κ₁ κ₂ κ₃ m c : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ := κ₁ * cl1FluxT m c φ p + κ₂ * cl2FluxT φ p + κ₃ * cl3FluxT m c φ p
theorem clFamily1DFluxT_def (κ₁ κ₂ κ₃ m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    clFamily1DFluxT κ₁ κ₂ κ₃ m c φ p =
      κ₁ * cl1FluxT m c φ p + κ₂ * cl2FluxT φ p + κ₃ * cl3FluxT m c φ p := by rfl
/-- General 3-parameter spatial flux for Eq. `(18)`. -/
noncomputable def clFamily1DFluxX (κ₁ κ₂ κ₃ m c : ℝ) (φ : MinkowskiSpace 1 → ℝ)
    (p : MinkowskiSpace 1) : ℝ := κ₁ * cl1FluxX m c φ p + κ₂ * cl2FluxX m c φ p + κ₃ * cl3FluxX φ p
theorem clFamily1DFluxX_def (κ₁ κ₂ κ₃ m c : ℝ) (φ : MinkowskiSpace 1 → ℝ) (p : MinkowskiSpace 1) :
    clFamily1DFluxX κ₁ κ₂ κ₃ m c φ p =
      κ₁ * cl1FluxX m c φ p + κ₂ * cl2FluxX m c φ p + κ₃ * cl3FluxX φ p := by rfl
/-- Eq. `(18)` + Eq. `(16)`: 3-parameter divergence identity via `divSpacetime_one`. -/
theorem clFamily1D_identity (κ₁ κ₂ κ₃ : ℝ) {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ}
    {p : MinkowskiSpace 1} (hφ : ContDiffAt ℝ 2 φ p) : clFamily1DMultiplier κ₁ κ₂ κ₃ φ p *
      phi4Residual 1 m c φ p = divSpacetime 1 (clFamily1DFluxT κ₁ κ₂ κ₃ m c φ)
        (fun _ ↦ clFamily1DFluxX κ₁ κ₂ κ₃ m c φ) p := by
  have ⟨ht, hx, h0, hdt, hdx⟩ := diffAt_coords_and_derivs_1 hφ
  rw [funext (clFamily1DFluxT_def κ₁ κ₂ κ₃ m c φ), show (fun _ : Fin 1 ↦ clFamily1DFluxX κ₁ κ₂
      κ₃ m c φ) = _ from funext fun _ ↦ funext (clFamily1DFluxX_def κ₁ κ₂ κ₃ m c φ),
    divSpacetime_one_comb3 κ₁ κ₂ κ₃]
  · rw [← cl1_identity hφ, ← cl2_identity hφ, ← cl3_identity hφ, clFamily1DMultiplier_eq_comb]
    ring
  all_goals
    first
    | rw [funext (cl1FluxT_def m c φ)] | rw [funext (cl2FluxT_def φ)]
    | rw [funext (cl3FluxT_def m c φ)] | rw [funext (cl1FluxX_def m c φ)]
    | rw [funext (cl2FluxX_def m c φ)] | rw [funext (cl3FluxX_def φ)]
    fun_prop (disch := assumption)
theorem clFamily1D_conserved (κ₁ κ₂ κ₃ : ℝ) {m c : ℝ} {φ : MinkowskiSpace 1 → ℝ}
    {p : MinkowskiSpace 1} (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 1 m c φ p) :
    divSpacetime 1 (clFamily1DFluxT κ₁ κ₂ κ₃ m c φ) (fun _ ↦ clFamily1DFluxX κ₁ κ₂ κ₃ m c φ) p =
      0 := by rw [← clFamily1D_identity κ₁ κ₂ κ₃ hφ, (isPhi4Sol_iff 1 m c φ p).mp hsol, mul_zero]
/-- Linear independence of the three $(1+1)$-dimensional multipliers `CL1`, `CL2`, `CL3`. -/
theorem clFamily1D_linearIndependent (κ₁ κ₂ κ₃ : ℝ) (h : ∀ φ p, clFamily1DMultiplier κ₁ κ₂ κ₃ φ p =
    0) : κ₁ = 0 ∧ κ₂ = 0 ∧ κ₃ = 0 := by
  have h1 := h (fun q : MinkowskiSpace 1 ↦ q.1) 0; have h2 := h (fun q : MinkowskiSpace 1 ↦ q.2 0) 0
  have h3 := h (fun q : MinkowskiSpace 1 ↦ q.1) (0, EuclideanSpace.single 0 1)
  simp only [clFamily1DMultiplier_def, dt_timeCoord, dspace_timeCoord, dt_spaceCoord,
    dspace_spaceCoord_self, Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, PiLp.single_apply,
    ite_true] at h1 h2 h3; exact ⟨by linarith, by linarith, by linarith⟩
/-- Bridge connecting `clFamily1D_identity` on `MinkowskiSpace 1` to `phi4Residual1DR`. -/
theorem clFamily1D_identity_1DR (κ₁ κ₂ κ₃ : ℝ) {m c : ℝ} {φ : ℝ × ℝ → ℝ} {p : ℝ × ℝ}
    (hφ : ContDiffAt ℝ 2 φ p) : clFamily1DMultiplier κ₁ κ₂ κ₃ (fun q ↦ φ (minkowski1Equiv.symm q))
      (minkowski1Equiv p) * phi4Residual1DR m c φ p = divSpacetime 1 (clFamily1DFluxT κ₁ κ₂ κ₃ m c
      (fun q ↦ φ (minkowski1Equiv.symm q))) (fun _ ↦ clFamily1DFluxX κ₁ κ₂ κ₃ m c
        (fun q ↦ φ (minkowski1Equiv.symm q))) (minkowski1Equiv p) := by
  rw [← phi4Residual_one_comp_minkowski1Equiv hφ]
  exact clFamily1D_identity κ₁ κ₂ κ₃ ((by rwa [minkowski1Equiv.symm_apply_apply] : ContDiffAt ℝ 2
    φ (minkowski1Equiv.symm (minkowski1Equiv p))).comp (minkowski1Equiv p)
    minkowski1Equiv.symm.contDiff.contDiffAt)

/-! ### Appendix C: Total Derivatives and Euler–Lagrange Operator -/

/-- First-order jet space `(x, t, u, ut, ux)` for `(1+1)`-dimensional scalar fields. -/
abbrev Jet1_1D : Type := ℝ × ℝ × ℝ × ℝ × ℝ
/-- Second-order jet space `(x, t, u, ut, ux, utt, uxt, uxx)` for `(1+1)`D scalar fields. -/
abbrev Jet2_1D : Type := ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ × ℝ
/-- Third-order jet space `(j2, (uttt, uttx, utxx, uxxx))`. -/
abbrev Jet3_1D : Type := Jet2_1D × (ℝ × ℝ × ℝ × ℝ)
/-- Fourth-order jet space `(j3, (utttt, utttx, uttxx, utxxx, uxxxx))`. -/
abbrev Jet4_1D : Type := Jet3_1D × (ℝ × ℝ × ℝ × ℝ × ℝ)
/-- Projection from `Jet2_1D` to `Jet1_1D`: `(x, t, u, ut, ux)`. -/
def jet1OfJet2 (j2 : Jet2_1D) : Jet1_1D := (j2.1, j2.2.1, j2.2.2.1, j2.2.2.2.1, j2.2.2.2.2.1)
theorem jet1OfJet2_def (j2 : Jet2_1D) :
    jet1OfJet2 j2 = (j2.1, j2.2.1, j2.2.2.1, j2.2.2.2.1, j2.2.2.2.2.1) := by rfl
/-- Unit `x`-direction in `Jet1_1D`. -/ abbrev jet1X : Jet1_1D := (1, 0, 0, 0, 0)
/-- Unit `t`-direction in `Jet1_1D`. -/ abbrev jet1T : Jet1_1D := (0, 1, 0, 0, 0)
/-- Unit `u`-direction in `Jet1_1D`. -/ abbrev jet1U : Jet1_1D := (0, 0, 1, 0, 0)
/-- Unit `u_t`-direction in `Jet1_1D`. -/ abbrev jet1Ut : Jet1_1D := (0, 0, 0, 1, 0)
/-- Unit `u_x`-direction in `Jet1_1D`. -/ abbrev jet1Ux : Jet1_1D := (0, 0, 0, 0, 1)
/-- Unit `u`-direction in `Jet2_1D`. -/ abbrev jet2U : Jet2_1D := (0, 0, 1, 0, 0, 0, 0, 0)
/-- Unit `u_t`-direction in `Jet2_1D`. -/ abbrev jet2Ut : Jet2_1D := (0, 0, 0, 1, 0, 0, 0, 0)
/-- Unit `u_x`-direction in `Jet2_1D`. -/ abbrev jet2Ux : Jet2_1D := (0, 0, 0, 0, 1, 0, 0, 0)
/-- Unit `u_{tt}`-direction in `Jet2_1D`. -/ abbrev jet2Utt : Jet2_1D := (0, 0, 0, 0, 0, 1, 0, 0)
/-- Unit `u_{xt}`-direction in `Jet2_1D`. -/ abbrev jet2Uxt : Jet2_1D := (0, 0, 0, 0, 0, 0, 1, 0)
/-- Unit `u_{xx}`-direction in `Jet2_1D`. -/ abbrev jet2Uxx : Jet2_1D := (0, 0, 0, 0, 0, 0, 0, 1)
private abbrev dtVec1 (j : Jet2_1D) : Jet1_1D := (0, 1, j.2.2.2.1, j.2.2.2.2.2.1, j.2.2.2.2.2.2.1)
private abbrev dxVec1 (j : Jet2_1D) : Jet1_1D :=
  (1, 0, j.2.2.2.2.1, j.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2)
private abbrev dtVec2 (j : Jet3_1D) : Jet2_1D :=
  (0, 1, j.1.2.2.2.1, j.1.2.2.2.2.2.1, j.1.2.2.2.2.2.2.1, j.2.1, j.2.2.1, j.2.2.2.1)
private abbrev dxVec2 (j : Jet3_1D) : Jet2_1D :=
  (1, 0, j.1.2.2.2.2.1, j.1.2.2.2.2.2.2.1, j.1.2.2.2.2.2.2.2, j.2.2.1, j.2.2.2.1, j.2.2.2.2)
private abbrev dtVec3 (j : Jet4_1D) : Jet3_1D :=
  (dtVec2 j.1, (j.2.1, j.2.2.1, j.2.2.2.1, j.2.2.2.2.1))
private abbrev dxVec3 (j : Jet4_1D) : Jet3_1D :=
  (dxVec2 j.1, (j.2.2.1, j.2.2.2.1, j.2.2.2.2.1, j.2.2.2.2.2))
/-- Total time derivative $D_t F$ on `Jet1_1D`. -/
noncomputable def totalDtJet1 (F : Jet1_1D → ℝ) (j2 : Jet2_1D) : ℝ :=
  partialDir F (dtVec1 j2) (jet1OfJet2 j2)
theorem totalDtJet1_def (F : Jet1_1D → ℝ) (j2 : Jet2_1D) : totalDtJet1 F j2 =
    partialDir F (0, 1, j2.2.2.2.1, j2.2.2.2.2.2.1, j2.2.2.2.2.2.2.1) (jet1OfJet2 j2) := by rfl
/-- Total spatial derivative $D_x F$ on `Jet1_1D`. -/
noncomputable def totalDxJet1 (F : Jet1_1D → ℝ) (j2 : Jet2_1D) : ℝ :=
  partialDir F (dxVec1 j2) (jet1OfJet2 j2)
theorem totalDxJet1_def (F : Jet1_1D → ℝ) (j2 : Jet2_1D) : totalDxJet1 F j2 = partialDir F
    (1, 0, j2.2.2.2.2.1, j2.2.2.2.2.2.2.1, j2.2.2.2.2.2.2.2) (jet1OfJet2 j2) := by rfl
/-- Total time derivative $D_t G$ on `Jet2_1D`. -/
noncomputable def totalDtJet2 (G : Jet2_1D → ℝ) (j3 : Jet3_1D) : ℝ := partialDir G (dtVec2 j3) j3.1
theorem totalDtJet2_def (G : Jet2_1D → ℝ) (j3 : Jet3_1D) : totalDtJet2 G j3 = partialDir G (0, 1,
    j3.1.2.2.2.1, j3.1.2.2.2.2.2.1, j3.1.2.2.2.2.2.2.1, j3.2.1, j3.2.2.1, j3.2.2.2.1) j3.1 := by rfl
/-- Total spatial derivative $D_x G$ on `Jet2_1D`. -/
noncomputable def totalDxJet2 (G : Jet2_1D → ℝ) (j3 : Jet3_1D) : ℝ := partialDir G (dxVec2 j3) j3.1
theorem totalDxJet2_def (G : Jet2_1D → ℝ) (j3 : Jet3_1D) : totalDxJet2 G j3 = partialDir G (1, 0,
    j3.1.2.2.2.2.1, j3.1.2.2.2.2.2.2.1, j3.1.2.2.2.2.2.2.2, j3.2.2.1, j3.2.2.2.1, j3.2.2.2.2)
    j3.1 := by rfl
/-- Second total time derivative $D_t^2 G$ on `Jet4_1D`. -/
noncomputable def totalDtDtJet2 (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : ℝ :=
  partialDir (totalDtJet2 G) (dtVec3 j4) j4.1
theorem totalDtDtJet2_def (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : totalDtDtJet2 G j4 = partialDir
    (totalDtJet2 G) ((0, 1, j4.1.1.2.2.2.1, j4.1.1.2.2.2.2.2.1, j4.1.1.2.2.2.2.2.2.1, j4.1.2.1,
    j4.1.2.2.1, j4.1.2.2.2.1), (j4.2.1, j4.2.2.1, j4.2.2.2.1, j4.2.2.2.2.1)) j4.1 := by rfl
/-- Mixed second total derivative $D_t D_x G$ on `Jet4_1D`. -/
noncomputable def totalDtDxJet2 (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : ℝ :=
  partialDir (totalDxJet2 G) (dtVec3 j4) j4.1
theorem totalDtDxJet2_def (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : totalDtDxJet2 G j4 = partialDir
    (totalDxJet2 G) ((0, 1, j4.1.1.2.2.2.1, j4.1.1.2.2.2.2.2.1, j4.1.1.2.2.2.2.2.2.1, j4.1.2.1,
    j4.1.2.2.1, j4.1.2.2.2.1), (j4.2.1, j4.2.2.1, j4.2.2.2.1, j4.2.2.2.2.1)) j4.1 := by rfl
/-- Second total spatial derivative $D_x^2 G$ on `Jet4_1D`. -/
noncomputable def totalDxDxJet2 (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : ℝ :=
  partialDir (totalDxJet2 G) (dxVec3 j4) j4.1
theorem totalDxDxJet2_def (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : totalDxDxJet2 G j4 = partialDir
    (totalDxJet2 G) ((1, 0, j4.1.1.2.2.2.2.1, j4.1.1.2.2.2.2.2.2.1, j4.1.1.2.2.2.2.2.2.2,
    j4.1.2.2.1, j4.1.2.2.2.1, j4.1.2.2.2.2), (j4.2.2.1, j4.2.2.2.1, j4.2.2.2.2.1, j4.2.2.2.2.2))
    j4.1 := by rfl
/-- Verbatim printed 2nd-order Euler–Lagrange operator from Eq. `(C.1)`, omitting `(-1)^r`. -/
noncomputable def eulerLagrange1DPrinted (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : ℝ := partialDir G
  jet2U j4.1.1 + totalDtJet2 (fun q ↦ partialDir G jet2Ut q) j4.1 + totalDxJet2 (fun q ↦
  partialDir G jet2Ux q) j4.1 + totalDtDtJet2 (fun q ↦ partialDir G jet2Utt q) j4 +
  totalDtDxJet2 (fun q ↦ partialDir G jet2Uxt q) j4 + totalDxDxJet2 (fun q ↦ partialDir G jet2Uxx
  q) j4
theorem eulerLagrange1DPrinted_def (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : eulerLagrange1DPrinted G j4 =
    partialDir G jet2U j4.1.1 + totalDtJet2 (fun q ↦ partialDir G jet2Ut q) j4.1 + totalDxJet2
    (fun q ↦ partialDir G jet2Ux q) j4.1 + totalDtDtJet2 (fun q ↦ partialDir G jet2Utt q) j4 +
    totalDtDxJet2 (fun q ↦ partialDir G jet2Uxt q) j4 + totalDxDxJet2 (fun q ↦ partialDir G
    jet2Uxx q) j4 := by rfl
/-- Repaired second-order Euler–Lagrange operator with alternating signs `(-1)^r`. -/
noncomputable def eulerLagrange1D (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : ℝ := partialDir G jet2U
  j4.1.1 - totalDtJet2 (fun q ↦ partialDir G jet2Ut q) j4.1 - totalDxJet2 (fun q ↦ partialDir G
  jet2Ux q) j4.1 + totalDtDtJet2 (fun q ↦ partialDir G jet2Utt q) j4 + totalDtDxJet2 (fun q ↦
  partialDir G jet2Uxt q) j4 + totalDxDxJet2 (fun q ↦ partialDir G jet2Uxx q) j4
theorem eulerLagrange1D_def (G : Jet2_1D → ℝ) (j4 : Jet4_1D) : eulerLagrange1D G j4 = partialDir G
    jet2U j4.1.1 - totalDtJet2 (fun q ↦ partialDir G jet2Ut q) j4.1 - totalDxJet2 (fun q ↦
    partialDir G jet2Ux q) j4.1 + totalDtDtJet2 (fun q ↦ partialDir G jet2Utt q) j4 +
    totalDtDxJet2 (fun q ↦ partialDir G jet2Uxt q) j4 + totalDxDxJet2 (fun q ↦ partialDir G
    jet2Uxx q) j4 := by rfl
private noncomputable def mkCLM {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (f : E → F) (ha : ∀ x y, f (x + y) = f x + f y)
    (hs : ∀ (c : ℝ) x, f (c • x) = c • f x) (hc : Continuous f) : E →L[ℝ] F := ⟨⟨⟨f, ha⟩, hs⟩, hc⟩
private theorem mkCLM_apply {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {ha hs hc} (x : E) :
    mkCLM f ha hs hc x = f x := rfl
private noncomputable def jet1ProjCLM : Jet2_1D →L[ℝ] Jet1_1D := mkCLM jet1OfJet2
  (fun _ _ ↦ by ext <;> rfl) (fun _ _ ↦ by ext <;> rfl) (by rw [funext jet1OfJet2_def]; fun_prop)
private noncomputable def dtLin1CLM : Jet2_1D →L[ℝ] Jet1_1D := mkCLM (fun j ↦ (0, 0, j.2.2.2.1,
  j.2.2.2.2.2.1, j.2.2.2.2.2.2.1)) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
  (by fun_prop)
private noncomputable def dxLin1CLM : Jet2_1D →L[ℝ] Jet1_1D := mkCLM (fun j ↦ (0, 0, j.2.2.2.2.1,
  j.2.2.2.2.2.2.1, j.2.2.2.2.2.2.2)) (fun _ _ ↦ by ext <;> simp) (fun _ _ ↦ by ext <;> simp)
  (by fun_prop)
private theorem partialDir_zero_dir {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → ℝ) (x : E) : partialDir F 0 x = 0 := by rw [partialDir_def, map_zero]
private theorem partialDir_comp_jet1 {F : Jet1_1D → ℝ} {v q : Jet2_1D}
    (hF : DifferentiableAt ℝ F (jet1OfJet2 q)) : partialDir (fun r ↦ F (jet1OfJet2 r)) v q =
      partialDir F (jet1OfJet2 v) (jet1OfJet2 q) := partialDir_comp_clm jet1ProjCLM hF
private theorem dtVec1_eq_lin (r : Jet2_1D) : dtVec1 r = jet1T + dtLin1CLM r := by
  ext <;> simp [dtLin1CLM, mkCLM_apply]
private theorem dxVec1_eq_lin (r : Jet2_1D) : dxVec1 r = jet1X + dxLin1CLM r := by
  ext <;> simp [dxLin1CLM, mkCLM_apply]
private theorem partialDir_contDiffAt {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {v x : E} (m : ℕ) (hF : ContDiffAt ℝ ((m : ℕ) + 1) F x) : ContDiffAt ℝ m
    (partialDir F v) x := (show partialDir F v = fun q ↦ ContinuousLinearMap.apply ℝ ℝ v
  (fderiv ℝ F q) from funext fun _ ↦ partialDir_def _ _ _) ▸ (ContinuousLinearMap.apply ℝ ℝ
  v).contDiff.contDiffAt.comp x (hF.fderiv_right le_rfl)
private theorem partialDir2_eq_sndFDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (v w : E) :
    partialDir (partialDir F v) w x = fderiv ℝ (fderiv ℝ F) x w v := by
  have h1 := ((ContinuousLinearMap.apply ℝ ℝ v).hasFDerivAt.comp x ((hF.fderiv_right (m := 1)
    (by norm_num)).differentiableAt (by norm_num)).hasFDerivAt).fderiv
  rw [show partialDir F v = ContinuousLinearMap.apply ℝ ℝ v ∘ fderiv ℝ F from funext fun q ↦
    partialDir_def F v q, partialDir_def, h1]; rfl
private theorem partialDir_ev_eq {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f g : E → F} {p : E} (h : f =ᶠ[𝓝 p] g) :
    ∀ᶠ x in 𝓝 p, ∀ v, partialDir f v x = partialDir g v x := by
  filter_upwards [h.eventually_nhds] with x hx v
  rw [partialDir_def, Filter.EventuallyEq.fderiv_eq hx, partialDir_def]
private theorem partialDir_totalD1 {c : Jet1_1D} {L : Jet2_1D →L[ℝ] Jet1_1D} {F : Jet1_1D → ℝ}
    {q : Jet2_1D} (hF : ContDiffAt ℝ 2 F (jet1OfJet2 q)) (v : Jet2_1D) : partialDir (fun r ↦
    partialDir F (c + L r) (jet1OfJet2 r)) v q = partialDir (partialDir F (jet1OfJet2 v))
    (c + L q) (jet1OfJet2 q) + partialDir F (L v) (jet1OfJet2 q) := by
  have hclm := (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).hasFDerivAt.comp q jet1ProjCLM.hasFDerivAt).clm_apply
    ((hasFDerivAt_const c q).fun_add L.hasFDerivAt)
  rw [show (fun y ↦ partialDir F (c + L y) (jet1OfJet2 y)) = fun y ↦ (fderiv ℝ F ∘ jet1OfJet2) y
    (c + L y) from funext fun y ↦ partialDir_def _ _ _, partialDir_def, hclm.fderiv]
  simp only [add_apply, zero_add, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    jet1ProjCLM, mkCLM_apply, Function.comp_apply]
  rw [← partialDir2_eq_sndFDeriv hF, partialDir_comm hF, ← partialDir_def]; ring
private theorem totalD1_diffAt {F : Jet1_1D → ℝ} {c : Jet1_1D} {L : Jet2_1D →L[ℝ] Jet1_1D}
    {j2 : Jet2_1D} (hF : ContDiffAt ℝ 2 F (jet1OfJet2 j2)) : DifferentiableAt ℝ (fun q ↦
    partialDir F (c + L q) (jet1OfJet2 q)) j2 := (show (fun q ↦ partialDir F (c + L q)
    (jet1OfJet2 q)) = fun q ↦ fderiv ℝ F (jet1ProjCLM q) (c + L q) from funext fun _ ↦
    partialDir_def _ _ _) ▸ (((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt
    (by norm_num)).comp j2 jet1ProjCLM.differentiableAt).clm_apply
    ((differentiableAt_const c).fun_add L.differentiableAt)
private theorem partialDir_jet1 (F : Jet1_1D → ℝ) (v j1 : Jet1_1D) : partialDir F v j1 =
    v.1 * partialDir F jet1X j1 + v.2.1 * partialDir F jet1T j1 + v.2.2.1 * partialDir F jet1U j1
      + v.2.2.2.1 * partialDir F jet1Ut j1 + v.2.2.2.2 * partialDir F jet1Ux j1 := by
  conv_lhs => rw [show v = v.1 • jet1X + v.2.1 • jet1T + v.2.2.1 • jet1U + v.2.2.2.1 • jet1Ut +
    v.2.2.2.2 • jet1Ux from by ext <;> simp, partialDir_def]
  simp only [map_add, map_smul, smul_eq_mul, ← partialDir_def]
private theorem totalD2_of_ev (d2 : Jet3_1D → Jet2_1D) (d3 : Jet4_1D → Jet3_1D) {H : Jet2_1D → ℝ}
    {d1 : Jet2_1D → ℝ} {j4 : Jet4_1D} (hEv : (fun q3 ↦ partialDir H (d2 q3) q3.1) =ᶠ[𝓝 j4.1] fun
    q3 ↦ d1 q3.1) (hd1d : DifferentiableAt ℝ d1 j4.1.1) : partialDir (fun q3 ↦ partialDir H
    (d2 q3) q3.1) (d3 j4) j4.1 = partialDir d1 (d3 j4).1 j4.1.1 := by
  rw [(partialDir_ev_eq hEv).self_of_nhds (d3 j4)]
  exact partialDir_comp_clm (ContinuousLinearMap.fst ℝ Jet2_1D (ℝ × ℝ × ℝ × ℝ)) hd1d
/-- Counterexample showing printed Eq. `(C.1)` fails on `G = t * ut + u = D_t(t * u)`. -/
theorem eulerLagrange1DPrinted_counterexample :
    let G : Jet2_1D → ℝ := fun j ↦ j.2.1 * j.2.2.2.1 + j.2.2.1
    eulerLagrange1D G 0 = 0 ∧ eulerLagrange1DPrinted G 0 ≠ 0 := by
  intro G
  let tC : Jet2_1D →L[ℝ] ℝ := mkCLM (·.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let uC : Jet2_1D →L[ℝ] ℝ := mkCLM (·.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let utC : Jet2_1D →L[ℝ] ℝ := mkCLM (·.2.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  have hpd (v q) : partialDir G v q = v.2.1 * q.2.2.2.1 + q.2.1 * v.2.2.2.1 + v.2.2.1 := by
    change partialDir (fun j ↦ tC j * utC j + uC j) v q = _
    simp (discharger := fun_prop) only [partialDir_add, partialDir_mul, partialDir_clm]; rfl
  have hz {w : Jet2_1D} (h1 : w.2.2.2.1 = 0) (h2 : w.2.1 = 0) (h3 : w.2.2.1 = 0) :
      (fun q ↦ partialDir G w q) = fun _ ↦ 0 := funext fun q ↦ by rw [hpd, h1, h2, h3]; ring
  have hz1 : totalDtJet2 (fun q ↦ partialDir G jet2Ut q) (0 : Jet4_1D).1 = 1 := by
    rw [show (fun q ↦ partialDir G jet2Ut q) = tC from funext fun q ↦ by
      rw [hpd]; simp only [tC, mkCLM_apply]; ring, totalDtJet2, partialDir_clm]; rfl
  rw [eulerLagrange1D_def, eulerLagrange1DPrinted_def, show partialDir G jet2U (0 : Jet4_1D).1.1 = 1
      by rw [hpd]; ring, hz1, hz rfl rfl rfl, hz (w := jet2Utt) rfl rfl rfl, hz (w := jet2Uxt) rfl
      rfl rfl, hz (w := jet2Uxx) rfl rfl rfl, totalDtDtJet2, totalDtDxJet2, totalDxDxJet2,
    show totalDtJet2 (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by
      rw [totalDtJet2, partialDir_const],
    show totalDxJet2 (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by
      rw [totalDxJet2, partialDir_const]]; simp only [partialDir_const]; norm_num
/-- Fundamental property: `eulerLagrange1D` annihilates every total divergence `D_t A + D_x B`
of $C^3$ first-order jet functions `A, B`. -/
theorem eulerLagrange1D_totalDivJet1 (A B : Jet1_1D → ℝ) {j4 : Jet4_1D}
    (hA : ContDiffAt ℝ 3 A (jet1OfJet2 j4.1.1)) (hB : ContDiffAt ℝ 3 B (jet1OfJet2 j4.1.1)) :
    eulerLagrange1D (fun j2 ↦ totalDtJet1 A j2 + totalDxJet1 B j2) j4 = 0 := by
  let j2 := j4.1.1; let G : Jet2_1D → ℝ := fun q ↦ totalDtJet1 A q + totalDxJet1 B q
  have hAn := jet1ProjCLM.continuous.continuousAt.eventually (hA.eventually (by simp))
  have hBn := jet1ProjCLM.continuous.continuousAt.eventually (hB.eventually (by simp))
  have hAp (v) := partialDir_contDiffAt (v := v) 2 hA
  have hBp (v) := partialDir_contDiffAt (v := v) 2 hB
  have ht1 (F) : totalDtJet1 F = fun r ↦ partialDir F (jet1T + dtLin1CLM r) (jet1OfJet2 r) :=
    funext fun _ ↦ by simp only [totalDtJet1, dtVec1_eq_lin]
  have hx1 (F) : totalDxJet1 F = fun r ↦ partialDir F (jet1X + dxLin1CLM r) (jet1OfJet2 r) :=
    funext fun _ ↦ by simp only [totalDxJet1, dxVec1_eq_lin]
  have hdtD {F} (hF : ContDiffAt ℝ 2 F (jet1OfJet2 j2)) := ht1 F ▸ totalD1_diffAt hF
  have hdxD {F} (hF : ContDiffAt ℝ 2 F (jet1OfJet2 j2)) := hx1 F ▸ totalD1_diffAt hF
  have hB0 (w q) : partialDir A w q + partialDir B 0 q = partialDir A w q := by
    rw [partialDir_zero_dir, add_zero]
  have hA0 (w q) : partialDir A 0 q + partialDir B w q = partialDir B w q := by
    rw [partialDir_zero_dir, zero_add]
  have hG (v : Jet2_1D) : (fun q ↦ partialDir G v q) =ᶠ[𝓝 j2] fun q ↦ totalDtJet1 (partialDir A
      (jet1OfJet2 v)) q + (partialDir A (dtLin1CLM v) (jet1OfJet2 q) + partialDir B (dxLin1CLM v)
      (jet1OfJet2 q)) + totalDxJet1 (partialDir B (jet1OfJet2 v)) q := by
    filter_upwards [hAn, hBn] with q hAq hBq
    have hA2 := hAq.of_le (m := 2) (by norm_num); have hB2 := hBq.of_le (m := 2) (by norm_num)
    rw [partialDir_add (ht1 A ▸ totalD1_diffAt hA2) (hx1 B ▸ totalD1_diffAt hB2), ht1 A, hx1 B,
      partialDir_totalD1 hA2 v, partialDir_totalD1 hB2 v, ← dtVec1_eq_lin, ← dxVec1_eq_lin]
    dsimp only [totalDtJet1, totalDxJet1]; ring
  have hD2 {w : Jet2_1D} (hw : jet1OfJet2 w = 0) {F : Jet1_1D → ℝ} (hF : ContDiffAt ℝ 2 F
      (jet1OfJet2 j2)) (hFw : ∀ q, partialDir A (dtLin1CLM w) q + partialDir B (dxLin1CLM w) q =
      F q) (d2 : Jet3_1D → Jet2_1D) (d3 : Jet4_1D → Jet3_1D) {d1 : Jet2_1D → ℝ}
      (hd1d : DifferentiableAt ℝ d1 j2) (hEq : (fun q3 ↦ partialDir F (jet1OfJet2 (d2 q3))
      (jet1OfJet2 q3.1)) =ᶠ[𝓝 j4.1] fun q3 ↦ d1 q3.1) : partialDir (fun q3 ↦ partialDir (fun q
      ↦ partialDir G w q) (d2 q3) q3.1) (d3 j4) j4.1 = partialDir d1 (d3 j4).1 j2 := by
    refine totalD2_of_ev d2 d3 ?_ hd1d
    have hZ : (fun q ↦ partialDir G w q) =ᶠ[𝓝 j2] fun q ↦ F (jet1OfJet2 q) := by
      filter_upwards [hG w] with q hq
      rw [hq, hw, totalDtJet1, totalDxJet1, show partialDir A 0 = fun _ ↦ 0 from funext fun _ ↦
        partialDir_zero_dir _ _, show partialDir B 0 = fun _ ↦ 0 from funext fun _ ↦
        partialDir_zero_dir _ _, partialDir_const, partialDir_const, hFw]; ring
    filter_upwards [continuousAt_fst.eventually (partialDir_ev_eq hZ), continuousAt_fst.eventually
      (jet1ProjCLM.continuous.continuousAt.eventually (hF.eventually (by simp))), hEq] with q3 hq3
      hFq3 heq; rw [hq3 (d2 q3), partialDir_comp_jet1 (hFq3.differentiableAt (by norm_num)), heq]
  have hstep (v d : Jet2_1D) {F₀ : Jet1_1D → ℝ} (h0 : DifferentiableAt ℝ F₀ (jet1OfJet2 j2))
      (hw : ∀ q, partialDir A (dtLin1CLM v) q + partialDir B (dxLin1CLM v) q = F₀ q) :
      partialDir (fun q ↦ partialDir G v q) d j2 = partialDir (totalDtJet1 (partialDir A
      (jet1OfJet2 v))) d j2 + partialDir F₀ (jet1OfJet2 d) (jet1OfJet2 j2) + partialDir
      (totalDxJet1 (partialDir B (jet1OfJet2 v))) d j2 := by
    have hF0c : DifferentiableAt ℝ (fun q ↦ F₀ (jet1OfJet2 q)) j2 :=
      h0.comp j2 jet1ProjCLM.differentiableAt
    rw [(partialDir_ev_eq (by filter_upwards [hG v] with q hq; rw [hq, hw] : (fun q ↦ partialDir
      G v q) =ᶠ[𝓝 j2] fun q ↦ (totalDtJet1 (partialDir A (jet1OfJet2 v)) q + F₀ (jet1OfJet2 q))
      + totalDxJet1 (partialDir B (jet1OfJet2 v)) q)).self_of_nhds d, partialDir_add ((hdtD
      (hAp _)).fun_add hF0c) (hdxD (hBp _)), partialDir_add (hdtD (hAp _)) hF0c,
      partialDir_comp_jet1 h0]
  have hU : partialDir G jet2U j2 =
      totalDtJet1 (partialDir A jet1U) j2 + totalDxJet1 (partialDir B jet1U) j2 := by
    have h := (hG jet2U).self_of_nhds; dsimp only at h
    rw [show dtLin1CLM jet2U = 0 from rfl, show dxLin1CLM jet2U = 0 from rfl, show jet1OfJet2
      jet2U = jet1U from rfl, partialDir_zero_dir, partialDir_zero_dir] at h; linarith
  have hdt_ut := hstep jet2Ut (dtVec2 j4.1) ((hAp jet1U).differentiableAt (by norm_num)) (hB0 _)
  have hdx_ux := hstep jet2Ux (dxVec2 j4.1) ((hBp jet1U).differentiableAt (by norm_num)) (hA0 _)
  have hdtdx : totalDtDxJet2 (fun q ↦ partialDir G jet2Uxt q) j4 = totalDtJet2 (totalDxJet1
      (partialDir A jet1Ux)) j4.1 + totalDtJet2 (totalDxJet1 (partialDir B jet1Ut)) j4.1 := by
    have h1 := hD2 (w := jet2Uxt) rfl ((hAp jet1Ux).add (hBp jet1Ut)) (fun _ ↦ rfl) dxVec2 dtVec3
      ((hdxD (hAp jet1Ux)).fun_add (hdxD (hBp jet1Ut))) (by
        filter_upwards [continuousAt_fst.eventually hAn, continuousAt_fst.eventually hBn] with q3
          hAq hBq
        exact partialDir_add ((partialDir_contDiffAt (v := jet1Ux) 2 hAq).differentiableAt
          (by norm_num)) ((partialDir_contDiffAt (v := jet1Ut) 2 hBq).differentiableAt
          (by norm_num)))
    change totalDtDxJet2 (fun q ↦ partialDir G jet2Uxt q) j4 = _ at h1
    rwa [partialDir_add (hdxD (hAp jet1Ux)) (hdxD (hBp jet1Ut))] at h1
  have hDDt : totalDtDtJet2 (fun q ↦ partialDir G jet2Utt q) j4 =
      partialDir (totalDtJet1 (partialDir A jet1Ut)) (dtVec3 j4).1 j2 :=
    hD2 (w := jet2Utt) rfl (hAp jet1Ut) (hB0 _) dtVec2 dtVec3 (hdtD (hAp jet1Ut))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hDDx : totalDxDxJet2 (fun q ↦ partialDir G jet2Uxx q) j4 =
      partialDir (totalDxJet1 (partialDir B jet1Ux)) (dxVec3 j4).1 j2 :=
    hD2 (w := jet2Uxx) rfl (hBp jet1Ux) (hA0 _) dxVec2 dxVec3 (hdxD (hBp jet1Ux))
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  have hcomm : totalDtJet2 (totalDxJet1 (partialDir A jet1Ux)) j4.1 = totalDxJet2 (totalDtJet1
      (partialDir A jet1Ux)) j4.1 := by
    rw [totalDtJet2, totalDxJet2, hx1, ht1, partialDir_totalD1 (hAp jet1Ux) (dtVec2 j4.1),
      partialDir_totalD1 (hAp jet1Ux) (dxVec2 j4.1), ← dxVec1_eq_lin, ← dtVec1_eq_lin,
      show dxLin1CLM (dtVec2 j4.1) = dtLin1CLM (dxVec2 j4.1) from rfl]
    change partialDir (partialDir _ (dtVec1 _)) (dxVec1 _) _ + _ =
      partialDir (partialDir _ (dxVec1 _)) (dtVec1 _) _ + _; rw [partialDir_comm (hAp jet1Ux)]
  change eulerLagrange1D G j4 = 0
  rw [eulerLagrange1D_def, totalDtJet2, totalDxJet2, hU, hdt_ut, hdx_ux, hDDt, hdtdx, hDDx, hcomm]
  dsimp only [totalDtJet1, totalDxJet1, totalDtJet2, totalDxJet2, j2]
  rw [show jet1OfJet2 jet2Ut = jet1Ut from rfl, show jet1OfJet2 jet2Ux = jet1Ux from rfl,
    show jet1OfJet2 (dtVec2 j4.1) = dtVec1 j4.1.1 from rfl,
    show jet1OfJet2 (dxVec2 j4.1) = dxVec1 j4.1.1 from rfl]; ring
/-- Appendix C, Eqs. `(C.3)`–`(C.4)`: any multiplier divergence identity `Λ * P = D_i Σ^i`
yields a local conservation law `D_i Σ^i = 0` on solutions `P = 0`. -/
theorem conservationLaw_of_multiplier_identity {d : ℕ} {Λ P : ℝ} {σt : MinkowskiSpace d → ℝ}
    {σx : Fin d → MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hid : Λ * P = divSpacetime d σt σx p) (hsol : P = 0) : divSpacetime d σt σx p = 0 := by
  rw [← hid, hsol, mul_zero]

/-! ### Section 4 (`\label{CL}`, Eqs. `(17.1)`–`(17.16)`, `(18)`): Determining System -/

/-- Second-order $\Phi^4$ PDE residual $u_{tt} - u_{xx} + m^2 u + c u^3$ on `Jet2_1D`. -/
def phi4JetResidual1D (m c : ℝ) (j2 : Jet2_1D) : ℝ :=
  j2.2.2.2.2.2.1 - j2.2.2.2.2.2.2.2 + m ^ 2 * j2.2.2.1 + c * j2.2.2.1 ^ 3
theorem phi4JetResidual1D_def (m c : ℝ) (j2 : Jet2_1D) : phi4JetResidual1D m c j2 =
    j2.2.2.2.2.2.1 - j2.2.2.2.2.2.2.2 + m ^ 2 * j2.2.2.1 + c * j2.2.2.1 ^ 3 := by rfl
private noncomputable abbrev pd2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (Λ : E → ℝ) (v w x : E) : ℝ := partialDir (partialDir Λ v) w x
/-- Determining equation `(17.1)`: $\Lambda_{u_x u_x} - \Lambda_{u_t u_t} = 0$. -/
def detEq17_1 (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : Prop :=
  pd2 Λ jet1Ux jet1Ux j1 - pd2 Λ jet1Ut jet1Ut j1 = 0
@[simp] theorem detEq17_1_iff (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : detEq17_1 Λ j1 ↔
    partialDir (partialDir Λ jet1Ux) jet1Ux j1 -
      partialDir (partialDir Λ jet1Ut) jet1Ut j1 = 0 := Iff.rfl
/-- Determining equation `(17.2)` for $\phi_{xt}$. -/
def detEq17_2 (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1Ux jet1T j1 -
    pd2 Λ jet1Ut jet1X j1 - m ^ 2 * j1.2.2.1 * pd2 Λ jet1Ux jet1Ut j1 -
    c * j1.2.2.1 ^ 3 * pd2 Λ jet1Ux jet1Ut j1 = 0
@[simp] theorem detEq17_2_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : detEq17_2 Λ m c j1 ↔
    partialDir (partialDir Λ jet1Ux) jet1T j1 - partialDir (partialDir Λ jet1Ut) jet1X j1 -
      m ^ 2 * j1.2.2.1 * partialDir (partialDir Λ jet1Ux) jet1Ut j1 -
      c * j1.2.2.1 ^ 3 * partialDir (partialDir Λ jet1Ux) jet1Ut j1 = 0 := Iff.rfl
/-- Determining equation `(17.3)` for $\phi_{xx}$. -/
def detEq17_3 (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1Ut jet1T j1 -
    m ^ 2 * j1.2.2.1 * pd2 Λ jet1Ux jet1Ux j1 - c * j1.2.2.1 ^ 3 * pd2 Λ jet1Ux jet1Ux j1 -
    2 * partialDir Λ jet1U j1 - pd2 Λ jet1Ux jet1X j1 = 0
@[simp] theorem detEq17_3_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : detEq17_3 Λ m c j1 ↔
    partialDir (partialDir Λ jet1Ut) jet1T j1 - m ^ 2 * j1.2.2.1 * partialDir (partialDir Λ
      jet1Ux) jet1Ux j1 - c * j1.2.2.1 ^ 3 * partialDir (partialDir Λ jet1Ux) jet1Ux j1 - 2 *
      partialDir Λ jet1U j1 - partialDir (partialDir Λ jet1Ux) jet1X j1 = 0 := Iff.rfl
/-- Determining equation `(17.4)` for $\phi_{tt}$. -/
def detEq17_4 (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1Ut jet1T j1 -
    m ^ 2 * j1.2.2.1 * pd2 Λ jet1Ut jet1Ut j1 - c * j1.2.2.1 ^ 3 * pd2 Λ jet1Ut jet1Ut j1 +
    2 * partialDir Λ jet1U j1 - pd2 Λ jet1Ux jet1X j1 = 0
@[simp] theorem detEq17_4_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : detEq17_4 Λ m c j1 ↔
    partialDir (partialDir Λ jet1Ut) jet1T j1 - m ^ 2 * j1.2.2.1 * partialDir (partialDir Λ
      jet1Ut) jet1Ut j1 - c * j1.2.2.1 ^ 3 * partialDir (partialDir Λ jet1Ut) jet1Ut j1 + 2 *
      partialDir Λ jet1U j1 - partialDir (partialDir Λ jet1Ux) jet1X j1 = 0 := Iff.rfl
/-- Determining equation `(17.5)`: $\Lambda_{u_t u_t} - \Lambda_{u_x u_x} = 0$. -/
def detEq17_5 (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : Prop :=
  pd2 Λ jet1Ut jet1Ut j1 - pd2 Λ jet1Ux jet1Ux j1 = 0
@[simp] theorem detEq17_5_iff (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : detEq17_5 Λ j1 ↔
    partialDir (partialDir Λ jet1Ut) jet1Ut j1 -
      partialDir (partialDir Λ jet1Ux) jet1Ux j1 = 0 := Iff.rfl
/-- Determining equation `(17.6)` (also `(17.7)`, `(17.9)`): $\Lambda_{u u_t} = 0$. -/
def detEq17_6 (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1Ut jet1U j1 = 0
@[simp] theorem detEq17_6_iff (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) :
    detEq17_6 Λ j1 ↔ partialDir (partialDir Λ jet1Ut) jet1U j1 = 0 := Iff.rfl
/-- Determining equation `(17.8)` (also `(17.10)`, `(17.11)`): $\Lambda_{u u_x} = 0$. -/
def detEq17_8 (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1Ux jet1U j1 = 0
@[simp] theorem detEq17_8_iff (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) :
    detEq17_8 Λ j1 ↔ partialDir (partialDir Λ jet1Ux) jet1U j1 = 0 := Iff.rfl
/-- Determining equation `(17.12)` (also `(17.13)`): $\Lambda_{u u} = 0$. -/
def detEq17_12 (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1U jet1U j1 = 0
@[simp] theorem detEq17_12_iff (Λ : Jet1_1D → ℝ) (j1 : Jet1_1D) :
    detEq17_12 Λ j1 ↔ partialDir (partialDir Λ jet1U) jet1U j1 = 0 := Iff.rfl
/-- Literal printed Eq. `(17.14)` (erroneous sign and uncombined splitting). -/
def detEq17_14Printed (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := 2 * pd2 Λ jet1U jet1T
    j1 - (m ^ 2 - 3 * c * j1.2.2.1 ^ 2) * partialDir Λ jet1Ut j1 -
    m ^ 2 * j1.2.2.1 * pd2 Λ jet1Ut jet1U j1 - c * j1.2.2.1 ^ 3 * pd2 Λ jet1Ut jet1U j1 = 0
@[simp] theorem detEq17_14Printed_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) :
    detEq17_14Printed Λ m c j1 ↔ 2 * partialDir (partialDir Λ jet1U) jet1T j1 - (m ^ 2 - 3 * c *
      j1.2.2.1 ^ 2) * partialDir Λ jet1Ut j1 - m ^ 2 * j1.2.2.1 * partialDir (partialDir Λ
      jet1Ut) jet1U j1 - c * j1.2.2.1 ^ 3 * partialDir (partialDir Λ jet1Ut) jet1U j1 = 0 :=
  Iff.rfl
/-- Literal printed Eq. `(17.15)` (typo `x φ_t`/`φ` and invalid splitting). -/
def detEq17_15Printed (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := 2 * pd2 Λ jet1Ut jet1X
    j1 + (m ^ 2 + 3 * c * j1.2.2.1 ^ 2) * partialDir Λ jet1U j1 +
    (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * pd2 Λ jet1Ux jet1U j1 = 0
@[simp] theorem detEq17_15Printed_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) :
    detEq17_15Printed Λ m c j1 ↔ 2 * partialDir (partialDir Λ jet1Ut) jet1X j1 + (m ^ 2 + 3 * c *
      j1.2.2.1 ^ 2) * partialDir Λ jet1U j1 + (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * partialDir
      (partialDir Λ jet1Ux) jet1U j1 = 0 := Iff.rfl
/-- Literal printed Eq. `(17.16)` (omits `u_t`, `u_x` terms from `(17.14)`–`(17.16)`). -/
def detEq17_16Printed (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := pd2 Λ jet1T jet1T j1 +
    (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * partialDir Λ jet1U j1 -
    (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * pd2 Λ jet1Ut jet1T j1 -
    (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * pd2 Λ jet1Ux jet1X j1 +
    (m ^ 2 + 3 * c * j1.2.2.1 ^ 2) * Λ j1 - pd2 Λ jet1X jet1X j1 = 0
@[simp] theorem detEq17_16Printed_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) :
    detEq17_16Printed Λ m c j1 ↔ partialDir (partialDir Λ jet1T) jet1T j1 + (m ^ 2 * j1.2.2.1 +
      c * j1.2.2.1 ^ 3) * partialDir Λ jet1U j1 - (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) *
      partialDir (partialDir Λ jet1Ut) jet1T j1 - (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) *
      partialDir (partialDir Λ jet1Ux) jet1X j1 + (m ^ 2 + 3 * c * j1.2.2.1 ^ 2) * Λ j1 -
      partialDir (partialDir Λ jet1X) jet1X j1 = 0 := Iff.rfl
/-- Sharp combined lower-order determining equation replacing `(17.14)`–`(17.16)`. -/
def detEq17_16Repaired (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) : Prop := 2 * j1.2.2.2.1 *
    pd2 Λ jet1U jet1T j1 - 2 * j1.2.2.2.2 * pd2 Λ jet1U jet1X j1 + pd2 Λ jet1T jet1T j1 - pd2 Λ
    jet1X jet1X j1 + (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3) * (partialDir Λ jet1U j1 - pd2 Λ
    jet1Ut jet1T j1 - pd2 Λ jet1Ux jet1X j1 - j1.2.2.2.1 * pd2 Λ jet1Ut jet1U j1 - j1.2.2.2.2 *
    pd2 Λ jet1Ux jet1U j1) + (m ^ 2 + 3 * c * j1.2.2.1 ^ 2) * (Λ j1 - j1.2.2.2.1 * partialDir Λ
    jet1Ut j1 - j1.2.2.2.2 * partialDir Λ jet1Ux j1) = 0
@[simp] theorem detEq17_16Repaired_iff (Λ : Jet1_1D → ℝ) (m c : ℝ) (j1 : Jet1_1D) :
    detEq17_16Repaired Λ m c j1 ↔ 2 * j1.2.2.2.1 * partialDir (partialDir Λ jet1U) jet1T j1 - 2 *
      j1.2.2.2.2 * partialDir (partialDir Λ jet1U) jet1X j1 + partialDir (partialDir Λ jet1T)
      jet1T j1 - partialDir (partialDir Λ jet1X) jet1X j1 + (m ^ 2 * j1.2.2.1 + c * j1.2.2.1 ^ 3)
      * (partialDir Λ jet1U j1 - partialDir (partialDir Λ jet1Ut) jet1T j1 - partialDir
        (partialDir Λ jet1Ux) jet1X j1 - j1.2.2.2.1 * partialDir (partialDir Λ jet1Ut) jet1U j1 -
        j1.2.2.2.2 * partialDir (partialDir Λ jet1Ux) jet1U j1) + (m ^ 2 + 3 * c * j1.2.2.1 ^ 2) *
      (Λ j1 - j1.2.2.2.1 * partialDir Λ jet1Ut j1 - j1.2.2.2.2 * partialDir Λ jet1Ux j1) = 0 :=
  Iff.rfl
private theorem partialDir2_comb4 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : E → ℝ} {x : E} (hF : ContDiffAt ℝ 2 F x) (e₀ e₁ e₂ e₃ : E) (c₁ c₂ c₃ : ℝ) :
    pd2 F (e₀ + c₁ • e₁ + c₂ • e₂ + c₃ • e₃) (e₀ + c₁ • e₁ + c₂ • e₂ + c₃ • e₃) x =
      pd2 F e₀ e₀ x + c₁ ^ 2 * pd2 F e₁ e₁ x + c₂ ^ 2 * pd2 F e₂ e₂ x + c₃ ^ 2 * pd2 F e₃ e₃ x +
      2 * c₁ * pd2 F e₁ e₀ x + 2 * c₂ * pd2 F e₂ e₀ x + 2 * c₃ * pd2 F e₃ e₀ x +
      2 * c₁ * c₂ * pd2 F e₂ e₁ x + 2 * c₁ * c₃ * pd2 F e₃ e₁ x +
      2 * c₂ * c₃ * pd2 F e₃ e₂ x := by
  dsimp only [pd2]; rw [partialDir2_eq_sndFDeriv hF]
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, ← partialDir2_eq_sndFDeriv hF]
  rw [partialDir_comm hF (v := e₀) (w := e₁), partialDir_comm hF (v := e₀) (w := e₂),
    partialDir_comm hF (v := e₀) (w := e₃), partialDir_comm hF (v := e₁) (w := e₂),
    partialDir_comm hF (v := e₁) (w := e₃), partialDir_comm hF (v := e₂) (w := e₃)]; ring
private theorem totalD2_jet1 (d2 : Jet3_1D → Jet2_1D) (d3 : Jet4_1D → Jet3_1D) (c : Jet1_1D)
    (L : Jet2_1D →L[ℝ] Jet1_1D) {Λ : Jet1_1D → ℝ} {j4 : Jet4_1D} (hΛ : ContDiffAt ℝ 2 Λ
    (jet1OfJet2 j4.1.1)) (hd2 : ∀ q3, jet1OfJet2 (d2 q3) = c + L q3.1) (hd3 : (d3 j4).1 =
    d2 j4.1) : partialDir (fun q3 ↦ partialDir (fun q ↦ Λ (jet1OfJet2 q)) (d2 q3) q3.1) (d3 j4)
    j4.1 = pd2 Λ (c + L j4.1.1) (c + L j4.1.1) (jet1OfJet2 j4.1.1) +
    partialDir Λ (L (d3 j4).1) (jet1OfJet2 j4.1.1) := by
  have h := totalD2_of_ev d2 d3 (d1 := fun q ↦ partialDir Λ (c + L q) (jet1OfJet2 q)) (by
    filter_upwards [continuousAt_fst.eventually (jet1ProjCLM.continuous.continuousAt.eventually
      (hΛ.eventually (by simp)))] with q3 hq3
    rw [partialDir_comp_jet1 (hq3.differentiableAt (by norm_num)), hd2]) (totalD1_diffAt hΛ)
  rwa [partialDir_totalD1 hΛ (d3 j4).1, show jet1OfJet2 (d3 j4).1 = c + L j4.1.1 by
    rw [hd3, hd2]] at h
/-- Expansion of `eulerLagrange1D (Λ * phi4JetResidual1D m c)` for $C^2$ `Λ : Jet1_1D → ℝ`. -/
theorem eulerLagrange1D_mul_phi4JetResidual1D (Λ : Jet1_1D → ℝ) (hΛ : ContDiff ℝ 2 Λ)
    (m c : ℝ) (j4 : Jet4_1D) :
    let j2 := j4.1.1; let j1 := jet1OfJet2 j2; let u := j1.2.2.1; let ut := j1.2.2.2.1
    let ux := j1.2.2.2.2; let utt := j2.2.2.2.2.2.1; let uxt := j2.2.2.2.2.2.2.1
    let uxx := j2.2.2.2.2.2.2.2; let R0 := m ^ 2 * u + c * u ^ 3; let R1 := m ^ 2 + 3 * c * u ^ 2
    eulerLagrange1D (fun q ↦ Λ (jet1OfJet2 q) * phi4JetResidual1D m c q) j4 = (utt * uxx -
      uxt ^ 2) * (partialDir (partialDir Λ jet1Ut) jet1Ut j1 - partialDir (partialDir Λ jet1Ux)
      jet1Ux j1) + 2 * uxt * (partialDir (partialDir Λ jet1Ux) jet1T j1 - partialDir (partialDir Λ
      jet1Ut) jet1X j1 - R0 * partialDir (partialDir Λ jet1Ux) jet1Ut j1 + ut * partialDir
      (partialDir Λ jet1Ux) jet1U j1 - ux * partialDir (partialDir Λ jet1Ut) jet1U j1) + utt *
      (partialDir (partialDir Λ jet1Ut) jet1T j1 - R0 * partialDir (partialDir Λ jet1Ut) jet1Ut j1
      + 2 * partialDir Λ jet1U j1 - partialDir (partialDir Λ jet1Ux) jet1X j1 + ut * partialDir
      (partialDir Λ jet1Ut) jet1U j1 - ux * partialDir (partialDir Λ jet1Ux) jet1U j1) + uxx *
      (partialDir (partialDir Λ jet1Ut) jet1T j1 - R0 * partialDir (partialDir Λ jet1Ux) jet1Ux j1
      - 2 * partialDir Λ jet1U j1 - partialDir (partialDir Λ jet1Ux) jet1X j1 + ut * partialDir
      (partialDir Λ jet1Ut) jet1U j1 - ux * partialDir (partialDir Λ jet1Ux) jet1U j1) + (2 * ut *
      partialDir (partialDir Λ jet1U) jet1T j1 - 2 * ux * partialDir (partialDir Λ jet1U) jet1X j1
      + partialDir (partialDir Λ jet1T) jet1T j1 - partialDir (partialDir Λ jet1X) jet1X j1 +
      (ut ^ 2 - ux ^ 2) * partialDir (partialDir Λ jet1U) jet1U j1 + R0 * (partialDir Λ jet1U j1
      - partialDir (partialDir Λ jet1Ut) jet1T j1 - partialDir (partialDir Λ jet1Ux) jet1X j1 -
      ut * partialDir (partialDir Λ jet1Ut) jet1U j1 - ux * partialDir (partialDir Λ jet1Ux) jet1U
      j1) + R1 * (Λ j1 - ut * partialDir Λ jet1Ut j1 - ux * partialDir Λ jet1Ux j1)) := by
  let j2 := j4.1.1; let j1 := jet1OfJet2 j2; let P := phi4JetResidual1D m c
  let hΛ2 := hΛ.contDiffAt (x := j1); let hΛd := hΛ.differentiable (by norm_num)
  let uC : Jet2_1D →L[ℝ] ℝ := mkCLM (·.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let L := mkCLM (fun q : Jet2_1D ↦ q.2.2.2.2.2.1 - q.2.2.2.2.2.2.2 + m ^ 2 * q.2.2.1)
    (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring) (by fun_prop)
  have hPd : Differentiable ℝ P := by rw [show P = fun q ↦ L q + c * uC q ^ 3 from rfl]; fun_prop
  have hPpd (v q) : partialDir P v q = v.2.2.2.2.2.1 - v.2.2.2.2.2.2.2 +
      (m ^ 2 + 3 * c * q.2.2.1 ^ 2) * v.2.2.1 := by
    rw [show P = fun q ↦ L q + c * uC q ^ 3 from rfl]
    simp (discharger := fun_prop) only [partialDir_add, partialDir_const_mul, partialDir_pow,
      partialDir_clm]; simp only [L, uC, mkCLM_apply]; ring
  have hGpd (v q) : partialDir (fun r ↦ Λ (jet1OfJet2 r) * P r) v q = partialDir Λ (jet1OfJet2 v)
      (jet1OfJet2 q) * P q + Λ (jet1OfJet2 q) * partialDir P v q := by
    rw [partialDir_mul (φ := fun r ↦ Λ (jet1OfJet2 r))
        ((hΛd (jet1OfJet2 q)).comp q jet1ProjCLM.differentiableAt) (hPd q),
      partialDir_comp_jet1 (hΛd _)]
  have hG0 (v : Jet2_1D) (hv : jet1OfJet2 v = 0) : (fun q ↦ partialDir (fun r ↦ Λ (jet1OfJet2 r)
      * P r) v q) = fun q ↦ (v.2.2.2.2.2.1 - v.2.2.2.2.2.2.2) * Λ (jet1OfJet2 q) := funext fun q ↦
    by rw [hGpd, hPpd, hv, show v.2.2.1 = 0 from congrArg (·.2.2.1) hv, partialDir_zero_dir]; ring
  have hD1 (v : Jet2_1D) (h1 : v.2.2.1 = 0) (h2 : v.2.2.2.2.2.1 = 0) (h3 : v.2.2.2.2.2.2.2 = 0)
      (d : Jet2_1D) : partialDir (fun q ↦ partialDir (fun r ↦ Λ (jet1OfJet2 r) * P r) v q) d j2 =
      pd2 Λ (jet1OfJet2 v) (jet1OfJet2 d) j1 * P j2 + partialDir Λ (jet1OfJet2 v) j1 *
        partialDir P d j2 := by
    have hΛv := (partialDir_contDiffAt (v := jet1OfJet2 v) 1 hΛ2).differentiableAt (by norm_num)
    rw [show (fun q ↦ partialDir (fun r ↦ Λ (jet1OfJet2 r) * P r) v q) = fun q ↦ partialDir Λ
      (jet1OfJet2 v) (jet1OfJet2 q) * P q from funext fun q ↦ by rw [hGpd, hPpd, h1, h2, h3]; ring,
      partialDir_mul (φ := fun q ↦ partialDir Λ (jet1OfJet2 v) (jet1OfJet2 q))
        (hΛv.comp j2 jet1ProjCLM.differentiableAt) (hPd j2), partialDir_comp_jet1 hΛv]
  have hDDt : totalDtDtJet2 (fun q ↦ Λ (jet1OfJet2 q)) j4 = pd2 Λ (dtVec1 j2) (dtVec1 j2) j1 +
      partialDir Λ (dtLin1CLM (dtVec2 j4.1)) j1 := dtVec1_eq_lin j2 ▸
    totalD2_jet1 dtVec2 dtVec3 jet1T dtLin1CLM hΛ2 (fun q3 ↦ dtVec1_eq_lin q3.1) rfl
  have hDDx : totalDxDxJet2 (fun q ↦ Λ (jet1OfJet2 q)) j4 = pd2 Λ (dxVec1 j2) (dxVec1 j2) j1 +
      partialDir Λ (dxLin1CLM (dxVec2 j4.1)) j1 := dxVec1_eq_lin j2 ▸
    totalD2_jet1 dxVec2 dxVec3 jet1X dxLin1CLM hΛ2 (fun q3 ↦ dxVec1_eq_lin q3.1) rfl
  have hdtv : dtVec1 j2 = jet1T + j2.2.2.2.1 • jet1U + j2.2.2.2.2.2.1 • jet1Ut +
      j2.2.2.2.2.2.2.1 • jet1Ux := by ext <;> simp
  have hdxv : dxVec1 j2 = jet1X + j2.2.2.2.2.1 • jet1U + j2.2.2.2.2.2.2.1 • jet1Ut +
      j2.2.2.2.2.2.2.2 • jet1Ux := by ext <;> simp
  have hDxN : totalDxDxJet2 (fun q ↦ -Λ (jet1OfJet2 q)) j4 = -totalDxDxJet2 (fun q ↦ Λ
      (jet1OfJet2 q)) j4 := by rw [totalDxDxJet2, totalDxDxJet2, show totalDxJet2 (fun q ↦ -Λ
    (jet1OfJet2 q)) = fun q ↦ -totalDxJet2 (fun q ↦ Λ (jet1OfJet2 q)) q from funext fun q ↦ by
    rw [totalDxJet2, totalDxJet2, partialDir_neg], partialDir_neg]
  change eulerLagrange1D (fun q ↦ Λ (jet1OfJet2 q) * P q) j4 = _
  rw [eulerLagrange1D_def, totalDtJet2, totalDxJet2, hGpd jet2U j2, hD1 jet2Ut rfl rfl rfl,
    hD1 jet2Ux rfl rfl rfl, hG0 jet2Utt rfl, hG0 jet2Uxt rfl, hG0 jet2Uxx rfl]
  simp only [sub_zero, one_mul, zero_sub, zero_mul, neg_one_mul]
  rw [totalDtDxJet2, show totalDxJet2 (fun _ ↦ (0 : ℝ)) = fun _ ↦ 0 from funext fun _ ↦ by
    rw [totalDxJet2, partialDir_const], partialDir_const, hDxN, hDDt, hDDx, hdtv,
    partialDir2_comb4 hΛ2, hdxv, partialDir2_comb4 hΛ2]
  dsimp only [pd2]
  rw [partialDir_jet1 (partialDir Λ (jet1OfJet2 jet2Ut)), partialDir_jet1 (partialDir Λ
    (jet1OfJet2 jet2Ux)), partialDir_jet1 Λ (dtLin1CLM (dtVec2 j4.1)), partialDir_jet1 Λ
    (dxLin1CLM (dxVec2 j4.1)), hPpd jet2U, hPpd (dtVec2 j4.1), hPpd (dxVec2 j4.1), show
    jet1OfJet2 jet2Ut = jet1Ut from rfl, show jet1OfJet2 jet2Ux = jet1Ux from rfl, show
    jet1OfJet2 jet2U = jet1U from rfl, partialDir_comm hΛ2 (v := jet1Ut) (w := jet1Ux)]
  dsimp only [j1, j2]; simp only [P, phi4JetResidual1D_def, jet1OfJet2_def, dtLin1CLM, dxLin1CLM,
    mkCLM_apply]; ring
/-- Equivalence between `eulerLagrange1D (Λ * P) = 0` and `(17.1)`–`(17.13)` and
`detEq17_16Repaired`. -/
theorem eulerLagrange1D_mul_phi4_iff_detSystem (Λ : Jet1_1D → ℝ) (hΛ : ContDiff ℝ 2 Λ)
    (m c : ℝ) : (∀ j4 : Jet4_1D, eulerLagrange1D (fun q ↦ Λ (jet1OfJet2 q) *
      phi4JetResidual1D m c q) j4 = 0) ↔ ∀ j1 : Jet1_1D, detEq17_1 Λ j1 ∧ detEq17_2 Λ m c j1 ∧
      detEq17_3 Λ m c j1 ∧ detEq17_4 Λ m c j1 ∧ detEq17_5 Λ j1 ∧ detEq17_6 Λ j1 ∧ detEq17_8 Λ j1 ∧
      detEq17_12 Λ j1 ∧ detEq17_16Repaired Λ m c j1 := by
  refine ⟨fun h j1 ↦ ?_, fun hsys j4 ↦ ?_⟩
  · have he (q : Jet1_1D) (a b d : ℝ) := by
      have h0 := h (((q.1, q.2.1, q.2.2.1, q.2.2.2.1, q.2.2.2.2, a, b, d), 0), 0)
      rw [eulerLagrange1D_mul_phi4JetResidual1D Λ hΛ m c] at h0
      simpa only [jet1OfJet2_def, Prod.mk.eta] using h0
    have hU (q : Jet1_1D) : partialDir Λ jet1U q = 0 ∧ detEq17_1 Λ q := by
      have h00 := he q 0 0 0; have h10 := he q 1 0 0
      have h001 := he q 0 0 1; have h11 := he q 1 0 1
      have h1 : pd2 Λ jet1Ut jet1Ut q - pd2 Λ jet1Ux jet1Ux q = 0 := by
        linear_combination h11 + h00 - h10 - h001
      have hu4 : 4 * partialDir Λ jet1U q = 0 := by
        linear_combination h10 - h001 + (m ^ 2 * q.2.2.1 + c * q.2.2.1 ^ 3) * h1
      exact ⟨by linarith, by simp only [detEq17_1_iff]; linarith⟩
    have h68 (v) : partialDir (partialDir Λ v) jet1U j1 = 0 := by
      rw [partialDir_comm hΛ.contDiffAt, show partialDir Λ jet1U = fun _ ↦ 0 from funext fun q ↦
        (hU q).1, partialDir_const]
    have h6 := h68 jet1Ut; have h8 := h68 jet1Ux; have h12 := h68 jet1U; have hu := (hU j1).1
    have h00 := he j1 0 0 0; have h01 := he j1 0 1 0; have h0m := he j1 0 (-1) 0
    have h10 := he j1 1 0 0; have h001 := he j1 0 0 1
    rw [h6, h8, h12, hu] at h00 h01 h0m h10 h001
    simp only [detEq17_2_iff, detEq17_3_iff, detEq17_4_iff, detEq17_5_iff, detEq17_6_iff,
      detEq17_8_iff, detEq17_12_iff, detEq17_16Repaired_iff]
    exact ⟨(hU j1).2, by linear_combination (h01 - h0m) / 4, by rw [hu]; linear_combination h001 -
      h00, by rw [hu]; linear_combination h10 - h00, by linarith, h6, h8, h12,
      by rw [h6, h8, hu]; linear_combination h00⟩
  · have ⟨_, h2, h3, h4, h5, h6, h8, h12, h16⟩ := hsys (jet1OfJet2 j4.1.1)
    simp only [detEq17_2_iff, detEq17_3_iff, detEq17_4_iff, detEq17_5_iff, detEq17_6_iff,
      detEq17_8_iff, detEq17_12_iff, detEq17_16Repaired_iff] at *
    rw [eulerLagrange1D_mul_phi4JetResidual1D Λ hΛ m c j4]; simp only [h6, h8, h12] at *
    let j2 := j4.1.1
    linear_combination (j2.2.2.2.2.2.1 * j2.2.2.2.2.2.2.2 - j2.2.2.2.2.2.2.1 ^ 2) * h5 +
      2 * j2.2.2.2.2.2.2.1 * h2 + j2.2.2.2.2.2.1 * h4 + j2.2.2.2.2.2.2.2 * h3 + h16
/-- First-order multiplier `(18)`: $(\kappa_1 x + \kappa_3) u_t + (\kappa_1 t + \kappa_2) u_x$. -/
def eq18MultiplierJet1 (κ₁ κ₂ κ₃ : ℝ) (j1 : Jet1_1D) : ℝ :=
  (κ₁ * j1.1 + κ₃) * j1.2.2.2.1 + (κ₁ * j1.2.1 + κ₂) * j1.2.2.2.2
theorem eq18MultiplierJet1_def (κ₁ κ₂ κ₃ : ℝ) (j1 : Jet1_1D) : eq18MultiplierJet1 κ₁ κ₂ κ₃ j1 =
    (κ₁ * j1.1 + κ₃) * j1.2.2.2.1 + (κ₁ * j1.2.1 + κ₂) * j1.2.2.2.2 := by rfl
private theorem eq18_partialDirs (κ₁ κ₂ κ₃ : ℝ) (v q : Jet1_1D) : partialDir
    (eq18MultiplierJet1 κ₁ κ₂ κ₃) v q = κ₁ * v.1 * q.2.2.2.1 + (κ₁ * q.1 + κ₃) * v.2.2.2.1 +
    κ₁ * v.2.1 * q.2.2.2.2 + (κ₁ * q.2.1 + κ₂) * v.2.2.2.2 := by
  let xC : Jet1_1D →L[ℝ] ℝ := mkCLM (·.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let tC : Jet1_1D →L[ℝ] ℝ := mkCLM (·.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let utC : Jet1_1D →L[ℝ] ℝ := mkCLM (·.2.2.2.1) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  let uxC : Jet1_1D →L[ℝ] ℝ := mkCLM (·.2.2.2.2) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (by fun_prop)
  rw [show eq18MultiplierJet1 κ₁ κ₂ κ₃ = fun j ↦ (κ₁ * xC j + κ₃) * utC j + (κ₁ * tC j + κ₂) *
    uxC j from rfl]; simp (discharger := fun_prop) only [partialDir_add, partialDir_mul,
    partialDir_const, partialDir_clm]; simp only [xC, tC, utC, uxC, mkCLM_apply]; ring
private theorem eq18_partialDir2 (κ₁ κ₂ κ₃ : ℝ) (v w q : Jet1_1D) : partialDir (partialDir
    (eq18MultiplierJet1 κ₁ κ₂ κ₃) v) w q = κ₁ * (v.1 * w.2.2.2.1 + w.1 * v.2.2.2.1 + v.2.1 *
    w.2.2.2.2 + w.2.1 * v.2.2.2.2) := by
  let L := mkCLM (fun r : Jet1_1D ↦ κ₁ * v.1 * r.2.2.2.1 + κ₁ * v.2.2.2.1 * r.1 + κ₁ * v.2.1 *
    r.2.2.2.2 + κ₁ * v.2.2.2.2 * r.2.1) (fun _ _ ↦ by simp; ring) (fun _ _ ↦ by simp; ring)
    (by fun_prop)
  rw [show partialDir (eq18MultiplierJet1 κ₁ κ₂ κ₃) v = fun r ↦ L r + (κ₃ * v.2.2.2.1 + κ₂ *
    v.2.2.2.2) from funext fun _ ↦ by rw [eq18_partialDirs]; simp only [L, mkCLM_apply]; ring,
    partialDir_add L.differentiableAt (differentiableAt_const _), partialDir_clm, partialDir_const]
  simp only [L, mkCLM_apply]; ring
/-- Counterexample showing printed Eq. `(17.14)` fails on Eq. `(18)`'s multiplier. -/
theorem eq18_det14Printed_counterexample :
    ¬detEq17_14Printed (eq18MultiplierJet1 1 0 0) 1 1 (1, 0, 1, 1, 0) := by
  simp only [detEq17_14Printed_iff, eq18_partialDirs, eq18_partialDir2]; norm_num
/-- Counterexample showing printed Eq. `(17.15)` fails on Eq. `(18)`'s multiplier. -/
theorem eq18_det15Printed_counterexample :
    ¬detEq17_15Printed (eq18MultiplierJet1 1 0 0) 1 1 (1, 0, 1, 1, 0) := by
  simp only [detEq17_15Printed_iff, eq18_partialDirs, eq18_partialDir2]; norm_num
/-- Counterexample showing printed Eq. `(17.16)` fails on Eq. `(18)`'s multiplier. -/
theorem eq18_det16Printed_counterexample :
    ¬detEq17_16Printed (eq18MultiplierJet1 1 0 0) 1 1 (1, 0, 1, 1, 0) := by
  simp only [detEq17_16Printed_iff, eq18MultiplierJet1_def, eq18_partialDirs, eq18_partialDir2]
  norm_num
/-- Eq. `(18)` satisfies the sharp determining system `(17.1)`–`(17.13)` + `detEq17_16Repaired`. -/
theorem eq18_satisfies_detSystem (κ₁ κ₂ κ₃ m c : ℝ) (j1 : Jet1_1D) :
    detEq17_1 (eq18MultiplierJet1 κ₁ κ₂ κ₃) j1 ∧ detEq17_2 (eq18MultiplierJet1 κ₁ κ₂ κ₃) m c j1 ∧
      detEq17_3 (eq18MultiplierJet1 κ₁ κ₂ κ₃) m c j1 ∧ detEq17_4 (eq18MultiplierJet1 κ₁ κ₂ κ₃) m
        c j1 ∧ detEq17_5 (eq18MultiplierJet1 κ₁ κ₂ κ₃) j1 ∧ detEq17_6 (eq18MultiplierJet1 κ₁ κ₂
        κ₃) j1 ∧ detEq17_8 (eq18MultiplierJet1 κ₁ κ₂ κ₃) j1 ∧ detEq17_12 (eq18MultiplierJet1 κ₁ κ₂
        κ₃) j1 ∧ detEq17_16Repaired (eq18MultiplierJet1 κ₁ κ₂ κ₃) m c j1 := by
  simp only [detEq17_1_iff, detEq17_2_iff, detEq17_3_iff, detEq17_4_iff, detEq17_5_iff,
    detEq17_6_iff, detEq17_8_iff, detEq17_12_iff, detEq17_16Repaired_iff, eq18MultiplierJet1_def,
    eq18_partialDirs, eq18_partialDir2]; repeat' first | constructor | ring
/-- Therefore `eulerLagrange1D (Λ * P) = 0` identically for the Eq. `(18)` family. -/
theorem eulerLagrange1D_eq18_zero (κ₁ κ₂ κ₃ m c : ℝ) (j4 : Jet4_1D) :
    eulerLagrange1D (fun q ↦ eq18MultiplierJet1 κ₁ κ₂ κ₃ (jet1OfJet2 q) *
      phi4JetResidual1D m c q) j4 = 0 :=
  (eulerLagrange1D_mul_phi4_iff_detSystem _ (by
    rw [funext (eq18MultiplierJet1_def κ₁ κ₂ κ₃)]; fun_prop) m c).mpr
      (fun j1 ↦ eq18_satisfies_detSystem κ₁ κ₂ κ₃ m c j1) j4

end Papers.arxiv_2305_09338

end
