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
# $(2+1)$-Dimensional Conservation Laws and 6-Parameter Multiplier Family

Formalization of Section 5a (`\label{HDCL}`, $(2+1)$-dimensional case), Equations `(19)`–`(21)`,
Table 3 (`CL4`–`CL9`), and the Section 6 (`L737`) count discrepancy of Khan, Moodley, and
Petruccione (`arXiv:2305.09338v1`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_09338.cl4Multiplier` – `Papers.arxiv_2305_09338.cl9_conserved`:
  multipliers, conserved currents, divergence identities `(20)`, and `IsPhi4Sol 2` conservation
  laws for `CL4`–`CL9` in Table 3.
* `Papers.arxiv_2305_09338.cl5MultiplierPrinted`,
  `Papers.arxiv_2305_09338.cl5FluxYPrinted`, `Papers.arxiv_2305_09338.cl6MultiplierPrinted`,
  `Papers.arxiv_2305_09338.cl5_printed_counterexample`,
  `Papers.arxiv_2305_09338.cl5MultiplierPrinted_counterexample`,
  `Papers.arxiv_2305_09338.cl6_printed_counterexample`: verbatim printed discrepancies in
  Table 3 (`CL5`, `CL6`) paired with concrete counterexamples and sharp repairs matching Eq. `(21)`.
* `Papers.arxiv_2305_09338.clFamily2DMultiplier`,
  `Papers.arxiv_2305_09338.clFamily2D_identity`,
  `Papers.arxiv_2305_09338.clFamily2D_conserved`,
  `Papers.arxiv_2305_09338.clFamily2D_linearIndependent`: 6-parameter `(2+1)`-dimensional
  multiplier family `(21)` and linear independence of its 6 basis multipliers (refuting the
  Section 6 `L737` statement of five laws).

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{19}`,
and `\label{DISCUSSION}` (`L737`).

## Formalization Notes

* Table 3 (`CL5`, `CL6`): printed $\Lambda^{[5]} = t\phi_y - y\phi_t$ and
  $\Lambda^{[6]} = t\phi_x - x\phi_t$ negate the $\phi_t$ term compared to Eq. `(21)` and
  $\Sigma_{5,6}^{[t]}$, and printed $\Sigma_5^{[y]}$ duplicates $-m^2 t x \phi \phi_x$ while
  omitting $-\frac{1}{2} t \phi_t^2$.
* Section 6 (`\label{DISCUSSION}`, `L737`) states five conservation laws from five multipliers in
  `(2+1)`D, whereas Abstract (`L146`), Eq. `(21)`, and Table 3 produce six linearly independent
  laws (`clFamily2D_linearIndependent`).
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Internal Differentiation Helpers on 2D Minkowski Space -/

private theorem diffAt_timeCoord {d : ℕ} (p : MinkowskiSpace d) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace d ↦ q.1) p := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q :=
    funext fun q ↦ (timeCoordCLM_apply q).symm
  rw [h]; exact (timeCoordCLM d).differentiableAt

private theorem diffAt_spaceCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace d ↦ q.2 i) p := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [h]; exact (spaceCoordCLM i).differentiableAt

private theorem dt_const {d : ℕ} (a : ℝ) (p : MinkowskiSpace d) : dt (fun _ ↦ a) p = 0 := by
  rw [dt_apply]; exact partialDir_const a (timeDir d) p

private theorem dspace_const {d : ℕ} (a : ℝ) (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun _ ↦ a) i p = 0 := by
  rw [dspace_apply]; exact partialDir_const a (spaceDir i) p

private theorem dt_timeCoord {d : ℕ} (p : MinkowskiSpace d) :
    dt (fun q : MinkowskiSpace d ↦ q.1) p = 1 := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q :=
    funext fun q ↦ (timeCoordCLM_apply q).symm
  rw [dt_apply, h, partialDir_clm, timeCoordCLM_timeDir]

private theorem dspace_timeCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun q : MinkowskiSpace d ↦ q.1) i p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.1) = fun q ↦ timeCoordCLM d q :=
    funext fun q ↦ (timeCoordCLM_apply q).symm
  rw [dspace_apply, h, partialDir_clm, timeCoordCLM_spaceDir]

private theorem dt_spaceCoord {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dt (fun q : MinkowskiSpace d ↦ q.2 i) p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [dt_apply, h, partialDir_clm, spaceCoordCLM_timeDir]

private theorem dspace_spaceCoord_self {d : ℕ} (i : Fin d) (p : MinkowskiSpace d) :
    dspace (fun q : MinkowskiSpace d ↦ q.2 i) i p = 1 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [dspace_apply, h, partialDir_clm, spaceCoordCLM_spaceDir]
  exact ite_eq_left_iff.mpr (fun hne ↦ False.elim (hne rfl))

private theorem dspace_spaceCoord_ne {d : ℕ} {i j : Fin d} (hij : i ≠ j)
    (p : MinkowskiSpace d) : dspace (fun q : MinkowskiSpace d ↦ q.2 i) j p = 0 := by
  have h : (fun q : MinkowskiSpace d ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [dspace_apply, h, partialDir_clm, spaceCoordCLM_spaceDir]
  exact ite_eq_right_iff.mpr (fun heq ↦ False.elim (hij heq))

private theorem dspace_spaceCoord_01 (p : MinkowskiSpace 2) :
    dspace (fun q : MinkowskiSpace 2 ↦ q.2 0) 1 p = 0 := dspace_spaceCoord_ne (by decide) p

private theorem dspace_spaceCoord_10 (p : MinkowskiSpace 2) :
    dspace (fun q : MinkowskiSpace 2 ↦ q.2 1) 0 p = 0 := dspace_spaceCoord_ne (by decide) p

private theorem dt_add {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q + g q) p = dt f p + dt g p := by
  rw [dt_apply, dt_apply, dt_apply]; exact partialDir_add hf hg

private theorem dt_sub {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q - g q) p = dt f p - dt g p := by
  rw [dt_apply, dt_apply, dt_apply]; exact partialDir_sub hf hg

private theorem dt_neg {d : ℕ} (f : MinkowskiSpace d → ℝ) (p : MinkowskiSpace d) :
    dt (fun q ↦ -f q) p = -dt f p := by
  rw [dt_apply, dt_apply]; exact partialDir_neg f (timeDir d) p

private theorem dt_const_mul {d : ℕ} (a : ℝ) {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dt (fun q ↦ a * f q) p = a * dt f p := by
  rw [dt_apply, dt_apply]; exact partialDir_const_mul a f (timeDir d) p hf

private theorem dt_mul {d : ℕ} {f g : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dt (fun q ↦ f q * g q) p = dt f p * g p + f p * dt g p := by
  rw [dt_apply, dt_apply, dt_apply]; exact partialDir_mul hf hg

private theorem dt_pow2 {d : ℕ} {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dt (fun q ↦ f q ^ 2) p = 2 * f p * dt f p := by
  simp only [dt_apply, partialDir_pow 2 hf]; ring

private theorem dt_pow4 {d : ℕ} {f : MinkowskiSpace d → ℝ} {p : MinkowskiSpace d}
    (hf : DifferentiableAt ℝ f p) : dt (fun q ↦ f q ^ 4) p = 4 * f p ^ 3 * dt f p := by
  simp only [dt_apply, partialDir_pow 4 hf]; ring

private theorem dspace_add {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q + g q) i p = dspace f i p + dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]; exact partialDir_add hf hg

private theorem dspace_sub {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q - g q) i p = dspace f i p - dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]; exact partialDir_sub hf hg

private theorem dspace_neg {d : ℕ} (f : MinkowskiSpace d → ℝ) (i : Fin d)
    (p : MinkowskiSpace d) : dspace (fun q ↦ -f q) i p = -dspace f i p := by
  rw [dspace_apply, dspace_apply]; exact partialDir_neg f (spaceDir i) p

private theorem dspace_const_mul {d : ℕ} (a : ℝ) {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ a * f q) i p = a * dspace f i p := by
  rw [dspace_apply, dspace_apply]; exact partialDir_const_mul a f (spaceDir i) p hf

private theorem dspace_mul {d : ℕ} {f g : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) (hg : DifferentiableAt ℝ g p) :
    dspace (fun q ↦ f q * g q) i p = dspace f i p * g p + f p * dspace g i p := by
  rw [dspace_apply, dspace_apply, dspace_apply]; exact partialDir_mul hf hg

private theorem dspace_pow2 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ f q ^ 2) i p = 2 * f p * dspace f i p := by
  simp only [dspace_apply, partialDir_pow 2 hf]; ring

private theorem dspace_pow3 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ f q ^ 3) i p = 3 * f p ^ 2 * dspace f i p := by
  simp only [dspace_apply, partialDir_pow 3 hf]; ring

private theorem dspace_pow4 {d : ℕ} {f : MinkowskiSpace d → ℝ} {i : Fin d}
    {p : MinkowskiSpace d} (hf : DifferentiableAt ℝ f p) :
    dspace (fun q ↦ f q ^ 4) i p = 4 * f p ^ 3 * dspace f i p := by
  simp only [dspace_apply, partialDir_pow 4 hf]; ring

private theorem dspace_dspace_10 {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) : dspace (dspace φ 1) 0 p = dspace (dspace φ 0) 1 p :=
  dspace_dspace_comm hφ

private theorem diffAt_coords_and_derivs {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace 2 ↦ q.1) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 2 ↦ q.2 0) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 2 ↦ q.2 1) p ∧
      DifferentiableAt ℝ φ p ∧ DifferentiableAt ℝ (dt φ) p ∧
      DifferentiableAt ℝ (dspace φ 0) p ∧ DifferentiableAt ℝ (dspace φ 1) p :=
  ⟨diffAt_timeCoord p, diffAt_spaceCoord (0 : Fin 2) p, diffAt_spaceCoord (1 : Fin 2) p,
    hφ.differentiableAt (by norm_num), differentiableAt_dt hφ,
    differentiableAt_dspace (i := 0) hφ, differentiableAt_dspace (i := 1) hφ⟩

private theorem contDiff_timeCoord : ContDiff ℝ 2 (fun q : MinkowskiSpace 2 ↦ q.1) := by
  have h : (fun q : MinkowskiSpace 2 ↦ q.1) = fun q ↦ timeCoordCLM 2 q :=
    funext fun q ↦ (timeCoordCLM_apply q).symm
  rw [h]; exact (timeCoordCLM 2).contDiff

private theorem contDiff_spaceCoord (i : Fin 2) :
    ContDiff ℝ 2 (fun q : MinkowskiSpace 2 ↦ q.2 i) := by
  have h : (fun q : MinkowskiSpace 2 ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [h]; exact (spaceCoordCLM i).contDiff

/-! ### Conservation Law CL4 (Table 3) -/

/-- Multiplier $\Lambda^{[4]} = y\phi_x - x\phi_y$ in Table 3. -/
noncomputable def cl4Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.2 1 * dspace φ 0 p - p.2 0 * dspace φ 1 p

theorem cl4Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl4Multiplier φ p = p.2 1 * dspace φ 0 p - p.2 0 * dspace φ 1 p := by rfl

/-- Temporal flux $\Sigma_4^{[t]} = y\phi_t\phi_x - x\phi_t\phi_y$ in Table 3. -/
noncomputable def cl4FluxT (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.2 1 * dt φ p * dspace φ 0 p - p.2 0 * dt φ p * dspace φ 1 p

theorem cl4FluxT_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl4FluxT φ p = p.2 1 * dt φ p * dspace φ 0 p - p.2 0 * dt φ p * dspace φ 1 p := by rfl

/-- Spatial $x$-flux $\Sigma_4^{[x]}$ in Table 3. -/
noncomputable def cl4FluxX (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 -
    (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 - (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 1 p -
    (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 1 p +
    p.2 0 * dspace φ 0 p * dspace φ 1 p

theorem cl4FluxX_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl4FluxX m c φ p =
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 -
        (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 -
        (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 - (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 1 p -
        (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 1 p +
        p.2 0 * dspace φ 0 p * dspace φ 1 p := by rfl

/-- Spatial $y$-flux $\Sigma_4^{[y]}$ in Table 3. -/
noncomputable def cl4FluxY (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -p.2 1 * dspace φ 0 p * dspace φ 1 p + (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 0 p +
    (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 0 p +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2

theorem cl4FluxY_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl4FluxY m c φ p =
      -p.2 1 * dspace φ 0 p * dspace φ 1 p +
        (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 0 p +
        (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 0 p +
        (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
        (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 := by rfl

theorem cl4_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl4Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl4FluxT φ) ![cl4FluxX m c φ, cl4FluxY m c φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl4Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl4FluxT_def φ), funext (cl4FluxX_def m c φ), funext (cl4FluxY_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_sub, dt_mul, dt_spaceCoord, dspace_add, dspace_sub, dspace_neg, dspace_const_mul,
      dspace_mul, dspace_pow2, dspace_pow3, dspace_pow4, dspace_spaceCoord_self,
      dspace_spaceCoord_01, dspace_spaceCoord_10]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ]
  ring

theorem cl4_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl4FluxT φ) ![cl4FluxX m c φ, cl4FluxY m c φ] p = 0 := by
  rw [← cl4_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL5 (Table 3: Printed Discrepancy, Counterexamples, and Repair) -/

/-- Printed multiplier $\Lambda_{\text{printed}}^{[5]} = t\phi_y - y\phi_t$ in Table 3, which
negates the $y\phi_t$ term relative to Eq. `(21)` ($t\phi_y + y\phi_t$) and $\Sigma_5^{[t]}$. -/
noncomputable def cl5MultiplierPrinted (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.1 * dspace φ 1 p - p.2 1 * dt φ p

theorem cl5MultiplierPrinted_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5MultiplierPrinted φ p = p.1 * dspace φ 1 p - p.2 1 * dt φ p := by rfl

/-- Repaired multiplier $\Lambda^{[5]} = t\phi_y + y\phi_t$ matching Eq. `(21)`. -/
noncomputable def cl5Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.1 * dspace φ 1 p + p.2 1 * dt φ p

theorem cl5Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5Multiplier φ p = p.1 * dspace φ 1 p + p.2 1 * dt φ p := by rfl

/-- Temporal flux $\Sigma_5^{[t]}$ in Table 3. -/
noncomputable def cl5FluxT (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.1 * dt φ p * dspace φ 1 p + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 + (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 +
    (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2

theorem cl5FluxT_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5FluxT m c φ p = p.1 * dt φ p * dspace φ 1 p + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 + (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 +
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_5^{[x]}$ in Table 3. -/
noncomputable def cl5FluxX (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 1 p + m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 1 p -
    p.1 * dspace φ 0 p * dspace φ 1 p - p.2 1 * dt φ p * dspace φ 0 p

theorem cl5FluxX_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5FluxX m c φ p = c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 1 p +
      m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 1 p - p.1 * dspace φ 0 p * dspace φ 1 p -
      p.2 1 * dt φ p * dspace φ 0 p := by rfl

/-- Verbatim printed spatial $y$-flux $\Sigma_{5,\text{printed}}^{[y]}$ in Table 3, which duplicates
$-m^2 t x \phi \phi_x$ and omits $-\frac{1}{2} t \phi_t^2$. -/
noncomputable def cl5FluxYPrinted (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ)
    (p : MinkowskiSpace 2) : ℝ :=
  -p.2 1 * dt φ p * dspace φ 1 p - c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p -
    m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p - m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p -
    (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2

theorem cl5FluxYPrinted_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5FluxYPrinted m c φ p = -p.2 1 * dt φ p * dspace φ 1 p -
      c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p -
      m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p - (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 := by rfl

/-- Repaired spatial $y$-flux $\Sigma_5^{[y]}$ in Table 3. -/
noncomputable def cl5FluxY (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -p.2 1 * dt φ p * dspace φ 1 p - c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p -
    m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p - (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2

theorem cl5FluxY_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl5FluxY m c φ p = -p.2 1 * dt φ p * dspace φ 1 p -
      c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p -
      (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 -
      (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 := by rfl

theorem cl5_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl5Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl5FluxT m c φ) ![cl5FluxX m c φ, cl5FluxY m c φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl5Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl5FluxT_def m c φ), funext (cl5FluxX_def m c φ), funext (cl5FluxY_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord,
      dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul, dspace_pow2, dspace_pow3,
      dspace_timeCoord, dspace_spaceCoord_self, dspace_spaceCoord_01, dspace_spaceCoord_10]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ]
  ring

theorem cl5_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl5FluxT m c φ) ![cl5FluxX m c φ, cl5FluxY m c φ] p = 0 := by
  rw [← cl5_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the literal printed Table 3 `CL5` entry (`cl5MultiplierPrinted` and
`cl5FluxYPrinted`) fails Eq. `(20)` for every choice of parameters `(m, c)`. -/
theorem cl5_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 2 → ℝ := fun q ↦ q.1 * (q.2 1 + 1)
    let p : MinkowskiSpace 2 := (1, 0)
    ContDiff ℝ 2 φ ∧
      cl5MultiplierPrinted φ p * phi4Residual 2 m c φ p ≠
        divSpacetime 2 (cl5FluxT m c φ) ![cl5FluxX m c φ, cl5FluxYPrinted m c φ] p := by
  intro φ p
  have hφ : ContDiff ℝ 2 φ :=
    contDiff_timeCoord.mul ((contDiff_spaceCoord 1).add contDiff_const)
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ_at
  have hdt_eq : dt φ = fun q ↦ q.2 1 + 1 := funext fun q ↦ by
    change dt (fun r : MinkowskiSpace 2 ↦ r.1 * (r.2 1 + 1)) q = _
    rw [dt_mul (diffAt_timeCoord q) ((diffAt_spaceCoord 1 q).fun_add (differentiableAt_const 1)),
      dt_timeCoord, dt_add (diffAt_spaceCoord 1 q) (differentiableAt_const 1),
      dt_spaceCoord, dt_const]
    ring
  have hdx_eq : dspace φ 0 = fun _ ↦ 0 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 2 ↦ r.1 * (r.2 1 + 1)) 0 q = 0
    rw [dspace_mul (diffAt_timeCoord q)
        ((diffAt_spaceCoord 1 q).fun_add (differentiableAt_const 1)),
      dspace_timeCoord, dspace_add (diffAt_spaceCoord 1 q) (differentiableAt_const 1),
      dspace_spaceCoord_10, dspace_const]
    ring
  have hmult : cl5MultiplierPrinted φ p = cl5Multiplier φ p := by
    rw [cl5MultiplierPrinted_def, cl5Multiplier_def, show p.2 1 = 0 by simp [p]]
    ring
  let Δ : MinkowskiSpace 2 → ℝ := fun q ↦
    -m ^ 2 * q.1 * q.2 0 * φ q * dspace φ 0 q + (1 / 2 : ℝ) * q.1 * dt φ q ^ 2
  have hsplit : cl5FluxYPrinted m c φ = fun q ↦ cl5FluxY m c φ q + Δ q :=
    funext fun q ↦ by rw [cl5FluxYPrinted_def, cl5FluxY_def]; dsimp [Δ]; ring
  have hy₅ : DifferentiableAt ℝ (cl5FluxY m c φ) p := by
    rw [funext (cl5FluxY_def m c φ)]; fun_prop (disch := assumption)
  have hΔ_diff : DifferentiableAt ℝ Δ p := by dsimp [Δ]; fun_prop (disch := assumption)
  have hdy_Δ : dspace Δ 1 p = 1 := by
    have hΔ_simp : Δ = fun q ↦ (1 / 2 : ℝ) * q.1 * (q.2 1 + 1) ^ 2 := funext fun q ↦ by
      dsimp [Δ]; rw [hdt_eq, hdx_eq]; ring
    rw [hΔ_simp]
    have h1 : DifferentiableAt ℝ (fun q : MinkowskiSpace 2 ↦ q.2 1 + 1) p :=
      (diffAt_spaceCoord 1 p).fun_add (differentiableAt_const 1)
    rw [dspace_mul (ht.const_mul (1 / 2 : ℝ)) (h1.fun_pow 2), dspace_const_mul (1 / 2 : ℝ) ht,
      dspace_timeCoord, dspace_pow2 h1, dspace_add hy (differentiableAt_const 1),
      dspace_spaceCoord_self, dspace_const]
    rw [show p.1 = 1 from rfl, show p.2 1 = 0 by simp [p]]
    ring
  rw [hmult, cl5_identity hφ_at, divSpacetime_two, divSpacetime_two,
    hsplit, dspace_add hy₅ hΔ_diff, hdy_Δ]
  linarith

/-- Counterexample showing printed $\Lambda_{\text{printed}}^{[5]} = t\phi_y - y\phi_t$ fails
Eq. `(20)` even when paired with the repaired fluxes `cl5Flux*`, for all `(m, c)`. -/
theorem cl5MultiplierPrinted_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 2 → ℝ := fun q ↦ q.1 + q.1 ^ 2
    let p : MinkowskiSpace 2 := (0, EuclideanSpace.single 1 1)
    ContDiff ℝ 2 φ ∧
      cl5MultiplierPrinted φ p * phi4Residual 2 m c φ p ≠
        divSpacetime 2 (cl5FluxT m c φ) ![cl5FluxX m c φ, cl5FluxY m c φ] p := by
  intro φ p
  have hφ : ContDiff ℝ 2 φ := contDiff_timeCoord.add (contDiff_timeCoord.pow 2)
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have hdt_eq : dt φ = fun q ↦ 1 + 2 * q.1 := funext fun q ↦ by
    change dt (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) q = _
    rw [dt_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dt_timeCoord, dt_pow2 (diffAt_timeCoord q), dt_timeCoord]
    ring
  have hdy_eq : dspace φ 1 = fun _ ↦ 0 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) 1 q = 0
    rw [dspace_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_timeCoord, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]
    ring
  have hdx_eq : dspace φ 0 = fun _ ↦ 0 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) 0 q = 0
    rw [dspace_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_timeCoord, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]
    ring
  have hres : phi4Residual 2 m c φ p = 2 := by
    rw [phi4Residual_def, dalembert_two, hdt_eq, hdx_eq, hdy_eq,
      dt_add (differentiableAt_const 1) ((diffAt_timeCoord p).const_mul 2),
      dt_const, dt_const_mul 2 (diffAt_timeCoord p), dt_timeCoord,
      dspace_const, dspace_const]
    have hφp : φ p = 0 := by simp [φ, p]
    rw [hφp]
    ring
  rw [← cl5_identity hφ_at, cl5MultiplierPrinted_def, cl5Multiplier_def, hdt_eq, hdy_eq, hres]
  rw [show p.1 = 0 from rfl, show p.2 1 = 1 by simp [p]]
  norm_num

/-! ### Conservation Law CL6 (Table 3: Printed Discrepancy, Counterexample, and Repair) -/

/-- Printed multiplier $\Lambda_{\text{printed}}^{[6]} = t\phi_x - x\phi_t$ in Table 3, which
negates the $x\phi_t$ term relative to Eq. `(21)` ($t\phi_x + x\phi_t$) and $\Sigma_6^{[t]}$. -/
noncomputable def cl6MultiplierPrinted (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.1 * dspace φ 0 p - p.2 0 * dt φ p

theorem cl6MultiplierPrinted_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl6MultiplierPrinted φ p = p.1 * dspace φ 0 p - p.2 0 * dt φ p := by rfl

/-- Repaired multiplier $\Lambda^{[6]} = t\phi_x + x\phi_t$ matching Eq. `(21)`. -/
noncomputable def cl6Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  p.1 * dspace φ 0 p + p.2 0 * dt φ p

theorem cl6Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl6Multiplier φ p = p.1 * dspace φ 0 p + p.2 0 * dt φ p := by rfl

/-- Temporal flux $\Sigma_6^{[t]}$ in Table 3. -/
noncomputable def cl6FluxT (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 +
    p.1 * dt φ p * dspace φ 0 p + (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 +
    (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2

theorem cl6FluxT_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl6FluxT m c φ p = (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 + p.1 * dt φ p * dspace φ 0 p +
      (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
      (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_6^{[x]}$ in Table 3. -/
noncomputable def cl6FluxX (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2 + (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 -
    (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 - p.2 0 * dt φ p * dspace φ 0 p

theorem cl6FluxX_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl6FluxX m c φ p = (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2 +
      (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 - (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 -
      p.2 0 * dt φ p * dspace φ 0 p := by rfl

/-- Spatial $y$-flux $\Sigma_6^{[y]} = -t\phi_x\phi_y - x\phi_t\phi_y$ in Table 3. -/
noncomputable def cl6FluxY (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -p.1 * dspace φ 0 p * dspace φ 1 p - p.2 0 * dt φ p * dspace φ 1 p

theorem cl6FluxY_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl6FluxY φ p = -p.1 * dspace φ 0 p * dspace φ 1 p - p.2 0 * dt φ p * dspace φ 1 p := by rfl

theorem cl6_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl6Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl6FluxT m c φ) ![cl6FluxX m c φ, cl6FluxY φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl6Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl6FluxT_def m c φ), funext (cl6FluxX_def m c φ), funext (cl6FluxY_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord,
      dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul, dspace_pow2, dspace_pow4,
      dspace_timeCoord, dspace_spaceCoord_self, dspace_spaceCoord_01]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ]
  ring

theorem cl6_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl6FluxT m c φ) ![cl6FluxX m c φ, cl6FluxY φ] p = 0 := by
  rw [← cl6_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that printed $\Lambda_{\text{printed}}^{[6]} = t\phi_x - x\phi_t$
in Table 3 fails Eq. `(20)` for every choice of parameters `(m, c)`. -/
theorem cl6_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 2 → ℝ := fun q ↦ q.1 + q.1 ^ 2
    let p : MinkowskiSpace 2 := (0, EuclideanSpace.single 0 1)
    ContDiff ℝ 2 φ ∧
      cl6MultiplierPrinted φ p * phi4Residual 2 m c φ p ≠
        divSpacetime 2 (cl6FluxT m c φ) ![cl6FluxX m c φ, cl6FluxY φ] p := by
  intro φ p
  have hφ : ContDiff ℝ 2 φ := contDiff_timeCoord.add (contDiff_timeCoord.pow 2)
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have hdt_eq : dt φ = fun q ↦ 1 + 2 * q.1 := funext fun q ↦ by
    change dt (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) q = _
    rw [dt_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dt_timeCoord, dt_pow2 (diffAt_timeCoord q), dt_timeCoord]
    ring
  have hdx_eq : dspace φ 0 = fun _ ↦ 0 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) 0 q = 0
    rw [dspace_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_timeCoord, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]
    ring
  have hdy_eq : dspace φ 1 = fun _ ↦ 0 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 2 ↦ r.1 + r.1 ^ 2) 1 q = 0
    rw [dspace_add (diffAt_timeCoord q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_timeCoord, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]
    ring
  have hres : phi4Residual 2 m c φ p = 2 := by
    rw [phi4Residual_def, dalembert_two, hdt_eq, hdx_eq, hdy_eq,
      dt_add (differentiableAt_const 1) ((diffAt_timeCoord p).const_mul 2),
      dt_const, dt_const_mul 2 (diffAt_timeCoord p), dt_timeCoord,
      dspace_const, dspace_const]
    have hφp : φ p = 0 := by simp [φ, p]
    rw [hφp]
    ring
  rw [← cl6_identity hφ_at, cl6MultiplierPrinted_def, cl6Multiplier_def, hdt_eq, hdx_eq, hres]
  rw [show p.1 = 0 from rfl, show p.2 0 = 1 by simp [p]]
  norm_num

/-! ### Conservation Laws CL7, CL8, CL9 (Table 3) -/

/-- Multiplier $\Lambda^{[7]} = \phi_x$ in Table 3. -/
noncomputable def cl7Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  dspace φ 0 p

theorem cl7Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl7Multiplier φ p = dspace φ 0 p := by rfl

/-- Temporal flux $\Sigma_7^{[t]} = \phi_t \phi_x$ in Table 3. -/
noncomputable def cl7FluxT (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  dt φ p * dspace φ 0 p

theorem cl7FluxT_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl7FluxT φ p = dt φ p * dspace φ 0 p := by rfl

/-- Spatial $x$-flux $\Sigma_7^{[x]}$ in Table 3. -/
noncomputable def cl7FluxX (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 -
    (1 / 2 : ℝ) * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * dt φ p ^ 2

theorem cl7FluxX_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl7FluxX m c φ p = (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 -
      (1 / 2 : ℝ) * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2 -
      (1 / 2 : ℝ) * dt φ p ^ 2 := by rfl

/-- Spatial $y$-flux $\Sigma_7^{[y]} = -\phi_x \phi_y$ in Table 3. -/
noncomputable def cl7FluxY (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -dspace φ 0 p * dspace φ 1 p

theorem cl7FluxY_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl7FluxY φ p = -dspace φ 0 p * dspace φ 1 p := by rfl

theorem cl7_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl7Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl7FluxT φ) ![cl7FluxX m c φ, cl7FluxY φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl7Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl7FluxT_def φ), funext (cl7FluxX_def m c φ), funext (cl7FluxY_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_mul, dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul,
      dspace_pow2, dspace_pow4]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ]
  ring

theorem cl7_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl7FluxT φ) ![cl7FluxX m c φ, cl7FluxY φ] p = 0 := by
  rw [← cl7_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-- Multiplier $\Lambda^{[8]} = \phi_y$ in Table 3. -/
noncomputable def cl8Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  dspace φ 1 p

theorem cl8Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl8Multiplier φ p = dspace φ 1 p := by rfl

/-- Temporal flux $\Sigma_8^{[t]} = \phi_y \phi_t$ in Table 3. -/
noncomputable def cl8FluxT (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  dspace φ 1 p * dt φ p

theorem cl8FluxT_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl8FluxT φ p = dspace φ 1 p * dt φ p := by rfl

/-- Spatial $x$-flux $\Sigma_8^{[x]}$ in Table 3. -/
noncomputable def cl8FluxX (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  c * p.2 0 * φ p ^ 3 * dspace φ 1 p + m ^ 2 * p.2 0 * φ p * dspace φ 1 p -
    dspace φ 0 p * dspace φ 1 p

theorem cl8FluxX_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl8FluxX m c φ p = c * p.2 0 * φ p ^ 3 * dspace φ 1 p +
      m ^ 2 * p.2 0 * φ p * dspace φ 1 p - dspace φ 0 p * dspace φ 1 p := by rfl

/-- Spatial $y$-flux $\Sigma_8^{[y]}$ in Table 3. -/
noncomputable def cl8FluxY (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -(1 / 2 : ℝ) * dt φ p ^ 2 - c * φ p ^ 3 * p.2 0 * dspace φ 0 p -
    m ^ 2 * p.2 0 * φ p * dspace φ 0 p + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
    (1 / 2 : ℝ) * dspace φ 1 p ^ 2

theorem cl8FluxY_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl8FluxY m c φ p = -(1 / 2 : ℝ) * dt φ p ^ 2 - c * φ p ^ 3 * p.2 0 * dspace φ 0 p -
      m ^ 2 * p.2 0 * φ p * dspace φ 0 p + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
      (1 / 2 : ℝ) * dspace φ 1 p ^ 2 := by rfl

theorem cl8_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl8Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl8FluxT φ) ![cl8FluxX m c φ, cl8FluxY m c φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl8Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl8FluxT_def φ), funext (cl8FluxX_def m c φ), funext (cl8FluxY_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_mul, dspace_add, dspace_sub, dspace_const_mul, dspace_mul,
      dspace_pow2, dspace_pow3, dspace_spaceCoord_self, dspace_spaceCoord_01]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ]
  ring

theorem cl8_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl8FluxT φ) ![cl8FluxX m c φ, cl8FluxY m c φ] p = 0 := by
  rw [← cl8_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-- Multiplier $\Lambda^{[9]} = \phi_t$ in Table 3. -/
noncomputable def cl9Multiplier (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  dt φ p

theorem cl9Multiplier_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl9Multiplier φ p = dt φ p := by rfl

/-- Temporal flux $\Sigma_9^{[t]}$ in Table 3. -/
noncomputable def cl9FluxT (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 +
    (1 / 2 : ℝ) * dspace φ 1 p ^ 2

theorem cl9FluxT_def (m c : ℝ) (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl9FluxT m c φ p = (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
      (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 +
      (1 / 2 : ℝ) * dspace φ 1 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_9^{[x]} = -\phi_t \phi_x$ in Table 3. -/
noncomputable def cl9FluxX (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -dt φ p * dspace φ 0 p

theorem cl9FluxX_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl9FluxX φ p = -dt φ p * dspace φ 0 p := by rfl

/-- Spatial $y$-flux $\Sigma_9^{[y]} = -\phi_t \phi_y$ in Table 3. -/
noncomputable def cl9FluxY (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  -dt φ p * dspace φ 1 p

theorem cl9FluxY_def (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    cl9FluxY φ p = -dt φ p * dspace φ 1 p := by rfl

theorem cl9_identity {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl9Multiplier φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (cl9FluxT m c φ) ![cl9FluxX φ, cl9FluxY φ] p := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  rw [cl9Multiplier_def, phi4Residual_def, dalembert_two, divSpacetime_two,
    funext (cl9FluxT_def m c φ), funext (cl9FluxX_def φ), funext (cl9FluxY_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_pow2, dt_pow4, dspace_neg, dspace_mul]
  simp only [dspace_dt_comm hφ]
  ring

theorem cl9_conserved {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (cl9FluxT m c φ) ![cl9FluxX φ, cl9FluxY φ] p = 0 := by
  rw [← cl9_identity hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-! ### General 6-Parameter Multiplier Family (Equation `(21)`) and Linear Independence -/

/-- General 6-parameter $(2+1)$-dimensional multiplier family from Equation `(21)` (`u_t, u_x, u_y`
denote $\phi_t, \phi_x, \phi_y$). -/
noncomputable def clFamily2DMultiplier (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  (κ₅ * p.2 1 + κ₆ * p.2 0 + κ₉) * dt φ p +
    (κ₄ * p.2 1 + κ₆ * p.1 + κ₇) * dspace φ 0 p -
    (κ₄ * p.2 0 - κ₅ * p.1 - κ₈) * dspace φ 1 p

theorem clFamily2DMultiplier_def (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    clFamily2DMultiplier κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ φ p =
      (κ₅ * p.2 1 + κ₆ * p.2 0 + κ₉) * dt φ p +
        (κ₄ * p.2 1 + κ₆ * p.1 + κ₇) * dspace φ 0 p -
        (κ₄ * p.2 0 - κ₅ * p.1 - κ₈) * dspace φ 1 p := by rfl

theorem clFamily2DMultiplier_eq_linearCombination (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    clFamily2DMultiplier κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ φ p =
      κ₄ * cl4Multiplier φ p + κ₅ * cl5Multiplier φ p + κ₆ * cl6Multiplier φ p +
        κ₇ * cl7Multiplier φ p + κ₈ * cl8Multiplier φ p + κ₉ * cl9Multiplier φ p := by
  rw [clFamily2DMultiplier_def, cl4Multiplier_def, cl5Multiplier_def, cl6Multiplier_def,
    cl7Multiplier_def, cl8Multiplier_def, cl9Multiplier_def]
  ring

/-- Temporal flux for the 6-parameter $(2+1)$-dimensional family Eq. `(21)`. -/
noncomputable def clFamily2DFluxT (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  κ₄ * cl4FluxT φ p + κ₅ * cl5FluxT m c φ p + κ₆ * cl6FluxT m c φ p +
    κ₇ * cl7FluxT φ p + κ₈ * cl8FluxT φ p + κ₉ * cl9FluxT m c φ p

theorem clFamily2DFluxT_def (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    clFamily2DFluxT κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ p =
      κ₄ * cl4FluxT φ p + κ₅ * cl5FluxT m c φ p + κ₆ * cl6FluxT m c φ p +
        κ₇ * cl7FluxT φ p + κ₈ * cl8FluxT φ p + κ₉ * cl9FluxT m c φ p := by rfl

/-- Spatial $x$-flux for the 6-parameter $(2+1)$-dimensional family Eq. `(21)`. -/
noncomputable def clFamily2DFluxX (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  κ₄ * cl4FluxX m c φ p + κ₅ * cl5FluxX m c φ p + κ₆ * cl6FluxX m c φ p +
    κ₇ * cl7FluxX m c φ p + κ₈ * cl8FluxX m c φ p + κ₉ * cl9FluxX φ p

theorem clFamily2DFluxX_def (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    clFamily2DFluxX κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ p =
      κ₄ * cl4FluxX m c φ p + κ₅ * cl5FluxX m c φ p + κ₆ * cl6FluxX m c φ p +
        κ₇ * cl7FluxX m c φ p + κ₈ * cl8FluxX m c φ p + κ₉ * cl9FluxX φ p := by rfl

/-- Spatial $y$-flux for the 6-parameter $(2+1)$-dimensional family Eq. `(21)`. -/
noncomputable def clFamily2DFluxY (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) : ℝ :=
  κ₄ * cl4FluxY m c φ p + κ₅ * cl5FluxY m c φ p + κ₆ * cl6FluxY φ p +
    κ₇ * cl7FluxY φ p + κ₈ * cl8FluxY m c φ p + κ₉ * cl9FluxY φ p

theorem clFamily2DFluxY_def (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c : ℝ)
    (φ : MinkowskiSpace 2 → ℝ) (p : MinkowskiSpace 2) :
    clFamily2DFluxY κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ p =
      κ₄ * cl4FluxY m c φ p + κ₅ * cl5FluxY m c φ p + κ₆ * cl6FluxY φ p +
        κ₇ * cl7FluxY φ p + κ₈ * cl8FluxY m c φ p + κ₉ * cl9FluxY φ p := by rfl

private theorem diffAt_clFluxes2D (m c : ℝ) {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) :
    (DifferentiableAt ℝ (cl4FluxT φ) p ∧ DifferentiableAt ℝ (cl4FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl4FluxY m c φ) p) ∧
    (DifferentiableAt ℝ (cl5FluxT m c φ) p ∧ DifferentiableAt ℝ (cl5FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl5FluxY m c φ) p) ∧
    (DifferentiableAt ℝ (cl6FluxT m c φ) p ∧ DifferentiableAt ℝ (cl6FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl6FluxY φ) p) ∧
    (DifferentiableAt ℝ (cl7FluxT φ) p ∧ DifferentiableAt ℝ (cl7FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl7FluxY φ) p) ∧
    (DifferentiableAt ℝ (cl8FluxT φ) p ∧ DifferentiableAt ℝ (cl8FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl8FluxY m c φ) p) ∧
    (DifferentiableAt ℝ (cl9FluxT m c φ) p ∧ DifferentiableAt ℝ (cl9FluxX φ) p ∧
      DifferentiableAt ℝ (cl9FluxY φ) p) := by
  have ⟨ht, hx, hy, h0, hdt, hdx, hdy⟩ := diffAt_coords_and_derivs hφ
  refine ⟨⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩ <;>
    (first | rw [funext (cl4FluxT_def φ)] | rw [funext (cl4FluxX_def m c φ)] |
      rw [funext (cl4FluxY_def m c φ)] | rw [funext (cl5FluxT_def m c φ)] |
      rw [funext (cl5FluxX_def m c φ)] | rw [funext (cl5FluxY_def m c φ)] |
      rw [funext (cl6FluxT_def m c φ)] | rw [funext (cl6FluxX_def m c φ)] |
      rw [funext (cl6FluxY_def φ)] | rw [funext (cl7FluxT_def φ)] |
      rw [funext (cl7FluxX_def m c φ)] | rw [funext (cl7FluxY_def φ)] |
      rw [funext (cl8FluxT_def φ)] | rw [funext (cl8FluxX_def m c φ)] |
      rw [funext (cl8FluxY_def m c φ)] | rw [funext (cl9FluxT_def m c φ)] |
      rw [funext (cl9FluxX_def φ)] | rw [funext (cl9FluxY_def φ)]) <;>
    fun_prop (disch := assumption)

/-- Exact Eq. `(20)` divergence identity for the repaired 6-parameter family Eq. `(21)`. -/
theorem clFamily2D_identity (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2} (hφ : ContDiffAt ℝ 2 φ p) :
    clFamily2DMultiplier κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ φ p * phi4Residual 2 m c φ p =
      divSpacetime 2 (clFamily2DFluxT κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ)
        ![clFamily2DFluxX κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ,
          clFamily2DFluxY κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ] p := by
  have ⟨⟨ht₄, hx₄, hy₄⟩, ⟨ht₅, hx₅, hy₅⟩, ⟨ht₆, hx₆, hy₆⟩, ⟨ht₇, hx₇, hy₇⟩, ⟨ht₈, hx₈, hy₈⟩,
    ⟨ht₉, hx₉, hy₉⟩⟩ := diffAt_clFluxes2D m c hφ
  rw [clFamily2DMultiplier_eq_linearCombination, divSpacetime_two,
    funext (clFamily2DFluxT_def _ _ _ _ _ _ m c φ),
    funext (clFamily2DFluxX_def _ _ _ _ _ _ m c φ),
    funext (clFamily2DFluxY_def _ _ _ _ _ _ m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dspace_add, dspace_const_mul]
  simp only [add_mul, mul_assoc, cl4_identity hφ, cl5_identity hφ, cl6_identity hφ,
    cl7_identity hφ, cl8_identity hφ, cl9_identity hφ, divSpacetime_two]
  ring

/-- 6-parameter conservation law Eq. `(21)` on solutions of `IsPhi4Sol 2 m c φ p`. -/
theorem clFamily2D_conserved (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    {m c : ℝ} {φ : MinkowskiSpace 2 → ℝ} {p : MinkowskiSpace 2}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 2 m c φ p) :
    divSpacetime 2 (clFamily2DFluxT κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ)
      ![clFamily2DFluxX κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ,
        clFamily2DFluxY κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ m c φ] p = 0 := by
  rw [← clFamily2D_identity κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ hφ, (isPhi4Sol_iff 2 m c φ p).mp hsol, mul_zero]

/-- Linear independence of the six $(2+1)$-dimensional multipliers `CL4`–`CL9`, refuting the
Section 6 (`L737`) prose claim that only five conservation laws arise in `(2+1)`D. -/
theorem clFamily2D_linearIndependent (κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ : ℝ)
    (h : ∀ φ p, clFamily2DMultiplier κ₄ κ₅ κ₆ κ₇ κ₈ κ₉ φ p = 0) :
    κ₄ = 0 ∧ κ₅ = 0 ∧ κ₆ = 0 ∧ κ₇ = 0 ∧ κ₈ = 0 ∧ κ₉ = 0 := by
  have h₇ := h (fun q : MinkowskiSpace 2 ↦ q.2 0) 0
  have h₈ := h (fun q : MinkowskiSpace 2 ↦ q.2 1) 0
  have h₉ := h (fun q : MinkowskiSpace 2 ↦ q.1) 0
  have h₄ := h (fun q : MinkowskiSpace 2 ↦ q.2 0) (0, EuclideanSpace.single 1 1)
  have h₅ := h (fun q : MinkowskiSpace 2 ↦ q.1) (0, EuclideanSpace.single 1 1)
  have h₆ := h (fun q : MinkowskiSpace 2 ↦ q.1) (0, EuclideanSpace.single 0 1)
  simp only [clFamily2DMultiplier_def, dt_timeCoord, dspace_timeCoord, dt_spaceCoord,
    dspace_spaceCoord_self, dspace_spaceCoord_01, dspace_spaceCoord_10,
    Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, PiLp.single_apply, ite_true,
    show (0 : Fin 2) ≠ 1 by decide, show (1 : Fin 2) ≠ 0 by decide,
    ite_false] at h₇ h₈ h₉ h₄ h₅ h₆
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2305_09338

end
