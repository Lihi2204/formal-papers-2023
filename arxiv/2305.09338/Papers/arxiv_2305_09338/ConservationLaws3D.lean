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
# $(3+1)$-Dimensional Conservation Laws and 10-Parameter Multiplier Family

Formalization of Section 5b (`\label{HDCL}`, $(3+1)$-dimensional case), Equations `(22)`–`(24)`,
and Tables 4–6 (`CL10`–`CL19`) of Khan, Moodley, and Petruccione (`arXiv:2305.09338v1`) under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2305_09338.cl10Multiplier` – `Papers.arxiv_2305_09338.cl19_conserved`:
  multipliers, conserved currents, divergence identities `(23)`, and `IsPhi4Sol 3` conservation
  laws for `CL10`–`CL19`.
* `Papers.arxiv_2305_09338.cl11MultiplierPrinted`,
  `Papers.arxiv_2305_09338.cl11FluxYPrinted`, `Papers.arxiv_2305_09338.cl12FluxTPrinted`,
  `Papers.arxiv_2305_09338.cl12FluxYPrinted`, `Papers.arxiv_2305_09338.cl17FluxYPrinted`,
  `Papers.arxiv_2305_09338.cl19FluxYPrinted`: verbatim printed formulas with errata, paired with
  concrete counterexamples and sharp repairs.
* `Papers.arxiv_2305_09338.clFamily3DMultiplierPrinted`,
  `Papers.arxiv_2305_09338.clFamily3DMultiplier`,
  `Papers.arxiv_2305_09338.clFamily3D_conserved`: printed and repaired 10-parameter multiplier
  family `(24)`, counterexamples on the `κ₁₁` and `κ₁₃` branches, and 10-parameter conservation.

## Source correspondence

Read against `arXiv:2305.09338v1`: `\label{22}`, `\label{table:6}`.

## Formalization Notes

* Equation `(24)`: printed `-(κ₁₀ x - κ₁₁ z - κ₁₂ t - κ₁₇) φ_y` gives `+κ₁₁ z φ_y` instead of
  `-κ₁₁ z φ_y`, and printed `+κ₁₃ z φ_x + κ₁₃ x φ_z` gives `+κ₁₃ z φ_x` instead of
  `-κ₁₃ z φ_x` (`CL13`).
* Table 4 (`CL11`): printed `Λ^{[11]} = -z φ_y - y φ_z` negates `y φ_z`, and printed
  `Σ₁₁^{[y]}` has `+(1/2) z φ_t` (missing `^2`) and `+(1/2) m^2 φ^2 φ φ_z` instead of
  `+(1/2) m^2 y^2 φ φ_z`.
* Table 4 (`CL12`): printed `Σ₁₂^{[t]}` has `(1/2) c y φ^4` instead of `(1/4) c y φ^4` and
  `+(1/2) y φ_x` (missing `^2`), and printed `Σ₁₂^{[y]}` has `+(1/2) t φ_x` (missing `^2`).
* Table 5 (`CL17`): printed `Σ₁₇^{[y]}` has `+(1/2) φ_x` (missing `^2`).
* Table 6 (`CL19`): printed `Σ₁₉^{[y]}` has `-φ_t φ_x` instead of `-φ_t φ_y`.
-/

public section

namespace Papers.arxiv_2305_09338

open Real
open scoped Topology

/-! ### Internal Differentiation Helpers on 3D Minkowski Space -/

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

private theorem dspace_spaceCoord_01 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 0) 1 p = 0 := dspace_spaceCoord_ne (by decide) p
private theorem dspace_spaceCoord_02 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 0) 2 p = 0 := dspace_spaceCoord_ne (by decide) p
private theorem dspace_spaceCoord_10 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 1) 0 p = 0 := dspace_spaceCoord_ne (by decide) p
private theorem dspace_spaceCoord_12 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 1) 2 p = 0 := dspace_spaceCoord_ne (by decide) p
private theorem dspace_spaceCoord_20 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 2) 0 p = 0 := dspace_spaceCoord_ne (by decide) p
private theorem dspace_spaceCoord_21 (p : MinkowskiSpace 3) :
    dspace (fun q : MinkowskiSpace 3 ↦ q.2 2) 1 p = 0 := dspace_spaceCoord_ne (by decide) p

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

private theorem dspace_dspace_10 {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) : dspace (dspace φ 1) 0 p = dspace (dspace φ 0) 1 p :=
  dspace_dspace_comm hφ
private theorem dspace_dspace_20 {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) : dspace (dspace φ 2) 0 p = dspace (dspace φ 0) 2 p :=
  dspace_dspace_comm hφ
private theorem dspace_dspace_21 {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) : dspace (dspace φ 2) 1 p = dspace (dspace φ 1) 2 p :=
  dspace_dspace_comm hφ

private theorem diffAt_coords_and_derivs {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    DifferentiableAt ℝ (fun q : MinkowskiSpace 3 ↦ q.1) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 3 ↦ q.2 0) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 3 ↦ q.2 1) p ∧
      DifferentiableAt ℝ (fun q : MinkowskiSpace 3 ↦ q.2 2) p ∧
      DifferentiableAt ℝ φ p ∧ DifferentiableAt ℝ (dt φ) p ∧
      DifferentiableAt ℝ (dspace φ 0) p ∧ DifferentiableAt ℝ (dspace φ 1) p ∧
      DifferentiableAt ℝ (dspace φ 2) p :=
  ⟨diffAt_timeCoord p, diffAt_spaceCoord (0 : Fin 3) p, diffAt_spaceCoord (1 : Fin 3) p,
    diffAt_spaceCoord (2 : Fin 3) p, hφ.differentiableAt (by norm_num), differentiableAt_dt hφ,
    differentiableAt_dspace (i := 0) hφ, differentiableAt_dspace (i := 1) hφ,
    differentiableAt_dspace (i := 2) hφ⟩

private theorem contDiff_timeCoord : ContDiff ℝ 2 (fun q : MinkowskiSpace 3 ↦ q.1) := by
  have h : (fun q : MinkowskiSpace 3 ↦ q.1) = fun q ↦ timeCoordCLM 3 q :=
    funext fun q ↦ (timeCoordCLM_apply q).symm
  rw [h]; exact (timeCoordCLM 3).contDiff

private theorem contDiff_spaceCoord (i : Fin 3) :
    ContDiff ℝ 2 (fun q : MinkowskiSpace 3 ↦ q.2 i) := by
  have h : (fun q : MinkowskiSpace 3 ↦ q.2 i) = fun q ↦ spaceCoordCLM i q :=
    funext fun q ↦ (spaceCoordCLM_apply i q).symm
  rw [h]; exact (spaceCoordCLM i).contDiff

private theorem derivs_coord_add_tSq (m c : ℝ) (i : Fin 3) (p : MinkowskiSpace 3)
    (htp : p.1 = 0) (hip : p.2 i = 0) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.2 i + q.1 ^ 2
    ContDiff ℝ 2 φ ∧ dt φ = (fun q ↦ 2 * q.1) ∧ dspace φ i = (fun _ ↦ 1) ∧
      (∀ j : Fin 3, j ≠ i → dspace φ j = fun _ ↦ 0) ∧ phi4Residual 3 m c φ p = 2 := by
  intro φ
  have hφ : ContDiff ℝ 2 φ := (contDiff_spaceCoord i).add (contDiff_timeCoord.pow 2)
  have hdt : dt φ = fun q ↦ 2 * q.1 := funext fun q ↦ by
    change dt (fun r : MinkowskiSpace 3 ↦ r.2 i + r.1 ^ 2) q = _
    rw [dt_add (diffAt_spaceCoord i q) ((diffAt_timeCoord q).fun_pow 2),
      dt_spaceCoord, dt_pow2 (diffAt_timeCoord q), dt_timeCoord]; ring
  have hdi : dspace φ i = fun _ ↦ 1 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 3 ↦ r.2 i + r.1 ^ 2) i q = 1
    rw [dspace_add (diffAt_spaceCoord i q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_spaceCoord_self, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]; ring
  have hdj : ∀ j : Fin 3, j ≠ i → dspace φ j = fun _ ↦ 0 := fun j hji ↦ funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 3 ↦ r.2 i + r.1 ^ 2) j q = 0
    rw [dspace_add (diffAt_spaceCoord i q) ((diffAt_timeCoord q).fun_pow 2),
      dspace_spaceCoord_ne hji.symm, dspace_pow2 (diffAt_timeCoord q), dspace_timeCoord]; ring
  have hdj2 : ∀ j : Fin 3, dspace (dspace φ j) j p = 0 := fun j ↦ by
    by_cases hji : j = i
    · subst hji; rw [hdi, dspace_const]
    · rw [hdj j hji, dspace_const]
  have hres : phi4Residual 3 m c φ p = 2 := by
    rw [phi4Residual_def, dalembert_three, hdt, dt_const_mul 2 (diffAt_timeCoord p),
      dt_timeCoord, hdj2 0, hdj2 1, hdj2 2]
    have hφp : φ p = 0 := by simp [φ, htp, hip]
    rw [hφp]; ring
  exact ⟨hφ, hdt, hdi, hdj, hres⟩

private theorem derivs_prod_t_space (i : Fin 3) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.1 * q.2 i
    ContDiff ℝ 2 φ ∧ dt φ = (fun q ↦ q.2 i) ∧ dspace φ i = (fun q ↦ q.1) ∧
      (∀ j : Fin 3, j ≠ i → dspace φ j = fun _ ↦ 0) := by
  intro φ
  refine ⟨contDiff_timeCoord.mul (contDiff_spaceCoord i), funext fun q ↦ ?_,
    funext fun q ↦ ?_, fun j hji ↦ funext fun q ↦ ?_⟩
  · change dt (fun r : MinkowskiSpace 3 ↦ r.1 * r.2 i) q = _
    rw [dt_mul (diffAt_timeCoord q) (diffAt_spaceCoord i q), dt_timeCoord, dt_spaceCoord]; ring
  · change dspace (fun r : MinkowskiSpace 3 ↦ r.1 * r.2 i) i q = _
    rw [dspace_mul (diffAt_timeCoord q) (diffAt_spaceCoord i q),
      dspace_timeCoord, dspace_spaceCoord_self]; ring
  · change dspace (fun r : MinkowskiSpace 3 ↦ r.1 * r.2 i) j q = 0
    rw [dspace_mul (diffAt_timeCoord q) (diffAt_spaceCoord i q),
      dspace_timeCoord, dspace_spaceCoord_ne hji.symm]; ring

/-! ### Conservation Law CL10 (Table 4) -/

/-- Multiplier $\Lambda^{[10]} = y \phi_x - x \phi_y$ in Table 4. -/
noncomputable def cl10Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.2 1 * dspace φ 0 p - p.2 0 * dspace φ 1 p

theorem cl10Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl10Multiplier φ p = p.2 1 * dspace φ 0 p - p.2 0 * dspace φ 1 p := by rfl

/-- Temporal flux $\Sigma_{10}^{[t]}$ in Table 4. -/
noncomputable def cl10FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.2 1 * dt φ p * dspace φ 0 p - p.2 0 * dt φ p * dspace φ 1 p

theorem cl10FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl10FluxT φ p = p.2 1 * dt φ p * dspace φ 0 p - p.2 0 * dt φ p * dspace φ 1 p := by rfl

/-- Spatial $x$-flux $\Sigma_{10}^{[x]}$ in Table 4. -/
noncomputable def cl10FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.2 0 * dspace φ 0 p * dspace φ 1 p - (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 1 p -
    (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 1 p -
    (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 +
    (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4

theorem cl10FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl10FluxX m c φ p =
      p.2 0 * dspace φ 0 p * dspace φ 1 p - (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 +
        (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 -
        (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 1 p -
        (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 1 p -
        (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 +
        (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 := by rfl

/-- Spatial $y$-flux $\Sigma_{10}^{[y]}$ in Table 4 (`u_x` denotes $\phi_x$). -/
noncomputable def cl10FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
    (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 0 p +
    (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 0 p - p.2 1 * dspace φ 0 p * dspace φ 1 p

theorem cl10FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl10FluxY m c φ p =
      (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2 +
        (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
        (1 / 2 : ℝ) * c * p.2 0 ^ 2 * φ p ^ 3 * dspace φ 0 p +
        (1 / 2 : ℝ) * m ^ 2 * p.2 0 ^ 2 * φ p * dspace φ 0 p -
        p.2 1 * dspace φ 0 p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{10}^{[z]}$ in Table 4. -/
noncomputable def cl10FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 1 * dspace φ 0 p * dspace φ 2 p + p.2 0 * dspace φ 1 p * dspace φ 2 p

theorem cl10FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl10FluxZ φ p =
      -p.2 1 * dspace φ 0 p * dspace φ 2 p + p.2 0 * dspace φ 1 p * dspace φ 2 p := by rfl

theorem cl10_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl10Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl10FluxT φ) ![cl10FluxX m c φ, cl10FluxY m c φ, cl10FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl10Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl10FluxT_def φ), funext (cl10FluxX_def m c φ),
    funext (cl10FluxY_def m c φ), funext (cl10FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_sub, dt_mul, dt_spaceCoord, dspace_add, dspace_sub, dspace_neg, dspace_const_mul,
      dspace_mul, dspace_pow2, dspace_pow3, dspace_pow4, dspace_spaceCoord_self,
      dspace_spaceCoord_01, dspace_spaceCoord_02, dspace_spaceCoord_10, dspace_spaceCoord_12]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_20 hφ, dspace_dspace_21 hφ]
  ring

theorem cl10_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl10FluxT φ) ![cl10FluxX m c φ, cl10FluxY m c φ, cl10FluxZ φ] p = 0 := by
  rw [← cl10_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL11 (Table 4: Printed Errata, Counterexamples, and Sharp Repair) -/

/-- Printed multiplier $\Lambda_{\text{printed}}^{[11]} = -z\phi_y - y\phi_z$ in Table 4, which
negates the $y\phi_z$ term relative to the valid rotation multiplier $-z\phi_y + y\phi_z$. -/
noncomputable def cl11MultiplierPrinted (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 2 * dspace φ 1 p - p.2 1 * dspace φ 2 p

theorem cl11MultiplierPrinted_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11MultiplierPrinted φ p = -p.2 2 * dspace φ 1 p - p.2 1 * dspace φ 2 p := by rfl

/-- Repaired multiplier $\Lambda^{[11]} = -z\phi_y + y\phi_z$ in Table 4, matching
$\Sigma_{11}^{[t]} = -z\phi_t\phi_y + y\phi_t\phi_z$. -/
noncomputable def cl11Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 2 * dspace φ 1 p + p.2 1 * dspace φ 2 p

theorem cl11Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11Multiplier φ p = -p.2 2 * dspace φ 1 p + p.2 1 * dspace φ 2 p := by rfl

/-- Temporal flux $\Sigma_{11}^{[t]}$ in Table 4. -/
noncomputable def cl11FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 2 * dt φ p * dspace φ 1 p + p.2 1 * dt φ p * dspace φ 2 p

theorem cl11FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11FluxT φ p = -p.2 2 * dt φ p * dspace φ 1 p + p.2 1 * dt φ p * dspace φ 2 p := by rfl

/-- Spatial $x$-flux $\Sigma_{11}^{[x]}$ in Table 4. -/
noncomputable def cl11FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 1 p - m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 1 p +
    p.2 2 * dspace φ 0 p * dspace φ 1 p - p.2 1 * dspace φ 0 p * dspace φ 2 p

theorem cl11FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11FluxX m c φ p = -c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 1 p -
      m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 1 p + p.2 2 * dspace φ 0 p * dspace φ 1 p -
      p.2 1 * dspace φ 0 p * dspace φ 2 p := by rfl

/-- Printed spatial $y$-flux $\Sigma_{11,\text{printed}}^{[y]}$ in Table 4, which prints
$+\frac{1}{2} z \phi_t$ instead of $+\frac{1}{2} z \phi_t^2$ and
$+\frac{1}{2} m^2 \phi^2 \phi \phi_z$ instead of $+\frac{1}{2} m^2 y^2 \phi \phi_z$. -/
noncomputable def cl11FluxYPrinted (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ)
    (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 +
    (1 / 2 : ℝ) * p.2 2 * dt φ p - (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 +
    c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 0 p + m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 0 p +
    (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 2 p +
    (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 * φ p * dspace φ 2 p - p.2 1 * dspace φ 1 p * dspace φ 2 p

theorem cl11FluxYPrinted_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11FluxYPrinted m c φ p = (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 -
      (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.2 2 * dt φ p -
      (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 + c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 0 p +
      m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 0 p +
      (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 2 p +
      (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 * φ p * dspace φ 2 p -
      p.2 1 * dspace φ 1 p * dspace φ 2 p := by rfl

/-- Repaired spatial $y$-flux $\Sigma_{11}^{[y]}$ in Table 4. -/
noncomputable def cl11FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 +
    (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 - (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 +
    c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 0 p + m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 0 p +
    (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 2 p +
    (1 / 2 : ℝ) * m ^ 2 * p.2 1 ^ 2 * φ p * dspace φ 2 p - p.2 1 * dspace φ 1 p * dspace φ 2 p

theorem cl11FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11FluxY m c φ p = (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 -
      (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 -
      (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 + c * p.2 0 * p.2 2 * φ p ^ 3 * dspace φ 0 p +
      m ^ 2 * p.2 0 * p.2 2 * φ p * dspace φ 0 p +
      (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 2 p +
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 ^ 2 * φ p * dspace φ 2 p -
      p.2 1 * dspace φ 1 p * dspace φ 2 p := by rfl

/-- Spatial $z$-flux $\Sigma_{11}^{[z]}$ in Table 4. -/
noncomputable def cl11FluxZ (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 -
    (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 1 p -
    (1 / 2 : ℝ) * m ^ 2 * p.2 1 ^ 2 * φ p * dspace φ 1 p + p.2 2 * dspace φ 1 p * dspace φ 2 p

theorem cl11FluxZ_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl11FluxZ m c φ p = (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 +
      (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 -
      (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 - (1 / 2 : ℝ) * c * p.2 1 ^ 2 * φ p ^ 3 * dspace φ 1 p -
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 ^ 2 * φ p * dspace φ 1 p +
      p.2 2 * dspace φ 1 p * dspace φ 2 p := by rfl

theorem cl11_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl11Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl11FluxT φ) ![cl11FluxX m c φ, cl11FluxY m c φ, cl11FluxZ m c φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl11Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl11FluxT_def φ), funext (cl11FluxX_def m c φ),
    funext (cl11FluxY_def m c φ), funext (cl11FluxZ_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_neg, dt_mul, dt_spaceCoord, dspace_add, dspace_sub, dspace_const_mul,
      dspace_mul, dspace_pow2, dspace_pow3, dspace_spaceCoord_self, dspace_spaceCoord_01,
      dspace_spaceCoord_10, dspace_spaceCoord_12, dspace_spaceCoord_20, dspace_spaceCoord_21]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_20 hφ, dspace_dspace_21 hφ]
  ring

theorem cl11_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl11FluxT φ) ![cl11FluxX m c φ, cl11FluxY m c φ, cl11FluxZ m c φ] p = 0 := by
  rw [← cl11_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the literal printed `CL11` entry in Table 4 fails Eq. `(23)`
for every choice of parameters `(m, c)`. -/
theorem cl11_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.1 * q.2 1
    let p : MinkowskiSpace 3 := (0, EuclideanSpace.single 2 1)
    ContDiff ℝ 2 φ ∧
      cl11MultiplierPrinted φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (cl11FluxT φ)
          ![cl11FluxX m c φ, cl11FluxYPrinted m c φ, cl11FluxZ m c φ] p := by
  intro φ p
  have ⟨hφ, hdt_eq, _, hdj⟩ := derivs_prod_t_space 1
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have hdz_eq : dspace φ 2 = fun _ ↦ 0 := hdj 2 (by decide)
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ_at
  have hmult : cl11MultiplierPrinted φ p = cl11Multiplier φ p := by
    rw [cl11MultiplierPrinted_def, cl11Multiplier_def, hdz_eq]; ring
  let Δ : MinkowskiSpace 3 → ℝ := fun q ↦
    ((1 / 2 : ℝ) * q.2 2 * dt φ q - (1 / 2 : ℝ) * q.2 2 * dt φ q ^ 2) +
      ((1 / 2 : ℝ) * m ^ 2 * φ q ^ 2 * φ q * dspace φ 2 q -
        (1 / 2 : ℝ) * m ^ 2 * q.2 1 ^ 2 * φ q * dspace φ 2 q)
  have hsplit : cl11FluxYPrinted m c φ = fun q ↦ cl11FluxY m c φ q + Δ q :=
    funext fun q ↦ by rw [cl11FluxYPrinted_def, cl11FluxY_def]; dsimp [Δ]; ring
  have hy₁₁ : DifferentiableAt ℝ (cl11FluxY m c φ) p := by
    rw [funext (cl11FluxY_def m c φ)]; fun_prop (disch := assumption)
  have hΔ_diff : DifferentiableAt ℝ Δ p := by dsimp [Δ]; fun_prop (disch := assumption)
  have hdy_Δ : dspace Δ 1 p = 1 / 2 := by
    have hΔ_simp : Δ = fun q ↦ (1 / 2 : ℝ) * q.2 2 * q.2 1 - (1 / 2 : ℝ) * q.2 2 * q.2 1 ^ 2 :=
      funext fun q ↦ by dsimp [Δ]; rw [hdt_eq, hdz_eq]; ring
    rw [hΔ_simp]
    simp (discharger := fun_prop (disch := assumption)) only
      [dspace_sub, dspace_const_mul, dspace_mul, dspace_pow2,
        dspace_spaceCoord_self, dspace_spaceCoord_21]
    rw [show p.2 1 = 0 by simp [p], show p.2 2 = 1 by simp [p]]; ring
  rw [hmult, cl11_identity hφ_at, divSpacetime_three, divSpacetime_three,
    hsplit, dspace_add hy₁₁ hΔ_diff, hdy_Δ]
  linarith

/-- Counterexample showing that printed `Λ^{[11]} = -z φ_y - y φ_z` also fails Eq. `(23)`
even when paired with the repaired fluxes `cl11Flux*`. -/
theorem cl11MultiplierPrinted_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.1 ^ 2 + q.2 2
    let p : MinkowskiSpace 3 := (0, EuclideanSpace.single 1 1)
    ContDiff ℝ 2 φ ∧
      cl11MultiplierPrinted φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (cl11FluxT φ) ![cl11FluxX m c φ, cl11FluxY m c φ, cl11FluxZ m c φ] p := by
  intro φ p
  have hφ_eq : φ = fun q : MinkowskiSpace 3 ↦ q.2 2 + q.1 ^ 2 := funext fun q ↦ add_comm _ _
  have ⟨hφ, _, hdz, hdy, hres⟩ := derivs_coord_add_tSq m c 2 p rfl (by simp [p])
  rw [← hφ_eq] at hφ hdz hdy hres
  refine ⟨hφ, ?_⟩
  rw [← cl11_identity hφ.contDiffAt, cl11MultiplierPrinted_def, cl11Multiplier_def,
    hdy 1 (by decide), hdz, hres]
  rw [show p.2 1 = 1 by simp [p]]; norm_num

/-! ### Conservation Law CL12 (Table 4: Printed Errata, Counterexample, and Sharp Repair) -/

/-- Multiplier $\Lambda^{[12]} = t\phi_y + y\phi_t$ in Table 4. -/
noncomputable def cl12Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.1 * dspace φ 1 p + p.2 1 * dt φ p

theorem cl12Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12Multiplier φ p = p.1 * dspace φ 1 p + p.2 1 * dt φ p := by rfl

/-- Printed temporal flux $\Sigma_{12,\text{printed}}^{[t]}$ in Table 4, which prints
$\frac{1}{2} c y \phi^4$ instead of $\frac{1}{4} c y \phi^4$ and $+\frac{1}{2} y \phi_x$
instead of $+\frac{1}{2} y \phi_x^2$. -/
noncomputable def cl12FluxTPrinted (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ)
    (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * c * p.2 1 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p + p.1 * dt φ p * dspace φ 1 p +
    (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2

theorem cl12FluxTPrinted_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxTPrinted m c φ p = (1 / 2 : ℝ) * c * p.2 1 * φ p ^ 4 +
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p +
      p.1 * dt φ p * dspace φ 1 p + (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 := by rfl

/-- Repaired temporal flux $\Sigma_{12}^{[t]}$ in Table 4. -/
noncomputable def cl12FluxT (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 + p.1 * dt φ p * dspace φ 1 p +
    (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2

theorem cl12FluxT_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxT m c φ p = (1 / 4 : ℝ) * c * p.2 1 * φ p ^ 4 +
      (1 / 2 : ℝ) * m ^ 2 * p.2 1 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.2 1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.2 1 * dspace φ 0 p ^ 2 +
      p.1 * dt φ p * dspace φ 1 p + (1 / 2 : ℝ) * p.2 1 * dspace φ 2 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_{12}^{[x]}$ in Table 4. -/
noncomputable def cl12FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 1 p + m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 1 p -
    p.1 * dspace φ 0 p * dspace φ 1 p - p.2 1 * dt φ p * dspace φ 0 p

theorem cl12FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxX m c φ p = c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 1 p +
      m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 1 p - p.1 * dspace φ 0 p * dspace φ 1 p -
      p.2 1 * dt φ p * dspace φ 0 p := by rfl

/-- Printed spatial $y$-flux $\Sigma_{12,\text{printed}}^{[y]}$ in Table 4, which prints
$+\frac{1}{2} t \phi_x$ instead of $+\frac{1}{2} t \phi_x^2$. -/
noncomputable def cl12FluxYPrinted (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ)
    (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 -
    (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p -
    c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p -
    p.2 1 * dt φ p * dspace φ 1 p

theorem cl12FluxYPrinted_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxYPrinted m c φ p = -(1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 0 p - c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p -
      m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p - p.2 1 * dt φ p * dspace φ 1 p := by rfl

/-- Repaired spatial $y$-flux $\Sigma_{12}^{[y]}$ in Table 4. -/
noncomputable def cl12FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 -
    (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 -
    c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p -
    p.2 1 * dt φ p * dspace φ 1 p

theorem cl12FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxY m c φ p = -(1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 - c * p.1 * p.2 0 * φ p ^ 3 * dspace φ 0 p -
      m ^ 2 * p.1 * p.2 0 * φ p * dspace φ 0 p - p.2 1 * dt φ p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{12}^{[z]}$ in Table 4. -/
noncomputable def cl12FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.1 * dspace φ 1 p * dspace φ 2 p - p.2 1 * dt φ p * dspace φ 2 p

theorem cl12FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl12FluxZ φ p = -p.1 * dspace φ 1 p * dspace φ 2 p - p.2 1 * dt φ p * dspace φ 2 p := by rfl

theorem cl12_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl12Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl12FluxT m c φ) ![cl12FluxX m c φ, cl12FluxY m c φ, cl12FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl12Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl12FluxT_def m c φ), funext (cl12FluxX_def m c φ),
    funext (cl12FluxY_def m c φ), funext (cl12FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord,
      dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul, dspace_pow2, dspace_pow3,
      dspace_timeCoord, dspace_spaceCoord_self, dspace_spaceCoord_01,
      dspace_spaceCoord_10, dspace_spaceCoord_12]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_21 hφ]
  ring

theorem cl12_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl12FluxT m c φ) ![cl12FluxX m c φ, cl12FluxY m c φ, cl12FluxZ φ] p = 0 := by
  rw [← cl12_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the literal printed `CL12` entry in Table 4 fails Eq. `(23)`
for every choice of parameters `(m, c)`. -/
theorem cl12_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.1 * q.2 0
    let p : MinkowskiSpace 3 := (0, EuclideanSpace.single 1 1)
    ContDiff ℝ 2 φ ∧
      cl12Multiplier φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (cl12FluxTPrinted m c φ)
          ![cl12FluxX m c φ, cl12FluxYPrinted m c φ, cl12FluxZ φ] p := by
  intro φ p
  have ⟨hφ, _, hdx_eq, _⟩ := derivs_prod_t_space 0
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ_at
  let Δt : MinkowskiSpace 3 → ℝ := fun q ↦ (1 / 4 : ℝ) * c * q.2 1 * φ q ^ 4 +
    ((1 / 2 : ℝ) * q.2 1 * dspace φ 0 q - (1 / 2 : ℝ) * q.2 1 * dspace φ 0 q ^ 2)
  let Δy : MinkowskiSpace 3 → ℝ := fun q ↦
    (1 / 2 : ℝ) * q.1 * dspace φ 0 q - (1 / 2 : ℝ) * q.1 * dspace φ 0 q ^ 2
  have hsplitT : cl12FluxTPrinted m c φ = fun q ↦ cl12FluxT m c φ q + Δt q :=
    funext fun q ↦ by rw [cl12FluxTPrinted_def, cl12FluxT_def]; dsimp [Δt]; ring
  have hsplitY : cl12FluxYPrinted m c φ = fun q ↦ cl12FluxY m c φ q + Δy q :=
    funext fun q ↦ by rw [cl12FluxYPrinted_def, cl12FluxY_def]; dsimp [Δy]; ring
  have hΔt_diff : DifferentiableAt ℝ Δt p := by dsimp [Δt]; fun_prop (disch := assumption)
  have hΔy_diff : DifferentiableAt ℝ Δy p := by dsimp [Δy]; fun_prop (disch := assumption)
  have hdt_Δt : dt Δt p = 1 / 2 := by
    have hΔt_simp : Δt = fun q ↦ (1 / 4 : ℝ) * c * q.2 1 * (q.1 * q.2 0) ^ 4 +
        ((1 / 2 : ℝ) * q.2 1 * q.1 - (1 / 2 : ℝ) * q.2 1 * q.1 ^ 2) :=
      funext fun q ↦ by dsimp [Δt, φ]; rw [hdx_eq]
    rw [hΔt_simp]
    simp (discharger := fun_prop (disch := assumption)) only
      [dt_add, dt_sub, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord]
    rw [show p.1 = 0 from rfl, show p.2 0 = 0 by simp [p], show p.2 1 = 1 by simp [p]]; ring
  have hdy_Δy : dspace Δy 1 p = 0 := by
    have hΔy_simp : Δy = fun q ↦ (1 / 2 : ℝ) * q.1 * q.1 - (1 / 2 : ℝ) * q.1 * q.1 ^ 2 :=
      funext fun q ↦ by dsimp [Δy]; rw [hdx_eq]
    rw [hΔy_simp]
    simp (discharger := fun_prop (disch := assumption)) only
      [dspace_sub, dspace_const_mul, dspace_mul, dspace_pow2, dspace_timeCoord]
    rw [show p.1 = 0 from rfl]; ring
  have ht₁₂ : DifferentiableAt ℝ (cl12FluxT m c φ) p := by
    rw [funext (cl12FluxT_def m c φ)]; fun_prop (disch := assumption)
  have hy₁₂ : DifferentiableAt ℝ (cl12FluxY m c φ) p := by
    rw [funext (cl12FluxY_def m c φ)]; fun_prop (disch := assumption)
  rw [cl12_identity hφ_at, divSpacetime_three, divSpacetime_three,
    hsplitT, hsplitY, dt_add ht₁₂ hΔt_diff, dspace_add hy₁₂ hΔy_diff, hdt_Δt, hdy_Δy]
  linarith

/-! ### Conservation Law CL13 (Table 4) -/

/-- Multiplier $\Lambda^{[13]} = -z\phi_x + x\phi_z$ in Table 4. -/
noncomputable def cl13Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 2 * dspace φ 0 p + p.2 0 * dspace φ 2 p

theorem cl13Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl13Multiplier φ p = -p.2 2 * dspace φ 0 p + p.2 0 * dspace φ 2 p := by rfl

/-- Temporal flux $\Sigma_{13}^{[t]}$ in Table 4. -/
noncomputable def cl13FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 2 * dt φ p * dspace φ 0 p + p.2 0 * dt φ p * dspace φ 2 p

theorem cl13FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl13FluxT φ p = -p.2 2 * dt φ p * dspace φ 0 p + p.2 0 * dt φ p * dspace φ 2 p := by rfl

/-- Spatial $x$-flux $\Sigma_{13}^{[x]}$ in Table 4. -/
noncomputable def cl13FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 0 * dspace φ 0 p * dspace φ 2 p + (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 -
    (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 - (1 / 4 : ℝ) * c * p.2 2 * φ p ^ 4 -
    (1 / 2 : ℝ) * m ^ 2 * p.2 2 * φ p ^ 2

theorem cl13FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl13FluxX m c φ p = -p.2 0 * dspace φ 0 p * dspace φ 2 p + (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 -
      (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 - (1 / 4 : ℝ) * c * p.2 2 * φ p ^ 4 -
      (1 / 2 : ℝ) * m ^ 2 * p.2 2 * φ p ^ 2 := by rfl

/-- Spatial $y$-flux $\Sigma_{13}^{[y]}$ in Table 4 (`u_z` denotes $\phi_z$). -/
noncomputable def cl13FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  c * p.2 0 * p.2 1 * φ p ^ 3 * dspace φ 2 p + m ^ 2 * p.2 0 * p.2 1 * φ p * dspace φ 2 p +
    p.2 2 * dspace φ 0 p * dspace φ 1 p - p.2 0 * dspace φ 1 p * dspace φ 2 p

theorem cl13FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl13FluxY m c φ p = c * p.2 0 * p.2 1 * φ p ^ 3 * dspace φ 2 p +
      m ^ 2 * p.2 0 * p.2 1 * φ p * dspace φ 2 p + p.2 2 * dspace φ 0 p * dspace φ 1 p -
      p.2 0 * dspace φ 1 p * dspace φ 2 p := by rfl

/-- Spatial $z$-flux $\Sigma_{13}^{[z]}$ in Table 4. -/
noncomputable def cl13FluxZ (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2 +
    p.2 2 * dspace φ 0 p * dspace φ 2 p - c * p.2 0 * p.2 1 * φ p ^ 3 * dspace φ 1 p -
    m ^ 2 * p.2 0 * p.2 1 * φ p * dspace φ 1 p

theorem cl13FluxZ_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl13FluxZ m c φ p =
      -(1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
        (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2 +
        p.2 2 * dspace φ 0 p * dspace φ 2 p - c * p.2 0 * p.2 1 * φ p ^ 3 * dspace φ 1 p -
        m ^ 2 * p.2 0 * p.2 1 * φ p * dspace φ 1 p := by rfl

theorem cl13_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl13Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl13FluxT φ) ![cl13FluxX m c φ, cl13FluxY m c φ, cl13FluxZ m c φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl13Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl13FluxT_def φ), funext (cl13FluxX_def m c φ),
    funext (cl13FluxY_def m c φ), funext (cl13FluxZ_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_neg, dt_mul, dt_spaceCoord, dspace_add, dspace_sub, dspace_neg, dspace_const_mul,
      dspace_mul, dspace_pow2, dspace_pow3, dspace_pow4, dspace_spaceCoord_self,
      dspace_spaceCoord_01, dspace_spaceCoord_02, dspace_spaceCoord_12, dspace_spaceCoord_20,
      dspace_spaceCoord_21]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_20 hφ, dspace_dspace_21 hφ]
  ring

theorem cl13_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl13FluxT φ) ![cl13FluxX m c φ, cl13FluxY m c φ, cl13FluxZ m c φ] p = 0 := by
  rw [← cl13_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL14 (Table 5) -/

/-- Multiplier $\Lambda^{[14]} = t\phi_x + x\phi_t$ in Table 5. -/
noncomputable def cl14Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.1 * dspace φ 0 p + p.2 0 * dt φ p

theorem cl14Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl14Multiplier φ p = p.1 * dspace φ 0 p + p.2 0 * dt φ p := by rfl

/-- Temporal flux $\Sigma_{14}^{[t]}$ in Table 5. -/
noncomputable def cl14FluxT (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 + p.1 * dt φ p * dspace φ 0 p +
    (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2

theorem cl14FluxT_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl14FluxT m c φ p = (1 / 4 : ℝ) * c * p.2 0 * φ p ^ 4 +
      (1 / 2 : ℝ) * m ^ 2 * p.2 0 * φ p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.2 0 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.2 0 * dspace φ 0 p ^ 2 +
      p.1 * dt φ p * dspace φ 0 p + (1 / 2 : ℝ) * p.2 0 * dspace φ 2 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_{14}^{[x]}$ in Table 5. -/
noncomputable def cl14FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.2 0 * dt φ p * dspace φ 0 p - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 +
    (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 -
    (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 + (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 +
    (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2

theorem cl14FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl14FluxX m c φ p = -p.2 0 * dt φ p * dspace φ 0 p - (1 / 2 : ℝ) * p.1 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 -
      (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 + (1 / 4 : ℝ) * c * p.1 * φ p ^ 4 +
      (1 / 2 : ℝ) * m ^ 2 * p.1 * φ p ^ 2 := by rfl

/-- Spatial $y$-flux $\Sigma_{14}^{[y]}$ in Table 5. -/
noncomputable def cl14FluxY (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.1 * dspace φ 0 p * dspace φ 1 p - p.2 0 * dt φ p * dspace φ 1 p

theorem cl14FluxY_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl14FluxY φ p = -p.1 * dspace φ 0 p * dspace φ 1 p - p.2 0 * dt φ p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{14}^{[z]}$ in Table 5. -/
noncomputable def cl14FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.1 * dspace φ 0 p * dspace φ 2 p - p.2 0 * dt φ p * dspace φ 2 p

theorem cl14FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl14FluxZ φ p = -p.1 * dspace φ 0 p * dspace φ 2 p - p.2 0 * dt φ p * dspace φ 2 p := by rfl

theorem cl14_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl14Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl14FluxT m c φ) ![cl14FluxX m c φ, cl14FluxY φ, cl14FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl14Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl14FluxT_def m c φ), funext (cl14FluxX_def m c φ),
    funext (cl14FluxY_def φ), funext (cl14FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord,
      dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul, dspace_pow2, dspace_pow4,
      dspace_timeCoord, dspace_spaceCoord_self, dspace_spaceCoord_01, dspace_spaceCoord_02]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_20 hφ]
  ring

theorem cl14_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl14FluxT m c φ) ![cl14FluxX m c φ, cl14FluxY φ, cl14FluxZ φ] p = 0 := by
  rw [← cl14_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL15 (Table 5) -/

/-- Multiplier $\Lambda^{[15]} = t\phi_z + z\phi_t$ in Table 5. -/
noncomputable def cl15Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  p.1 * dspace φ 2 p + p.2 2 * dt φ p

theorem cl15Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl15Multiplier φ p = p.1 * dspace φ 2 p + p.2 2 * dt φ p := by rfl

/-- Temporal flux $\Sigma_{15}^{[t]}$ in Table 5. -/
noncomputable def cl15FluxT (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * m ^ 2 * p.2 2 * φ p ^ 2 + (1 / 4 : ℝ) * c * p.2 2 * φ p ^ 4 +
    (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 +
    p.1 * dt φ p * dspace φ 2 p

theorem cl15FluxT_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl15FluxT m c φ p = (1 / 2 : ℝ) * m ^ 2 * p.2 2 * φ p ^ 2 +
      (1 / 4 : ℝ) * c * p.2 2 * φ p ^ 4 + (1 / 2 : ℝ) * p.2 2 * dt φ p ^ 2 +
      (1 / 2 : ℝ) * p.2 2 * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * p.2 2 * dspace φ 0 p ^ 2 +
      (1 / 2 : ℝ) * p.2 2 * dspace φ 2 p ^ 2 + p.1 * dt φ p * dspace φ 2 p := by rfl

/-- Spatial $x$-flux $\Sigma_{15}^{[x]}$ in Table 5. -/
noncomputable def cl15FluxX (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -p.1 * dspace φ 0 p * dspace φ 2 p - p.2 2 * dt φ p * dspace φ 0 p

theorem cl15FluxX_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl15FluxX φ p = -p.1 * dspace φ 0 p * dspace φ 2 p - p.2 2 * dt φ p * dspace φ 0 p := by rfl

/-- Spatial $y$-flux $\Sigma_{15}^{[y]}$ in Table 5. -/
noncomputable def cl15FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  c * p.1 * p.2 1 * φ p ^ 3 * dspace φ 2 p + m ^ 2 * p.1 * p.2 1 * φ p * dspace φ 2 p -
    p.1 * dspace φ 1 p * dspace φ 2 p - p.2 2 * dt φ p * dspace φ 1 p

theorem cl15FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl15FluxY m c φ p = c * p.1 * p.2 1 * φ p ^ 3 * dspace φ 2 p +
      m ^ 2 * p.1 * p.2 1 * φ p * dspace φ 2 p - p.1 * dspace φ 1 p * dspace φ 2 p -
      p.2 2 * dt φ p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{15}^{[z]}$ in Table 5. -/
noncomputable def cl15FluxZ (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * p.1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 +
    (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 -
    p.2 2 * dt φ p * dspace φ 2 p - c * p.1 * p.2 1 * φ p ^ 3 * dspace φ 1 p -
    m ^ 2 * p.1 * p.2 1 * φ p * dspace φ 1 p

theorem cl15FluxZ_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl15FluxZ m c φ p =
      -(1 / 2 : ℝ) * p.1 * dt φ p ^ 2 + (1 / 2 : ℝ) * p.1 * dspace φ 0 p ^ 2 +
        (1 / 2 : ℝ) * p.1 * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * p.1 * dspace φ 2 p ^ 2 -
        p.2 2 * dt φ p * dspace φ 2 p - c * p.1 * p.2 1 * φ p ^ 3 * dspace φ 1 p -
        m ^ 2 * p.1 * p.2 1 * φ p * dspace φ 1 p := by rfl

theorem cl15_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl15Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl15FluxT m c φ) ![cl15FluxX φ, cl15FluxY m c φ, cl15FluxZ m c φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl15Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl15FluxT_def m c φ), funext (cl15FluxX_def φ),
    funext (cl15FluxY_def m c φ), funext (cl15FluxZ_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_mul, dt_pow2, dt_pow4, dt_timeCoord, dt_spaceCoord,
      dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul, dspace_pow2, dspace_pow3,
      dspace_timeCoord, dspace_spaceCoord_self, dspace_spaceCoord_12, dspace_spaceCoord_20,
      dspace_spaceCoord_21]
  simp only [dspace_dt_comm hφ, dspace_dspace_20 hφ, dspace_dspace_21 hφ]
  ring

theorem cl15_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl15FluxT m c φ) ![cl15FluxX φ, cl15FluxY m c φ, cl15FluxZ m c φ] p = 0 := by
  rw [← cl15_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]


/-! ### Conservation Law CL16 (Table 5) -/

/-- Multiplier $\Lambda^{[16]} = \phi_x$ in Table 5. -/
noncomputable def cl16Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dspace φ 0 p

theorem cl16Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl16Multiplier φ p = dspace φ 0 p := by rfl

/-- Temporal flux $\Sigma_{16}^{[t]} = \phi_t \phi_x$ in Table 5. -/
noncomputable def cl16FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dt φ p * dspace φ 0 p

theorem cl16FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl16FluxT φ p = dt φ p * dspace φ 0 p := by rfl

/-- Spatial $x$-flux $\Sigma_{16}^{[x]}$ in Table 5. -/
noncomputable def cl16FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
    (1 / 2 : ℝ) * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2

theorem cl16FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl16FluxX m c φ p = (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
      (1 / 2 : ℝ) * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
      (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2 := by rfl

/-- Spatial $y$-flux $\Sigma_{16}^{[y]} = -\phi_x \phi_y$ in Table 5. -/
noncomputable def cl16FluxY (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dspace φ 0 p * dspace φ 1 p

theorem cl16FluxY_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl16FluxY φ p = -dspace φ 0 p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{16}^{[z]} = -\phi_x \phi_z$ in Table 5. -/
noncomputable def cl16FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dspace φ 0 p * dspace φ 2 p

theorem cl16FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl16FluxZ φ p = -dspace φ 0 p * dspace φ 2 p := by rfl

theorem cl16_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl16Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl16FluxT φ) ![cl16FluxX m c φ, cl16FluxY φ, cl16FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl16Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl16FluxT_def φ), funext (cl16FluxX_def m c φ),
    funext (cl16FluxY_def φ), funext (cl16FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_mul, dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul,
      dspace_pow2, dspace_pow4]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_20 hφ]
  ring

theorem cl16_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl16FluxT φ) ![cl16FluxX m c φ, cl16FluxY φ, cl16FluxZ φ] p = 0 := by
  rw [← cl16_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL17 (Table 5: Printed Erratum, Counterexample, and Sharp Repair) -/

/-- Multiplier $\Lambda^{[17]} = \phi_y$ in Table 5. -/
noncomputable def cl17Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dspace φ 1 p

theorem cl17Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17Multiplier φ p = dspace φ 1 p := by rfl

/-- Temporal flux $\Sigma_{17}^{[t]} = \phi_y \phi_t$ in Table 5. -/
noncomputable def cl17FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dspace φ 1 p * dt φ p

theorem cl17FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17FluxT φ p = dspace φ 1 p * dt φ p := by rfl

/-- Spatial $x$-flux $\Sigma_{17}^{[x]}$ in Table 5. -/
noncomputable def cl17FluxX (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  c * p.2 0 * φ p ^ 3 * dspace φ 1 p + m ^ 2 * p.2 0 * φ p * dspace φ 1 p -
    dspace φ 0 p * dspace φ 1 p

theorem cl17FluxX_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17FluxX m c φ p = c * p.2 0 * φ p ^ 3 * dspace φ 1 p +
      m ^ 2 * p.2 0 * φ p * dspace φ 1 p - dspace φ 0 p * dspace φ 1 p := by rfl

/-- Printed spatial $y$-flux $\Sigma_{17,\text{printed}}^{[y]}$ in Table 5 (`u_x` denotes
$\phi_x$), which prints $+\frac{1}{2}\phi_x$ instead of $+\frac{1}{2}\phi_x^2$. -/
noncomputable def cl17FluxYPrinted (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ)
    (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * dspace φ 2 p ^ 2 -
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p -
    c * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.2 0 * φ p * dspace φ 0 p

theorem cl17FluxYPrinted_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17FluxYPrinted m c φ p = -(1 / 2 : ℝ) * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * dspace φ 2 p ^ 2 - (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p -
      c * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.2 0 * φ p * dspace φ 0 p := by rfl

/-- Repaired spatial $y$-flux $\Sigma_{17}^{[y]}$ in Table 5. -/
noncomputable def cl17FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -(1 / 2 : ℝ) * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * dspace φ 2 p ^ 2 -
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
    c * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.2 0 * φ p * dspace φ 0 p

theorem cl17FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17FluxY m c φ p = -(1 / 2 : ℝ) * dspace φ 1 p ^ 2 + (1 / 2 : ℝ) * dspace φ 2 p ^ 2 -
      (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
      c * p.2 0 * φ p ^ 3 * dspace φ 0 p - m ^ 2 * p.2 0 * φ p * dspace φ 0 p := by rfl

/-- Spatial $z$-flux $\Sigma_{17}^{[z]} = -\phi_y \phi_z$ in Table 5. -/
noncomputable def cl17FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dspace φ 1 p * dspace φ 2 p

theorem cl17FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl17FluxZ φ p = -dspace φ 1 p * dspace φ 2 p := by rfl

theorem cl17_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl17Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl17FluxT φ) ![cl17FluxX m c φ, cl17FluxY m c φ, cl17FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl17Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl17FluxT_def φ), funext (cl17FluxX_def m c φ),
    funext (cl17FluxY_def m c φ), funext (cl17FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_mul, dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul,
      dspace_pow2, dspace_pow3, dspace_spaceCoord_self, dspace_spaceCoord_01]
  simp only [dspace_dt_comm hφ, dspace_dspace_10 hφ, dspace_dspace_21 hφ]
  ring

theorem cl17_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl17FluxT φ) ![cl17FluxX m c φ, cl17FluxY m c φ, cl17FluxZ φ] p = 0 := by
  rw [← cl17_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the literal printed `CL17` entry in Table 5 fails Eq. `(23)`
for every choice of parameters `(m, c)`. -/
theorem cl17_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.2 0 * q.2 1
    let p : MinkowskiSpace 3 := (0, 0)
    ContDiff ℝ 2 φ ∧
      cl17Multiplier φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (cl17FluxT φ)
          ![cl17FluxX m c φ, cl17FluxYPrinted m c φ, cl17FluxZ φ] p := by
  intro φ p
  have hφ : ContDiff ℝ 2 φ := (contDiff_spaceCoord 0).mul (contDiff_spaceCoord 1)
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ_at
  have hdx_eq : dspace φ 0 = fun q ↦ q.2 1 := funext fun q ↦ by
    change dspace (fun r : MinkowskiSpace 3 ↦ r.2 0 * r.2 1) 0 q = _
    rw [dspace_mul (diffAt_spaceCoord (0 : Fin 3) q) (diffAt_spaceCoord (1 : Fin 3) q),
      dspace_spaceCoord_self, dspace_spaceCoord_10]; ring
  let Δ : MinkowskiSpace 3 → ℝ := fun q ↦
    (1 / 2 : ℝ) * dspace φ 0 q - (1 / 2 : ℝ) * dspace φ 0 q ^ 2
  have hsplit : cl17FluxYPrinted m c φ = fun q ↦ cl17FluxY m c φ q + Δ q :=
    funext fun q ↦ by rw [cl17FluxYPrinted_def, cl17FluxY_def]; dsimp [Δ]; ring
  have hy₁₇ : DifferentiableAt ℝ (cl17FluxY m c φ) p := by
    rw [funext (cl17FluxY_def m c φ)]; fun_prop (disch := assumption)
  have hΔ_diff : DifferentiableAt ℝ Δ p := by dsimp [Δ]; fun_prop (disch := assumption)
  have hdy_Δ : dspace Δ 1 p = 1 / 2 := by
    have hΔ_simp : Δ = fun q ↦ (1 / 2 : ℝ) * q.2 1 - (1 / 2 : ℝ) * q.2 1 ^ 2 :=
      funext fun q ↦ by dsimp [Δ]; rw [hdx_eq]
    rw [hΔ_simp]
    simp (discharger := fun_prop (disch := assumption)) only
      [dspace_sub, dspace_const_mul, dspace_pow2, dspace_spaceCoord_self]
    rw [show p.2 1 = 0 from rfl]; ring
  rw [cl17_identity hφ_at, divSpacetime_three, divSpacetime_three,
    hsplit, dspace_add hy₁₇ hΔ_diff, hdy_Δ]
  linarith

/-! ### Conservation Law CL18 (Table 6) -/

/-- Multiplier $\Lambda^{[18]} = u_z = \phi_z$ in Table 6. -/
noncomputable def cl18Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dspace φ 2 p

theorem cl18Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl18Multiplier φ p = dspace φ 2 p := by rfl

/-- Temporal flux $\Sigma_{18}^{[t]} = \phi_t \phi_z$ in Table 6. -/
noncomputable def cl18FluxT (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dt φ p * dspace φ 2 p

theorem cl18FluxT_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl18FluxT φ p = dt φ p * dspace φ 2 p := by rfl

/-- Spatial $x$-flux $\Sigma_{18}^{[x]} = -\phi_x \phi_z$ in Table 6. -/
noncomputable def cl18FluxX (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dspace φ 0 p * dspace φ 2 p

theorem cl18FluxX_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl18FluxX φ p = -dspace φ 0 p * dspace φ 2 p := by rfl

/-- Spatial $y$-flux $\Sigma_{18}^{[y]}$ in Table 6 (`u_z` denotes $\phi_z$). -/
noncomputable def cl18FluxY (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  c * p.2 1 * φ p ^ 3 * dspace φ 2 p + m ^ 2 * p.2 1 * φ p * dspace φ 2 p -
    dspace φ 1 p * dspace φ 2 p

theorem cl18FluxY_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl18FluxY m c φ p = c * p.2 1 * φ p ^ 3 * dspace φ 2 p +
      m ^ 2 * p.2 1 * φ p * dspace φ 2 p - dspace φ 1 p * dspace φ 2 p := by rfl

/-- Spatial $z$-flux $\Sigma_{18}^{[z]}$ in Table 6. -/
noncomputable def cl18FluxZ (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 2 : ℝ) * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * dspace φ 2 p ^ 2 -
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
    c * p.2 1 * φ p ^ 3 * dspace φ 1 p - m ^ 2 * p.2 1 * φ p * dspace φ 1 p

theorem cl18FluxZ_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl18FluxZ m c φ p = (1 / 2 : ℝ) * dspace φ 1 p ^ 2 - (1 / 2 : ℝ) * dspace φ 2 p ^ 2 -
      (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 0 p ^ 2 -
      c * p.2 1 * φ p ^ 3 * dspace φ 1 p - m ^ 2 * p.2 1 * φ p * dspace φ 1 p := by rfl

theorem cl18_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl18Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl18FluxT φ) ![cl18FluxX φ, cl18FluxY m c φ, cl18FluxZ m c φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl18Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl18FluxT_def φ), funext (cl18FluxX_def φ),
    funext (cl18FluxY_def m c φ), funext (cl18FluxZ_def m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_mul, dspace_add, dspace_sub, dspace_neg, dspace_const_mul, dspace_mul,
      dspace_pow2, dspace_pow3, dspace_spaceCoord_self, dspace_spaceCoord_12]
  simp only [dspace_dt_comm hφ, dspace_dspace_20 hφ, dspace_dspace_21 hφ]
  ring

theorem cl18_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl18FluxT φ) ![cl18FluxX φ, cl18FluxY m c φ, cl18FluxZ m c φ] p = 0 := by
  rw [← cl18_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-! ### Conservation Law CL19 (Table 6: Printed Erratum, Counterexample, and Sharp Repair) -/

/-- Multiplier $\Lambda^{[19]} = \phi_t$ in Table 6. -/
noncomputable def cl19Multiplier (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  dt φ p

theorem cl19Multiplier_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19Multiplier φ p = dt φ p := by rfl

/-- Temporal flux $\Sigma_{19}^{[t]}$ in Table 6 (`u_x` denotes $\phi_x$). -/
noncomputable def cl19FluxT (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
    (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2 +
    (1 / 2 : ℝ) * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * dspace φ 2 p ^ 2

theorem cl19FluxT_def (m c : ℝ) (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19FluxT m c φ p = (1 / 4 : ℝ) * c * φ p ^ 4 + (1 / 2 : ℝ) * m ^ 2 * φ p ^ 2 +
      (1 / 2 : ℝ) * dt φ p ^ 2 + (1 / 2 : ℝ) * dspace φ 1 p ^ 2 +
      (1 / 2 : ℝ) * dspace φ 0 p ^ 2 + (1 / 2 : ℝ) * dspace φ 2 p ^ 2 := by rfl

/-- Spatial $x$-flux $\Sigma_{19}^{[x]} = -\phi_t \phi_x$ in Table 6. -/
noncomputable def cl19FluxX (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dt φ p * dspace φ 0 p

theorem cl19FluxX_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19FluxX φ p = -dt φ p * dspace φ 0 p := by rfl

/-- Printed spatial $y$-flux $\Sigma_{19,\text{printed}}^{[y]} = -\phi_t \phi_x$ in Table 6,
duplicating $\Sigma_{19}^{[x]}$ instead of $-\phi_t \phi_y$. -/
noncomputable def cl19FluxYPrinted (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dt φ p * dspace φ 0 p

theorem cl19FluxYPrinted_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19FluxYPrinted φ p = -dt φ p * dspace φ 0 p := by rfl

/-- Repaired spatial $y$-flux $\Sigma_{19}^{[y]} = -\phi_t \phi_y$ in Table 6. -/
noncomputable def cl19FluxY (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dt φ p * dspace φ 1 p

theorem cl19FluxY_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19FluxY φ p = -dt φ p * dspace φ 1 p := by rfl

/-- Spatial $z$-flux $\Sigma_{19}^{[z]} = -\phi_t \phi_z$ in Table 6. -/
noncomputable def cl19FluxZ (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  -dt φ p * dspace φ 2 p

theorem cl19FluxZ_def (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    cl19FluxZ φ p = -dt φ p * dspace φ 2 p := by rfl

theorem cl19_identity {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    cl19Multiplier φ p * phi4Residual 3 m c φ p =
      divSpacetime 3 (cl19FluxT m c φ) ![cl19FluxX φ, cl19FluxY φ, cl19FluxZ φ] p := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  rw [cl19Multiplier_def, phi4Residual_def, dalembert_three, divSpacetime_three,
    funext (cl19FluxT_def m c φ), funext (cl19FluxX_def φ),
    funext (cl19FluxY_def φ), funext (cl19FluxZ_def φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dt_pow2, dt_pow4, dspace_neg, dspace_mul]
  simp only [dspace_dt_comm hφ]
  ring

theorem cl19_conserved {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (cl19FluxT m c φ) ![cl19FluxX φ, cl19FluxY φ, cl19FluxZ φ] p = 0 := by
  rw [← cl19_identity hφ, (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the literal printed `CL19` entry in Table 6 fails Eq. `(23)`
for every choice of parameters `(m, c)`. -/
theorem cl19_printed_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.1 * q.2 1
    let p : MinkowskiSpace 3 := (1, 0)
    ContDiff ℝ 2 φ ∧
      cl19Multiplier φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (cl19FluxT m c φ)
          ![cl19FluxX φ, cl19FluxYPrinted φ, cl19FluxZ φ] p := by
  intro φ p
  have ⟨hφ, hdt_eq, hdy_eq, hdj⟩ := derivs_prod_t_space 1
  refine ⟨hφ, ?_⟩
  have hφ_at : ContDiffAt ℝ 2 φ p := hφ.contDiffAt
  have hdx_eq : dspace φ 0 = fun _ ↦ 0 := hdj 0 (by decide)
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ_at
  let Δ : MinkowskiSpace 3 → ℝ := fun q ↦ dt φ q * dspace φ 1 q - dt φ q * dspace φ 0 q
  have hsplit : cl19FluxYPrinted φ = fun q ↦ cl19FluxY φ q + Δ q :=
    funext fun q ↦ by rw [cl19FluxYPrinted_def, cl19FluxY_def]; dsimp [Δ]; ring
  have hy₁₉ : DifferentiableAt ℝ (cl19FluxY φ) p := by
    rw [funext (cl19FluxY_def φ)]; fun_prop (disch := assumption)
  have hΔ_diff : DifferentiableAt ℝ Δ p := by dsimp [Δ]; fun_prop (disch := assumption)
  have hdy_Δ : dspace Δ 1 p = 1 := by
    have hΔ_simp : Δ = fun q ↦ q.2 1 * q.1 := funext fun q ↦ by
      dsimp [Δ]; rw [hdt_eq, hdx_eq, hdy_eq]; ring
    rw [hΔ_simp, dspace_mul (diffAt_spaceCoord (1 : Fin 3) p) (diffAt_timeCoord p),
      dspace_spaceCoord_self, dspace_timeCoord, show p.1 = 1 from rfl]; ring
  rw [cl19_identity hφ_at, divSpacetime_three, divSpacetime_three,
    hsplit, dspace_add hy₁₉ hΔ_diff, hdy_Δ]
  linarith

/-! ### General 10-Parameter Multiplier Family (Equation `(24)`) -/

/-- Verbatim printed 10-parameter multiplier family in Eq. `(24)` (`u_t` denotes $\phi_t$),
whose `κ₁₁` and `κ₁₃` terms give `+κ₁₁ z φ_y + κ₁₁ y φ_z` and `+κ₁₃ z φ_x + κ₁₃ x φ_z`
rather than `κ₁₁ (-z φ_y + y φ_z)` and `κ₁₃ (-z φ_x + x φ_z)`. -/
noncomputable def clFamily3DMultiplierPrinted (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (κ₁₂ * p.2 1 + κ₁₄ * p.2 0 + κ₁₅ * p.2 2 + κ₁₉) * dt φ p +
    (κ₁₀ * p.2 1 + κ₁₃ * p.2 2 + κ₁₄ * p.1 + κ₁₆) * dspace φ 0 p -
    (κ₁₀ * p.2 0 - κ₁₁ * p.2 2 - κ₁₂ * p.1 - κ₁₇) * dspace φ 1 p +
    (κ₁₁ * p.2 1 + κ₁₃ * p.2 0 + κ₁₅ * p.1 + κ₁₈) * dspace φ 2 p

theorem clFamily3DMultiplierPrinted_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DMultiplierPrinted κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ φ p =
      (κ₁₂ * p.2 1 + κ₁₄ * p.2 0 + κ₁₅ * p.2 2 + κ₁₉) * dt φ p +
        (κ₁₀ * p.2 1 + κ₁₃ * p.2 2 + κ₁₄ * p.1 + κ₁₆) * dspace φ 0 p -
        (κ₁₀ * p.2 0 - κ₁₁ * p.2 2 - κ₁₂ * p.1 - κ₁₇) * dspace φ 1 p +
        (κ₁₁ * p.2 1 + κ₁₃ * p.2 0 + κ₁₅ * p.1 + κ₁₈) * dspace φ 2 p := by rfl

/-- Repaired 10-parameter multiplier family for Eq. `(24)` matching `CL10`–`CL19`. -/
noncomputable def clFamily3DMultiplier (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  (κ₁₂ * p.2 1 + κ₁₄ * p.2 0 + κ₁₅ * p.2 2 + κ₁₉) * dt φ p +
    (κ₁₀ * p.2 1 - κ₁₃ * p.2 2 + κ₁₄ * p.1 + κ₁₆) * dspace φ 0 p -
    (κ₁₀ * p.2 0 + κ₁₁ * p.2 2 - κ₁₂ * p.1 - κ₁₇) * dspace φ 1 p +
    (κ₁₁ * p.2 1 + κ₁₃ * p.2 0 + κ₁₅ * p.1 + κ₁₈) * dspace φ 2 p

theorem clFamily3DMultiplier_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DMultiplier κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ φ p =
      (κ₁₂ * p.2 1 + κ₁₄ * p.2 0 + κ₁₅ * p.2 2 + κ₁₉) * dt φ p +
        (κ₁₀ * p.2 1 - κ₁₃ * p.2 2 + κ₁₄ * p.1 + κ₁₆) * dspace φ 0 p -
        (κ₁₀ * p.2 0 + κ₁₁ * p.2 2 - κ₁₂ * p.1 - κ₁₇) * dspace φ 1 p +
        (κ₁₁ * p.2 1 + κ₁₃ * p.2 0 + κ₁₅ * p.1 + κ₁₈) * dspace φ 2 p := by rfl

theorem clFamily3DMultiplier_eq_linearCombination
    (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DMultiplier κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ φ p =
      κ₁₀ * cl10Multiplier φ p + κ₁₁ * cl11Multiplier φ p + κ₁₂ * cl12Multiplier φ p +
        κ₁₃ * cl13Multiplier φ p + κ₁₄ * cl14Multiplier φ p + κ₁₅ * cl15Multiplier φ p +
        κ₁₆ * cl16Multiplier φ p + κ₁₇ * cl17Multiplier φ p + κ₁₈ * cl18Multiplier φ p +
        κ₁₉ * cl19Multiplier φ p := by
  rw [clFamily3DMultiplier_def, cl10Multiplier_def, cl11Multiplier_def, cl12Multiplier_def,
    cl13Multiplier_def, cl14Multiplier_def, cl15Multiplier_def, cl16Multiplier_def,
    cl17Multiplier_def, cl18Multiplier_def, cl19Multiplier_def]
  ring

/-- Temporal flux for the 10-parameter $(3+1)$-dimensional family Eq. `(24)`. -/
noncomputable def clFamily3DFluxT (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  κ₁₀ * cl10FluxT φ p + κ₁₁ * cl11FluxT φ p + κ₁₂ * cl12FluxT m c φ p + κ₁₃ * cl13FluxT φ p +
    κ₁₄ * cl14FluxT m c φ p + κ₁₅ * cl15FluxT m c φ p + κ₁₆ * cl16FluxT φ p +
    κ₁₇ * cl17FluxT φ p + κ₁₈ * cl18FluxT φ p + κ₁₉ * cl19FluxT m c φ p

theorem clFamily3DFluxT_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DFluxT κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ p = κ₁₀ * cl10FluxT φ p +
      κ₁₁ * cl11FluxT φ p + κ₁₂ * cl12FluxT m c φ p + κ₁₃ * cl13FluxT φ p +
      κ₁₄ * cl14FluxT m c φ p + κ₁₅ * cl15FluxT m c φ p + κ₁₆ * cl16FluxT φ p +
      κ₁₇ * cl17FluxT φ p + κ₁₈ * cl18FluxT φ p + κ₁₉ * cl19FluxT m c φ p := by rfl

/-- Spatial $x$-flux for the 10-parameter $(3+1)$-dimensional family Eq. `(24)`. -/
noncomputable def clFamily3DFluxX (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  κ₁₀ * cl10FluxX m c φ p + κ₁₁ * cl11FluxX m c φ p + κ₁₂ * cl12FluxX m c φ p +
    κ₁₃ * cl13FluxX m c φ p + κ₁₄ * cl14FluxX m c φ p + κ₁₅ * cl15FluxX φ p +
    κ₁₆ * cl16FluxX m c φ p + κ₁₇ * cl17FluxX m c φ p + κ₁₈ * cl18FluxX φ p +
    κ₁₉ * cl19FluxX φ p

theorem clFamily3DFluxX_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DFluxX κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ p =
      κ₁₀ * cl10FluxX m c φ p + κ₁₁ * cl11FluxX m c φ p + κ₁₂ * cl12FluxX m c φ p +
      κ₁₃ * cl13FluxX m c φ p + κ₁₄ * cl14FluxX m c φ p + κ₁₅ * cl15FluxX φ p +
      κ₁₆ * cl16FluxX m c φ p + κ₁₇ * cl17FluxX m c φ p + κ₁₈ * cl18FluxX φ p +
      κ₁₉ * cl19FluxX φ p := by rfl

/-- Spatial $y$-flux for the 10-parameter $(3+1)$-dimensional family Eq. `(24)`. -/
noncomputable def clFamily3DFluxY (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  κ₁₀ * cl10FluxY m c φ p + κ₁₁ * cl11FluxY m c φ p + κ₁₂ * cl12FluxY m c φ p +
    κ₁₃ * cl13FluxY m c φ p + κ₁₄ * cl14FluxY φ p + κ₁₅ * cl15FluxY m c φ p +
    κ₁₆ * cl16FluxY φ p + κ₁₇ * cl17FluxY m c φ p + κ₁₈ * cl18FluxY m c φ p +
    κ₁₉ * cl19FluxY φ p

theorem clFamily3DFluxY_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DFluxY κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ p =
      κ₁₀ * cl10FluxY m c φ p + κ₁₁ * cl11FluxY m c φ p + κ₁₂ * cl12FluxY m c φ p +
      κ₁₃ * cl13FluxY m c φ p + κ₁₄ * cl14FluxY φ p + κ₁₅ * cl15FluxY m c φ p +
      κ₁₆ * cl16FluxY φ p + κ₁₇ * cl17FluxY m c φ p + κ₁₈ * cl18FluxY m c φ p +
      κ₁₉ * cl19FluxY φ p := by rfl

/-- Spatial $z$-flux for the 10-parameter $(3+1)$-dimensional family Eq. `(24)`. -/
noncomputable def clFamily3DFluxZ (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) : ℝ :=
  κ₁₀ * cl10FluxZ φ p + κ₁₁ * cl11FluxZ m c φ p + κ₁₂ * cl12FluxZ φ p +
    κ₁₃ * cl13FluxZ m c φ p + κ₁₄ * cl14FluxZ φ p + κ₁₅ * cl15FluxZ m c φ p +
    κ₁₆ * cl16FluxZ φ p + κ₁₇ * cl17FluxZ φ p + κ₁₈ * cl18FluxZ m c φ p +
    κ₁₉ * cl19FluxZ φ p

theorem clFamily3DFluxZ_def (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c : ℝ)
    (φ : MinkowskiSpace 3 → ℝ) (p : MinkowskiSpace 3) :
    clFamily3DFluxZ κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ p = κ₁₀ * cl10FluxZ φ p +
      κ₁₁ * cl11FluxZ m c φ p + κ₁₂ * cl12FluxZ φ p + κ₁₃ * cl13FluxZ m c φ p +
      κ₁₄ * cl14FluxZ φ p + κ₁₅ * cl15FluxZ m c φ p + κ₁₆ * cl16FluxZ φ p +
      κ₁₇ * cl17FluxZ φ p + κ₁₈ * cl18FluxZ m c φ p + κ₁₉ * cl19FluxZ φ p := by rfl

private theorem diffAt_clFluxes (m c : ℝ) {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) :
    (DifferentiableAt ℝ (cl10FluxT φ) p ∧ DifferentiableAt ℝ (cl10FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl10FluxY m c φ) p ∧ DifferentiableAt ℝ (cl10FluxZ φ) p) ∧
    (DifferentiableAt ℝ (cl11FluxT φ) p ∧ DifferentiableAt ℝ (cl11FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl11FluxY m c φ) p ∧ DifferentiableAt ℝ (cl11FluxZ m c φ) p) ∧
    (DifferentiableAt ℝ (cl12FluxT m c φ) p ∧ DifferentiableAt ℝ (cl12FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl12FluxY m c φ) p ∧ DifferentiableAt ℝ (cl12FluxZ φ) p) ∧
    (DifferentiableAt ℝ (cl13FluxT φ) p ∧ DifferentiableAt ℝ (cl13FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl13FluxY m c φ) p ∧ DifferentiableAt ℝ (cl13FluxZ m c φ) p) ∧
    (DifferentiableAt ℝ (cl14FluxT m c φ) p ∧ DifferentiableAt ℝ (cl14FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl14FluxY φ) p ∧ DifferentiableAt ℝ (cl14FluxZ φ) p) ∧
    (DifferentiableAt ℝ (cl15FluxT m c φ) p ∧ DifferentiableAt ℝ (cl15FluxX φ) p ∧
      DifferentiableAt ℝ (cl15FluxY m c φ) p ∧ DifferentiableAt ℝ (cl15FluxZ m c φ) p) ∧
    (DifferentiableAt ℝ (cl16FluxT φ) p ∧ DifferentiableAt ℝ (cl16FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl16FluxY φ) p ∧ DifferentiableAt ℝ (cl16FluxZ φ) p) ∧
    (DifferentiableAt ℝ (cl17FluxT φ) p ∧ DifferentiableAt ℝ (cl17FluxX m c φ) p ∧
      DifferentiableAt ℝ (cl17FluxY m c φ) p ∧ DifferentiableAt ℝ (cl17FluxZ φ) p) ∧
    (DifferentiableAt ℝ (cl18FluxT φ) p ∧ DifferentiableAt ℝ (cl18FluxX φ) p ∧
      DifferentiableAt ℝ (cl18FluxY m c φ) p ∧ DifferentiableAt ℝ (cl18FluxZ m c φ) p) ∧
    (DifferentiableAt ℝ (cl19FluxT m c φ) p ∧ DifferentiableAt ℝ (cl19FluxX φ) p ∧
      DifferentiableAt ℝ (cl19FluxY φ) p ∧ DifferentiableAt ℝ (cl19FluxZ φ) p) := by
  have ⟨ht, hx, hy, hz, h0, hdt, hdx, hdy, hdz⟩ := diffAt_coords_and_derivs hφ
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩,
    ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
    (first | rw [funext (cl10FluxT_def φ)] | rw [funext (cl10FluxX_def m c φ)] |
      rw [funext (cl10FluxY_def m c φ)] | rw [funext (cl10FluxZ_def φ)] |
      rw [funext (cl11FluxT_def φ)] | rw [funext (cl11FluxX_def m c φ)] |
      rw [funext (cl11FluxY_def m c φ)] | rw [funext (cl11FluxZ_def m c φ)] |
      rw [funext (cl12FluxT_def m c φ)] | rw [funext (cl12FluxX_def m c φ)] |
      rw [funext (cl12FluxY_def m c φ)] | rw [funext (cl12FluxZ_def φ)] |
      rw [funext (cl13FluxT_def φ)] | rw [funext (cl13FluxX_def m c φ)] |
      rw [funext (cl13FluxY_def m c φ)] | rw [funext (cl13FluxZ_def m c φ)] |
      rw [funext (cl14FluxT_def m c φ)] | rw [funext (cl14FluxX_def m c φ)] |
      rw [funext (cl14FluxY_def φ)] | rw [funext (cl14FluxZ_def φ)] |
      rw [funext (cl15FluxT_def m c φ)] | rw [funext (cl15FluxX_def φ)] |
      rw [funext (cl15FluxY_def m c φ)] | rw [funext (cl15FluxZ_def m c φ)] |
      rw [funext (cl16FluxT_def φ)] | rw [funext (cl16FluxX_def m c φ)] |
      rw [funext (cl16FluxY_def φ)] | rw [funext (cl16FluxZ_def φ)] |
      rw [funext (cl17FluxT_def φ)] | rw [funext (cl17FluxX_def m c φ)] |
      rw [funext (cl17FluxY_def m c φ)] | rw [funext (cl17FluxZ_def φ)] |
      rw [funext (cl18FluxT_def φ)] | rw [funext (cl18FluxX_def φ)] |
      rw [funext (cl18FluxY_def m c φ)] | rw [funext (cl18FluxZ_def m c φ)] |
      rw [funext (cl19FluxT_def m c φ)] | rw [funext (cl19FluxX_def φ)] |
      rw [funext (cl19FluxY_def φ)] | rw [funext (cl19FluxZ_def φ)]) <;>
    fun_prop (disch := assumption)

/-- Exact Eq. `(23)` divergence identity for the repaired 10-parameter family Eq. `(24)`. -/
theorem clFamily3D_identity (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3} (hφ : ContDiffAt ℝ 2 φ p) :
    clFamily3DMultiplier κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ φ p *
        phi4Residual 3 m c φ p =
      divSpacetime 3
        (clFamily3DFluxT κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ)
        ![clFamily3DFluxX κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ,
          clFamily3DFluxY κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ,
          clFamily3DFluxZ κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ] p := by
  have ⟨⟨ht₁₀, hx₁₀, hy₁₀, hz₁₀⟩, ⟨ht₁₁, hx₁₁, hy₁₁, hz₁₁⟩, ⟨ht₁₂, hx₁₂, hy₁₂, hz₁₂⟩,
    ⟨ht₁₃, hx₁₃, hy₁₃, hz₁₃⟩, ⟨ht₁₄, hx₁₄, hy₁₄, hz₁₄⟩, ⟨ht₁₅, hx₁₅, hy₁₅, hz₁₅⟩,
    ⟨ht₁₆, hx₁₆, hy₁₆, hz₁₆⟩, ⟨ht₁₇, hx₁₇, hy₁₇, hz₁₇⟩, ⟨ht₁₈, hx₁₈, hy₁₈, hz₁₈⟩,
    ⟨ht₁₉, hx₁₉, hy₁₉, hz₁₉⟩⟩ := diffAt_clFluxes m c hφ
  rw [clFamily3DMultiplier_eq_linearCombination, divSpacetime_three,
    funext (clFamily3DFluxT_def _ _ _ _ _ _ _ _ _ _ m c φ),
    funext (clFamily3DFluxX_def _ _ _ _ _ _ _ _ _ _ m c φ),
    funext (clFamily3DFluxY_def _ _ _ _ _ _ _ _ _ _ m c φ),
    funext (clFamily3DFluxZ_def _ _ _ _ _ _ _ _ _ _ m c φ)]
  simp (discharger := fun_prop (disch := assumption)) only
    [dt_add, dt_const_mul, dspace_add, dspace_const_mul]
  simp only [add_mul, mul_assoc, cl10_identity hφ, cl11_identity hφ, cl12_identity hφ,
    cl13_identity hφ, cl14_identity hφ, cl15_identity hφ, cl16_identity hφ, cl17_identity hφ,
    cl18_identity hφ, cl19_identity hφ, divSpacetime_three]
  ring

/-- 10-parameter conservation law Eq. `(24)` on solutions of `IsPhi4Sol 3 m c φ p`. -/
theorem clFamily3D_conserved (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    {m c : ℝ} {φ : MinkowskiSpace 3 → ℝ} {p : MinkowskiSpace 3}
    (hφ : ContDiffAt ℝ 2 φ p) (hsol : IsPhi4Sol 3 m c φ p) :
    divSpacetime 3 (clFamily3DFluxT κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ)
      ![clFamily3DFluxX κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ,
        clFamily3DFluxY κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ,
        clFamily3DFluxZ κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ m c φ] p = 0 := by
  rw [← clFamily3D_identity κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ hφ,
    (isPhi4Sol_iff 3 m c φ p).mp hsol, mul_zero]

/-- Counterexample showing that the `κ₁₁` branch of literal printed Eq. `(24)` fails Eq. `(23)`
for every choice of `(m, c)`. -/
theorem clFamily3D_printed_kappa11_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.2 1 + q.1 ^ 2
    let p : MinkowskiSpace 3 := (0, EuclideanSpace.single 2 1)
    ContDiff ℝ 2 φ ∧
      clFamily3DMultiplierPrinted 0 1 0 0 0 0 0 0 0 0 φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (clFamily3DFluxT 0 1 0 0 0 0 0 0 0 0 m c φ)
          ![clFamily3DFluxX 0 1 0 0 0 0 0 0 0 0 m c φ,
            clFamily3DFluxY 0 1 0 0 0 0 0 0 0 0 m c φ,
            clFamily3DFluxZ 0 1 0 0 0 0 0 0 0 0 m c φ] p := by
  intro φ p
  have ⟨hφ, _, hdy, hdj, hres⟩ := derivs_coord_add_tSq m c 1 p rfl (by simp [p])
  refine ⟨hφ, ?_⟩
  rw [← clFamily3D_identity 0 1 0 0 0 0 0 0 0 0 hφ.contDiffAt,
    clFamily3DMultiplierPrinted_def, clFamily3DMultiplier_def, hdy, hdj 2 (by decide), hres]
  rw [show p.2 2 = 1 by simp [p]]; norm_num

/-- Counterexample showing that the `κ₁₃` branch of literal printed Eq. `(24)` fails Eq. `(23)`
for every choice of `(m, c)`. -/
theorem clFamily3D_printed_kappa13_counterexample (m c : ℝ) :
    let φ : MinkowskiSpace 3 → ℝ := fun q ↦ q.2 0 + q.1 ^ 2
    let p : MinkowskiSpace 3 := (0, EuclideanSpace.single 2 1)
    ContDiff ℝ 2 φ ∧
      clFamily3DMultiplierPrinted 0 0 0 1 0 0 0 0 0 0 φ p * phi4Residual 3 m c φ p ≠
        divSpacetime 3 (clFamily3DFluxT 0 0 0 1 0 0 0 0 0 0 m c φ)
          ![clFamily3DFluxX 0 0 0 1 0 0 0 0 0 0 m c φ,
            clFamily3DFluxY 0 0 0 1 0 0 0 0 0 0 m c φ,
            clFamily3DFluxZ 0 0 0 1 0 0 0 0 0 0 m c φ] p := by
  intro φ p
  have ⟨hφ, _, hdx, hdj, hres⟩ := derivs_coord_add_tSq m c 0 p rfl (by simp [p])
  refine ⟨hφ, ?_⟩
  rw [← clFamily3D_identity 0 0 0 1 0 0 0 0 0 0 hφ.contDiffAt,
    clFamily3DMultiplierPrinted_def, clFamily3DMultiplier_def, hdx, hdj 2 (by decide), hres]
  rw [show p.2 2 = 1 by simp [p]]; norm_num

/-- Linear independence of the ten $(3+1)$-dimensional multipliers `CL10`–`CL19`. -/
theorem clFamily3D_linearIndependent
    (κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ : ℝ)
    (h : ∀ φ p, clFamily3DMultiplier κ₁₀ κ₁₁ κ₁₂ κ₁₃ κ₁₄ κ₁₅ κ₁₆ κ₁₇ κ₁₈ κ₁₉ φ p = 0) :
    κ₁₀ = 0 ∧ κ₁₁ = 0 ∧ κ₁₂ = 0 ∧ κ₁₃ = 0 ∧ κ₁₄ = 0 ∧
      κ₁₅ = 0 ∧ κ₁₆ = 0 ∧ κ₁₇ = 0 ∧ κ₁₈ = 0 ∧ κ₁₉ = 0 := by
  have h₁₆ := h (fun q : MinkowskiSpace 3 ↦ q.2 0) 0
  have h₁₇ := h (fun q : MinkowskiSpace 3 ↦ q.2 1) 0
  have h₁₈ := h (fun q : MinkowskiSpace 3 ↦ q.2 2) 0
  have h₁₉ := h (fun q : MinkowskiSpace 3 ↦ q.1) 0
  have h₁₀ := h (fun q : MinkowskiSpace 3 ↦ q.2 0) (0, EuclideanSpace.single 1 1)
  have h₁₁ := h (fun q : MinkowskiSpace 3 ↦ q.2 2) (0, EuclideanSpace.single 1 1)
  have h₁₂ := h (fun q : MinkowskiSpace 3 ↦ q.1) (0, EuclideanSpace.single 1 1)
  have h₁₃ := h (fun q : MinkowskiSpace 3 ↦ q.2 2) (0, EuclideanSpace.single 0 1)
  have h₁₄ := h (fun q : MinkowskiSpace 3 ↦ q.1) (0, EuclideanSpace.single 0 1)
  have h₁₅ := h (fun q : MinkowskiSpace 3 ↦ q.1) (0, EuclideanSpace.single 2 1)
  simp only [clFamily3DMultiplier_def, dt_timeCoord, dspace_timeCoord, dt_spaceCoord,
    dspace_spaceCoord_self, dspace_spaceCoord_01, dspace_spaceCoord_02, dspace_spaceCoord_10,
    dspace_spaceCoord_12, dspace_spaceCoord_20, dspace_spaceCoord_21,
    Prod.fst_zero, Prod.snd_zero, PiLp.zero_apply, PiLp.single_apply, ite_true,
    show (0 : Fin 3) ≠ 1 by decide, show (1 : Fin 3) ≠ 0 by decide,
    show (0 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 0 by decide,
    show (1 : Fin 3) ≠ 2 by decide, show (2 : Fin 3) ≠ 1 by decide,
    ite_false] at h₁₆ h₁₇ h₁₈ h₁₉ h₁₀ h₁₁ h₁₂ h₁₃ h₁₄ h₁₅
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith⟩

end Papers.arxiv_2305_09338

end
