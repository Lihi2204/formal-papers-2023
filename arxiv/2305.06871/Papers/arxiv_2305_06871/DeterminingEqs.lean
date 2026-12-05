module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roman Kozlov, "Conservation laws of mean
   field games equations", arXiv:2305.06871 (v1), https://arxiv.org/abs/2305.06871. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_06871.Defs
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.Convex.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.CompMul
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Topology
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Equivalence Transformations, Determining Equations, and Classifying ODE

Formalizes Section 4's equivalence transformations and Hamiltonian normal-form reductions,
Remark 4.3 on scaling vs. density normalization, Appendix B's preliminary analysis of the
determining equations, the reduced determining system (I)–(IV), and the complete seven-family
classification of solutions to the fourth-order Hamiltonian classifying ODE.

Corresponds to Section 4 (`\ref{transformation_1}`–`\ref{transformation_4}`,
`\ref{form_2}`–`\ref{form_5}`, `\ref{form_2_mod}`–`\ref{form_5_mod}`), Remark 4.3, and
Appendix B of Roman Kozlov, *Conservation laws of mean field games
equations* (`arXiv:2305.06871v1`, `main.tex`).
-/

namespace Papers.arxiv_2305_06871

public section

/-! ### Shared Calculus Helpers -/

private lemma deriv_eq_of_eqOn {f g : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (hOpen : IsOpen I) (hz : z ∈ I)
    (h : ∀ y ∈ I, f y = g y) : deriv f z = deriv g z :=
  Filter.EventuallyEq.deriv_eq (Filter.eventually_of_mem (hOpen.mem_nhds hz) h)

private lemma deriv_zero_of_eqOn {f : ℝ → ℝ} {I : Set ℝ} {z : ℝ} (hOpen : IsOpen I) (hz : z ∈ I)
    (h : ∀ y ∈ I, f y = 0) : deriv f z = 0 := by
  rw [deriv_eq_of_eqOn (g := fun _ ↦ 0) hOpen hz h, deriv_const]

private lemma contDiffOn_hasDerivAt {g : ℝ → ℝ} {I : Set ℝ} {z : ℝ} {n : WithTop ℕ∞}
    (hI : IsOpen I) (hg : ContDiffOn ℝ n g I) (hn : n ≠ 0) (hz : z ∈ I) :
    HasDerivAt g (deriv g z) z :=
  ((hg.differentiableOn hn).differentiableAt (hI.mem_nhds hz)).hasDerivAt

private lemma hasDerivAt_const_mul (a x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma hasDerivAt_affine (a b x : ℝ) : HasDerivAt (fun y : ℝ ↦ a * y + b) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma hasDerivAt_const_add_mul (b a x : ℝ) : HasDerivAt (fun y : ℝ ↦ b + a * y) a x := by
  simpa using (hasDerivAt_id x).const_mul a
private lemma hasDerivAt_shift (q x : ℝ) : HasDerivAt (fun y : ℝ ↦ y + q) 1 x := by
  simpa using (hasDerivAt_id x).add_const q

/-! ### Part 1: Equivalence Transformations and Hamiltonian Simplifications -/

/-- Equivalence transformation (1): linear-in-`x` shift `ū(t, x) = u(t, x) + A x`. -/
def equivTrans1 (A : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u q + A * q.2

/-- Equivalence transformation (2): linear-in-`t` shift `ū(t, x) = u(t, x) + B t`. -/
def equivTrans2 (B : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u q + B * q.1

/-- Equivalence transformation (3): Galilean shear `ū(t, x) = u(t, x - h₁ t)`. -/
def equivTrans3 (h1 : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ := u (q.1, q.2 - h1 * q.1)

/-- Equivalence transformation (4) on `u`: scaling `ū(t, x) = C₃ u(t / C₁, x / C₂)`. -/
noncomputable def equivTrans4 (C1 C2 C3 : ℝ) (u : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  C3 * u (q.1 / C1, q.2 / C2)

/-- Equivalence transformation (4) on `m`: scaling `m̄(t, x) = C₄ m(t / C₁, x / C₂)`. -/
noncomputable def equivTrans4M (C1 C2 C4 : ℝ) (m : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  C4 * m (q.1 / C1, q.2 / C2)

/-- Combined action of equivalence transformations (1)–(4) on a Hamiltonian `H`. -/
noncomputable def equivTransH (A c1 B C1 C2 C3 : ℝ) (H : ℝ → ℝ) (z : ℝ) : ℝ :=
  (C3 / C1) * (H ((C2 / C3) * z - A) - c1 * ((C2 / C3) * z) + B)

@[simp] lemma equivTrans1_apply (A u q) : equivTrans1 A u q = u q + A * q.2 := by rfl
@[simp] lemma equivTrans2_apply (B u q) : equivTrans2 B u q = u q + B * q.1 := by rfl
@[simp] lemma equivTrans3_apply (h1 u q) : equivTrans3 h1 u q = u (q.1, q.2 - h1 * q.1) := by rfl
@[simp] lemma equivTrans4_apply (C1 C2 C3 u q) :
    equivTrans4 C1 C2 C3 u q = C3 * u (q.1 / C1, q.2 / C2) := by rfl
@[simp] lemma equivTrans4M_apply (C1 C2 C4 m q) :
    equivTrans4M C1 C2 C4 m q = C4 * m (q.1 / C1, q.2 / C2) := by rfl
@[simp] lemma equivTransH_apply (A c1 B C1 C2 C3 H z) :
    equivTransH A c1 B C1 C2 C3 H z =
      (C3 / C1) * (H ((C2 / C3) * z - A) - c1 * ((C2 / C3) * z) + B) := by rfl

private lemma diffAt_t_slice {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {t x : ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) (hq : (t, x) ∈ U) : DifferentiableAt ℝ (fun t' : ℝ ↦ g (t', x)) t :=
  ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).comp t
    (differentiableAt_id.prodMk (differentiableAt_const x))

private lemma diffAt_x_slice {g : ℝ × ℝ → ℝ} {U : Set (ℝ × ℝ)} {t x : ℝ} (hU : IsOpen U)
    (hg : ContDiffOn ℝ 2 g U) (hq : (t, x) ∈ U) : DifferentiableAt ℝ (fun x' : ℝ ↦ g (t, x')) x :=
  ((hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)

/-- Equivalence transformation (1) maps MFG solutions for `H` to MFG solutions for `H(· - A)`. -/
theorem equivTrans1_preserves_mfg {ε A : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U) (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ H (z - A)) f U ((fun z ↦ z - A) ⁻¹' I_H) I_f (equivTrans1 A u) m := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  refine isMfgSolution_iff.mpr
    ⟨hu.add (contDiffOn_const.mul contDiffOn_snd), hm, fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t, x) hq with ⟨hIH, hIf, hF1, hF2⟩
  rw [mfgF1_apply] at hF1; rw [mfgF2_apply] at hF2
  have hpt : pt (equivTrans1 A u) (t, x) = pt u (t, x) :=
    (pt_apply _ t x).trans ((deriv_add_const (A * x)).trans (pt_apply u t x).symm)
  have hpx_at : ∀ x', (t, x') ∈ U → px (equivTrans1 A u) (t, x') = px u (t, x') + A :=
    fun x' hx' ↦ by
      rw [px_apply, px_apply]
      exact ((diffAt_x_slice hU hu hx').hasDerivAt.add (hasDerivAt_const_mul A x')).deriv
  have hpx : px (equivTrans1 A u) (t, x) = px u (t, x) + A := hpx_at x hq
  have hpxx : pxx (equivTrans1 A u) (t, x) = pxx u (t, x) := by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, Filter.EventuallyEq.deriv_eq
      (Filter.Eventually.mono ((continuousAt_const.prodMk continuousAt_id).preimage_mem_nhds
        (hU.mem_nhds hq)) hpx_at), deriv_add_const]
  have hdH : deriv (fun z ↦ H (z - A)) = fun z ↦ deriv H (z - A) :=
    funext fun z ↦ deriv_comp_sub_const H A z
  refine ⟨by simpa [hpx] using hIH, hIf,
    by simp only [mfgF1_apply, hpt, hpx, hpxx, add_sub_cancel_right]; exact hF1, ?_⟩
  simp only [mfgF2_apply, hpx, hpxx, hdH, add_sub_cancel_right]
  rw [deriv_comp_sub_const (deriv H) A (px u (t, x) + A), add_sub_cancel_right]; exact hF2

/-- Equivalence transformation (2) shifts the Hamiltonian by `+ B`: `H̄(z) = H(z) + B`. -/
theorem equivTrans2_preserves_mfg {ε B : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U) (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ H z + B) f U I_H I_f (equivTrans2 B u) m := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  refine isMfgSolution_iff.mpr
    ⟨hu.add (contDiffOn_const.mul contDiffOn_fst), hm, fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t, x) hq with ⟨hIH, hIf, hF1, hF2⟩
  rw [mfgF1_apply] at hF1; rw [mfgF2_apply] at hF2
  have hpt : pt (equivTrans2 B u) (t, x) = pt u (t, x) + B := by
    rw [pt_apply, pt_apply]
    exact ((diffAt_t_slice hU hu hq).hasDerivAt.add (hasDerivAt_const_mul B t)).deriv
  have hpx_all : ∀ x', px (equivTrans2 B u) (t, x') = px u (t, x') := fun x' ↦
    (px_apply _ t x').trans ((deriv_add_const (B * t)).trans (px_apply u t x').symm)
  have hpxx : pxx (equivTrans2 B u) (t, x) = pxx u (t, x) := by
    rw [pxx_apply, pxx_apply, px_apply, px_apply]; exact congrArg (deriv · x) (funext hpx_all)
  have hdH : deriv (fun z ↦ H z + B) = deriv H := funext fun _ ↦ deriv_add_const B
  exact ⟨by rw [hpx_all]; exact hIH, hIf,
    by simp only [mfgF1_apply, hpt, hpx_all, hpxx]; linarith,
    by simp only [mfgF2_apply, hpx_all, hpxx, hdH]; exact hF2⟩

/-- Equivalence transformation (2) equivalently shifts the coupling by `- B`: `f̄(m) = f(m) - B`. -/
theorem equivTrans2_preserves_mfg_f {ε B : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U) (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε H (fun y ↦ f y - B) U I_H I_f (equivTrans2 B u) m := by
  rcases isMfgSolution_iff.mp (equivTrans2_preserves_mfg (B := B) hU hSol) with ⟨hu, hm, hEq⟩
  refine isMfgSolution_iff.mpr ⟨hu, hm, fun q hq ↦ ?_⟩
  rcases hEq q hq with ⟨hIH, hIf, hF1, hF2⟩
  have hdH : deriv (fun z ↦ H z + B) = deriv H := funext fun _ ↦ deriv_add_const B
  exact ⟨hIH, hIf, by simp only [mfgF1_apply] at hF1 ⊢; linarith,
    by simp only [mfgF2_apply, hdH] at hF2 ⊢; exact hF2⟩

private lemma equivTrans3_derivs {h1 t x : ℝ} {U : Set (ℝ × ℝ)} {g : ℝ × ℝ → ℝ}
    (hU : IsOpen U) (hg : ContDiffOn ℝ 2 g U) (hq : (t, x - h1 * t) ∈ U) :
    pt (equivTrans3 h1 g) (t, x) = pt g (t, x - h1 * t) - h1 * px g (t, x - h1 * t) ∧
    px (equivTrans3 h1 g) (t, x) = px g (t, x - h1 * t) ∧
    pxx (equivTrans3 h1 g) (t, x) = pxx g (t, x - h1 * t) := by
  have hdiff : DifferentiableAt ℝ g (t, x - h1 * t) :=
    (hg.contDiffAt (hU.mem_nhds hq)).differentiableAt (by simp)
  have hpt : pt (equivTrans3 h1 g) (t, x) = pt g (t, x - h1 * t) - h1 * px g (t, x - h1 * t) := by
    have hsub : HasDerivAt (fun t' : ℝ ↦ x - h1 * t') (-h1) t := by
      rw [show (fun t' : ℝ ↦ x - h1 * t') = fun t' ↦ x + (-h1) * t' from funext fun _ ↦ by ring]
      exact hasDerivAt_const_add_mul x (-h1) t
    have hcomp : deriv (fun t' : ℝ ↦ g (t', x - h1 * t')) t =
        fderiv ℝ g (t, x - h1 * t) (1, -h1) := by
      simpa [Function.comp_def] using (hdiff.hasFDerivAt.comp t
        ((hasDerivAt_id t).hasFDerivAt.prodMk hsub.hasFDerivAt)).hasDerivAt.deriv
    have hvec : ((1 : ℝ), -h1) = ((1 : ℝ), (0 : ℝ)) + (-h1) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [pt_apply]; simp only [equivTrans3_apply]
    rw [hcomp, hvec, map_add, map_smul, smul_eq_mul, ← pt_eq_fderiv hdiff, ← px_eq_fderiv hdiff]
    ring
  have hpx_all : ∀ x' : ℝ, px (equivTrans3 h1 g) (t, x') = px g (t, x' - h1 * t) := fun x' ↦ by
    rw [px_apply, px_apply]; simp only [equivTrans3_apply]
    exact deriv_comp_sub_const (fun y ↦ g (t, y)) (h1 * t) x'
  exact ⟨hpt, hpx_all x, by
    rw [pxx_apply, pxx_apply, px_apply, px_apply, funext hpx_all]
    exact deriv_comp_sub_const (fun y ↦ px g (t, y)) (h1 * t) x⟩

/-- Equivalence transformation (3) removes linear `h₁ u_x` from `H`: `H̄(z) = H(z) - h₁ z`. -/
theorem equivTrans3_preserves_mfg {ε h1 : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)} {I_H I_f : Set ℝ}
    {u m : ℝ × ℝ → ℝ} (hU : IsOpen U) (hIH : IsOpen I_H) (hH : DifferentiableOn ℝ H I_H)
    (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ε (fun z ↦ H z - h1 * z) f
      ((fun q : ℝ × ℝ ↦ (q.1, q.2 - h1 * q.1)) ⁻¹' U) I_H I_f
      (equivTrans3 h1 u) (equivTrans3 h1 m) := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1, q.2 - h1 * q.1)) :=
    contDiff_fst.prodMk (contDiff_snd.sub (contDiff_const.mul contDiff_fst))
  refine isMfgSolution_iff.mpr
    ⟨hu.comp hmap.contDiffOn (Set.mapsTo_preimage _ U),
     hm.comp hmap.contDiffOn (Set.mapsTo_preimage _ U), fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t, x - h1 * t) hq with ⟨hIHq, hIfq, hF1, hF2⟩
  rw [mfgF1_apply] at hF1; rw [mfgF2_apply] at hF2
  rcases equivTrans3_derivs (h1 := h1) hU hu hq with ⟨hptu, hpxu, hpxxu⟩
  rcases equivTrans3_derivs (h1 := h1) hU hm hq with ⟨hptm, hpxm, hpxxm⟩
  have hdH_at : ∀ z' ∈ I_H, deriv (fun y ↦ H y - h1 * y) z' = deriv H z' - h1 := fun z' hz' ↦
    ((hH.differentiableAt (hIH.mem_nhds hz')).hasDerivAt.sub (hasDerivAt_const_mul h1 z')).deriv
  refine ⟨by rw [hpxu]; exact hIHq, hIfq,
    by simp only [mfgF1_apply, equivTrans3_apply, hptu, hpxu, hpxxu]; linarith, ?_⟩
  simp only [mfgF2_apply, equivTrans3_apply, hptm, hpxm, hpxxm, hpxu, hpxxu]
  rw [hdH_at _ hIHq, deriv_eq_of_eqOn hIH hIHq hdH_at, deriv_sub_const]; linarith

private lemma deriv_div_const_comp (f : ℝ → ℝ) (c x : ℝ) :
    deriv (fun s : ℝ ↦ f (s / c)) x = c⁻¹ * deriv f (x / c) := by
  rw [show (fun s : ℝ ↦ f (s / c)) = fun s ↦ f (c⁻¹ * s) from funext fun _ ↦ by rw [div_eq_inv_mul],
    deriv_comp_mul_left (f := f) (c := c⁻¹) (x := x), smul_eq_mul, div_eq_inv_mul]

private lemma equivTrans4_derivs {C1 C2 C t x : ℝ} (g : ℝ × ℝ → ℝ) :
    pt (equivTrans4 C1 C2 C g) (t, x) = (C / C1) * pt g (t / C1, x / C2) ∧
    px (equivTrans4 C1 C2 C g) (t, x) = (C / C2) * px g (t / C1, x / C2) ∧
    pxx (equivTrans4 C1 C2 C g) (t, x) = (C / C2 ^ 2) * pxx g (t / C1, x / C2) := by
  have hpx_all : ∀ x' : ℝ,
      px (equivTrans4 C1 C2 C g) (t, x') = (C / C2) * px g (t / C1, x' / C2) :=
    fun x' ↦ by
      rw [px_apply, px_apply]; simp only [equivTrans4_apply]
      rw [deriv_const_mul_field, deriv_div_const_comp (fun s ↦ g (t / C1, s)) C2 x']; ring
  exact ⟨by rw [pt_apply, pt_apply]; simp only [equivTrans4_apply];
            rw [deriv_const_mul_field, deriv_div_const_comp (fun s ↦ g (s, x / C2)) C1 t]; ring,
    hpx_all x, by
      rw [pxx_apply, pxx_apply, px_apply, px_apply, funext hpx_all, deriv_const_mul_field,
        deriv_div_const_comp (fun s ↦ px g (t / C1, s)) C2 x]; ring⟩

/-- Equivalence transformation (4): scaling `(t, x, u, m) ↦ (C₁ t, C₂ x, C₃ u, C₄ m)` maps MFG
solutions to MFG solutions with `ε̄ = (C₂² / C₁) ε`, `H̄(z) = (C₃ / C₁) H((C₂ / C₃) z)`, and
`f̄(y) = (C₃ / C₁) f(y / C₄)`. -/
theorem equivTrans4_preserves_mfg {ε C1 C2 C3 C4 : ℝ} {H f : ℝ → ℝ} {U : Set (ℝ × ℝ)}
    {I_H I_f : Set ℝ} {u m : ℝ × ℝ → ℝ} (hC1 : C1 ≠ 0) (hC2 : C2 ≠ 0) (hC3 : C3 ≠ 0)
    (hC4 : C4 ≠ 0) (hSol : IsMfgSolution ε H f U I_H I_f u m) :
    IsMfgSolution ((C2 ^ 2 / C1) * ε) (fun z ↦ (C3 / C1) * H ((C2 / C3) * z))
      (fun y ↦ (C3 / C1) * f (y / C4)) ((fun q : ℝ × ℝ ↦ (q.1 / C1, q.2 / C2)) ⁻¹' U)
      ((fun z ↦ (C2 / C3) * z) ⁻¹' I_H) ((fun y ↦ y / C4) ⁻¹' I_f)
      (equivTrans4 C1 C2 C3 u) (equivTrans4M C1 C2 C4 m) := by
  rcases isMfgSolution_iff.mp hSol with ⟨hu, hm, hEq⟩
  have hmap : ContDiff ℝ 2 (fun q : ℝ × ℝ ↦ (q.1 / C1, q.2 / C2)) :=
    (contDiff_fst.div_const C1).prodMk (contDiff_snd.div_const C2)
  refine isMfgSolution_iff.mpr
    ⟨contDiffOn_const.mul (hu.comp hmap.contDiffOn (Set.mapsTo_preimage _ U)),
     contDiffOn_const.mul (hm.comp hmap.contDiffOn (Set.mapsTo_preimage _ U)), fun ⟨t, x⟩ hq ↦ ?_⟩
  rcases hEq (t / C1, x / C2) hq with ⟨hIHq, hIfq, hF1, hF2⟩
  rw [mfgF1_apply] at hF1; rw [mfgF2_apply] at hF2
  rcases equivTrans4_derivs (C1 := C1) (C2 := C2) (C := C3) (t := t) (x := x) u with
    ⟨hptu, hpxu, hpxxu⟩
  rcases equivTrans4_derivs (C1 := C1) (C2 := C2) (C := C4) (t := t) (x := x) m with
    ⟨hptm, hpxm, hpxxm⟩
  have hzu : (C2 / C3) * ((C3 / C2) * px u (t / C1, x / C2)) = px u (t / C1, x / C2) := by
    field_simp
  have hzm : C4 * m (t / C1, x / C2) / C4 = m (t / C1, x / C2) := by field_simp
  have hdH : deriv (fun z ↦ (C3 / C1) * H ((C2 / C3) * z)) =
      fun z ↦ (C2 / C1) * deriv H ((C2 / C3) * z) := funext fun z ↦ by
    rw [deriv_const_mul_field, deriv_comp_mul_left (f := H) (c := C2 / C3) (x := z), smul_eq_mul]
    field_simp
  have hddH : deriv (fun z ↦ (C2 / C1) * deriv H ((C2 / C3) * z)) =
      fun z ↦ (C2 ^ 2 / (C1 * C3)) * deriv (deriv H) ((C2 / C3) * z) := funext fun z ↦ by
    rw [deriv_const_mul_field, deriv_comp_mul_left (f := deriv H) (c := C2 / C3) (x := z),
      smul_eq_mul]; field_simp
  refine ⟨by rw [Set.mem_preimage, hpxu, hzu]; exact hIHq,
    by rw [Set.mem_preimage, equivTrans4M_apply, hzm]; exact hIfq, ?_, ?_⟩
  · simp only [mfgF1_apply, equivTrans4M_apply, hptu, hpxu, hpxxu, hzu, hzm]
    have h1 : -((C3 / C1) * pt u (t / C1, x / C2)) -
        (C2 ^ 2 / C1) * ε * ((C3 / C2 ^ 2) * pxx u (t / C1, x / C2)) +
        (C3 / C1) * H (px u (t / C1, x / C2)) - (C3 / C1) * f (m (t / C1, x / C2)) =
      (C3 / C1) * (-pt u (t / C1, x / C2) - ε * pxx u (t / C1, x / C2) +
        H (px u (t / C1, x / C2)) - f (m (t / C1, x / C2))) := by field_simp
    rw [h1, hF1, mul_zero]
  · have hM4 : equivTrans4M C1 C2 C4 m = equivTrans4 C1 C2 C4 m := rfl
    simp only [mfgF2_apply, hdH, hddH, hM4, hptm, hpxm, hpxxm, hpxu, hpxxu, hzu]
    have h2 : (C4 / C1) * pt m (t / C1, x / C2) -
        (C2 ^ 2 / C1) * ε * ((C4 / C2 ^ 2) * pxx m (t / C1, x / C2)) -
        (C4 / C2) * px m (t / C1, x / C2) * ((C2 / C1) * deriv H (px u (t / C1, x / C2))) -
        equivTrans4 C1 C2 C4 m (t, x) * ((C2 ^ 2 / (C1 * C3)) *
          deriv (deriv H) (px u (t / C1, x / C2))) * ((C3 / C2 ^ 2) * pxx u (t / C1, x / C2)) =
      (C4 / C1) * (pt m (t / C1, x / C2) - ε * pxx m (t / C1, x / C2) -
        px m (t / C1, x / C2) * deriv H (px u (t / C1, x / C2)) -
        m (t / C1, x / C2) * deriv (deriv H) (px u (t / C1, x / C2)) *
          pxx u (t / C1, x / C2)) := by simp only [equivTrans4_apply]; field_simp
    rw [h2, hF2, mul_zero]

/-- When `C₂ > 0` and `C₂ C₄ = 1`, transformation (4) preserves `∫ m dx` (Section 4, L1039). -/
theorem equivTrans4_preserves_integral {C1 C2 C4 t : ℝ} {m : ℝ × ℝ → ℝ}
    (hC2 : 0 < C2) (hNorm : C2 * C4 = 1) :
    (∫ x : ℝ, equivTrans4M C1 C2 C4 m (t, x)) = ∫ x : ℝ, m (t / C1, x) := by
  simp only [equivTrans4M_apply]
  rw [MeasureTheory.integral_const_mul,
    MeasureTheory.Measure.integral_comp_div (fun x ↦ m (t / C1, x)) C2,
    smul_eq_mul, abs_of_pos hC2, ← mul_assoc, mul_comm C4 C2, hNorm, one_mul]

private lemma equivTransH_shift_scale {q h2 h1 h0 c : ℝ} (hc : c ≠ 0) (g g₀ : ℝ → ℝ)
    (hg : ∀ z, c⁻¹ * g z = g₀ z) :
    ∃ A c1 B C1 C2 C3 C4 h2' : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ g (y + q) + h2 * y ^ 2 + h1 * y + h0) z = g₀ z + h2' * z ^ 2 := by
  refine ⟨q, h1 - 2 * h2 * q, -(h2 * q ^ 2 - h1 * q + h0), c ^ 2, c, c, c⁻¹, h2 / c,
    pow_ne_zero 2 hc, hc, hc, inv_ne_zero hc, div_self (pow_ne_zero 2 hc), mul_inv_cancel₀ hc,
    fun z ↦ ?_⟩
  rw [equivTransH_apply, div_self hc, one_mul, sub_add_cancel, ← hg z]; field_simp; ring

/-- Algebraic reduction of the power Hamiltonian `(\ref{form_2})` to `(\ref{form_2_mod})`. -/
theorem simplify_hamiltonian_power {h q p h2 h1 h0 : ℝ} (hh : h ≠ 0) (hp : p ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 h2' : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * (y + q) ^ p + h2 * y ^ 2 + h1 * y + h0) z = (1 / p) * z ^ p + h2' * z ^ 2 :=
  equivTransH_shift_scale (mul_ne_zero hp hh) (fun y ↦ h * y ^ p) (fun z ↦ (1 / p) * z ^ p)
    fun _ ↦ by field_simp
/-- Algebraic reduction of the exponential Hamiltonian `(\ref{form_3})` to `(\ref{form_3_mod})`. -/
theorem simplify_hamiltonian_exp {h k h2 h1 h0 : ℝ} (hh : h ≠ 0) (hk : k ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 h2' : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * Real.exp (k * y) + h2 * y ^ 2 + h1 * y + h0) z =
          (1 / k) * Real.exp (k * z) + h2' * z ^ 2 := by
  simpa only [add_zero] using equivTransH_shift_scale (q := 0) (h2 := h2) (h1 := h1) (h0 := h0)
    (mul_ne_zero hh hk) (fun y ↦ h * Real.exp (k * y)) (fun z ↦ (1 / k) * Real.exp (k * z))
    fun _ ↦ by field_simp
/-- Shift-only reduction of `(\ref{form_3})` to `(\ref{form_3_mod})` when `h k > 0` (L989). -/
theorem simplify_hamiltonian_exp_shift {h k h2 h1 h0 : ℝ} (hhk : 0 < h * k) (hk : k ≠ 0) :
    ∃ A c1 B : ℝ, ∀ z : ℝ, equivTransH A c1 B 1 1 1
      (fun y ↦ h * Real.exp (k * y) + h2 * y ^ 2 + h1 * y + h0) z =
      (1 / k) * Real.exp (k * z) + h2 * z ^ 2 := by
  set A := Real.log (h * k) / k
  refine ⟨A, h1 - 2 * h2 * A, -(h2 * A ^ 2 - h1 * A + h0), fun z ↦ ?_⟩
  simp only [equivTransH_apply, div_one, one_mul]
  have hh : h ≠ 0 := fun h0' ↦ by rw [h0', zero_mul] at hhk; exact lt_irrefl 0 hhk
  have hexp : h * Real.exp (k * (z - A)) = (1 / k) * Real.exp (k * z) := by
    rw [show k * (z - A) = k * z - Real.log (h * k) by dsimp only [A]; field_simp,
      Real.exp_sub, Real.exp_log hhk]; field_simp
  linarith
/-- Algebraic reduction of the cubic Hamiltonian `(\ref{form_4})` to `(\ref{form_4_mod})`. -/
theorem simplify_hamiltonian_cubic {h h2 h1 h0 : ℝ} (hh : h ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * y ^ 3 + h2 * y ^ 2 + h1 * y + h0) z = (1 / 3) * z ^ 3 := by
  set A := h2 / (3 * h); have h3h : 3 * h ≠ 0 := mul_ne_zero (by norm_num) hh
  refine ⟨A, h1 - h2 ^ 2 / (3 * h), -(h * (-A) ^ 3 + h2 * (-A) ^ 2 + h1 * (-A) + h0),
    (3 * h) ^ 2, 3 * h, 3 * h, (3 * h)⁻¹, pow_ne_zero 2 h3h, h3h, h3h, inv_ne_zero h3h,
    div_self (pow_ne_zero 2 h3h), mul_inv_cancel₀ h3h, fun z ↦ ?_⟩
  simp only [equivTransH_apply, div_self h3h, one_mul]; dsimp only [A]; field_simp; ring
/-- Algebraic reduction of the quadratic Hamiltonian `(\ref{form_5})` to `(\ref{form_5_mod})`. -/
theorem simplify_hamiltonian_quadratic {h h1 h0 : ℝ} (hh : h ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 : ℝ,
      C1 ≠ 0 ∧ 0 < C2 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * y ^ 2 + h1 * y + h0) z = (1 / 2) * z ^ 2 := by
  refine ⟨0, h1, -h0, 1, 1, 2 * h, 1, one_ne_zero, zero_lt_one, mul_ne_zero two_ne_zero hh,
    one_ne_zero, by norm_num, by norm_num, fun z ↦ ?_⟩
  simp only [equivTransH_apply, div_one, sub_zero]; field_simp; ring
/-- Algebraic reduction of `h log(z + q) + quad` to `log z + h₂' z²`. -/
theorem simplify_hamiltonian_log {h q h2 h1 h0 : ℝ} (hh : h ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 h2' : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * Real.log (y + q) + h2 * y ^ 2 + h1 * y + h0) z = Real.log z + h2' * z ^ 2 :=
  equivTransH_shift_scale hh (fun y ↦ h * Real.log y) Real.log fun _ ↦ by field_simp
/-- Algebraic reduction of `h (z + q) log(z + q) + quad` to `z log z + h₂' z²`. -/
theorem simplify_hamiltonian_zlog {h q h2 h1 h0 : ℝ} (hh : h ≠ 0) :
    ∃ A c1 B C1 C2 C3 C4 h2' : ℝ,
      C1 ≠ 0 ∧ C2 ≠ 0 ∧ C3 ≠ 0 ∧ C4 ≠ 0 ∧ C2 ^ 2 / C1 = 1 ∧ C2 * C4 = 1 ∧
      ∀ z : ℝ, equivTransH A c1 B C1 C2 C3
          (fun y ↦ h * (y + q) * Real.log (y + q) + h2 * y ^ 2 + h1 * y + h0) z =
          z * Real.log z + h2' * z ^ 2 :=
  equivTransH_shift_scale hh (fun y ↦ h * y * Real.log y) (fun z ↦ z * Real.log z)
    fun _ ↦ by field_simp
/-- Remark 4.3 (`main.tex`, L1318–1328): for `H(z) = z² / 2`, `f(m) = α m²` (`α > 0`, `α ≠ 1`),
a positive scaling eliminates `α` while leaving `ε` and `H` invariant, yet no
normalization-preserving scaling (`C₂ C₄ = 1`) can do so. -/
theorem remark_alpha_scaling_not_preserving_norm {ε α : ℝ} (hε : ε ≠ 0) (hα : 0 < α) (hα1 : α ≠ 1) :
    (∃ C1 C2 C3 C4 : ℝ, 0 < C1 ∧ 0 < C2 ∧ 0 < C3 ∧ 0 < C4 ∧ (C2 ^ 2 / C1) * ε = ε ∧
      (∀ z : ℝ, (C3 / C1) * ((1 / 2) * ((C2 / C3) * z) ^ 2) = (1 / 2) * z ^ 2) ∧
      (∀ m : ℝ, (C3 / C1) * (α * (m / C4) ^ 2) = m ^ 2) ∧ C2 * C4 ≠ 1) ∧
    (∀ C1 C2 C3 C4 : ℝ, C1 ≠ 0 → 0 < C2 → C3 ≠ 0 → 0 < C4 → (C2 ^ 2 / C1) * ε = ε →
      (∀ z : ℝ, (C3 / C1) * ((1 / 2) * ((C2 / C3) * z) ^ 2) = (1 / 2) * z ^ 2) →
      (∀ m : ℝ, (C3 / C1) * (α * (m / C4) ^ 2) = m ^ 2) → C2 * C4 ≠ 1) := by
  refine ⟨⟨1, 1, 1, Real.sqrt α, zero_lt_one, zero_lt_one, zero_lt_one, Real.sqrt_pos.mpr hα,
      by ring, fun _ ↦ by ring, fun m ↦ ?_, fun hEq ↦ hα1 ?_⟩,
    fun C1 C2 C3 C4 hC1 hC2 hC3 hC4 hEps hH hf hNorm ↦ ?_⟩
  · rw [div_one, one_mul, div_pow, Real.sq_sqrt (le_of_lt hα)]; field_simp [ne_of_gt hα]
  · rw [one_mul] at hEq; rw [← Real.sq_sqrt (le_of_lt hα), hEq]; norm_num
  · have hC1_eq : C1 = C2 ^ 2 :=
      ((div_eq_one_iff_eq hC1).mp (mul_right_cancel₀ hε (by linarith))).symm
    have hC2_ne : C2 ≠ 0 := ne_of_gt hC2; have hC4_ne : C4 ≠ 0 := ne_of_gt hC4
    have hH1 := hH 1; rw [hC1_eq] at hH1
    have hC3_eq : C3 = 1 := by field_simp at hH1; linarith
    have hf1 := hf 1; rw [hC3_eq, hC1_eq] at hf1
    have hC24 : C2 ^ 2 * C4 ^ 2 = 1 := by rw [← mul_pow, hNorm]; norm_num
    exact hα1 (by field_simp at hf1; linarith)

/-! ### Part 2: Appendix B Preliminary Analysis and Reduced Determining Equations -/

/-- Linear-in-`m` coefficient `G_1 = ∂_m η^m` of `η^m` on `(t, x, u, m)`. -/
noncomputable def detG1 (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) : ℝ := pM X.ηm p
/-- `m`-independent part `G_0 = η^m - m ∂_m η^m` of `η^m` on `(t, x, u, m)`. -/
noncomputable def detG0 (X : PointGenerator) (p : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  X.ηm p - p.2.2.2 * pM X.ηm p
@[simp] lemma detG1_apply (X p) : detG1 X p = pM X.ηm p := by rfl
@[simp] lemma detG0_apply (X p) : detG0 X p = X.ηm p - p.2.2.2 * pM X.ηm p := by rfl

private lemma box_isOpen {It Ix Iu If : Set ℝ} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu)
    (hf : IsOpen If) : IsOpen (It ×ˢ Ix ×ˢ Iu ×ˢ If) := ht.prod (hx.prod (hu.prod hf))

private lemma exists_two_of_isOpen_nonempty {I : Set ℝ} (hOpen : IsOpen I) (hNE : I.Nonempty) :
    ∃ z₁ ∈ I, ∃ z₂ ∈ I, z₁ ≠ z₂ := by
  rcases hNE with ⟨z₁, hz₁⟩; rcases Metric.isOpen_iff.mp hOpen z₁ hz₁ with ⟨r, hr, hball⟩
  refine ⟨z₁, hz₁, z₁ + r / 2, hball ?_, by linarith⟩
  rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (by linarith)]; linarith

private lemma affine_eq_zero {I : Set ℝ} (a b : ℝ) (hOpen : IsOpen I) (hNE : I.Nonempty)
    (h : ∀ z ∈ I, a * z + b = 0) : a = 0 ∧ b = 0 := by
  rcases exists_two_of_isOpen_nonempty hOpen hNE with ⟨z₁, hz₁, z₂, hz₂, hne⟩
  have h1 := h z₁ hz₁; have h2 := h z₂ hz₂
  have ha : a = 0 := (mul_eq_zero.mp (by linarith : a * (z₁ - z₂) = 0)).resolve_right
    (sub_ne_zero.mpr hne)
  exact ⟨ha, by rw [ha, zero_mul, zero_add] at h1; exact h1⟩

private lemma pX_congrOn {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (hx : IsOpen Ix)
    (hEq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g₁ q = g₂ q) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pX g₁ p = pX g₂ p :=
  (pX_apply g₁ p.1 p.2.1 p.2.2.1 p.2.2.2).trans ((deriv_eq_of_eqOn hx hp.2.1 fun x' hx' ↦
    hEq (p.1, x', p.2.2.1, p.2.2.2) ⟨hp.1, hx', hp.2.2.1, hp.2.2.2⟩).trans
      (pX_apply g₂ p.1 p.2.1 p.2.2.1 p.2.2.2).symm)
private lemma pM_congrOn {g₁ g₂ : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (hf : IsOpen If)
    (hEq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g₁ q = g₂ q) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pM g₁ p = pM g₂ p :=
  (pM_apply g₁ p.1 p.2.1 p.2.2.1 p.2.2.2).trans ((deriv_eq_of_eqOn hf hp.2.2.2 fun m' hf' ↦
    hEq (p.1, p.2.1, p.2.2.1, m') ⟨hp.1, hp.2.1, hp.2.2.1, hf'⟩).trans
      (pM_apply g₂ p.1 p.2.1 p.2.2.1 p.2.2.2).symm)
private lemma pT_zeroOn {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (ht : IsOpen It)
    (h0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g q = 0) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pT g p = 0 :=
  (pT_apply g p.1 p.2.1 p.2.2.1 p.2.2.2).trans ((deriv_eq_of_eqOn ht hp.1 fun t' ht' ↦
    h0 (t', p.2.1, p.2.2.1, p.2.2.2) ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩).trans (deriv_const p.1 0))
private lemma pX_zeroOn {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (hx : IsOpen Ix)
    (h0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g q = 0) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pX g p = 0 :=
  (pX_congrOn hx h0 hp).trans ((pX_apply _ p.1 p.2.1 p.2.2.1 p.2.2.2).trans (deriv_const p.2.1 0))
private lemma pU_zeroOn {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (hu : IsOpen Iu)
    (h0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g q = 0) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pU g p = 0 :=
  (pU_apply g p.1 p.2.1 p.2.2.1 p.2.2.2).trans ((deriv_eq_of_eqOn hu hp.2.2.1 fun u' hu' ↦
    h0 (p.1, p.2.1, u', p.2.2.2) ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩).trans (deriv_const p.2.2.1 0))
private lemma pM_zeroOn {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ} (hf : IsOpen If)
    (h0 : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, g q = 0) {p : ℝ × ℝ × ℝ × ℝ}
    (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) : pM g p = 0 :=
  (pM_congrOn hf h0 hp).trans ((pM_apply _ p.1 p.2.1 p.2.2.1 p.2.2.2).trans (deriv_const p.2.2.2 0))

private lemma diffAt_4_x {g : ℝ × ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {t x u m : ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω) (hp : (t, x, u, m) ∈ Ω) :
    DifferentiableAt ℝ (fun x' : ℝ ↦ g (t, x', u, m)) x :=
  ((hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).comp x
    ((differentiableAt_const (c := t)).prodMk (differentiableAt_id.prodMk
      ((differentiableAt_const (c := u)).prodMk (differentiableAt_const (c := m)))))
private lemma diffAt_4_u {g : ℝ × ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {t x u m : ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω) (hp : (t, x, u, m) ∈ Ω) :
    DifferentiableAt ℝ (fun u' : ℝ ↦ g (t, x, u', m)) u :=
  ((hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).comp u
    ((differentiableAt_const (c := t)).prodMk ((differentiableAt_const (c := x)).prodMk
      (differentiableAt_id.prodMk (differentiableAt_const (c := m)))))
private lemma diffAt_4_m {g : ℝ × ℝ × ℝ × ℝ → ℝ} {Ω : Set (ℝ × ℝ × ℝ × ℝ)} {t x u m : ℝ}
    (hΩ : IsOpen Ω) (hg : ContDiffOn ℝ 1 g Ω) (hp : (t, x, u, m) ∈ Ω) :
    DifferentiableAt ℝ (fun m' : ℝ ↦ g (t, x, u, m')) m :=
  ((hg.contDiffAt (hΩ.mem_nhds hp)).differentiableAt (by simp)).comp m
    ((differentiableAt_const (c := t)).prodMk ((differentiableAt_const (c := x)).prodMk
      ((differentiableAt_const (c := u)).prodMk differentiableAt_id)))

private lemma slice_m_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hfC : Convex ℝ If)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hpM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g p = 0) {t x u m₁ m₂ : ℝ} (ht' : t ∈ It)
    (hx' : x ∈ Ix) (hu' : u ∈ Iu) (hm₁ : m₁ ∈ If) (hm₂ : m₂ ∈ If) :
    g (t, x, u, m₁) = g (t, x, u, m₂) :=
  hf.is_const_of_deriv_eq_zero hfC.isPreconnected (fun _ hm' ↦ (diffAt_4_m
    (box_isOpen ht hx hu hf) hg ⟨ht', hx', hu', hm'⟩).differentiableWithinAt)
    (fun m' hm' ↦ (pM_apply g t x u m').symm.trans (hpM _ ⟨ht', hx', hu', hm'⟩)) hm₁ hm₂
private lemma slice_u_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (huC : Convex ℝ Iu)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hpU : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU g p = 0) {t x u₁ u₂ m : ℝ} (ht' : t ∈ It)
    (hx' : x ∈ Ix) (hu₁ : u₁ ∈ Iu) (hu₂ : u₂ ∈ Iu) (hm' : m ∈ If) :
    g (t, x, u₁, m) = g (t, x, u₂, m) :=
  hu.is_const_of_deriv_eq_zero huC.isPreconnected (fun _ hu' ↦ (diffAt_4_u
    (box_isOpen ht hx hu hf) hg ⟨ht', hx', hu', hm'⟩).differentiableWithinAt)
    (fun u' hu' ↦ (pU_apply g t x u' m).symm.trans (hpU _ ⟨ht', hx', hu', hm'⟩)) hu₁ hu₂
private lemma slice_x_const {g : ℝ × ℝ × ℝ × ℝ → ℝ} {It Ix Iu If : Set ℝ}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (hg : ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If))
    (hpX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX g p = 0) {t x₁ x₂ u m : ℝ} (ht' : t ∈ It)
    (hx₁ : x₁ ∈ Ix) (hx₂ : x₂ ∈ Ix) (hu' : u ∈ Iu) (hm' : m ∈ If) :
    g (t, x₁, u, m) = g (t, x₂, u, m) :=
  hx.is_const_of_deriv_eq_zero hxC.isPreconnected (fun _ hx' ↦ (diffAt_4_x
    (box_isOpen ht hx hu hf) hg ⟨ht', hx', hu', hm'⟩).differentiableWithinAt)
    (fun x' hx' ↦ (pX_apply g t x' u m).symm.trans (hpX _ ⟨ht', hx', hu', hm'⟩)) hx₁ hx₂

private lemma xiT_partials_zero {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ξt p = 0 ∧ pU X.ξt p = 0 ∧ pM X.ξt p = 0 := by
  have hDet := (isLieSymmetry_iff.mp hSym).2; intro p hp
  have hJet : ∀ ux ∈ I_H, ∀ mx : ℝ, jetDx X.ξt p ux mx = 0 := fun ux hux mx ↦ by
    have hd : detE1 ε H f X p 0 0 ux mx 1 - detE1 ε H f X p 0 0 ux mx 0 =
        2 * ε * jetDx X.ξt p ux mx := by simp only [detE1_apply, zetaUxx_apply]; ring
    exact (mul_eq_zero.mp (by linarith [(hDet p hp ux hux 0 0 mx 0 0).1,
      (hDet p hp ux hux 0 0 mx 1 0).1] : 2 * ε * jetDx X.ξt p ux mx = 0)).resolve_left
      (by positivity)
  rcases hIHNE with ⟨ux₀, hux₀⟩
  have hpM : pM X.ξt p = 0 := by
    have h0 := hJet ux₀ hux₀ 0; have h1 := hJet ux₀ hux₀ 1; simp only [jetDx_apply] at h0 h1
    linarith
  rcases affine_eq_zero (pU X.ξt p) (pX X.ξt p) hIH ⟨ux₀, hux₀⟩ (fun ux hux ↦ by
    have h0 := hJet ux hux 0; simp only [jetDx_apply, zero_mul, add_zero] at h0; linarith) with
    ⟨hpU, hpX⟩
  exact ⟨hpX, hpU, hpM⟩

private lemma xiT_snd_zero {It Ix Iu If : Set ℝ} {X : PointGenerator}
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hPart : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ξt p = 0 ∧ pU X.ξt p = 0 ∧ pM X.ξt p = 0)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) :
    pX (pX X.ξt) p = 0 ∧ pX (pU X.ξt) p = 0 ∧ pX (pM X.ξt) p = 0 ∧
    pU (pU X.ξt) p = 0 ∧ pU (pM X.ξt) p = 0 ∧ pM (pM X.ξt) p = 0 :=
  ⟨pX_zeroOn hx (fun q hq ↦ (hPart q hq).1) hp, pX_zeroOn hx (fun q hq ↦ (hPart q hq).2.1) hp,
   pX_zeroOn hx (fun q hq ↦ (hPart q hq).2.2) hp, pU_zeroOn hu (fun q hq ↦ (hPart q hq).2.1) hp,
   pU_zeroOn hu (fun q hq ↦ (hPart q hq).2.2) hp, pM_zeroOn hf (fun q hq ↦ (hPart q hq).2.2) hp⟩

/-- Appendix B, Step 1 (`main.tex`, L3154–3165): `ξ^t_x = ξ^t_u = ξ^t_m = 0` on `Ω`, hence
`ξ^t(t, x, u, m) = A(t)` for a `C^3` function `A`. -/
theorem detEq_step1_xiT {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If)
    (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty) (hfNE : If.Nonempty)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ξt p = 0 ∧ pU X.ξt p = 0 ∧ pM X.ξt p = 0) ∧
      ∃ A : ℝ → ℝ, ContDiffOn ℝ 3 A It ∧ ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ξt p = A p.1 := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨hξt, _, _, _⟩
  rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
  refine ⟨hPart, fun t ↦ X.ξt (t, x₀, u₀, m₀),
    hξt.comp (contDiff_id.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn fun t ht' ↦ ⟨ht', hx₀, hu₀, hm₀⟩,
    fun p hp ↦ ?_⟩
  have hC1 : ContDiffOn ℝ 1 X.ξt (It ×ˢ Ix ×ˢ Iu ×ˢ If) := hξt.of_le (by norm_num)
  linarith [slice_m_const ht hx hu hf hfC hC1 (fun q hq ↦ (hPart q hq).2.2)
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀,
    slice_u_const ht hx hu hf huC hC1 (fun q hq ↦ (hPart q hq).2.1)
      hp.1 hp.2.1 hp.2.2.1 hu₀ hm₀,
    slice_x_const ht hx hu hf hxC hC1 (fun q hq ↦ (hPart q hq).1) hp.1 hp.2.1 hx₀ hu₀ hm₀]

/-- Appendix B, Step 2 (`main.tex`, L3169–3183): the `m_x²`-coefficient of `detE1` gives
`ξ^x_{mm} = 0` and `η^u_{mm} = 0` on `Ω`. -/
theorem detEq_step2_xiX_etaU_mm {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty)
    (hε : 0 < ε) (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM (pM X.ξx) p = 0 ∧ pM (pM X.ηu) p = 0 := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hDet := (isLieSymmetry_iff.mp hSym).2; intro p hp
  rcases hPart p hp with ⟨hXt, hUt, hMt⟩
  rcases xiT_snd_zero hx hu hf hPart hp with ⟨hXXt, hXUt, hXMt, hUUt, hUMt, hMMt⟩
  rcases affine_eq_zero (pM (pM X.ξx) p) (-pM (pM X.ηu) p) hIH hIHNE (fun ux hux ↦ by
    have h2 : detE1 ε H f X p 0 0 ux 1 0 + detE1 ε H f X p 0 0 ux (-1) 0 -
        2 * detE1 ε H f X p 0 0 ux 0 0 = 2 * ε * (pM (pM X.ξx) p * ux - pM (pM X.ηu) p) := by
      simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, hXt, hUt, hMt, hXXt, hXUt, hXMt,
        hUUt, hUMt, hMMt]; ring
    linarith [(mul_eq_zero.mp (by linarith [(hDet p hp ux hux 0 0 1 0 0).1,
      (hDet p hp ux hux 0 0 (-1) 0 0).1, (hDet p hp ux hux 0 0 0 0 0).1] :
      2 * ε * (pM (pM X.ξx) p * ux - pM (pM X.ηu) p) = 0)).resolve_left (by positivity)]) with
    ⟨h1, h2⟩
  exact ⟨h1, by linarith⟩

/-- Appendix B, Step 3 (`main.tex`, L3189–3193): the exact `m_x²`-coefficient identity in `detE2`
and its second `u_x`-derivative `2 (ξ^x_m u_x - η^u_m) H''''(u_x) = 0`. -/
theorem detEq_step3_appendix_mx2 {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε) (hH : ContDiffOn ℝ 4 H I_H)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      -ε * pM (pM X.ηm) p + 2 * ε * pX (pM X.ξx) p + 2 * ε * ux * pU (pM X.ξx) p -
        2 * deriv H ux * pM X.ξx p +
        deriv (deriv H) ux * (ux * pM X.ξx p - pM X.ηu p) = 0) ∧
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * (pM X.ξx p * ux - pM X.ηu p) * deriv (deriv (deriv (deriv H))) ux = 0) := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hMM := detEq_step2_xiX_etaU_mm hx hu hf hIH hIHNE hε hSym
  have hDet := (isLieSymmetry_iff.mp hSym).2; have hε0 : ε ≠ 0 := ne_of_gt hε
  have hId : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      -ε * pM (pM X.ηm) p + 2 * ε * pX (pM X.ξx) p + 2 * ε * ux * pU (pM X.ξx) p -
        2 * deriv H ux * pM X.ξx p +
        deriv (deriv H) ux * (ux * pM X.ξx p - pM X.ηu p) = 0 := fun p hp ux hux ↦ by
    rcases hPart p hp with ⟨hXt, hUt, hMt⟩
    rcases xiT_snd_zero hx hu hf hPart hp with ⟨hXXt, hXUt, hXMt, hUUt, hUMt, hMMt⟩
    rcases hMM p hp with ⟨hMMx, hMMu⟩
    have hcalc : detE2 ε H f X p 0 0 ux 1 0 0 + detE2 ε H f X p 0 0 ux (-1) 0 0 -
        2 * detE2 ε H f X p 0 0 ux 0 0 0 =
        2 * (-ε * pM (pM X.ηm) p + 2 * ε * pX (pM X.ξx) p + 2 * ε * ux * pU (pM X.ξx) p -
          2 * deriv H ux * pM X.ξx p +
          deriv (deriv H) ux * (ux * pM X.ξx p - pM X.ηu p)) := by
      simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply,
        mfgMxxSubst_apply, hXt, hUt, hMt, hXXt, hXUt, hXMt, hUUt, hUMt, hMMt, hMMx, hMMu]
      field_simp; ring
    linarith [(hDet p hp ux hux 0 0 1 0 0).2, (hDet p hp ux hux 0 0 (-1) 0 0).2,
      (hDet p hp ux hux 0 0 0 0 0).2]
  refine ⟨hId, fun p hp ux hux ↦ ?_⟩
  have hH1 : ContDiffOn ℝ 3 (deriv H) I_H := hH.deriv_of_isOpen hIH (by norm_num)
  have hH2 : ContDiffOn ℝ 2 (deriv (deriv H)) I_H := hH1.deriv_of_isOpen hIH (by norm_num)
  have hH3 : ContDiffOn ℝ 1 (deriv (deriv (deriv H))) I_H := hH2.deriv_of_isOpen hIH (by norm_num)
  have hd1 : ∀ z ∈ I_H, 2 * ε * pU (pM X.ξx) p - deriv (deriv H) z * pM X.ξx p +
      deriv (deriv (deriv H)) z * (z * pM X.ξx p - pM X.ηu p) = 0 := fun z hz ↦ by
    have hFull := (((hasDerivAt_const_add_mul (-ε * pM (pM X.ηm) p + 2 * ε * pX (pM X.ξx) p)
        (2 * ε * pU (pM X.ξx) p) z).sub (((contDiffOn_hasDerivAt hIH hH1 (by norm_num)
        hz).const_mul 2).mul_const (pM X.ξx p))).add ((contDiffOn_hasDerivAt hIH hH2
        (by norm_num) hz).mul (hasDerivAt_affine (pM X.ξx p) (-pM X.ηu p) z))).deriv
    have h0 : deriv (fun y ↦ -ε * pM (pM X.ηm) p + 2 * ε * pX (pM X.ξx) p +
        2 * ε * pU (pM X.ξx) p * y - 2 * deriv H y * pM X.ξx p +
        deriv (deriv H) y * (pM X.ξx p * y + -pM X.ηu p)) z = 0 :=
      deriv_zero_of_eqOn hIH hz fun y hy ↦ by linarith [hId p hp y hy]
    linarith [hFull.symm.trans h0]
  have hFull2 := (((hasDerivAt_const ux (2 * ε * pU (pM X.ξx) p)).sub
    ((contDiffOn_hasDerivAt hIH hH2 (by norm_num) hux).mul_const (pM X.ξx p))).add
    ((contDiffOn_hasDerivAt hIH hH3 (by norm_num) hux).mul
      (hasDerivAt_affine (pM X.ξx p) (-pM X.ηu p) ux))).deriv
  have h02 : deriv (fun y ↦ 2 * ε * pU (pM X.ξx) p - deriv (deriv H) y * pM X.ξx p +
      deriv (deriv (deriv H)) y * (pM X.ξx p * y + -pM X.ηu p)) ux = 0 :=
    deriv_zero_of_eqOn hIH hux fun y hy ↦ by linarith [hd1 y hy]
  linarith [hFull2.symm.trans h02]

/-- Step 3 (unconditional for ALL `H`): `ξ^x_m = 0` and `η^u_m = 0` on `Ω` from `m_t` of `E₁`. -/
theorem detEq_step3_xiX_etaU_indep_m {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM X.ξx p = 0 ∧ pM X.ηu p = 0 := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hDet := (isLieSymmetry_iff.mp hSym).2; have hε0 : ε ≠ 0 := ne_of_gt hε; intro p hp
  rcases hPart p hp with ⟨hXt, hUt, hMt⟩
  rcases xiT_snd_zero hx hu hf hPart hp with ⟨hXXt, hXUt, hXMt, hUUt, hUMt, hMMt⟩
  rcases affine_eq_zero (pM X.ξx p) (-pM X.ηu p) hIH hIHNE (fun ux hux ↦ by
    have hd : detE1 ε H f X p 0 1 ux 0 0 - detE1 ε H f X p 0 0 ux 0 0 =
        2 * (pM X.ξx p * ux - pM X.ηu p) := by
      simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
        jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, hXt, hUt, hMt, hXXt, hXUt, hXMt,
        hUUt, hUMt, hMMt]; field_simp; ring
    linarith [(hDet p hp ux hux 0 0 0 0 0).1, (hDet p hp ux hux 0 1 0 0 0).1]) with ⟨h1, h2⟩
  exact ⟨h1, by linarith⟩

/-- Appendix B, Step 4 (`main.tex`, L3233–3242): `η^m_{mm} = 0` on `Ω`, hence
`η^m(t, x, u, m) = G₁(t, x, u) m + G₀(t, x, u)` with `C^3` coefficients `G₁, G₀`. -/
theorem detEq_step4_etaM_mm {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hfC : Convex ℝ If)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM (pM X.ηm) p = 0) ∧
      ∃ G1 G0 : ℝ × ℝ × ℝ → ℝ,
        ContDiffOn ℝ 3 G1 (It ×ˢ Ix ×ˢ Iu) ∧ ContDiffOn ℝ 3 G0 (It ×ˢ Ix ×ˢ Iu) ∧
        ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
          X.ηm p = G1 (p.1, p.2.1, p.2.2.1) * p.2.2.2 + G0 (p.1, p.2.1, p.2.2.1) := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  rcases isLieSymmetry_iff.mp hSym with ⟨hSmooth, hDet⟩
  rcases isSmoothGenerator_iff.mp hSmooth with ⟨_, _, _, hηm⟩
  have hε0 : ε ≠ 0 := ne_of_gt hε; have hΩ := box_isOpen ht hx hu hf
  have hMM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM (pM X.ηm) p = 0 := fun p hp ↦ by
    rcases hPart p hp with ⟨hXt, hUt, hMt⟩
    rcases xiT_snd_zero hx hu hf hPart hp with ⟨hXXt, hXUt, hXMt, hUUt, hUMt, hMMt⟩
    rcases hInd p hp with ⟨hMx, hMu⟩; rcases hIHNE with ⟨ux₀, hux₀⟩
    have hcalc : detE2 ε H f X p 0 0 ux₀ 1 0 0 + detE2 ε H f X p 0 0 ux₀ (-1) 0 0 -
        2 * detE2 ε H f X p 0 0 ux₀ 0 0 0 = -2 * ε * pM (pM X.ηm) p := by
      simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply,
        zetaUxx_apply, jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply,
        mfgMxxSubst_apply, hXt, hUt, hMt, hXXt, hXUt, hXMt, hUUt, hUMt, hMMt, hMx, hMu,
        pX_zeroOn hx (fun q hq ↦ (hInd q hq).1) hp, pU_zeroOn hu (fun q hq ↦ (hInd q hq).1) hp,
        pM_zeroOn hf (fun q hq ↦ (hInd q hq).1) hp, pM_zeroOn hf (fun q hq ↦ (hInd q hq).2) hp]
      field_simp; ring
    exact (mul_eq_zero.mp (by linarith [(hDet p hp ux₀ hux₀ 0 0 1 0 0).2,
      (hDet p hp ux₀ hux₀ 0 0 (-1) 0 0).2, (hDet p hp ux₀ hux₀ 0 0 0 0 0).2] :
      2 * ε * pM (pM X.ηm) p = 0)).resolve_left (by positivity)
  have hG1_C1 : ContDiffOn ℝ 1 (detG1 X) (It ×ˢ Ix ×ˢ Iu ×ˢ If) := fun p hp ↦
    (contDiffAt_pM (m := 2) (hηm.contDiffAt (hΩ.mem_nhds hp))).contDiffWithinAt.of_le (by norm_num)
  have hG0_C1 : ContDiffOn ℝ 1 (detG0 X) (It ×ˢ Ix ×ˢ Iu ×ˢ If) := (hηm.of_le (by norm_num)).sub
    ((contDiff_snd.comp (contDiff_snd.comp contDiff_snd)).contDiffOn.mul hG1_C1)
  have hG0_pM : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM (detG0 X) p = 0 := fun ⟨t, x, u, m⟩ hp ↦ by
    have h2 : deriv (fun m' ↦ detG1 X (t, x, u, m')) m = 0 :=
      (pM_apply (detG1 X) t x u m).symm.trans (hMM (t, x, u, m) hp)
    rw [pM_apply]
    exact ((diffAt_4_m hΩ (hηm.of_le (by norm_num)) hp).hasDerivAt.sub
      ((hasDerivAt_id m).mul (diffAt_4_m hΩ hG1_C1 hp).hasDerivAt)).deriv.trans
      (by dsimp only [id_eq]; rw [h2, ← pM_apply, ← detG1_apply]; ring)
  rcases exists_two_of_isOpen_nonempty hf hfNE with ⟨m₁, hm₁, m₂, hm₂, hmne⟩
  have hAff_pt : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      detG1 X p = detG1 X (p.1, p.2.1, p.2.2.1, m₁) ∧
      detG0 X p = detG0 X (p.1, p.2.1, p.2.2.1, m₁) := fun p hp ↦
    ⟨slice_m_const ht hx hu hf hfC hG1_C1 hMM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₁,
     slice_m_const ht hx hu hf hfC hG0_C1 hG0_pM hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₁⟩
  set G1 : ℝ × ℝ × ℝ → ℝ :=
    fun q ↦ (X.ηm (q.1, q.2.1, q.2.2, m₂) - X.ηm (q.1, q.2.1, q.2.2, m₁)) / (m₂ - m₁)
  set G0 : ℝ × ℝ × ℝ → ℝ := fun q ↦ X.ηm (q.1, q.2.1, q.2.2, m₁) - G1 q * m₁
  have hsub : m₂ - m₁ ≠ 0 := sub_ne_zero.mpr hmne.symm
  have hEmb : ∀ m' ∈ If, ContDiffOn ℝ 3 (fun q : ℝ × ℝ × ℝ ↦ X.ηm (q.1, q.2.1, q.2.2, m'))
      (It ×ˢ Ix ×ˢ Iu) := fun m' hm' ↦ hηm.comp (contDiff_fst.prodMk
    ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
    fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2, hm'⟩
  have hG1_C3 : ContDiffOn ℝ 3 G1 (It ×ˢ Ix ×ˢ Iu) :=
    ((hEmb m₂ hm₂).sub (hEmb m₁ hm₁)).div_const (m₂ - m₁)
  refine ⟨hMM, G1, G0, hG1_C3, (hEmb m₁ hm₁).sub (hG1_C3.mul contDiffOn_const), fun p hp ↦ ?_⟩
  rcases hAff_pt p hp with ⟨h1, h0⟩
  rcases hAff_pt (p.1, p.2.1, p.2.2.1, m₂) ⟨hp.1, hp.2.1, hp.2.2.1, hm₂⟩ with ⟨h2_1, h2_0⟩
  dsimp only [G0, G1]; simp only [detG1_apply, detG0_apply] at h1 h0 h2_1 h2_0 ⊢
  rw [h1] at h0; rw [h2_1] at h2_0; field_simp
  linear_combination (m₂ - m₁) * h0 - (p.2.2.2 - m₁) * h2_0

/-- Regularity and `m`-independence of `detG1 X` and `detG0 X` on `Ω`. -/
theorem detEq_detG_props {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hfC : Convex ℝ If)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ContDiffOn ℝ 3 (detG1 X) (It ×ˢ Ix ×ˢ Iu ×ˢ If) ∧
    ContDiffOn ℝ 3 (detG0 X) (It ×ˢ Ix ×ˢ Iu ×ˢ If) ∧
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pM (detG1 X) p = 0 ∧ pM (detG0 X) p = 0 ∧
      X.ηm p = detG1 X p * p.2.2.2 + detG0 X p := by
  rcases detEq_step4_etaM_mm ht hx hu hf hfC hfNE hIH hIHNE hε hSym with
    ⟨hMM, G1, G0, hG1C, hG0C, hEq⟩
  have hG1_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG1 X p = G1 (p.1, p.2.1, p.2.2.1) :=
    fun ⟨t, x, u, m⟩ hp ↦ by
      rw [detG1_apply, pM_apply, deriv_eq_of_eqOn hf hp.2.2.2
        fun m' hm' ↦ hEq (t, x, u, m') ⟨hp.1, hp.2.1, hp.2.2.1, hm'⟩]
      exact (hasDerivAt_affine (G1 (t, x, u)) (G0 (t, x, u)) m).deriv
  have hG0_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, detG0 X p = G0 (p.1, p.2.1, p.2.2.1) := fun p hp ↦ by
    simp only [detG0_apply]; rw [hEq p hp, show pM X.ηm p = detG1 X p from rfl, hG1_eq p hp]; ring
  have hProj : ContDiff ℝ 3 (fun p : ℝ × ℝ × ℝ × ℝ ↦ (p.1, p.2.1, p.2.2.1)) :=
    contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      (contDiff_fst.comp (contDiff_snd.comp contDiff_snd)))
  refine ⟨(hG1C.comp (s := It ×ˢ Ix ×ˢ Iu ×ˢ If) (t := It ×ˢ Ix ×ˢ Iu) hProj.contDiffOn
      (fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1⟩)).congr hG1_eq,
    (hG0C.comp (s := It ×ˢ Ix ×ˢ Iu ×ˢ If) (t := It ×ˢ Ix ×ˢ Iu) hProj.contDiffOn
      (fun p hp ↦ ⟨hp.1, hp.2.1, hp.2.2.1⟩)).congr hG0_eq,
    fun p hp ↦ ⟨hMM p hp,
      by rw [pM_congrOn hf hG0_eq hp, pM_apply]
         exact deriv_const p.2.2.2 (G0 (p.1, p.2.1, p.2.2.1)),
      by simp only [detG1_apply, detG0_apply]; ring⟩⟩

/-- Appendix B, Step 5 (`main.tex`, L3250–3258): `ξ^x_u = 0`, `ξ^x_x = (1/2) A'(t)`, and
`ξ^x(t, x, u, m) = (1/2) A'(t) x + β(t)`. -/
theorem detEq_step5_xiX_affine {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pU X.ξx p = 0 ∧ pX X.ξx p = (1 / 2) * pT X.ξt p) ∧
      ∃ A β : ℝ → ℝ,
        ContDiffOn ℝ 3 A It ∧ ContDiffOn ℝ 2 β It ∧
        (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ξt p = A p.1) ∧
        ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, X.ξx p = (1 / 2) * deriv A p.1 * p.2.1 + β p.1 := by
  rcases detEq_step1_xiT ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym with
    ⟨hPart, A, hAC, hAeq⟩
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  rcases isLieSymmetry_iff.mp hSym with ⟨hSmooth, hDet⟩
  rcases isSmoothGenerator_iff.mp hSmooth with ⟨_, hξx, _, _⟩
  have hε0 : ε ≠ 0 := ne_of_gt hε; have hΩ := box_isOpen ht hx hu hf
  have hPartX : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
      pU X.ξx p = 0 ∧ pX X.ξx p = (1 / 2) * pT X.ξt p := fun p hp ↦ by
    rcases hPart p hp with ⟨hXt, hUt, hMt⟩
    rcases xiT_snd_zero hx hu hf hPart hp with ⟨hXXt, hXUt, hXMt, hUUt, hUMt, hMMt⟩
    rcases hInd p hp with ⟨hMx, hMu⟩
    rcases affine_eq_zero (-2 * pU X.ξx p) (pT X.ξt p - 2 * pX X.ξx p) hIH hIHNE (fun ux hux ↦ by
      have hd : detE1 ε H f X p 1 0 ux 0 0 - detE1 ε H f X p 0 0 ux 0 0 =
          pT X.ξt p - 2 * pX X.ξx p - 2 * ux * pU X.ξx p := by
        simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
          jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, hXt, hUt, hMt, hXXt, hXUt, hXMt,
          hUUt, hUMt, hMMt, hMx, hMu]; field_simp; ring
      linarith [(hDet p hp ux hux 0 0 0 0 0).1, (hDet p hp ux hux 1 0 0 0 0).1]) with ⟨h1, h2⟩
    exact ⟨by linarith, by linarith⟩
  have hpT_A : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pT X.ξt p = deriv A p.1 := fun ⟨t, x, u, m⟩ hp ↦ by
    rw [pT_apply]
    exact deriv_eq_of_eqOn ht hp.1 fun t' ht' ↦ hAeq (t', x, u, m) ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩
  rcases hxNE with ⟨x₀, hx₀⟩; rcases huNE with ⟨u₀, hu₀⟩; rcases hfNE with ⟨m₀, hm₀⟩
  set β : ℝ → ℝ := fun t ↦ X.ξx (t, x₀, u₀, m₀) - (1 / 2) * deriv A t * x₀
  refine ⟨hPartX, A, β, hAC,
    ((hξx.of_le (by norm_num)).comp (contDiff_id.prodMk (contDiff_const.prodMk
      (contDiff_const.prodMk contDiff_const))).contDiffOn fun t ht' ↦ ⟨ht', hx₀, hu₀, hm₀⟩).sub
      ((contDiffOn_const.mul (hAC.deriv_of_isOpen ht (by norm_num))).mul contDiffOn_const),
    hAeq, fun ⟨t, x, u, m⟩ hp ↦ ?_⟩
  have hC1 : ContDiffOn ℝ 1 X.ξx (It ×ˢ Ix ×ˢ Iu ×ˢ If) := hξx.of_le (by norm_num)
  have hmem : ∀ x' ∈ Ix, (t, x', u₀, m₀) ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If := fun x' hx' ↦
    ⟨hp.1, hx', hu₀, hm₀⟩
  have hconst : X.ξx (t, x, u₀, m₀) - (1 / 2) * deriv A t * x =
      X.ξx (t, x₀, u₀, m₀) - (1 / 2) * deriv A t * x₀ :=
    hx.is_const_of_deriv_eq_zero hxC.isPreconnected
      (f := fun x' : ℝ ↦ X.ξx (t, x', u₀, m₀) - (1 / 2) * deriv A t * x')
      (fun x' hx' ↦ ((diffAt_4_x hΩ hC1 (hmem x' hx')).sub
        ((differentiableAt_const _).mul differentiableAt_id)).differentiableWithinAt)
      (fun x' hx' ↦ ((diffAt_4_x hΩ hC1 (hmem x' hx')).hasDerivAt.sub
        (hasDerivAt_const_mul ((1 / 2) * deriv A t) x')).deriv.trans
        (by rw [← pX_apply, (hPartX _ (hmem x' hx')).2, hpT_A _ (hmem x' hx')]
            simp only [Pi.zero_apply, sub_self]))
      hp.2.1 hx₀
  dsimp only [β] at hconst ⊢
  linarith [slice_m_const ht hx hu hf hfC hC1 (fun q hq ↦ (hInd q hq).1)
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀,
    slice_u_const ht hx hu hf huC hC1 (fun q hq ↦ (hPartX q hq).1) hp.1 hp.2.1 hp.2.2.1 hu₀ hm₀]

private lemma all_vanished_partials {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty)
    (huNE : Iu.Nonempty) (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty)
    (hε : 0 < ε) (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) :
    pX X.ξt p = 0 ∧ pU X.ξt p = 0 ∧ pM X.ξt p = 0 ∧
    pX (pX X.ξt) p = 0 ∧ pX (pU X.ξt) p = 0 ∧ pX (pM X.ξt) p = 0 ∧
    pU (pU X.ξt) p = 0 ∧ pU (pM X.ξt) p = 0 ∧ pM (pM X.ξt) p = 0 ∧
    pM X.ξx p = 0 ∧ pM X.ηu p = 0 ∧ pU X.ξx p = 0 ∧ pX X.ξx p = (1 / 2) * pT X.ξt p ∧
    pX (pX X.ξx) p = 0 ∧ pX (pU X.ξx) p = 0 ∧ pX (pM X.ξx) p = 0 ∧
    pU (pU X.ξx) p = 0 ∧ pU (pM X.ξx) p = 0 ∧ pM (pM X.ξx) p = 0 ∧
    pX (pM X.ηu) p = 0 ∧ pU (pM X.ηu) p = 0 ∧ pM (pM X.ηu) p = 0 ∧
    pM (pM X.ηm) p = 0 := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  have hMMm := (detEq_step4_etaM_mm ht hx hu hf hfC hfNE hIH hIHNE hε hSym).1
  rcases detEq_step5_xiX_affine ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym with
    ⟨hPX, A, _, _, _, hAeq, _⟩
  have hSnd := xiT_snd_zero hx hu hf hPart hp
  refine ⟨(hPart p hp).1, (hPart p hp).2.1, (hPart p hp).2.2, hSnd.1, hSnd.2.1, hSnd.2.2.1,
    hSnd.2.2.2.1, hSnd.2.2.2.2.1, hSnd.2.2.2.2.2, (hInd p hp).1, (hInd p hp).2, (hPX p hp).1,
    (hPX p hp).2, ?_, pX_zeroOn hx (fun q hq ↦ (hPX q hq).1) hp,
    pX_zeroOn hx (fun q hq ↦ (hInd q hq).1) hp, pU_zeroOn hu (fun q hq ↦ (hPX q hq).1) hp,
    pU_zeroOn hu (fun q hq ↦ (hInd q hq).1) hp, pM_zeroOn hf (fun q hq ↦ (hInd q hq).1) hp,
    pX_zeroOn hx (fun q hq ↦ (hInd q hq).2) hp, pU_zeroOn hu (fun q hq ↦ (hInd q hq).2) hp,
    pM_zeroOn hf (fun q hq ↦ (hInd q hq).2) hp, hMMm p hp⟩
  have hpx_eq : ∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pX X.ξx q = 1 / 2 * deriv A q.1 := fun q hq ↦
    (hPX q hq).2.trans (by
      rw [pT_apply]; exact congrArg ((1 / 2) * ·) (deriv_eq_of_eqOn ht hq.1
        fun t' ht' ↦ hAeq (t', q.2.1, q.2.2.1, q.2.2.2) ⟨ht', hq.2.1, hq.2.2.1, hq.2.2.2⟩))
  rw [pX_congrOn hx hpx_eq hp, pX_apply]
  exact deriv_const p.2.1 (1 / 2 * deriv A p.1)

private lemma detE2_reduced {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X)
    {p : ℝ × ℝ × ℝ × ℝ} (hp : p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If) (ux ut mx : ℝ) :
    detE2 ε H f X p ut 0 ux mx 0 0 =
      (pT X.ηm p - ε * (pX (pX X.ηm) p + 2 * pX (pU X.ηm) p * ux + pU (pU X.ηm) p * ux ^ 2) +
        pU X.ηm p * (H ux - f p.2.2.2) - (pX X.ηm p + pU X.ηm p * ux) * deriv H ux -
        p.2.2.2 * deriv (deriv H) ux *
          (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2)) +
      (ut - (H ux - f p.2.2.2)) *
        ((2 * ε * pU X.ηm p + detG0 X p * deriv (deriv H) ux +
          p.2.2.2 * (deriv (deriv H) ux * pU X.ηu p +
            deriv (deriv (deriv H)) ux *
              (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux))) / ε) +
      mx * (-pT X.ξx p - 2 * ε * (pX (detG1 X) p + pU (detG1 X) p * ux) -
        (1 / 2 * pT X.ξt p) * deriv H ux -
        deriv (deriv H) ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux)) := by
  have hε0 : ε ≠ 0 := ne_of_gt hε
  rcases all_vanished_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, h23⟩
  have hG1 : detG1 X = pM X.ηm := funext fun _ ↦ detG1_apply X _
  rw [hG1]
  simp only [detE2_apply, zetaMt_apply, zetaMx_apply, zetaMxx_apply, zetaUx_apply, zetaUxx_apply,
    jetDt_apply, jetDx_apply, jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, detG0_apply,
    h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
    h14, h15, h16, h17, h18, h19, h20, h21, h22, h23]; field_simp; ring

/-- Reduced determining equation **(III)** (from `E₁ = 0`). -/
theorem detEq_III {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      -pT X.ηu p + pT X.ξx p * ux -
        ε * (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) +
        (pT X.ξt p - pU X.ηu p) * (H ux - f p.2.2.2) +
        deriv H ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) -
        deriv f p.2.2.2 * X.ηm p = 0 := by
  have hDet := (isLieSymmetry_iff.mp hSym).2; have hε0 : ε ≠ 0 := ne_of_gt hε
  intro p hp ux hux
  rcases all_vanished_partials ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13,
      h14, h15, h16, h17, h18, h19, h20, h21, h22, _⟩
  have h0 := (hDet p hp ux hux 0 0 0 0 0).1
  rw [show detE1 ε H f X p 0 0 ux 0 0 =
      -pT X.ηu p + pT X.ξx p * ux -
        ε * (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) +
        (pT X.ξt p - pU X.ηu p) * (H ux - f p.2.2.2) +
        deriv H ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) -
        deriv f p.2.2.2 * X.ηm p by
    simp only [detE1_apply, zetaUt_apply, zetaUx_apply, zetaUxx_apply, jetDt_apply, jetDx_apply,
      jetDxx_apply, mfgUxxSubst_apply, mfgMxxSubst_apply, h1, h2, h3, h4, h5, h6, h7, h8, h9,
      h10, h11, h12, h13, h14, h15, h16, h17, h18, h19, h20, h21, h22]; field_simp; ring] at h0
  exact h0

/-- Reduced determining equation **(II)** (from the `m_x`-coefficient of `E₂ = 0`). -/
theorem detEq_II {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      -pT X.ξx p - 2 * ε * (pX (detG1 X) p + pU (detG1 X) p * ux) -
        (1 / 2 * pT X.ξt p) * deriv H ux -
        deriv (deriv H) ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0 := by
  have hDet := (isLieSymmetry_iff.mp hSym).2; intro p hp ux hux
  linarith [(hDet p hp ux hux 0 0 0 0 0).2, (hDet p hp ux hux 0 0 1 0 0).2,
    detE2_reduced ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp ux 0 0,
    detE2_reduced ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp ux 0 1]

/-- Reduced determining equation **(IV)** (from `E₂|_{u_t = m_t = m_x = 0} = 0`). -/
theorem detEq_IV {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      pT X.ηm p -
        ε * (pX (pX X.ηm) p + 2 * pX (pU X.ηm) p * ux + pU (pU X.ηm) p * ux ^ 2) +
        pU X.ηm p * (H ux - f p.2.2.2) -
        (pX X.ηm p + pU X.ηm p * ux) * deriv H ux -
        p.2.2.2 * deriv (deriv H) ux *
          (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) = 0 := by
  have hDet := (isLieSymmetry_iff.mp hSym).2; intro p hp ux hux
  linarith [(hDet p hp ux hux (H ux - f p.2.2.2) 0 0 0 0).2,
    detE2_reduced ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp ux
      (H ux - f p.2.2.2) 0]

private theorem detEq_I_and_II_deriv {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ}
    {X : PointGenerator} (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If)
    (hxC : Convex ℝ Ix) (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty)
    (huNE : Iu.Nonempty) (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty)
    (hε : 0 < ε) (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux = 0) ∧
    (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * ε * pU (detG1 X) p + deriv (deriv H) ux * pU X.ηu p +
        deriv (deriv (deriv H)) ux *
          (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0) := by
  have hPart := xiT_partials_zero hIH hIHNE hε hSym
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  rcases detEq_detG_props ht hx hu hf hfC hfNE hIH hIHNE hε hSym with ⟨hG1C, hG0C, hGProps⟩
  rcases isLieSymmetry_iff.mp hSym with ⟨hSmooth, hDet⟩
  rcases isSmoothGenerator_iff.mp hSmooth with ⟨hξt, _, hηu, _⟩
  have hΩ := box_isOpen ht hx hu hf; have hε0 : ε ≠ 0 := ne_of_gt hε
  have hUT_eq : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux +
        p.2.2.2 * (2 * ε * pU (detG1 X) p + deriv (deriv H) ux * pU X.ηu p +
          deriv (deriv (deriv H)) ux *
            (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux)) = 0 :=
    fun ⟨t, x, u, m⟩ hp ux hux ↦ by
      have hpU_etaM : pU X.ηm (t, x, u, m) =
          pU (detG1 X) (t, x, u, m) * m + pU (detG0 X) (t, x, u, m) := by
        rw [pU_apply, pU_apply, pU_apply, deriv_eq_of_eqOn hu hp.2.2.1
          fun u' hu' ↦ (hGProps (t, x, u', m) ⟨hp.1, hp.2.1, hu', hp.2.2.2⟩).2.2]
        exact (((diffAt_4_u hΩ (hG1C.of_le (by norm_num)) hp).hasDerivAt.mul_const m).add
          (diffAt_4_u hΩ (hG0C.of_le (by norm_num)) hp).hasDerivAt).deriv
      have hdiv : (2 * ε * pU X.ηm (t, x, u, m) + detG0 X (t, x, u, m) * deriv (deriv H) ux +
          m * (deriv (deriv H) ux * pU X.ηu (t, x, u, m) + deriv (deriv (deriv H)) ux *
            (pX X.ηu (t, x, u, m) + (pU X.ηu (t, x, u, m) - 1 / 2 * pT X.ξt (t, x, u, m)) * ux)))
          / ε = 0 := by
        linarith [(hDet (t, x, u, m) hp ux hux 0 0 0 0 0).2,
          (hDet (t, x, u, m) hp ux hux 1 0 0 0 0).2,
          detE2_reduced ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp ux 0 0,
          detE2_reduced ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym hp ux 1 0]
      have hnum := (div_eq_zero_iff.mp hdiv).resolve_right hε0
      rw [hpU_etaM] at hnum; linarith
  have hInd_m : ∀ g : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 1 g (It ×ˢ Ix ×ˢ Iu ×ˢ If) →
      (∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g q = 0) →
      ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ m' ∈ If, g (p.1, p.2.1, p.2.2.1, m') = g p :=
    fun g hg h0 p hp m' hm' ↦ slice_m_const ht hx hu hf hfC hg h0 hp.1 hp.2.1 hp.2.2.1 hm' hp.2.2.2
  have hInd_pU : ∀ g : ℝ × ℝ × ℝ × ℝ → ℝ, ContDiffOn ℝ 3 g (It ×ˢ Ix ×ˢ Iu ×ˢ If) →
      (∀ q ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, pM g q = 0) →
      ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ m' ∈ If, pU g (p.1, p.2.1, p.2.2.1, m') = pU g p :=
    fun g hg h0 ↦ hInd_m (pU g) (fun q hq ↦ (contDiffAt_pU (m := 2)
      (hg.contDiffAt (hΩ.mem_nhds hq))).contDiffWithinAt.of_le (by norm_num)) fun q hq ↦
        (pU_pM_comm ((hg.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))).symm.trans
          (pU_zeroOn hu h0 hq)
  have hBoth : ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      (2 * ε * pU (detG1 X) p + deriv (deriv H) ux * pU X.ηu p +
        deriv (deriv (deriv H)) ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux)) = 0 ∧
      (2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux) = 0 := fun p hp ux hux ↦
    affine_eq_zero _ _ hf hfNE fun m' hm' ↦ by
      have h := hUT_eq (p.1, p.2.1, p.2.2.1, m') ⟨hp.1, hp.2.1, hp.2.2.1, hm'⟩ ux hux
      rw [hInd_m (detG0 X) (hG0C.of_le (by norm_num)) (fun q hq ↦ (hGProps q hq).2.1) p hp m' hm',
        hInd_pU (detG0 X) hG0C (fun q hq ↦ (hGProps q hq).2.1) p hp m' hm',
        hInd_pU (detG1 X) hG1C (fun q hq ↦ (hGProps q hq).1) p hp m' hm',
        hInd_pU X.ηu hηu (fun q hq ↦ (hInd q hq).2) p hp m' hm',
        hInd_m (pX X.ηu) (fun q hq ↦ (contDiffAt_pX (m := 2)
          (hηu.contDiffAt (hΩ.mem_nhds hq))).contDiffWithinAt.of_le (by norm_num))
          (fun q hq ↦
            (pX_pM_comm ((hηu.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))).symm.trans
              (pX_zeroOn hx (fun r hr ↦ (hInd r hr).2) hq)) p hp m' hm',
        hInd_m (pT X.ξt) (fun q hq ↦ (contDiffAt_pT (m := 2)
          (hξt.contDiffAt (hΩ.mem_nhds hq))).contDiffWithinAt.of_le (by norm_num))
          (fun q hq ↦
            (pT_pM_comm ((hξt.of_le (by norm_num)).contDiffAt (hΩ.mem_nhds hq))).symm.trans
              (pT_zeroOn ht (fun r hr ↦ (hPart r hr).2.2) hq)) p hp m' hm'] at h
      linarith
  exact ⟨fun p hp ux hux ↦ (hBoth p hp ux hux).2, fun p hp ux hux ↦ (hBoth p hp ux hux).1⟩
/-- Reduced determining equation **(I)**: `2 ε ∂_u G₀ + G₀ H''(u_x) = 0`. -/
theorem detEq_I {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux = 0 :=
  (detEq_I_and_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym).1
/-- The `u_x`-derivative **(II')** of reduced determining equation **(II)**. -/
theorem detEq_II_deriv {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      2 * ε * pU (detG1 X) p + deriv (deriv H) ux * pU X.ηu p +
        deriv (deriv (deriv H)) ux *
          (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0 :=
  (detEq_I_and_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym).2
/-- Fourth-order classifying ODE (`main.tex`, Appendix B, L3280) obtained by differentiating
**(II')** with respect to `u_x`. -/
theorem detEq_classifying_ode {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
      ((pU X.ηu p - 1 / 2 * pT X.ξt p) * ux + pX X.ηu p) *
        deriv (deriv (deriv (deriv H))) ux +
        (2 * pU X.ηu p - 1 / 2 * pT X.ξt p) * deriv (deriv (deriv H)) ux = 0 := by
  have hIID := detEq_II_deriv ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym
  have hH2 : ContDiffOn ℝ 2 (deriv (deriv H)) I_H :=
    (hH.deriv_of_isOpen (m := 3) hIH (by norm_num)).deriv_of_isOpen hIH (by norm_num)
  have hH3 : ContDiffOn ℝ 1 (deriv (deriv (deriv H))) I_H := hH2.deriv_of_isOpen hIH (by norm_num)
  intro p hp ux hux
  have hFull := (((hasDerivAt_const ux (2 * ε * pU (detG1 X) p)).add
    ((contDiffOn_hasDerivAt hIH hH2 (by norm_num) hux).mul_const (pU X.ηu p))).add
    ((contDiffOn_hasDerivAt hIH hH3 (by norm_num) hux).mul
      (hasDerivAt_const_add_mul (pX X.ηu p) (pU X.ηu p - 1 / 2 * pT X.ξt p) ux))).deriv
  have h0 := deriv_zero_of_eqOn hIH hux (f := fun z ↦
    2 * ε * pU (detG1 X) p + deriv (deriv H) z * pU X.ηu p +
      deriv (deriv (deriv H)) z * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * z))
    fun z hz ↦ hIID p hp z hz
  linarith [hFull.symm.trans h0]

/-- Master reduced determining equations theorem: packages `(A, β, C, G₁, G₀)` with `C^3`/`C^2`
regularity together with all four reduced determining equations **(I)**–**(IV)** and the
fourth-order classifying ODE on `It ×ˢ Ix ×ˢ Iu ×ˢ If ×ˢ I_H`. -/
theorem detEq_reduced_system {ε : ℝ} {H f : ℝ → ℝ} {It Ix Iu If I_H : Set ℝ} {X : PointGenerator}
    (ht : IsOpen It) (hx : IsOpen Ix) (hu : IsOpen Iu) (hf : IsOpen If) (hxC : Convex ℝ Ix)
    (huC : Convex ℝ Iu) (hfC : Convex ℝ If) (hxNE : Ix.Nonempty) (huNE : Iu.Nonempty)
    (hfNE : If.Nonempty) (hIH : IsOpen I_H) (hIHNE : I_H.Nonempty) (hε : 0 < ε)
    (hH : ContDiffOn ℝ 4 H I_H) (hSym : IsLieSymmetry ε H f (It ×ˢ Ix ×ˢ Iu ×ˢ If) I_H X) :
    ∃ (A β : ℝ → ℝ) (C G1 G0 : ℝ × ℝ × ℝ → ℝ),
      ContDiffOn ℝ 3 A It ∧ ContDiffOn ℝ 2 β It ∧ ContDiffOn ℝ 3 C (It ×ˢ Ix ×ˢ Iu) ∧
      ContDiffOn ℝ 3 G1 (It ×ˢ Ix ×ˢ Iu) ∧ ContDiffOn ℝ 3 G0 (It ×ˢ Ix ×ˢ Iu) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If,
        X.ξt p = A p.1 ∧ X.ξx p = (1 / 2) * deriv A p.1 * p.2.1 + β p.1 ∧
        pT X.ξt p = deriv A p.1 ∧ pT X.ξx p = (1 / 2) * deriv (deriv A) p.1 * p.2.1 + deriv β p.1 ∧
        X.ηu p = C (p.1, p.2.1, p.2.2.1) ∧ detG1 X p = G1 (p.1, p.2.1, p.2.2.1) ∧
        detG0 X p = G0 (p.1, p.2.1, p.2.2.1) ∧
        X.ηm p = G1 (p.1, p.2.1, p.2.2.1) * p.2.2.2 + G0 (p.1, p.2.1, p.2.2.1)) ∧
      (∀ p ∈ It ×ˢ Ix ×ˢ Iu ×ˢ If, ∀ ux ∈ I_H,
        (2 * ε * pU (detG0 X) p + detG0 X p * deriv (deriv H) ux = 0) ∧
        (-pT X.ξx p - 2 * ε * (pX (detG1 X) p + pU (detG1 X) p * ux) -
          (1 / 2 * pT X.ξt p) * deriv H ux -
          deriv (deriv H) ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) = 0) ∧
        (-pT X.ηu p + pT X.ξx p * ux -
          ε * (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) +
          (pT X.ξt p - pU X.ηu p) * (H ux - f p.2.2.2) +
          deriv H ux * (pX X.ηu p + (pU X.ηu p - 1 / 2 * pT X.ξt p) * ux) -
          deriv f p.2.2.2 * X.ηm p = 0) ∧
        (pT X.ηm p - ε * (pX (pX X.ηm) p + 2 * pX (pU X.ηm) p * ux + pU (pU X.ηm) p * ux ^ 2) +
          pU X.ηm p * (H ux - f p.2.2.2) - (pX X.ηm p + pU X.ηm p * ux) * deriv H ux -
          p.2.2.2 * deriv (deriv H) ux *
            (pX (pX X.ηu) p + 2 * pX (pU X.ηu) p * ux + pU (pU X.ηu) p * ux ^ 2) = 0) ∧
        (((pU X.ηu p - 1 / 2 * pT X.ξt p) * ux + pX X.ηu p) *
            deriv (deriv (deriv (deriv H))) ux +
          (2 * pU X.ηu p - 1 / 2 * pT X.ξt p) * deriv (deriv (deriv H)) ux = 0)) := by
  rcases detEq_step5_xiX_affine ht hx hu hf hxC huC hfC hxNE huNE hfNE hIH hIHNE hε hSym with
    ⟨_, A, β, hAC, hβC, hAeq, hXeq⟩
  rcases detEq_step4_etaM_mm ht hx hu hf hfC hfNE hIH hIHNE hε hSym with
    ⟨_, G1, G0, hG1C, hG0C, hMeq⟩
  have hInd := detEq_step3_xiX_etaU_indep_m hx hu hf hIH hIHNE hε hSym
  rcases isSmoothGenerator_iff.mp (isLieSymmetry_iff.mp hSym).1 with ⟨_, _, hηu, _⟩
  rcases hfNE with ⟨m₀, hm₀⟩; have hf' : If.Nonempty := ⟨m₀, hm₀⟩
  refine ⟨A, β, fun q ↦ X.ηu (q.1, q.2.1, q.2.2, m₀), G1, G0, hAC, hβC,
    hηu.comp (contDiff_fst.prodMk ((contDiff_fst.comp contDiff_snd).prodMk
      ((contDiff_snd.comp contDiff_snd).prodMk contDiff_const))).contDiffOn
      (fun q hq ↦ ⟨hq.1, hq.2.1, hq.2.2, hm₀⟩), hG1C, hG0C, fun ⟨t, x, u, m⟩ hp ↦ ?_,
    fun p hp ux hux ↦ ⟨detEq_I ht hx hu hf hxC huC hfC hxNE huNE hf' hIH hIHNE hε hSym p hp ux hux,
      detEq_II ht hx hu hf hxC huC hfC hxNE huNE hf' hIH hIHNE hε hSym p hp ux hux,
      detEq_III ht hx hu hf hxC huC hfC hxNE huNE hf' hIH hIHNE hε hSym p hp ux hux,
      detEq_IV ht hx hu hf hxC huC hfC hxNE huNE hf' hIH hIHNE hε hSym p hp ux hux,
      detEq_classifying_ode ht hx hu hf hxC huC hfC hxNE huNE hf' hIH hIHNE hε hH hSym p hp ux hux⟩⟩
  have hG1eq : detG1 X (t, x, u, m) = G1 (t, x, u) := by
    rw [detG1_apply, pM_apply, deriv_eq_of_eqOn hf hp.2.2.2
      fun m' hm' ↦ hMeq (t, x, u, m') ⟨hp.1, hp.2.1, hp.2.2.1, hm'⟩]
    exact (hasDerivAt_affine (G1 (t, x, u)) (G0 (t, x, u)) m).deriv
  refine ⟨hAeq _ hp, hXeq _ hp, ?_, ?_,
    slice_m_const ht hx hu hf hfC (hηu.of_le (by norm_num)) (fun q hq ↦ (hInd q hq).2)
      hp.1 hp.2.1 hp.2.2.1 hp.2.2.2 hm₀, hG1eq, ?_, hMeq _ hp⟩
  · rw [pT_apply]
    exact deriv_eq_of_eqOn ht hp.1 fun t' ht' ↦ hAeq (t', x, u, m) ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩
  · rw [pT_apply, deriv_eq_of_eqOn ht hp.1
      fun t' ht' ↦ hXeq (t', x, u, m) ⟨ht', hp.2.1, hp.2.2.1, hp.2.2.2⟩]
    exact ((((contDiffOn_hasDerivAt ht (hAC.deriv_of_isOpen (m := 2) ht (by norm_num))
      (by norm_num) hp.1).const_mul (1 / 2)).mul_const x).add
      (contDiffOn_hasDerivAt ht hβC (by norm_num) hp.1)).deriv
  · simp only [detG0_apply]; rw [hMeq _ hp, show pM X.ηm _ = detG1 X _ from rfl, hG1eq]; ring

/-! ### Part 3: Complete Solution of the Fourth-Order Classifying ODE -/

/-- The seven Hamiltonian families solving `(a z + b) H''''(z) + c H'''(z) = 0` on `I_H`:
quadratic (degree ≤ 2), cubic, exponential, power (`p ∉ {0, 1, 2, 3}`),
`h ln |z + q| + quad`, `h (z + q) ln |z + q| + quad`, and `h (z + q)² ln |z + q| + quad`. -/
def IsClassifiedHamiltonian (H : ℝ → ℝ) (I_H : Set ℝ) : Prop :=
  (∃ h2 h1 h0 : ℝ, ∀ z ∈ I_H, H z = h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h h2 h1 h0 : ℝ, h ≠ 0 ∧ ∀ z ∈ I_H, H z = h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h k h2 h1 h0 : ℝ, h ≠ 0 ∧ k ≠ 0 ∧
    ∀ z ∈ I_H, H z = h * Real.exp (k * z) + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h q p h2 h1 h0 : ℝ, h ≠ 0 ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
    ∀ z ∈ I_H, H z = h * |z + q| ^ p + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
    ∀ z ∈ I_H, H z = h * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
    ∀ z ∈ I_H, H z = h * (z + q) * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0) ∨
  (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
    ∀ z ∈ I_H, H z = h * (z + q) ^ 2 * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0)

@[simp] lemma isClassifiedHamiltonian_iff {H : ℝ → ℝ} {I_H : Set ℝ} :
    IsClassifiedHamiltonian H I_H ↔
      (∃ h2 h1 h0 : ℝ, ∀ z ∈ I_H, H z = h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h h2 h1 h0 : ℝ, h ≠ 0 ∧ ∀ z ∈ I_H, H z = h * z ^ 3 + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h k h2 h1 h0 : ℝ, h ≠ 0 ∧ k ≠ 0 ∧
        ∀ z ∈ I_H, H z = h * Real.exp (k * z) + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h q p h2 h1 h0 : ℝ, h ≠ 0 ∧ p ≠ 0 ∧ p ≠ 1 ∧ p ≠ 2 ∧ p ≠ 3 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
        ∀ z ∈ I_H, H z = h * |z + q| ^ p + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
        ∀ z ∈ I_H, H z = h * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
        ∀ z ∈ I_H, H z = h * (z + q) * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0) ∨
      (∃ h q h2 h1 h0 : ℝ, h ≠ 0 ∧ (∀ z ∈ I_H, z + q ≠ 0) ∧
        ∀ z ∈ I_H, H z = h * (z + q) ^ 2 * Real.log |z + q| + h2 * z ^ 2 + h1 * z + h0) := by rfl

private lemma eq_quad_of_third_deriv_eq_zero {g : ℝ → ℝ} {I : Set ℝ} (hOpen : IsOpen I)
    (hConv : Convex ℝ I) (hg : ContDiffOn ℝ 3 g I) (h3 : ∀ z ∈ I, deriv (deriv (deriv g)) z = 0) :
    ∃ h2 h1 h0 : ℝ, ∀ z ∈ I, g z = h2 * z ^ 2 + h1 * z + h0 := by
  have hg1 : ContDiffOn ℝ 2 (deriv g) I := hg.deriv_of_isOpen hOpen (by norm_num)
  rcases hOpen.exists_is_const_of_deriv_eq_zero hConv.isPreconnected
      ((hg1.deriv_of_isOpen (m := 1) hOpen (by norm_num)).differentiableOn (by norm_num)) h3 with
    ⟨c2, hc2⟩
  rcases hOpen.exists_is_const_of_deriv_eq_zero hConv.isPreconnected
      ((hg1.differentiableOn (by norm_num)).sub
        ((differentiable_const c2).mul differentiable_id).differentiableOn)
      (fun z hz ↦ ((contDiffOn_hasDerivAt hOpen hg1 (by norm_num) hz).sub
        (hasDerivAt_const_mul c2 z)).deriv.trans (by rw [hc2 z hz, sub_self]; rfl)) with ⟨c1, hc1⟩
  rcases hOpen.exists_is_const_of_deriv_eq_zero hConv.isPreconnected
      ((hg.differentiableOn (by norm_num)).sub
        (((differentiable_const (c2 / 2)).mul (differentiable_id.pow 2)).add
          ((differentiable_const c1).mul differentiable_id)).differentiableOn)
      (fun z hz ↦ by
        have hB : HasDerivAt (fun y : ℝ ↦ (c2 / 2) * y ^ 2 + c1 * y) (c2 * z + c1) z := by
          convert ((hasDerivAt_pow 2 z).const_mul (c2 / 2)).add (hasDerivAt_const_mul c1 z) using 1
          ring
        have hc1' := hc1 z hz; simp only [Pi.sub_apply, Pi.mul_apply, id_eq] at hc1'
        exact ((contDiffOn_hasDerivAt hOpen hg (by norm_num) hz).sub hB).deriv.trans
          (by change deriv g z - (c2 * z + c1) = 0; linarith)) with ⟨c0, hc0⟩
  refine ⟨c2 / 2, c1, c0, fun z hz ↦ ?_⟩
  have hc0' := hc0 z hz
  simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.pow_apply, id_eq] at hc0'; linarith

private lemma eq_add_quad_of_third_deriv_eq {H : ℝ → ℝ} (φ : ℝ → ℝ) {I : Set ℝ}
    (hOpen : IsOpen I) (hConv : Convex ℝ I) (hH : ContDiffOn ℝ 3 H I) (hφ : ContDiffOn ℝ 3 φ I)
    (h3 : ∀ z ∈ I, deriv (deriv (deriv H)) z = deriv (deriv (deriv φ)) z) :
    ∃ h2 h1 h0 : ℝ, ∀ z ∈ I, H z = φ z + h2 * z ^ 2 + h1 * z + h0 := by
  have hH1 : ContDiffOn ℝ 2 (deriv H) I := hH.deriv_of_isOpen hOpen (by norm_num)
  have hφ1 : ContDiffOn ℝ 2 (deriv φ) I := hφ.deriv_of_isOpen hOpen (by norm_num)
  have hd1 : ∀ z ∈ I, deriv (fun y ↦ H y - φ y) z = deriv H z - deriv φ z := fun z hz ↦
    ((contDiffOn_hasDerivAt hOpen hH (by norm_num) hz).sub
      (contDiffOn_hasDerivAt hOpen hφ (by norm_num) hz)).deriv
  have hd2 : ∀ z ∈ I, deriv (deriv (fun y ↦ H y - φ y)) z = deriv (deriv H) z - deriv (deriv φ) z :=
    fun z hz ↦ by rw [deriv_eq_of_eqOn hOpen hz hd1]; exact ((contDiffOn_hasDerivAt hOpen hH1
      (by norm_num) hz).sub (contDiffOn_hasDerivAt hOpen hφ1 (by norm_num) hz)).deriv
  rcases eq_quad_of_third_deriv_eq_zero hOpen hConv (hH.sub hφ) (fun z hz ↦ by
      rw [deriv_eq_of_eqOn hOpen hz hd2]
      exact ((contDiffOn_hasDerivAt hOpen
          (hH1.deriv_of_isOpen (m := 1) hOpen (by norm_num)) (by norm_num) hz).sub
        (contDiffOn_hasDerivAt hOpen
          (hφ1.deriv_of_isOpen (m := 1) hOpen (by norm_num)) (by norm_num) hz)).deriv.trans
        (by rw [h3 z hz, sub_self])) with ⟨h2, h1, h0, hEq⟩
  exact ⟨h2, h1, h0, fun z hz ↦ by linarith [hEq z hz]⟩

private lemma eventually_abs_shift_eq {q z : ℝ} (hz : z + q ≠ 0) :
    ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ 0 < s * (z + q) ∧
      (fun y : ℝ ↦ |y + q|) =ᶠ[nhds z] fun y ↦ s * (y + q) := by
  rcases lt_or_gt_of_ne hz with hlt | hgt
  · exact ⟨-1, Or.inr rfl, by linarith, Filter.eventually_of_mem
      ((isOpen_lt (continuous_id.add continuous_const) continuous_const).mem_nhds hlt)
      fun y hy ↦ by change y + q < 0 at hy; dsimp only; rw [abs_of_neg hy]; ring⟩
  · exact ⟨1, Or.inl rfl, by linarith, Filter.eventually_of_mem
      ((isOpen_lt continuous_const (continuous_id.add continuous_const)).mem_nhds hgt)
      fun y hy ↦ by change 0 < y + q at hy; dsimp only; rw [abs_of_pos hy, one_mul]⟩

private lemma hasDerivAt_abs_shift_rpow {q t z : ℝ} (hz : z + q ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ |y + q| ^ t) (t * |z + q| ^ t / (z + q)) z := by
  rcases eventually_abs_shift_eq hz with ⟨s, hs, hpos, hev⟩
  convert ((Real.hasDerivAt_rpow_const (p := t) (Or.inl (ne_of_gt hpos))).comp z
    (by simpa using (hasDerivAt_shift q z).const_mul s)).congr_of_eventuallyEq
      (Filter.Eventually.mono hev fun y hy ↦ congrArg (· ^ t) hy) using 1
  have hpow : (s * (z + q)) ^ t = (s * (z + q)) ^ (t - 1) * (s * (z + q)) := by
    rw [← Real.rpow_add_one (ne_of_gt hpos), sub_add_cancel]
  have hs0 : s ≠ 0 := by rcases hs with rfl | rfl <;> norm_num
  rw [Filter.EventuallyEq.eq_of_nhds hev, hpow]; field_simp

private lemma contDiffOn_abs_shift_rpow {I : Set ℝ} {q t : ℝ} (hNe : ∀ z ∈ I, z + q ≠ 0) :
    ContDiffOn ℝ 3 (fun z : ℝ ↦ |z + q| ^ t) I := fun z hz ↦ by
  rcases eventually_abs_shift_eq (hNe z hz) with ⟨s, _, hpos, hev⟩
  exact (((Real.contDiffAt_rpow_const (Or.inl (ne_of_gt hpos))).comp z
    (contDiffAt_const.mul (contDiffAt_id.add contDiffAt_const))).congr_of_eventuallyEq
      (Filter.Eventually.mono hev fun y hy ↦ congrArg (· ^ t) hy)).contDiffWithinAt

private lemma contDiffOn_log_abs_shift {I : Set ℝ} {q : ℝ} (hNe : ∀ z ∈ I, z + q ≠ 0) :
    ContDiffOn ℝ 3 (fun z : ℝ ↦ Real.log |z + q|) I := by
  rw [show (fun z : ℝ ↦ Real.log |z + q|) = fun z ↦ Real.log (z + q) from
    funext fun z ↦ Real.log_abs _]
  exact fun z hz ↦ ((Real.contDiffAt_log.mpr (hNe z hz)).comp z
    (contDiffAt_id.add contDiffAt_const)).contDiffWithinAt

private lemma hasDerivAt_log_abs_shift {q z : ℝ} (hz : z + q ≠ 0) :
    HasDerivAt (fun y : ℝ ↦ Real.log |y + q|) ((z + q)⁻¹) z := by
  rw [show (fun y : ℝ ↦ Real.log |y + q|) = fun y ↦ Real.log (y + q) from
    funext fun y ↦ Real.log_abs _]
  have h := (Real.hasDerivAt_log hz).comp z (hasDerivAt_shift q z); rw [mul_one] at h; exact h

private lemma exists_sign_on_convex {I : Set ℝ} {q : ℝ} (hConv : Convex ℝ I)
    (hNe : ∀ z ∈ I, z + q ≠ 0) : ∃ s : ℝ, (s = 1 ∨ s = -1) ∧ ∀ z ∈ I, |z + q| = s * (z + q) := by
  have hSign : (∀ z ∈ I, 0 < z + q) ∨ (∀ z ∈ I, z + q < 0) := by
    by_contra h; push Not at h; rcases h with ⟨⟨z₁, hz₁, hle₁⟩, ⟨z₂, hz₂, hge₂⟩⟩
    exact hNe (-q) (hConv.ordConnected.out hz₁ hz₂
      ⟨by linarith [lt_of_le_of_ne hle₁ (hNe z₁ hz₁)],
       by linarith [lt_of_le_of_ne hge₂ (hNe z₂ hz₂).symm]⟩) (neg_add_cancel q)
  rcases hSign with hPos | hNeg
  · exact ⟨1, Or.inl rfl, fun z hz ↦ by rw [one_mul, abs_of_pos (hPos z hz)]⟩
  · exact ⟨-1, Or.inr rfl, fun z hz ↦ by rw [abs_of_neg (hNeg z hz)]; ring⟩

private lemma deriv_inv_shift {q z : ℝ} (hz : z + q ≠ 0) :
    deriv (fun y : ℝ ↦ (y + q)⁻¹) z = -((z + q) ^ 2)⁻¹ := by
  have h := ((hasDerivAt_inv hz).comp z (hasDerivAt_shift q z)).deriv; rw [mul_one] at h; exact h

private lemma third_deriv_log_abs {I : Set ℝ} {q z : ℝ} (hOpen : IsOpen I)
    (hNe : ∀ y ∈ I, y + q ≠ 0) (hz : z ∈ I) :
    deriv (deriv (deriv (fun u : ℝ ↦ Real.log |u + q|))) z = 2 / (z + q) ^ 3 := by
  have d2 : ∀ y ∈ I, deriv (deriv (fun u : ℝ ↦ Real.log |u + q|)) y = -((y + q) ^ 2)⁻¹ :=
    fun y hy ↦ by
      rw [deriv_eq_of_eqOn hOpen hy fun u hu ↦ (hasDerivAt_log_abs_shift (hNe u hu)).deriv,
        deriv_inv_shift (hNe y hy)]
  have hzq := hNe z hz; rw [deriv_eq_of_eqOn hOpen hz d2]
  exact (((hasDerivAt_shift q z).pow 2).inv (pow_ne_zero 2 hzq)).neg.deriv.trans
    (by simp only [Pi.pow_apply]; field_simp; ring)

private lemma third_deriv_mul_log_abs {I : Set ℝ} {q z : ℝ} (hOpen : IsOpen I)
    (hNe : ∀ y ∈ I, y + q ≠ 0) (hz : z ∈ I) :
    deriv (deriv (deriv (fun u : ℝ ↦ (u + q) * Real.log |u + q|))) z = -((z + q) ^ 2)⁻¹ := by
  have d1 : ∀ y ∈ I, deriv (fun u : ℝ ↦ (u + q) * Real.log |u + q|) y = Real.log |y + q| + 1 :=
    fun y hy ↦ ((hasDerivAt_shift q y).mul (hasDerivAt_log_abs_shift (hNe y hy))).deriv.trans
      (by rw [one_mul, mul_inv_cancel₀ (hNe y hy)])
  have d2 : ∀ y ∈ I, deriv (deriv (fun u : ℝ ↦ (u + q) * Real.log |u + q|)) y = (y + q)⁻¹ :=
    fun y hy ↦ by
      rw [deriv_eq_of_eqOn hOpen hy d1, deriv_add_const,
        (hasDerivAt_log_abs_shift (hNe y hy)).deriv]
  rw [deriv_eq_of_eqOn hOpen hz d2, deriv_inv_shift (hNe z hz)]

private lemma third_deriv_sq_log_abs {I : Set ℝ} {q z : ℝ} (hOpen : IsOpen I)
    (hNe : ∀ y ∈ I, y + q ≠ 0) (hz : z ∈ I) :
    deriv (deriv (deriv (fun u : ℝ ↦ (u + q) ^ 2 * Real.log |u + q|))) z = 2 / (z + q) := by
  have d1 : ∀ y ∈ I, deriv (fun u : ℝ ↦ (u + q) ^ 2 * Real.log |u + q|) y =
      2 * (y + q) * Real.log |y + q| + (y + q) := fun y hy ↦
    (((hasDerivAt_shift q y).pow 2).mul (hasDerivAt_log_abs_shift (hNe y hy))).deriv.trans
      (by have hzq := hNe y hy; simp only [Pi.pow_apply]; field_simp; ring)
  have d2 : ∀ y ∈ I, deriv (deriv (fun u : ℝ ↦ (u + q) ^ 2 * Real.log |u + q|)) y =
      2 * Real.log |y + q| + 3 := fun y hy ↦ by
    have hzq := hNe y hy; rw [deriv_eq_of_eqOn hOpen hy d1]
    exact ((((hasDerivAt_shift q y).const_mul 2).mul (hasDerivAt_log_abs_shift hzq)).add
      (hasDerivAt_shift q y)).deriv.trans (by field_simp; ring)
  rw [deriv_eq_of_eqOn hOpen hz d2, deriv_add_const, deriv_const_mul_field,
    (hasDerivAt_log_abs_shift (hNe z hz)).deriv, div_eq_mul_inv]

private lemma third_deriv_abs_rpow {I : Set ℝ} {q p s z : ℝ} (hOpen : IsOpen I)
    (hs : s = 1 ∨ s = -1) (hNe : ∀ y ∈ I, y + q ≠ 0) (hAbs : ∀ y ∈ I, |y + q| = s * (y + q))
    (hz : z ∈ I) : deriv (deriv (deriv (fun u : ℝ ↦ |u + q| ^ p))) z =
      s * p * (p - 1) * (p - 2) * |z + q| ^ (p - 3) := by
  have hs2 : s * s = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hdStep : ∀ t : ℝ, ∀ y ∈ I, deriv (fun u : ℝ ↦ |u + q| ^ t) y = s * t * |y + q| ^ (t - 1) :=
    fun t y hy ↦ by
      have hzq := hNe y hy
      have hpow : |y + q| ^ t = |y + q| ^ (t - 1) * |y + q| := by
        rw [← Real.rpow_add_one (abs_ne_zero.mpr hzq), sub_add_cancel]
      rw [(hasDerivAt_abs_shift_rpow (q := q) (t := t) hzq).deriv, hpow, hAbs y hy]; field_simp
  have d2 : ∀ y ∈ I, deriv (deriv (fun u : ℝ ↦ |u + q| ^ p)) y =
      p * (p - 1) * |y + q| ^ (p - 2) := fun y hy ↦ by
    rw [deriv_eq_of_eqOn hOpen hy (hdStep p), deriv_const_mul_field, hdStep (p - 1) y hy,
      show p - 1 - 1 = p - 2 by ring]
    linear_combination p * (p - 1) * |y + q| ^ (p - 2) * hs2
  rw [deriv_eq_of_eqOn hOpen hz d2, deriv_const_mul_field, hdStep (p - 2) z hz,
    show p - 2 - 1 = p - 3 by ring]; ring

/-- Complete solution of `(a z + b) H''''(z) + c H'''(z) = 0` on an open convex interval `I_H`
avoiding `-b / a` when `a ≠ 0`: every `C^4` solution belongs to one of the seven families. -/
theorem classify_hamiltonian_ode {H : ℝ → ℝ} {I_H : Set ℝ} {a b c : ℝ}
    (hOpen : IsOpen I_H) (hConv : Convex ℝ I_H) (hH : ContDiffOn ℝ 4 H I_H)
    (habc : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0) (hSing : a ≠ 0 → -(b / a) ∉ I_H)
    (hODE : ∀ z ∈ I_H, (a * z + b) * deriv (deriv (deriv (deriv H))) z +
      c * deriv (deriv (deriv H)) z = 0) : IsClassifiedHamiltonian H I_H := by
  set w : ℝ → ℝ := deriv (deriv (deriv H))
  have hH3_reg : ContDiffOn ℝ 3 H I_H := hH.of_le (by norm_num)
  have hwC : ContDiffOn ℝ 1 w I_H :=
    ((hH.deriv_of_isOpen (m := 3) hOpen (by norm_num)).deriv_of_isOpen
      (m := 2) hOpen (by norm_num)).deriv_of_isOpen (m := 1) hOpen (by norm_num)
  have hConst : ∀ C : ℝ, (∀ z ∈ I_H, w z = C) → IsClassifiedHamiltonian H I_H := fun C hC ↦ by
    by_cases hC0 : C = 0
    · exact Or.inl (eq_quad_of_third_deriv_eq_zero hOpen hConv hH3_reg
        fun z hz ↦ (hC z hz).trans hC0)
    · rcases eq_add_quad_of_third_deriv_eq (fun y : ℝ ↦ (C / 6) * y ^ 3) hOpen hConv hH3_reg
          (contDiff_const.mul (contDiff_id.pow 3)).contDiffOn (fun z hz ↦ by
            have d1 : deriv (fun y : ℝ ↦ y ^ 3) = fun y ↦ 3 * y ^ 2 := funext fun y ↦ by simp
            have d2 : deriv (fun y : ℝ ↦ 3 * y ^ 2) = fun y ↦ 6 * y :=
              funext fun y ↦ by convert ((hasDerivAt_pow 2 y).const_mul 3).deriv using 1; ring
            change w z = _
            simp only [deriv_const_mul_field']; rw [d1, d2]; simp [hC z hz]) with ⟨h2, h1, h0, hEq⟩
      exact Or.inr (Or.inl ⟨C / 6, h2, h1, h0, div_ne_zero hC0 (by norm_num), hEq⟩)
  by_cases ha : a = 0
  · subst ha; by_cases hb : b = 0
    · subst hb
      exact hConst 0 fun z hz ↦ (mul_eq_zero.mp (by simpa using hODE z hz)).resolve_left (by tauto)
    · set k : ℝ := -(c / b)
      have hdiff : DifferentiableOn ℝ (fun z ↦ w z * Real.exp (-k * z)) I_H :=
        (hwC.differentiableOn (by norm_num)).mul (Real.differentiable_exp.comp
          ((differentiable_const (-k)).mul differentiable_id)).differentiableOn
      have hd0 : I_H.EqOn (deriv (fun z ↦ w z * Real.exp (-k * z))) 0 := fun z hz ↦ by
        have hw' := contDiffOn_hasDerivAt hOpen hwC (by norm_num) hz
        have he' : HasDerivAt (fun y : ℝ ↦ Real.exp (-k * y)) (Real.exp (-k * z) * -k) z :=
          (Real.hasDerivAt_exp (-k * z)).comp z (hasDerivAt_const_mul (-k) z)
        have hO := hODE z hz; simp only [zero_mul, zero_add] at hO
        have hwk : deriv w z - k * w z = 0 := by dsimp only [k]; field_simp; linarith
        exact (hw'.mul he').deriv.trans (by
          change deriv w z * Real.exp (-k * z) + w z * (Real.exp (-k * z) * -k) = (0 : ℝ)
          linear_combination Real.exp (-k * z) * hwk)
      rcases hOpen.exists_is_const_of_deriv_eq_zero hConv.isPreconnected hdiff hd0 with ⟨C, hC⟩
      have hw_eq : ∀ z ∈ I_H, w z = C * Real.exp (k * z) := fun z hz ↦ by
        rw [← hC z hz, mul_assoc, ← Real.exp_add]; simp
      by_cases hk : k = 0
      · exact hConst C fun z hz ↦ by simpa [hk] using hw_eq z hz
      · by_cases hC0 : C = 0
        · exact hConst 0 fun z hz ↦ by simpa [hC0] using hw_eq z hz
        · rcases eq_add_quad_of_third_deriv_eq (fun y : ℝ ↦ (C / k ^ 3) * Real.exp (k * y))
              hOpen hConv hH3_reg (contDiff_const.mul (Real.contDiff_exp.comp
                (contDiff_const.mul contDiff_id))).contDiffOn (fun z hz ↦ by
                  have dE : deriv (fun y : ℝ ↦ Real.exp (k * y)) = fun y ↦ k * Real.exp (k * y) :=
                    funext fun y ↦ ((Real.hasDerivAt_exp (k * y)).comp y
                      (hasDerivAt_const_mul k y)).deriv.trans (mul_comm _ _)
                  change w z = _; simp only [deriv_const_mul_field']
                  rw [hw_eq z hz, dE, deriv_const_mul_field', dE,
                    deriv_const_mul_field', deriv_const_mul_field', dE]; field_simp) with
            ⟨h2, h1, h0, hEq⟩
          exact Or.inr (Or.inr (Or.inl ⟨C / k ^ 3, k, h2, h1, h0,
            div_ne_zero hC0 (pow_ne_zero 3 hk), hk, hEq⟩))
  · set q : ℝ := b / a; set r : ℝ := -(c / a)
    have hNe : ∀ z ∈ I_H, z + q ≠ 0 := fun z hz h0 ↦
      hSing ha ((show z = -(b / a) by dsimp only [q] at h0; linarith) ▸ hz)
    have hdiff : DifferentiableOn ℝ (fun z ↦ w z * |z + q| ^ (-r)) I_H := fun z hz ↦
      (hwC.differentiableOn (by norm_num) z hz).mul
        (hasDerivAt_abs_shift_rpow (t := -r) (hNe z hz)).differentiableAt.differentiableWithinAt
    have hd0 : I_H.EqOn (deriv (fun z ↦ w z * |z + q| ^ (-r))) 0 := fun z hz ↦ by
      have hw' := contDiffOn_hasDerivAt hOpen hwC (by norm_num) hz
      have hO := hODE z hz; have hzq := hNe z hz
      have hab : a * z + b ≠ 0 :=
        (show a * z + b = a * (z + q) by dsimp only [q]; field_simp) ▸ mul_ne_zero ha hzq
      have hlin : deriv w z + (-r) * w z / (z + q) = 0 := by
        rw [show deriv w z + (-r) * w z / (z + q) =
          ((a * z + b) * deriv w z + c * w z) / (a * z + b) by
            dsimp only [q, r] at hzq ⊢; field_simp, hO, zero_div]
      exact (hw'.mul (hasDerivAt_abs_shift_rpow (q := q) (t := -r) hzq)).deriv.trans (by
        change deriv w z * |z + q| ^ (-r) + w z * (-r * |z + q| ^ (-r) / (z + q)) = (0 : ℝ)
        linear_combination |z + q| ^ (-r) * hlin)
    rcases hOpen.exists_is_const_of_deriv_eq_zero hConv.isPreconnected hdiff hd0 with ⟨C, hC⟩
    have hw_eq : ∀ z ∈ I_H, w z = C * |z + q| ^ r := fun z hz ↦ by
      rw [← hC z hz, mul_assoc, ← Real.rpow_add (abs_pos.mpr (hNe z hz)), neg_add_cancel,
        Real.rpow_zero, mul_one]
    by_cases hC0 : C = 0
    · exact hConst 0 fun z hz ↦ by simpa [hC0] using hw_eq z hz
    · set p : ℝ := r + 3
      by_cases hp3 : p = 3
      · exact hConst C fun z hz ↦ by simpa [show r = 0 by linarith] using hw_eq z hz
      · rcases exists_sign_on_convex hConv hNe with ⟨s, hs, hAbs⟩
        have ⟨hs0, hs2⟩ : s ≠ 0 ∧ s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hSolve : ∀ (c : ℝ) (ψ : ℝ → ℝ), ContDiffOn ℝ 3 ψ I_H →
            (∀ z ∈ I_H, c * deriv (deriv (deriv ψ)) z = C * |z + q| ^ r) →
            ∃ h2 h1 h0 : ℝ, ∀ z ∈ I_H, H z = c * ψ z + h2 * z ^ 2 + h1 * z + h0 :=
          fun c ψ hψ h3 ↦ eq_add_quad_of_third_deriv_eq (fun y ↦ c * ψ y) hOpen hConv hH3_reg
            (contDiffOn_const.mul hψ) fun z hz ↦ by
              change w z = _; simp only [deriv_const_mul_field']; rw [hw_eq z hz, h3 z hz]
        by_cases hp0 : p = 0
        · rcases hSolve (s * C / 2) (fun y ↦ Real.log |y + q|) (contDiffOn_log_abs_shift hNe)
              (fun z hz ↦ by
                have hzq := hNe z hz
                have hs3 : s ^ 3 = s := by rcases hs with rfl | rfl <;> norm_num
                rw [third_deriv_log_abs hOpen hNe hz, show r = -3 by linarith,
                  Real.rpow_neg (abs_nonneg _), show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
                  Real.rpow_natCast, hAbs z hz, mul_pow, hs3]; field_simp; nlinarith [hs2]) with
            ⟨h2, h1, h0, hEq⟩
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨s * C / 2, q, h2, h1, h0,
            div_ne_zero (mul_ne_zero hs0 hC0) two_ne_zero, hNe, hEq⟩))))
        · by_cases hp1 : p = 1
          · rcases hSolve (-C) (fun y ↦ (y + q) * Real.log |y + q|)
                ((contDiffOn_id.add contDiffOn_const).mul (contDiffOn_log_abs_shift hNe))
                (fun z hz ↦ by
                  rw [third_deriv_mul_log_abs hOpen hNe hz, show r = -2 by linarith,
                    Real.rpow_neg (abs_nonneg _), show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num,
                    Real.rpow_natCast, sq_abs]; ring) with ⟨h2, h1, h0, hEq⟩
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨-C, q, h2, h1, h0,
              neg_ne_zero.mpr hC0, hNe, by simpa [mul_assoc] using hEq⟩)))))
          · by_cases hp2 : p = 2
            · rcases hSolve (s * C / 2) (fun y ↦ (y + q) ^ 2 * Real.log |y + q|)
                  (((contDiffOn_id.add contDiffOn_const).pow 2).mul
                    (contDiffOn_log_abs_shift hNe)) (fun z hz ↦ by
                      have hzq := hNe z hz
                      rw [third_deriv_sq_log_abs hOpen hNe hz, show r = -1 by linarith,
                        Real.rpow_neg_one, hAbs z hz]; field_simp; nlinarith [hs2]) with
                ⟨h2, h1, h0, hEq⟩
              exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨s * C / 2, q, h2, h1, h0,
                div_ne_zero (mul_ne_zero hs0 hC0) two_ne_zero, hNe,
                by simpa [mul_assoc] using hEq⟩)))))
            · set h : ℝ := s * C / (p * (p - 1) * (p - 2))
              have hden : p * (p - 1) * (p - 2) ≠ 0 :=
                mul_ne_zero (mul_ne_zero hp0 (sub_ne_zero.mpr hp1)) (sub_ne_zero.mpr hp2)
              rcases hSolve h (fun y ↦ |y + q| ^ p) (contDiffOn_abs_shift_rpow hNe) (fun z hz ↦ by
                  rw [third_deriv_abs_rpow hOpen hs hNe hAbs hz, show p - 3 = r by linarith]
                  dsimp only [h]; field_simp; rw [hs2, one_mul]) with ⟨h2, h1, h0, hEq⟩
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h, q, p, h2, h1, h0,
                div_ne_zero (mul_ne_zero hs0 hC0) hden, hp0, hp1, hp2, hp3, hNe, hEq⟩)))

/-- Subinterval corollary: if `-b / a` lies inside `I_H` when `a ≠ 0`, then `H` matches one of
the seven classified Hamiltonian families on both sides of `-b / a`. -/
theorem classify_hamiltonian_ode_subinterval {H : ℝ → ℝ} {I_H : Set ℝ} {a b c : ℝ}
    (hOpen : IsOpen I_H) (hConv : Convex ℝ I_H) (hH : ContDiffOn ℝ 4 H I_H) (ha : a ≠ 0)
    (hODE : ∀ z ∈ I_H, (a * z + b) * deriv (deriv (deriv (deriv H))) z +
      c * deriv (deriv (deriv H)) z = 0) :
    IsClassifiedHamiltonian H (I_H ∩ Set.Ioi (-(b / a))) ∧
    IsClassifiedHamiltonian H (I_H ∩ Set.Iio (-(b / a))) :=
  ⟨classify_hamiltonian_ode (hOpen.inter isOpen_Ioi) (hConv.inter (convex_Ioi _))
      (hH.mono Set.inter_subset_left) (Or.inl ha) (fun _ h ↦ lt_irrefl _ h.2) fun _ h ↦ hODE _ h.1,
   classify_hamiltonian_ode (hOpen.inter isOpen_Iio) (hConv.inter (convex_Iio _))
      (hH.mono Set.inter_subset_left) (Or.inl ha) (fun _ h ↦ lt_irrefl _ h.2) fun _ h ↦ hODE _ h.1⟩

end
end Papers.arxiv_2305_06871
