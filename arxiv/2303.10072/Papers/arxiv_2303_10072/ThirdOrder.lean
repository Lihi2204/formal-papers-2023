module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Douglas R. Anderson, Masakazu Onitsuka,
   "Hyers-Ulam Stability For A Type Of Discrete Hill Equation", arXiv:2303.10072,
   https://arxiv.org/abs/2303.10072. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Fin.VecNotation
public import Papers.arxiv_2303_10072.Defs
public import Papers.arxiv_2303_10072.FirstOrder
public import Papers.arxiv_2303_10072.SecondOrderHill

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Third-Order Periodic $h$-Difference Equations: Hyers-Ulam Stability

Formalization of Section 5 of Anderson and Onitsuka (`arXiv:2303.10072`), establishing Hyers-Ulam
stability and sharp stability constants $K_0(\lambda) K_0(-\lambda)^2$ and
$K_0(\lambda)^2 K_0(-\lambda)$ for four third-order linear $h$-difference equations factored via
the discrete Hill operator and first-order $h$-difference operators on $\mathcal{H}$.

## Main declarations
- `Papers.arxiv_2303_10072.thirdOrderOp`: third-order $h$-difference operator
  $\Delta_h^3 y + p \Delta_h^2 y + q \Delta_h y + r y$.
- `Papers.arxiv_2303_10072.IsThirdOrderHUSConst`, `IsThirdOrderHUS`: Hyers-Ulam stability
  predicates for third-order equations on $\mathcal{H}$.
- `Papers.arxiv_2303_10072.thirdOrderOp1`, `thirdOrder1_hus_const`, `thirdOrder1_hus`:
  equation `\eqref{third}` with coefficients `\eqref{pqr}`, constant $K_0(\lambda) K_0(-\lambda)^2$
  (Theorem `thm5.2`).
- `Papers.arxiv_2303_10072.thirdOrderOp2`, `thirdOrder2_hus_const`, `thirdOrder2_hus`:
  equation `\eqref{third}` with coefficients `\eqref{pqr2}`, constant $K_0(\lambda)^2 K_0(-\lambda)$
  (Theorem `thm5.3`).
- `Papers.arxiv_2303_10072.thirdOrderOp3`, `thirdOrder3_hus_const`, `thirdOrder3_hus`:
  equation `\eqref{third}` with coefficients `\eqref{pqr3}`, constant $K_0(\lambda) K_0(-\lambda)^2$
  (Theorem `thm5.4`).
- `Papers.arxiv_2303_10072.thirdOrderOp4`, `thirdOrder4_hus_const`, `thirdOrder4_hus`:
  equation `\eqref{third}` with coefficients `\eqref{pqr4}`, constant $K_0(\lambda)^2 K_0(-\lambda)$
  (Theorem `thm5.5`).
- `Papers.arxiv_2303_10072.thirdOrder_hus_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witness instantiating all four third-order stability theorems on a non-constant
  $2$-cycle.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 5,
  equations `\eqref{third}`, `\eqref{pqr}`, `\eqref{pqr2}`, `\eqref{pqr3}`, `\eqref{pqr4}`, and
  Theorems `thm5.2`, `thm5.3`, `thm5.4`, `thm5.5`.

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- General third-order linear $h$-difference operator
$\Delta_h^3 y(t) + p(t)\Delta_h^2 y(t) + q(t)\Delta_h y(t) + r(t) y(t)$ on $\mathcal{H}$. -/
def thirdOrderOp (h : ℝ) (p q r y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff3 h y t + p t * fwdDiff2 h y t + q t * fwdDiff h y t + r t * y t

theorem thirdOrderOp_def (h : ℝ) (p q r y : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp h p q r y t =
      fwdDiff3 h y t + p t * fwdDiff2 h y t + q t * fwdDiff h y t + r t * y t :=
  rfl

/-- `K` is a Hyers-Ulam stability constant for the third-order equation `\eqref{third}` on
$\mathcal{H}$. -/
def IsThirdOrderHUSConst (h : ℝ) (p q r : meshSet h → ℝ) (K : ℝ) : Prop :=
  0 < K ∧
    ∀ (ε : ℝ), 0 < ε → ∀ (ξ : meshSet h → ℝ),
      (∀ t : meshSet h, |thirdOrderOp h p q r ξ t| ≤ ε) →
      ∃ y : meshSet h → ℝ,
        (∀ t : meshSet h, thirdOrderOp h p q r y t = 0) ∧
        (∀ t : meshSet h, |ξ t - y t| ≤ K * ε)

/-- Hyers-Ulam stability of the third-order equation `\eqref{third}` on $\mathcal{H}$. -/
def IsThirdOrderHUS (h : ℝ) (p q r : meshSet h → ℝ) : Prop :=
  ∃ K : ℝ, IsThirdOrderHUSConst h p q r K

/-- Coefficients `(p, q, r)` of `\eqref{pqr}` for Theorem `thm5.2`. -/
def thirdOrderP1 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  lam (stepMesh h (stepMesh h t))

theorem thirdOrderP1_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderP1 h lam t = lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $q(t)$ in `\eqref{pqr}` for Theorem `thm5.2`. -/
def thirdOrderQ1 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  2 * fwdDiff h lam (stepMesh h t) + fwdDiff h lam (stepMesh h (stepMesh h t)) -
    lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t)))

theorem thirdOrderQ1_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderQ1 h lam t =
      2 * fwdDiff h lam (stepMesh h t) + fwdDiff h lam (stepMesh h (stepMesh h t)) -
        lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t))) :=
  rfl

/-- Coefficient $r(t)$ in `\eqref{pqr}` for Theorem `thm5.2`. -/
def thirdOrderR1 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff2 h lam t + lam t * fwdDiff h lam (stepMesh h (stepMesh h t)) -
    lam t * lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t)))

theorem thirdOrderR1_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderR1 h lam t =
      fwdDiff2 h lam t + lam t * fwdDiff h lam (stepMesh h (stepMesh h t)) -
        lam t * lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t))) :=
  rfl

/-- Third-order operator `\eqref{third}` with coefficients `\eqref{pqr}`. -/
def thirdOrderOp1 (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  thirdOrderOp h (thirdOrderP1 h lam) (thirdOrderQ1 h lam) (thirdOrderR1 h lam) y t

theorem thirdOrderOp1_def (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp1 h lam y t =
      thirdOrderOp h (thirdOrderP1 h lam) (thirdOrderQ1 h lam) (thirdOrderR1 h lam) y t :=
  rfl

/-- Coefficient $p(t)$ in `\eqref{pqr2}` for Theorem `thm5.3`. -/
def thirdOrderP2 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  -lam (stepMesh h (stepMesh h t))

theorem thirdOrderP2_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderP2 h lam t = -lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $q(t)$ in `\eqref{pqr2}` for Theorem `thm5.3`. -/
def thirdOrderQ2 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  -2 * fwdDiff h lam (stepMesh h t) + fwdDiff h lam (stepMesh h (stepMesh h t)) -
    lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t)))

theorem thirdOrderQ2_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderQ2 h lam t =
      -2 * fwdDiff h lam (stepMesh h t) + fwdDiff h lam (stepMesh h (stepMesh h t)) -
        lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t))) :=
  rfl

/-- Coefficient $r(t)$ in `\eqref{pqr2}` for Theorem `thm5.3`. -/
def thirdOrderR2 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  -fwdDiff2 h lam t - lam t * fwdDiff h lam (stepMesh h (stepMesh h t)) +
    lam t * lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t)))

theorem thirdOrderR2_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderR2 h lam t =
      -fwdDiff2 h lam t - lam t * fwdDiff h lam (stepMesh h (stepMesh h t)) +
        lam t * lam (stepMesh h (stepMesh h t)) * lam (stepMesh h (stepMesh h (stepMesh h t))) :=
  rfl

/-- Third-order operator `\eqref{third}` with coefficients `\eqref{pqr2}`. -/
def thirdOrderOp2 (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  thirdOrderOp h (thirdOrderP2 h lam) (thirdOrderQ2 h lam) (thirdOrderR2 h lam) y t

theorem thirdOrderOp2_def (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp2 h lam y t =
      thirdOrderOp h (thirdOrderP2 h lam) (thirdOrderQ2 h lam) (thirdOrderR2 h lam) y t :=
  rfl

/-- Coefficient $p(t)$ in `\eqref{pqr3}` for Theorem `thm5.4`. -/
def thirdOrderP3 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  lam (stepMesh h (stepMesh h t))

theorem thirdOrderP3_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderP3 h lam t = lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $q(t)$ in `\eqref{pqr3}` for Theorem `thm5.4`. -/
def thirdOrderQ3 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff h lam (stepMesh h t) - lam (stepMesh h t) * lam (stepMesh h (stepMesh h t))

theorem thirdOrderQ3_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderQ3 h lam t =
      fwdDiff h lam (stepMesh h t) - lam (stepMesh h t) * lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $r(t)$ in `\eqref{pqr3}` for Theorem `thm5.4`. -/
def thirdOrderR3 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff2 h lam t - lam t * fwdDiff h lam (stepMesh h t) -
    lam t * lam (stepMesh h t) * lam (stepMesh h (stepMesh h t))

theorem thirdOrderR3_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderR3 h lam t =
      fwdDiff2 h lam t - lam t * fwdDiff h lam (stepMesh h t) -
        lam t * lam (stepMesh h t) * lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Third-order operator `\eqref{third}` with coefficients `\eqref{pqr3}`. -/
def thirdOrderOp3 (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  thirdOrderOp h (thirdOrderP3 h lam) (thirdOrderQ3 h lam) (thirdOrderR3 h lam) y t

theorem thirdOrderOp3_def (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp3 h lam y t =
      thirdOrderOp h (thirdOrderP3 h lam) (thirdOrderQ3 h lam) (thirdOrderR3 h lam) y t :=
  rfl

/-- Coefficient $p(t)$ in `\eqref{pqr4}` for Theorem `thm5.5`. -/
def thirdOrderP4 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  -lam (stepMesh h (stepMesh h t))

theorem thirdOrderP4_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderP4 h lam t = -lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $q(t)$ in `\eqref{pqr4}` for Theorem `thm5.5`. -/
def thirdOrderQ4 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff h lam (stepMesh h t) - lam (stepMesh h t) * lam (stepMesh h (stepMesh h t))

theorem thirdOrderQ4_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderQ4 h lam t =
      fwdDiff h lam (stepMesh h t) - lam (stepMesh h t) * lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Coefficient $r(t)$ in `\eqref{pqr4}` for Theorem `thm5.5`. -/
def thirdOrderR4 (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  fwdDiff2 h lam t - lam (stepMesh h t) * fwdDiff h lam (stepMesh h t) -
    (lam (stepMesh h t) + lam (stepMesh h (stepMesh h t))) * fwdDiff h lam t +
    lam t * lam (stepMesh h t) * lam (stepMesh h (stepMesh h t))

theorem thirdOrderR4_def (h : ℝ) (lam : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderR4 h lam t =
      fwdDiff2 h lam t - lam (stepMesh h t) * fwdDiff h lam (stepMesh h t) -
        (lam (stepMesh h t) + lam (stepMesh h (stepMesh h t))) * fwdDiff h lam t +
        lam t * lam (stepMesh h t) * lam (stepMesh h (stepMesh h t)) :=
  rfl

/-- Third-order operator `\eqref{third}` with coefficients `\eqref{pqr4}`. -/
def thirdOrderOp4 (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  thirdOrderOp h (thirdOrderP4 h lam) (thirdOrderQ4 h lam) (thirdOrderR4 h lam) y t

theorem thirdOrderOp4_def (h : ℝ) (lam y : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp4 h lam y t =
      thirdOrderOp h (thirdOrderP4 h lam) (thirdOrderQ4 h lam) (thirdOrderR4 h lam) y t :=
  rfl

/-- Factorization of `thirdOrderOp1` via the discrete Hill operator applied to
$\Delta_h \xi + \lambda \xi$. -/
theorem thirdOrderOp1_factor {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp1 h lam ξ t =
      discreteHillOp h (fun s => lam (stepMesh h (stepMesh h s)))
        (fun s => fwdDiff h ξ s + lam s * ξ s) t := by
  simp only [thirdOrderOp1, thirdOrderOp_def, thirdOrderP1, thirdOrderQ1, thirdOrderR1,
    discreteHillOp_def, fwdDiff3_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

/-- Factorization of `thirdOrderOp2` via the discrete Hill operator applied to
$\Delta_h \xi - \lambda \xi$. -/
theorem thirdOrderOp2_factor {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp2 h lam ξ t =
      discreteHillOp h (fun s => lam (stepMesh h (stepMesh h s)))
        (fun s => fwdDiff h ξ s - lam s * ξ s) t := by
  simp only [thirdOrderOp2, thirdOrderOp_def, thirdOrderP2, thirdOrderQ2, thirdOrderR2,
    discreteHillOp_def, fwdDiff3_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

/-- Factorization of `thirdOrderOp3` via the first-order operator applied to the discrete Hill
operator. -/
theorem thirdOrderOp3_factor {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp3 h lam ξ t =
      fwdDiff h (discreteHillOp h lam ξ) t +
        lam (stepMesh h (stepMesh h t)) * discreteHillOp h lam ξ t := by
  simp only [thirdOrderOp3, thirdOrderOp_def, thirdOrderP3, thirdOrderQ3, thirdOrderR3,
    discreteHillOp_def, fwdDiff3_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

/-- Factorization of `thirdOrderOp4` via the first-order operator applied to the discrete Hill
operator. -/
theorem thirdOrderOp4_factor {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ) (t : meshSet h) :
    thirdOrderOp4 h lam ξ t =
      fwdDiff h (discreteHillOp h lam ξ) t -
        lam (stepMesh h (stepMesh h t)) * discreteHillOp h lam ξ t := by
  simp only [thirdOrderOp4, thirdOrderOp_def, thirdOrderP4, thirdOrderQ4, thirdOrderR4,
    discreteHillOp_def, fwdDiff3_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

private def shift2Right (h : ℝ) (φ : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  match meshIndex h t with
  | 0 => 0
  | 1 => 0
  | m + 2 => φ (meshPoint h m)

private theorem shift2Right_meshPoint {h : ℝ} (hh : 0 < h) (φ : meshSet h → ℝ) (m : ℕ) :
    shift2Right h φ (meshPoint h (m + 2)) = φ (meshPoint h m) := by
  simp [shift2Right, meshIndex_meshPoint hh]

private theorem hyersUlamConst0_pos_pair {h : ℝ} (hh : 0 < h) {n : ℕ} (hn : 0 < n)
    {c : Fin n → ℝ} (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    0 < hyersUlamConst0 h n hn c ∧ 0 < hyersUlamConst0 h n hn (fun i => -c i) := by
  have hc_neg_alt : ∀ i : Fin n, 1 + h * (-c i) ≠ 0 := fun i h0 =>
    hc_neg i (by linarith [mul_neg h (c i)])
  exact ⟨hyersUlamConst0_pos hh hn hc_pos hne_pos, hyersUlamConst0_pos hh hn hc_neg_alt hne_neg⟩

private def padInit2 (h : ℝ) (op : (meshSet h → ℝ) → meshSet h → ℝ)
    (ψ : meshSet h → ℝ) (t : meshSet h) : ℝ :=
  match meshIndex h t with
  | 0 => op ψ (meshPoint h 0)
  | 1 => op ψ (meshPoint h 1)
  | _ + 2 => 0

private theorem padInit2_succ2 {h : ℝ} (hh : 0 < h) (op : (meshSet h → ℝ) → meshSet h → ℝ)
    (ψ : meshSet h → ℝ) (m : ℕ) :
    padInit2 h op ψ (meshPoint h (m + 2)) = 0 := by
  simp [padInit2, meshIndex_meshPoint hh]

private theorem padInit2_res_le {h : ℝ} (hh : 0 < h) (op : (meshSet h → ℝ) → meshSet h → ℝ)
    (ψ : meshSet h → ℝ) {ε : ℝ} (hε : 0 < ε)
    (htail : ∀ m : ℕ, |op ψ (meshPoint h (m + 2))| ≤ ε) (t : meshSet h) :
    |op ψ t - padInit2 h op ψ t| ≤ ε := by
  rcases t.2 with ⟨k, hk⟩
  have ht : t = meshPoint h k := Subtype.ext hk.symm
  subst ht
  rcases k with _ | _ | m
  · have hf0 : padInit2 h op ψ (meshPoint h 0) = op ψ (meshPoint h 0) := by
      simp [padInit2, meshIndex_meshPoint hh]
    rw [hf0, sub_self, abs_zero]
    exact hε.le
  · have hf1 : padInit2 h op ψ (meshPoint h 1) = op ψ (meshPoint h 1) := by
      simp [padInit2, meshIndex_meshPoint hh]
    rw [hf1, sub_self, abs_zero]
    exact hε.le
  · rw [padInit2_succ2 hh, sub_zero]
    exact htail m

private theorem shift2Right_bound {h : ℝ} (hh : 0 < h) (φ x : meshSet h → ℝ) {B : ℝ}
    (hx : ∀ t : meshSet h, |shift2Right h φ t - x t| ≤ B) (t : meshSet h) :
    |φ t - x (stepMesh h (stepMesh h t))| ≤ B := by
  rcases t.2 with ⟨m, hm⟩
  have ht : t = meshPoint h m := Subtype.ext hm.symm
  subst ht
  rw [stepMesh_meshPoint, stepMesh_meshPoint, ← shift2Right_meshPoint hh φ m]
  exact hx (meshPoint h (m + 2))

/-- Theorem `thm5.2`: Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr}` and stability
constant $K = K_0(\lambda) (K_0(-\lambda))^2$. -/
theorem thirdOrder1_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUSConst h (thirdOrderP1 h lam) (thirdOrderQ1 h lam) (thirdOrderR1 h lam)
      (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) ^ 2) := by
  obtain ⟨hKpos, hKneg⟩ := hyersUlamConst0_pos_pair hh hlam.1 hc_pos hc_neg hne_pos hne_neg
  refine ⟨mul_pos hKpos (sq_pos_of_pos hKneg), fun ε hε ξ hξ => ?_⟩
  let φ : meshSet h → ℝ := fun s => fwdDiff h ξ s + lam s * ξ s
  let ψ : meshSet h → ℝ := shift2Right h φ
  let f : meshSet h → ℝ := padInit2 h (discreteHillOp h lam) ψ
  have hψ_res : ∀ t : meshSet h, |discreteHillOp h lam ψ t - f t| ≤ ε :=
    padInit2_res_le hh (discreteHillOp h lam) ψ hε fun m => by
      have heq :
          discreteHillOp h lam ψ (meshPoint h (m + 2)) = thirdOrderOp1 h lam ξ (meshPoint h m) := by
        rw [thirdOrderOp1_factor hh]
        dsimp only [ψ, φ]
        simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_meshPoint, stepMesh_meshPoint,
          shift2Right_meshPoint hh]
      rw [heq]
      exact hξ (meshPoint h m)
  obtain ⟨x, hx_sol, hx_bound⟩ :=
    (discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg f).2 ε hε ψ hψ_res
  have hφ_bound :
      ∀ t : meshSet h,
        |fwdDiff h ξ t + lam t * ξ t - x (stepMesh h (stepMesh h t))| ≤
          hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε :=
    shift2Right_bound hh φ x hx_bound
  have hε' : 0 < hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε :=
    mul_pos (mul_pos hKpos hKneg) hε
  obtain ⟨η, hη_sol, hη_bound⟩ :=
    (firstOrderNonhom_hus_const hh hlam hc_neg hne_neg
      (fun s => x (stepMesh h (stepMesh h s)))).2 _ hε' ξ hφ_bound
  refine ⟨η, fun t => ?_, fun t => ?_⟩
  · change thirdOrderOp1 h lam η t = 0
    rw [thirdOrderOp1_factor hh]
    have h1 :
        (fun s => fwdDiff h η s + lam s * η s) =
          (fun s => x (stepMesh h (stepMesh h s))) := funext hη_sol
    rw [h1]
    rcases t.2 with ⟨m, hm⟩
    have ht : t = meshPoint h m := Subtype.ext hm.symm
    subst ht
    have hx2 := hx_sol (meshPoint h (m + 2))
    dsimp only [f] at hx2
    rw [padInit2_succ2 hh] at hx2
    have heq :
        discreteHillOp h (fun s => lam (stepMesh h (stepMesh h s)))
            (fun s => x (stepMesh h (stepMesh h s))) (meshPoint h m) =
          discreteHillOp h lam x (meshPoint h (m + 2)) := by
      simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_meshPoint, stepMesh_meshPoint]
    rw [heq]
    exact hx2
  · calc
      |ξ t - η t| ≤
          hyersUlamConst0 h n hlam.1 (fun i => -c i) *
            (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε) :=
        hη_bound t
      _ = hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) ^ 2 * ε := by
        ring

/-- Existential Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr}` on $\mathcal{H}$. -/
theorem thirdOrder1_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUS h (thirdOrderP1 h lam) (thirdOrderQ1 h lam) (thirdOrderR1 h lam) :=
  ⟨_, thirdOrder1_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

/-- Theorem `thm5.3`: Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr2}` and stability
constant $K = (K_0(\lambda))^2 K_0(-\lambda)$. -/
theorem thirdOrder2_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUSConst h (thirdOrderP2 h lam) (thirdOrderQ2 h lam) (thirdOrderR2 h lam)
      (hyersUlamConst0 h n hlam.1 c ^ 2 * hyersUlamConst0 h n hlam.1 (fun i => -c i)) := by
  obtain ⟨hKpos, hKneg⟩ := hyersUlamConst0_pos_pair hh hlam.1 hc_pos hc_neg hne_pos hne_neg
  refine ⟨mul_pos (sq_pos_of_pos hKpos) hKneg, fun ε hε ξ hξ => ?_⟩
  let φ : meshSet h → ℝ := fun s => fwdDiff h ξ s - lam s * ξ s
  let ψ : meshSet h → ℝ := shift2Right h φ
  let f : meshSet h → ℝ := padInit2 h (discreteHillOp h lam) ψ
  have hψ_res : ∀ t : meshSet h, |discreteHillOp h lam ψ t - f t| ≤ ε :=
    padInit2_res_le hh (discreteHillOp h lam) ψ hε fun m => by
      have heq :
          discreteHillOp h lam ψ (meshPoint h (m + 2)) = thirdOrderOp2 h lam ξ (meshPoint h m) := by
        rw [thirdOrderOp2_factor hh]
        dsimp only [ψ, φ]
        simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_meshPoint, stepMesh_meshPoint,
          shift2Right_meshPoint hh]
      rw [heq]
      exact hξ (meshPoint h m)
  obtain ⟨x, hx_sol, hx_bound⟩ :=
    (discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg f).2 ε hε ψ hψ_res
  have hφ_bound :
      ∀ t : meshSet h,
        |fwdDiff h ξ t + (-lam t) * ξ t - x (stepMesh h (stepMesh h t))| ≤
          hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε := by
    intro t
    have hsub : fwdDiff h ξ t + (-lam t) * ξ t = φ t := by
      dsimp [φ]
      ring
    rw [hsub]
    exact shift2Right_bound hh φ x hx_bound t
  have hc_pos_neg : ∀ i : Fin n, 1 - h * (-c i) ≠ 0 := fun i h0 =>
    hc_pos i (by linarith [mul_neg h (c i)])
  have hneg_neg : (fun i : Fin n => -(-c i)) = c := funext fun i => neg_neg (c i)
  have hne_neg_neg : |cycleProd h n (fun i => -(-c i))| ≠ 1 := by
    rwa [hneg_neg]
  have hε' : 0 < hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε :=
    mul_pos (mul_pos hKpos hKneg) hε
  obtain ⟨η, hη_sol, hη_bound⟩ :=
    (firstOrderNonhom_hus_const hh hlam.neg hc_pos_neg hne_neg_neg
      (fun s => x (stepMesh h (stepMesh h s)))).2 _ hε' ξ hφ_bound
  refine ⟨η, fun t => ?_, fun t => ?_⟩
  · change thirdOrderOp2 h lam η t = 0
    rw [thirdOrderOp2_factor hh]
    have h1 :
        (fun s => fwdDiff h η s - lam s * η s) =
          (fun s => x (stepMesh h (stepMesh h s))) := by
      funext s
      have hs := hη_sol s
      linarith [neg_mul (lam s) (η s)]
    rw [h1]
    rcases t.2 with ⟨m, hm⟩
    have ht : t = meshPoint h m := Subtype.ext hm.symm
    subst ht
    have hx2 := hx_sol (meshPoint h (m + 2))
    dsimp only [f] at hx2
    rw [padInit2_succ2 hh] at hx2
    have heq :
        discreteHillOp h (fun s => lam (stepMesh h (stepMesh h s)))
            (fun s => x (stepMesh h (stepMesh h s))) (meshPoint h m) =
          discreteHillOp h lam x (meshPoint h (m + 2)) := by
      simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_meshPoint, stepMesh_meshPoint]
    rw [heq]
    exact hx2
  · have hbound := hη_bound t
    rw [hneg_neg] at hbound
    calc
      |ξ t - η t| ≤
          hyersUlamConst0 h n hlam.1 c *
            (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε) :=
        hbound
      _ = hyersUlamConst0 h n hlam.1 c ^ 2 * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε := by
        ring

/-- Existential Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr2}` on $\mathcal{H}$. -/
theorem thirdOrder2_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUS h (thirdOrderP2 h lam) (thirdOrderQ2 h lam) (thirdOrderR2 h lam) :=
  ⟨_, thirdOrder2_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

/-- Theorem `thm5.4`: Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr3}` and stability
constant $K = K_0(\lambda) (K_0(-\lambda))^2$. -/
theorem thirdOrder3_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUSConst h (thirdOrderP3 h lam) (thirdOrderQ3 h lam) (thirdOrderR3 h lam)
      (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) ^ 2) := by
  obtain ⟨hKpos, hKneg⟩ := hyersUlamConst0_pos_pair hh hlam.1 hc_pos hc_neg hne_pos hne_neg
  refine ⟨mul_pos hKpos (sq_pos_of_pos hKneg), fun ε hε ξ hξ => ?_⟩
  let φ : meshSet h → ℝ := discreteHillOp h lam ξ
  let ψ : meshSet h → ℝ := shift2Right h φ
  let op1 : (meshSet h → ℝ) → meshSet h → ℝ := fun u t => fwdDiff h u t + lam t * u t
  let f : meshSet h → ℝ := padInit2 h op1 ψ
  have hψ_res : ∀ t : meshSet h, |fwdDiff h ψ t + lam t * ψ t - f t| ≤ ε :=
    padInit2_res_le hh op1 ψ hε fun m => by
      have heq :
          op1 ψ (meshPoint h (m + 2)) = thirdOrderOp3 h lam ξ (meshPoint h m) := by
        rw [thirdOrderOp3_factor hh]
        dsimp only [op1, ψ, φ]
        simp only [fwdDiff_meshPoint, stepMesh_meshPoint, shift2Right_meshPoint hh]
      rw [heq]
      exact hξ (meshPoint h m)
  obtain ⟨x, hx_sol, hx_bound⟩ :=
    (firstOrderNonhom_hus_const hh hlam hc_neg hne_neg f).2 ε hε ψ hψ_res
  have hφ_bound :
      ∀ t : meshSet h,
        |discreteHillOp h lam ξ t - x (stepMesh h (stepMesh h t))| ≤
          hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε :=
    shift2Right_bound hh φ x hx_bound
  have hε' : 0 < hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε := mul_pos hKneg hε
  obtain ⟨η, hη_sol, hη_bound⟩ :=
    (discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg
      (fun s => x (stepMesh h (stepMesh h s)))).2 _ hε' ξ hφ_bound
  refine ⟨η, fun t => ?_, fun t => ?_⟩
  · change thirdOrderOp3 h lam η t = 0
    rw [thirdOrderOp3_factor hh]
    have h1 :
        discreteHillOp h lam η = (fun s => x (stepMesh h (stepMesh h s))) := funext hη_sol
    rw [h1]
    rcases t.2 with ⟨m, hm⟩
    have ht : t = meshPoint h m := Subtype.ext hm.symm
    subst ht
    have hx2 := hx_sol (meshPoint h (m + 2))
    dsimp only [f, op1] at hx2
    rw [padInit2_succ2 hh] at hx2
    have heq :
        fwdDiff h (fun s => x (stepMesh h (stepMesh h s))) (meshPoint h m) +
            lam (stepMesh h (stepMesh h (meshPoint h m))) *
              x (stepMesh h (stepMesh h (meshPoint h m))) =
          fwdDiff h x (meshPoint h (m + 2)) +
            lam (meshPoint h (m + 2)) * x (meshPoint h (m + 2)) := by
      simp only [fwdDiff_meshPoint, stepMesh_meshPoint]
    rw [heq]
    exact hx2
  · calc
      |ξ t - η t| ≤
          hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) *
            (hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε) :=
        hη_bound t
      _ = hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) ^ 2 * ε := by
        ring

/-- Existential Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr3}` on $\mathcal{H}$. -/
theorem thirdOrder3_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUS h (thirdOrderP3 h lam) (thirdOrderQ3 h lam) (thirdOrderR3 h lam) :=
  ⟨_, thirdOrder3_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

/-- Theorem `thm5.5`: Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr4}` and stability
constant $K = (K_0(\lambda))^2 K_0(-\lambda)$. -/
theorem thirdOrder4_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUSConst h (thirdOrderP4 h lam) (thirdOrderQ4 h lam) (thirdOrderR4 h lam)
      (hyersUlamConst0 h n hlam.1 c ^ 2 * hyersUlamConst0 h n hlam.1 (fun i => -c i)) := by
  obtain ⟨hKpos, hKneg⟩ := hyersUlamConst0_pos_pair hh hlam.1 hc_pos hc_neg hne_pos hne_neg
  have hc_pos_neg : ∀ i : Fin n, 1 - h * (-c i) ≠ 0 := fun i h0 =>
    hc_pos i (by linarith [mul_neg h (c i)])
  have hneg_neg : (fun i : Fin n => -(-c i)) = c := funext fun i => neg_neg (c i)
  have hne_neg_neg : |cycleProd h n (fun i => -(-c i))| ≠ 1 := by
    rwa [hneg_neg]
  refine ⟨mul_pos (sq_pos_of_pos hKpos) hKneg, fun ε hε ξ hξ => ?_⟩
  let φ : meshSet h → ℝ := discreteHillOp h lam ξ
  let ψ : meshSet h → ℝ := shift2Right h φ
  let op1 : (meshSet h → ℝ) → meshSet h → ℝ := fun u t => fwdDiff h u t + (-lam t) * u t
  let f : meshSet h → ℝ := padInit2 h op1 ψ
  have hψ_res : ∀ t : meshSet h, |fwdDiff h ψ t + (-lam t) * ψ t - f t| ≤ ε :=
    padInit2_res_le hh op1 ψ hε fun m => by
      have heq :
          op1 ψ (meshPoint h (m + 2)) = thirdOrderOp4 h lam ξ (meshPoint h m) := by
        rw [thirdOrderOp4_factor hh]
        dsimp only [op1, ψ, φ]
        simp only [fwdDiff_meshPoint, stepMesh_meshPoint, shift2Right_meshPoint hh]
        ring
      rw [heq]
      exact hξ (meshPoint h m)
  obtain ⟨x, hx_sol, hx_bound⟩ :=
    (firstOrderNonhom_hus_const hh hlam.neg hc_pos_neg hne_neg_neg f).2 ε hε ψ hψ_res
  have hφ_bound :
      ∀ t : meshSet h,
        |discreteHillOp h lam ξ t - x (stepMesh h (stepMesh h t))| ≤
          hyersUlamConst0 h n hlam.1 c * ε := by
    intro t
    have hbound := shift2Right_bound hh φ x hx_bound t
    rwa [hneg_neg] at hbound
  have hε' : 0 < hyersUlamConst0 h n hlam.1 c * ε := mul_pos hKpos hε
  obtain ⟨η, hη_sol, hη_bound⟩ :=
    (discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg
      (fun s => x (stepMesh h (stepMesh h s)))).2 _ hε' ξ hφ_bound
  refine ⟨η, fun t => ?_, fun t => ?_⟩
  · change thirdOrderOp4 h lam η t = 0
    rw [thirdOrderOp4_factor hh]
    have h1 :
        discreteHillOp h lam η = (fun s => x (stepMesh h (stepMesh h s))) := funext hη_sol
    rw [h1]
    rcases t.2 with ⟨m, hm⟩
    have ht : t = meshPoint h m := Subtype.ext hm.symm
    subst ht
    have hx2 := hx_sol (meshPoint h (m + 2))
    dsimp only [f, op1] at hx2
    rw [padInit2_succ2 hh] at hx2
    have heq :
        fwdDiff h (fun s => x (stepMesh h (stepMesh h s))) (meshPoint h m) -
            lam (stepMesh h (stepMesh h (meshPoint h m))) *
              x (stepMesh h (stepMesh h (meshPoint h m))) =
          fwdDiff h x (meshPoint h (m + 2)) +
            (-lam (meshPoint h (m + 2))) * x (meshPoint h (m + 2)) := by
      simp only [fwdDiff_meshPoint, stepMesh_meshPoint]
      ring
    rw [heq]
    exact hx2
  · calc
      |ξ t - η t| ≤
          hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) *
            (hyersUlamConst0 h n hlam.1 c * ε) :=
        hη_bound t
      _ = hyersUlamConst0 h n hlam.1 c ^ 2 * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε := by
        ring

/-- Existential Hyers-Ulam stability of `\eqref{third}` with `\eqref{pqr4}` on $\mathcal{H}$. -/
theorem thirdOrder4_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsThirdOrderHUS h (thirdOrderP4 h lam) (thirdOrderQ4 h lam) (thirdOrderR4 h lam) :=
  ⟨_, thirdOrder4_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 5.2, 5.3, 5.4, and 5.5
on a genuine non-constant $2$-cycle ($h = 1$, $n = 2$, $c = (2, 3)$). -/
theorem thirdOrder_hus_nonvacuous :
    let c : Fin 2 → ℝ := ![2, 3]
    let lam : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 2 else 3
    let k12 :=
      hyersUlamConst0 1 2 (by omega) c * hyersUlamConst0 1 2 (by omega) (fun i => -c i) ^ 2
    let k21 :=
      hyersUlamConst0 1 2 (by omega) c ^ 2 * hyersUlamConst0 1 2 (by omega) (fun i => -c i)
    IsNCycle 1 2 lam c ∧ c 0 ≠ c 1 ∧
      IsThirdOrderHUSConst 1 (thirdOrderP1 1 lam) (thirdOrderQ1 1 lam) (thirdOrderR1 1 lam) k12 ∧
      IsThirdOrderHUSConst 1 (thirdOrderP2 1 lam) (thirdOrderQ2 1 lam) (thirdOrderR2 1 lam) k21 ∧
      IsThirdOrderHUSConst 1 (thirdOrderP3 1 lam) (thirdOrderQ3 1 lam) (thirdOrderR3 1 lam) k12 ∧
      IsThirdOrderHUSConst 1 (thirdOrderP4 1 lam) (thirdOrderQ4 1 lam) (thirdOrderR4 1 lam)
        k21 := by
  intro c lam k12 k21
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hlam : IsNCycle 1 2 lam c := by
    refine ⟨by omega, fun k hk => ?_⟩
    dsimp only [lam]
    rw [meshIndex_meshPoint hh]
    rcases Nat.mod_two_eq_zero_or_one k with h0 | h1
    · simp [c, h0]
    · simp [c, h1]
  have hne_c : c 0 ≠ c 1 := by
    norm_num [c]
  have hc_pos : ∀ i : Fin 2, 1 + 1 * c i ≠ 0 := by
    rw [Fin.forall_fin_two]
    norm_num [c]
  have hc_neg : ∀ i : Fin 2, 1 - 1 * c i ≠ 0 := by
    rw [Fin.forall_fin_two]
    norm_num [c]
  have hne_pos : |cycleProd 1 2 c| ≠ 1 := by
    rw [cycleProd_def, Fin.prod_univ_two]
    norm_num [c]
  have hne_neg : |cycleProd 1 2 (fun i => -c i)| ≠ 1 := by
    rw [cycleProd_def, Fin.prod_univ_two]
    norm_num [c]
  exact ⟨hlam, hne_c,
    thirdOrder1_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg,
    thirdOrder2_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg,
    thirdOrder3_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg,
    thirdOrder4_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

end

end Papers.arxiv_2303_10072
