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

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Second-Order Discrete Hill-Type Equations: Hyers-Ulam Stability

Formalization of Section 3 of Anderson and Onitsuka (`arXiv:2303.10072`), establishing Hyers-Ulam
stability and the stability constant $K_0(\lambda) K_0(-\lambda)$ for both the homogeneous
discrete Hill equation $\Delta_h^2 y(t) + [\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)] y(t) = 0$
and its non-homogeneous counterpart on $\mathcal{H}$.

## Main declarations
- `Papers.arxiv_2303_10072.discreteHillOp_factor_plus`: algebraic factorization of the discrete
  Hill operator via $\Delta_h(\Delta_h \xi + \lambda \xi)(t) - \lambda(t+h)(\Delta_h \xi(t) +
  \lambda(t)\xi(t))$.
- `Papers.arxiv_2303_10072.discreteHillHom_hus_const`: Hyers-Ulam stability of the homogeneous
  discrete Hill equation with constant $K_0(\lambda) K_0(-\lambda)$ (Theorem `thm3.2`).
- `Papers.arxiv_2303_10072.discreteHillHom_hus`: existential Hyers-Ulam stability of the
  homogeneous discrete Hill equation.
- `Papers.arxiv_2303_10072.discreteHillNonhom_hus_const`: Hyers-Ulam stability of the
  non-homogeneous discrete Hill equation with constant $K_0(\lambda) K_0(-\lambda)$
  (Theorem `thm3.4`).
- `Papers.arxiv_2303_10072.discreteHillNonhom_hus`: existential Hyers-Ulam stability of the
  non-homogeneous discrete Hill equation.
- `Papers.arxiv_2303_10072.discreteHill_hus_nonvacuous`: unconditional non-degenerate
  joint-hypothesis witness for Theorems 3.2 and 3.4 on a non-constant $2$-cycle.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072`), Section 3,
  Theorem `thm3.2` (equation `\eqref{hilleq}`) and Theorem `thm3.4` (equation
  `\eqref{non-homohilleq}`).

## Formalization Notes
None.
-/

@[expose] public section

namespace Papers.arxiv_2303_10072

noncomputable section

/-- Algebraic factorization of the discrete Hill operator:
$\Delta_h^2 \xi(t) + [\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)] \xi(t) =
\Delta_h(\Delta_h \xi + \lambda \xi)(t) - \lambda(t+h)(\Delta_h \xi(t) + \lambda(t)\xi(t))$. -/
theorem discreteHillOp_factor_plus {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ)
    (t : meshSet h) :
    discreteHillOp h lam ξ t =
      fwdDiff h (fun s => fwdDiff h ξ s + lam s * ξ s) t -
        lam (stepMesh h t) * (fwdDiff h ξ t + lam t * ξ t) := by
  simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

/-- Dual algebraic factorization with $-\lambda$:
$\Delta_h^2 \xi(t) + [-\Delta_h \lambda(t) - \lambda(t)\lambda(t+h)] \xi(t) =
\Delta_h(\Delta_h \xi - \lambda \xi)(t) + \lambda(t+h)(\Delta_h \xi(t) - \lambda(t)\xi(t))$. -/
theorem discreteHillOp_factor_minus {h : ℝ} (hh : 0 < h) (lam ξ : meshSet h → ℝ)
    (t : meshSet h) :
    discreteHillOp h (fun s => -lam s) ξ t =
      fwdDiff h (fun s => fwdDiff h ξ s - lam s * ξ s) t +
        lam (stepMesh h t) * (fwdDiff h ξ t - lam t * ξ t) := by
  simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_def]
  field_simp [hh.ne']
  ring

private def hillParticularSeq (h : ℝ) (lam f : meshSet h → ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 0
  | m + 2 =>
      2 * hillParticularSeq h lam f (m + 1) - hillParticularSeq h lam f m +
        h ^ 2 * (f (meshPoint h m) -
          (fwdDiff h lam (meshPoint h m) - lam (meshPoint h m) * lam (meshPoint h (m + 1))) *
            hillParticularSeq h lam f m)

private theorem exists_discreteHillNonhom_sol {h : ℝ} (hh : 0 < h)
    (lam f : meshSet h → ℝ) :
    ∃ u : meshSet h → ℝ, ∀ t : meshSet h, discreteHillOp h lam u t = f t := by
  refine ⟨fun t => hillParticularSeq h lam f (meshIndex h t), fun t => ?_⟩
  rcases t.2 with ⟨m, hm⟩
  have ht : t = meshPoint h m := Subtype.ext hm.symm
  subst ht
  simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_meshPoint, meshIndex_meshPoint hh,
    stepMesh_meshPoint]
  have hrec :
      hillParticularSeq h lam f (m + 2) =
        2 * hillParticularSeq h lam f (m + 1) - hillParticularSeq h lam f m +
          h ^ 2 * (f (meshPoint h m) -
            (fwdDiff h lam (meshPoint h m) - lam (meshPoint h m) * lam (meshPoint h (m + 1))) *
              hillParticularSeq h lam f m) := rfl
  rw [hrec, fwdDiff_meshPoint]
  field_simp [hh.ne']
  ring

/-- Theorem `thm3.2`: If $\lambda$ is an $n$-cycle with $\lambda_j \neq \pm 1/h$ and
$0 < |e_{\pm\lambda}(nh)| \neq 1$, then the homogeneous discrete Hill equation is Hyers-Ulam
stable on $\mathcal{H}$ with stability constant $K = K_0(\lambda) K_0(-\lambda)$. -/
theorem discreteHillHom_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsDiscreteHillHomHUSConst h lam
      (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i)) := by
  have hc_neg_alt : ∀ i : Fin n, 1 + h * (-c i) ≠ 0 := fun i h0 =>
    hc_neg i (by linarith [mul_neg h (c i)])
  have hKpos : 0 < hyersUlamConst0 h n hlam.1 c :=
    hyersUlamConst0_pos hh hlam.1 hc_pos hne_pos
  have hKneg : 0 < hyersUlamConst0 h n hlam.1 (fun i => -c i) :=
    hyersUlamConst0_pos hh hlam.1 hc_neg_alt hne_neg
  refine ⟨mul_pos hKpos hKneg, fun ε hε ξ hξ => ?_⟩
  let φ : meshSet h → ℝ := fun s => fwdDiff h ξ s + lam s * ξ s
  let ψ : meshSet h → ℝ := fun t =>
    if meshIndex h t = 0 then
      φ (meshPoint h 0) / (1 + h * lam (meshPoint h 0))
    else
      φ (meshPoint h (meshIndex h t - 1))
  have hψ0 : ψ (meshPoint h 0) = φ (meshPoint h 0) / (1 + h * lam (meshPoint h 0)) := by
    simp [ψ, meshIndex_meshPoint hh]
  have hψ_succ : ∀ k : ℕ, ψ (meshPoint h (k + 1)) = φ (meshPoint h k) := by
    intro k
    simp [ψ, meshIndex_meshPoint hh]
  have hψ_res : ∀ t : meshSet h, |fwdDiff h ψ t - lam t * ψ t| ≤ ε := by
    intro t
    rcases t.2 with ⟨k, hk⟩
    have ht : t = meshPoint h k := Subtype.ext hk.symm
    subst ht
    cases k with
    | zero =>
      rw [fwdDiff_meshPoint, hψ0, hψ_succ 0]
      have ha0 : 1 + h * lam (meshPoint h 0) ≠ 0 := by
        rw [hlam.2 0 hlam.1]
        exact hc_pos _
      have hid0 :
          (φ (meshPoint h 0) - φ (meshPoint h 0) / (1 + h * lam (meshPoint h 0))) / h -
            lam (meshPoint h 0) * (φ (meshPoint h 0) / (1 + h * lam (meshPoint h 0))) = 0 := by
        field_simp [hh.ne', ha0]
        ring
      rw [hid0, abs_zero]
      exact hε.le
    | succ m =>
      rw [fwdDiff_meshPoint, hψ_succ (m + 1), hψ_succ m]
      have heq :
          (φ (meshPoint h (m + 1)) - φ (meshPoint h m)) / h -
            lam (meshPoint h (m + 1)) * φ (meshPoint h m) =
          discreteHillOp h lam ξ (meshPoint h m) := by
        rw [discreteHillOp_factor_plus hh, fwdDiff_meshPoint, stepMesh_meshPoint]
      rw [heq]
      exact hξ (meshPoint h m)
  obtain ⟨x, hx_sol, hx_bound⟩ :=
    (firstOrderHom_hus_const hh hlam hc_pos hne_pos).2 ε hε ψ hψ_res
  have hφ_bound :
      ∀ t : meshSet h,
        |fwdDiff h ξ t + lam t * ξ t - x (stepMesh h t)| ≤ hyersUlamConst0 h n hlam.1 c * ε := by
    intro t
    rcases t.2 with ⟨k, hk⟩
    have ht : t = meshPoint h k := Subtype.ext hk.symm
    subst ht
    rw [stepMesh_meshPoint]
    change |φ (meshPoint h k) - x (meshPoint h (k + 1))| ≤ _
    rw [← hψ_succ k]
    exact hx_bound (meshPoint h (k + 1))
  have hε' : 0 < hyersUlamConst0 h n hlam.1 c * ε := mul_pos hKpos hε
  obtain ⟨η, hη_sol, hη_bound⟩ :=
    (firstOrderNonhom_hus_const hh hlam hc_neg hne_neg (fun s => x (stepMesh h s))).2
      (hyersUlamConst0 h n hlam.1 c * ε) hε' ξ hφ_bound
  refine ⟨η, fun t => ?_, fun t => ?_⟩
  · rw [discreteHillOp_factor_plus hh]
    have h1 : (fun s => fwdDiff h η s + lam s * η s) = (fun s => x (stepMesh h s)) :=
      funext hη_sol
    rw [h1, hη_sol t]
    rcases t.2 with ⟨k, hk⟩
    have ht : t = meshPoint h k := Subtype.ext hk.symm
    subst ht
    dsimp only
    rw [fwdDiff_meshPoint, stepMesh_meshPoint, stepMesh_meshPoint]
    have hx1 := hx_sol (meshPoint h (k + 1))
    rw [fwdDiff_meshPoint] at hx1
    exact hx1
  · calc
      |ξ t - η t| ≤
          hyersUlamConst0 h n hlam.1 (fun i => -c i) * (hyersUlamConst0 h n hlam.1 c * ε) :=
        hη_bound t
      _ = hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i) * ε := by
        ring

/-- Existential Hyers-Ulam stability of the homogeneous discrete Hill equation on $\mathcal{H}$. -/
theorem discreteHillHom_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1) :
    IsDiscreteHillHomHUS h lam :=
  ⟨_, discreteHillHom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg⟩

/-- Theorem `thm3.4`: If $\lambda$ is an $n$-cycle with $\lambda_j \neq \pm 1/h$ and
$0 < |e_{\pm\lambda}(nh)| \neq 1$, then the non-homogeneous discrete Hill equation is Hyers-Ulam
stable on $\mathcal{H}$ with stability constant $L = K_0(\lambda) K_0(-\lambda)$. -/
theorem discreteHillNonhom_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1)
    (f : meshSet h → ℝ) :
    IsDiscreteHillNonhomHUSConst h lam f
      (hyersUlamConst0 h n hlam.1 c * hyersUlamConst0 h n hlam.1 (fun i => -c i)) := by
  have hhom := discreteHillHom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg
  refine ⟨hhom.1, fun ε hε η hη => ?_⟩
  obtain ⟨u, hu⟩ := exists_discreteHillNonhom_sol hh lam f
  have hdiff_res : ∀ t : meshSet h, |discreteHillOp h lam (fun s => η s - u s) t| ≤ ε := by
    intro t
    have h1 := hη t
    have h2 := hu t
    have hid :
        discreteHillOp h lam (fun s => η s - u s) t =
          (discreteHillOp h lam η t - f t) - (discreteHillOp h lam u t - f t) := by
      simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    rw [hid, h2, sub_self, sub_zero]
    exact h1
  obtain ⟨v, hv_sol, hv_bound⟩ := hhom.2 ε hε (fun s => η s - u s) hdiff_res
  refine ⟨fun s => u s + v s, fun t => ?_, fun t => ?_⟩
  · have h1 := hu t
    have h2 := hv_sol t
    have hid :
        discreteHillOp h lam (fun s => u s + v s) t - f t =
          (discreteHillOp h lam u t - f t) + discreteHillOp h lam v t := by
      simp only [discreteHillOp_def, fwdDiff2_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    linarith [h1, h2, hid]
  · have hsub : η t - (u t + v t) = (η t - u t) - v t := by ring
    rw [hsub]
    exact hv_bound t

/-- Existential Hyers-Ulam stability of the non-homogeneous discrete Hill equation on
$\mathcal{H}$. -/
theorem discreteHillNonhom_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c)
    (hc_pos : ∀ i : Fin n, 1 + h * c i ≠ 0)
    (hc_neg : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne_pos : |cycleProd h n c| ≠ 1)
    (hne_neg : |cycleProd h n (fun i => -c i)| ≠ 1)
    (f : meshSet h → ℝ) :
    IsDiscreteHillNonhomHUS h lam f :=
  ⟨_, discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg f⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorems 3.2 and 3.4 on a
genuine non-constant $2$-cycle ($h = 1$, $n = 2$, $c = (2, 3)$). -/
theorem discreteHill_hus_nonvacuous :
    let c : Fin 2 → ℝ := ![2, 3]
    let lam : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 2 else 3
    let f : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 1 else -1
    IsNCycle 1 2 lam c ∧ c 0 ≠ c 1 ∧
      IsDiscreteHillHomHUSConst 1 lam
        (hyersUlamConst0 1 2 (by omega) c * hyersUlamConst0 1 2 (by omega) (fun i => -c i)) ∧
      IsDiscreteHillNonhomHUSConst 1 lam f
        (hyersUlamConst0 1 2 (by omega) c * hyersUlamConst0 1 2 (by omega) (fun i => -c i)) := by
  intro c lam f
  have hh : (0 : ℝ) < 1 := zero_lt_one
  have hlam : IsNCycle 1 2 lam c := by
    refine ⟨by omega, fun k _ => ?_⟩
    dsimp only [lam, c]
    rw [meshIndex_meshPoint hh]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hc01 : c 0 ≠ c 1 := by
    dsimp only [c]
    norm_num
  have hc_pos : ∀ i : Fin 2, 1 + (1 : ℝ) * c i ≠ 0 := by
    intro i
    rcases i with ⟨_ | _ | m, hm⟩
    · dsimp only [c]; norm_num
    · dsimp only [c]; norm_num
    · omega
  have hc_neg : ∀ i : Fin 2, 1 - (1 : ℝ) * c i ≠ 0 := by
    intro i
    rcases i with ⟨_ | _ | m, hm⟩
    · dsimp only [c]; norm_num
    · dsimp only [c]; norm_num
    · omega
  have hne_pos : |cycleProd 1 2 c| ≠ 1 := by
    rw [cycleProd_def, Fin.prod_univ_two]
    dsimp only [c]
    norm_num
  have hne_neg : |cycleProd 1 2 (fun i => -c i)| ≠ 1 := by
    rw [cycleProd_def, Fin.prod_univ_two]
    dsimp only [c]
    norm_num
  exact ⟨hlam, hc01,
    discreteHillHom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg,
    discreteHillNonhom_hus_const hh hlam hc_pos hc_neg hne_pos hne_neg f⟩

end

end Papers.arxiv_2303_10072
