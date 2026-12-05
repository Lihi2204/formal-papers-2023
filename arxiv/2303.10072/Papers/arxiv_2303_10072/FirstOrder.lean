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
public import Papers.arxiv_2303_10072.FirstOrderHom

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# First-Order Periodic $h$-Difference Equations: Hyers-Ulam Stability

Formalization of Section 2 of Anderson and Onitsuka (`arXiv:2303.10072v1`), re-exporting the
homogeneous first-order theory from `Papers.arxiv_2303_10072.FirstOrderHom` and establishing
Hyers-Ulam stability, minimality of $K_0(-\lambda)$, failure of Hyers-Ulam stability when
$|e_{-\lambda}(nh)| = 1$, and a non-degenerate $2$-cycle witness for the non-homogeneous
first-order equation $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$.

## Main declarations
- `Papers.arxiv_2303_10072.firstOrderNonhom_hus_const`: Hyers-Ulam stability of
  $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$ with constant $K_0(-\lambda)$.
- `Papers.arxiv_2303_10072.firstOrderNonhom_hus`: existential Hyers-Ulam stability of
  $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$.
- `Papers.arxiv_2303_10072.firstOrderNonhom_hus_min_const`: minimality of $K_0(-\lambda)$ when
  $|e_{-\lambda}(nh)| > 1$.
- `Papers.arxiv_2303_10072.firstOrderNonhom_not_hus_of_abs_cycleProd_eq_one`: failure of
  Hyers-Ulam stability for $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ when
  $|e_{-\lambda}(nh)| = 1$.
- `Papers.arxiv_2303_10072.firstOrderNonhom_hus_nonvacuous`: unconditional non-degenerate witness
  for Theorem 2.5 on a non-constant $2$-cycle.

## Source correspondence
- Compiled source `main.tex` (`arXiv:2303.10072v1`), Section 2,
  Theorem 2.3 (Eqs. (2.2) and (2.6)) and Theorem 2.5 (Eqs. (2.7) and (2.8)).
-/

@[expose] public section

namespace Papers.arxiv_2303_10072

noncomputable section

private def firstOrderNonhomSeq (h : ℝ) (lam f : meshSet h → ℝ) : ℕ → ℝ
  | 0 => 0
  | m + 1 => (1 - h * lam (meshPoint h m)) * firstOrderNonhomSeq h lam f m + h * f (meshPoint h m)

private theorem exists_firstOrderNonhom_sol {h : ℝ} (hh : 0 < h) (lam f : meshSet h → ℝ) :
    ∃ u : meshSet h → ℝ, ∀ t : meshSet h, fwdDiff h u t + lam t * u t = f t := by
  refine ⟨fun t => firstOrderNonhomSeq h lam f (meshIndex h t), fun t => ?_⟩
  rcases t.2 with ⟨m, hm⟩
  have ht : t = meshPoint h m := Subtype.ext hm.symm
  subst ht
  rw [fwdDiff_meshPoint]
  simp only [meshIndex_meshPoint hh, firstOrderNonhomSeq]
  field_simp [hh.ne']
  ring

private theorem homHUSConst_neg_of_nonhom {h : ℝ} (hh : 0 < h) (lam f : meshSet h → ℝ) {L : ℝ}
    (hL : IsFirstOrderNonhomHUSConst h lam f L) :
    IsFirstOrderHomHUSConst h (fun t => -lam t) L := by
  refine ⟨hL.1, fun ε hε ψ hψ => ?_⟩
  obtain ⟨u, hu⟩ := exists_firstOrderNonhom_sol hh lam f
  have hη_res :
      ∀ t : meshSet h, |fwdDiff h (fun s => u s + ψ s) t + lam t * (u t + ψ t) - f t| ≤ ε := by
    intro t
    have h1 := hu t
    have h2 := hψ t
    have hid :
        fwdDiff h (fun s => u s + ψ s) t + lam t * (u t + ψ t) - f t =
          (fwdDiff h u t + lam t * u t - f t) + (fwdDiff h ψ t - (-lam t) * ψ t) := by
      rw [fwdDiff_def, fwdDiff_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    rw [hid, h1, sub_self, zero_add]
    exact h2
  obtain ⟨y, hy_sol, hy_bound⟩ := hL.2 ε hε (fun s => u s + ψ s) hη_res
  refine ⟨fun s => y s - u s, fun t => ?_, fun t => ?_⟩
  · have h1 := hy_sol t
    have h2 := hu t
    have hid :
        fwdDiff h (fun s => y s - u s) t - (-lam t) * (y t - u t) =
          (fwdDiff h y t + lam t * y t - f t) - (fwdDiff h u t + lam t * u t - f t) := by
      rw [fwdDiff_def, fwdDiff_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    linarith [h1, h2, hid]
  · have hsub : ψ t - (y t - u t) = (u t + ψ t) - y t := by ring
    rw [hsub]
    exact hy_bound t

/-- Hyers-Ulam stability of the first-order non-homogeneous $n$-cycle equation
$\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$ with stability constant
$K_0(-\lambda)$. -/
theorem firstOrderNonhom_hus_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne : |cycleProd h n (fun i => -c i)| ≠ 1) (f : meshSet h → ℝ) :
    IsFirstOrderNonhomHUSConst h lam f (hyersUlamConst0 h n hlam.1 (fun i => -c i)) := by
  have hc_neg : ∀ i : Fin n, 1 + h * (-c i) ≠ 0 := fun i => by
    have hci := hc i
    intro h0
    apply hci
    linarith [mul_neg h (c i)]
  have hhom := firstOrderHom_hus_const hh hlam.neg hc_neg hne
  refine ⟨hhom.1, fun ε hε η hη => ?_⟩
  obtain ⟨u, hu⟩ := exists_firstOrderNonhom_sol hh lam f
  have hdiff_res :
      ∀ t : meshSet h,
        |fwdDiff h (fun s => η s - u s) t - (-lam t) * (η t - u t)| ≤ ε := by
    intro t
    have h1 := hη t
    have h2 := hu t
    have hid :
        fwdDiff h (fun s => η s - u s) t - (-lam t) * (η t - u t) =
          (fwdDiff h η t + lam t * η t - f t) - (fwdDiff h u t + lam t * u t - f t) := by
      rw [fwdDiff_def, fwdDiff_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    rw [hid, h2, sub_self, sub_zero]
    exact h1
  obtain ⟨v, hv_sol, hv_bound⟩ := hhom.2 ε hε (fun s => η s - u s) hdiff_res
  refine ⟨fun s => u s + v s, fun t => ?_, fun t => ?_⟩
  · have h1 := hu t
    have h2 := hv_sol t
    have hid :
        fwdDiff h (fun s => u s + v s) t + lam t * (u t + v t) - f t =
          (fwdDiff h u t + lam t * u t - f t) + (fwdDiff h v t - (-lam t) * v t) := by
      rw [fwdDiff_def, fwdDiff_def, fwdDiff_def]
      field_simp [hh.ne']
      ring
    linarith [h1, h2, hid]
  · have hsub : η t - (u t + v t) = (η t - u t) - v t := by ring
    rw [hsub]
    exact hv_bound t

/-- Existential Hyers-Ulam stability of $\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on
$\mathcal{H}$. -/
theorem firstOrderNonhom_hus {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ} {c : Fin n → ℝ}
    (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hne : |cycleProd h n (fun i => -c i)| ≠ 1) (f : meshSet h → ℝ) :
    IsFirstOrderNonhomHUS h lam f :=
  ⟨hyersUlamConst0 h n hlam.1 (fun i => -c i), firstOrderNonhom_hus_const hh hlam hc hne f⟩

/-- Minimality of $K_0(-\lambda)$ as a Hyers-Ulam stability constant for
$\Delta_h y(t) + \lambda(t) y(t) = f(t)$ when $|e_{-\lambda}(nh)| > 1$. -/
theorem firstOrderNonhom_hus_min_const {h : ℝ} (hh : 0 < h) {n : ℕ} {lam : meshSet h → ℝ}
    {c : Fin n → ℝ} (hlam : IsNCycle h n lam c) (hc : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (hgt : 1 < |cycleProd h n (fun i => -c i)|) (f : meshSet h → ℝ) {L : ℝ}
    (hL : IsFirstOrderNonhomHUSConst h lam f L) :
    hyersUlamConst0 h n hlam.1 (fun i => -c i) ≤ L := by
  have hc_neg : ∀ i : Fin n, 1 + h * (-c i) ≠ 0 := fun i => by
    have hci := hc i
    intro h0
    apply hci
    linarith [mul_neg h (c i)]
  exact firstOrderHom_hus_min_const hh hlam.neg hc_neg hgt
    (homHUSConst_neg_of_nonhom hh lam f hL)

/-- Failure of Hyers-Ulam stability for the non-homogeneous first-order $n$-cycle equation
$\Delta_h y(t) + \lambda(t) y(t) = f(t)$ on $\mathcal{H}$ when $|e_{-\lambda}(nh)| = 1$. -/
theorem firstOrderNonhom_not_hus_of_abs_cycleProd_eq_one {h : ℝ} (hh : 0 < h) {n : ℕ}
    {lam : meshSet h → ℝ} {c : Fin n → ℝ} (hlam : IsNCycle h n lam c)
    (hc : ∀ i : Fin n, 1 - h * c i ≠ 0)
    (heq1 : |cycleProd h n (fun i => -c i)| = 1) (f : meshSet h → ℝ) :
    ¬ IsFirstOrderNonhomHUS h lam f := by
  have hc_neg : ∀ i : Fin n, 1 + h * (-c i) ≠ 0 := fun i => by
    have hci := hc i
    intro h0
    apply hci
    linarith [mul_neg h (c i)]
  rintro ⟨L, hL⟩
  exact firstOrderHom_not_hus_of_abs_cycleProd_eq_one hh hlam.neg hc_neg heq1
    ⟨L, homHUSConst_neg_of_nonhom hh lam f hL⟩

/-- Unconditional non-degenerate joint-hypothesis witness for Theorem 2.5 on a genuine
non-constant $2$-cycle ($h = 1$, $n = 2$, $c = (2, 3)$). -/
theorem firstOrderNonhom_hus_nonvacuous :
    let c : Fin 2 → ℝ := ![2, 3]
    let lam : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 2 else 3
    let f : meshSet 1 → ℝ := fun t => if meshIndex 1 t % 2 = 0 then 1 else -1
    IsNCycle 1 2 lam c ∧ c 0 ≠ c 1 ∧
      IsFirstOrderNonhomHUSConst 1 lam f (hyersUlamConst0 1 2 (by omega) (fun i => -c i)) ∧
      (∀ L : ℝ, IsFirstOrderNonhomHUSConst 1 lam f L →
        hyersUlamConst0 1 2 (by omega) (fun i => -c i) ≤ L) := by
  intro c lam f
  have hlam : IsNCycle 1 2 lam c := by
    refine ⟨by omega, fun k _ => ?_⟩
    dsimp [lam, c]
    rw [meshIndex_meshPoint zero_lt_one]
    have hmod : k % 2 = 0 ∨ k % 2 = 1 := by omega
    rcases hmod with h0 | h1
    · simp [h0]
    · simp [h1]
  have hneq : c 0 ≠ c 1 := by dsimp [c]; norm_num
  have hc : ∀ i : Fin 2, 1 - 1 * c i ≠ 0 := by
    intro i; fin_cases i <;> dsimp [c] <;> norm_num
  have hgt : 1 < |cycleProd 1 2 (fun i => -c i)| := by
    rw [cycleProd_def, Fin.prod_univ_two]; dsimp [c]; norm_num
  exact ⟨hlam, hneq, firstOrderNonhom_hus_const zero_lt_one hlam hc hgt.ne' f,
    fun L hL => firstOrderNonhom_hus_min_const zero_lt_one hlam hc hgt f hL⟩

end

end Papers.arxiv_2303_10072
