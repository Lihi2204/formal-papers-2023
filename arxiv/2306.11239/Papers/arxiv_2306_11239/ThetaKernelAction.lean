module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Chuzhinov, Andrey Vesnin,
   "Representations of flat virtual braids by automorphisms of free group", arXiv:2306.11239,
   https://arxiv.org/abs/2306.11239. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11239.LocalRepresentations

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group

/-!
# Kernel Inclusion and Generator Action Formulas for Local Representations

This module formalizes the kernel inclusion $\mathrm{Ker}(\Theta_n^{w,m}) \le FVP_n \cap FVK_n =
X_n$ (Lemma 2 / `\label{lemma3.1}`) and the explicit action of $\Theta_n^w$ and $\Theta_2^{w,m}$
on the pure generators $\lambda_{i,j}$, the $G_n$ generators $t_{i,j}, d_{i,j,k}, e_{i,j,k}$
(Lemma 5 / `\label{lemma3.3}`), and powers $t_{1,2}^k$ in $FVB_2$, from
`main.tex` (`arXiv:2306.11239`), Sections 3–4, in Lean with standard
axioms.

## Formalization Notes

Notice the minor typographical slip in `main.tex:1097`
($x_j \mapsto x_i w_{i,j} \mapsto x_i w_{i,j} w_{j,i}$ for
$x_j \mapsto x_j w_{i,j} \mapsto x_j w_{i,j} w_{j,i}$); the formalized statement and proof of
`applyAut_thetaW_tElem_xGen_right` match the true formula.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup

namespace Papers.arxiv_2306_11239

/-! ### 1. Inclusion of $\mathrm{Ker}(\Theta_n^{w,m})$ in $X_n = FVP_n \cap FVK_n$ -/
section KernelInclusion
variable (n : ℕ) (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
/-- Quotient projection $\mathbb{F}_{2n} \to \mathbb{F}_n$ killing $y_1, \dots, y_n$. -/
def killYHom : FreeGroup2n n →* FreeGroup (Fin n) := liftFreeGroup2n FreeGroup.of (fun _ ↦ 1)
/-- `killYHom n` sends `xGen i` to `FreeGroup.of i`. -/
@[simp, grind =] theorem killYHom_xGen (i : Fin n) :
    killYHom n (xGen i) = FreeGroup.of i := by rw [killYHom, liftFreeGroup2n_xGen]
/-- `killYHom n` sends every `yGen i` to `1`. -/
@[simp, grind =] theorem killYHom_yGen (i : Fin n) : killYHom n (yGen i) = 1 := by
  rw [killYHom, liftFreeGroup2n_yGen]
/-- For every flat virtual braid `g`, `thetaWM n w m g` permutes `yGen i` via
`(virtPermHom n g)⁻¹`. -/
theorem applyAut_thetaWM_yGen (g : FlatVirtualBraidGroup n) (i : Fin n) :
    applyAut (thetaWM n w m g) (yGen i) = yGen ((virtPermHom n g)⁻¹ i) := by
  induction g using gen_induction_on generalizing i with
  | one => simp
  | sigma k => simp
  | rho k => simp [inv_eq_of_mul_eq_one_right (transposition_mul_self k)]
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [map_mul, applyAut_mul, ih₁, ih₂, map_mul, mul_inv_rev, Equiv.Perm.mul_apply]
  | inv g₁ ih₁ =>
    have hstep := ih₁ (virtPermHom n g₁ i)
    have hcancel : (virtPermHom n g₁)⁻¹ (virtPermHom n g₁ i) = i :=
      (virtPermHom n g₁).symm_apply_apply i
    rw [hcancel] at hstep
    simpa [map_inv] using congrArg (applyAut (thetaWM n w m g₁)⁻¹) hstep.symm
private def permFreeGroupHom (π : Equiv.Perm (Fin n)) : FreeGroup (Fin n) →* FreeGroup (Fin n) :=
  FreeGroup.lift fun i ↦ FreeGroup.of (π i)
private lemma permFreeGroupHom_comp (π₁ π₂ : Equiv.Perm (Fin n)) :
    (permFreeGroupHom n π₂).comp (permFreeGroupHom n π₁) = permFreeGroupHom n (π₂ * π₁) := by
  ext i; simp [permFreeGroupHom]
private lemma killYHom_comp_transposition {φ : AutLR (FreeGroup2n n)} (k : Fin (n - 1))
    (hx1 : killYHom n (applyAut φ (xGen (strand k))) = FreeGroup.of (strandSucc k))
    (hx2 : killYHom n (applyAut φ (xGen (strandSucc k))) = FreeGroup.of (strand k))
    (hxn : ∀ i, i ≠ strand k → i ≠ strandSucc k →
      killYHom n (applyAut φ (xGen i)) = FreeGroup.of i)
    (hy : ∀ i, killYHom n (applyAut φ (yGen i)) = 1) (z : FreeGroup2n n) :
    killYHom n (applyAut φ z) = permFreeGroupHom n (transposition k)⁻¹ (killYHom n z) := by
  have hinv : (transposition k)⁻¹ = transposition k :=
    inv_eq_of_mul_eq_one_right (transposition_mul_self k)
  have hhom : (killYHom n).comp φ.unop.toMonoidHom =
      (permFreeGroupHom n (transposition k)⁻¹).comp (killYHom n) := by
    refine freeGroup2n_hom_ext (fun i ↦ ?_) (fun i ↦ by
      simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← applyAut_def,
        killYHom_yGen, map_one]; exact hy i)
    simp only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← applyAut_def, hinv,
      killYHom_xGen, permFreeGroupHom, FreeGroup.lift_apply_of]
    by_cases hi1 : i = strand k; · subst hi1; simpa using hx1
    by_cases hi2 : i = strandSucc k; · subst hi2; simpa using hx2
    rw [hxn i hi1 hi2, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hi1 hi2]
  have hres := DFunLike.congr_fun hhom z
  simpa only [MonoidHom.comp_apply, MulEquiv.coe_toMonoidHom, ← applyAut_def] using hres
private lemma killYHom_applyAut_thetaWM (g : FlatVirtualBraidGroup n) (z : FreeGroup2n n) :
    killYHom n (applyAut (thetaWM n w m g) z) =
      permFreeGroupHom n (FlatVirtualBraidGroup.permHom n g)⁻¹ (killYHom n z) := by
  induction g using gen_induction_on generalizing z with
  | one =>
    have hid : permFreeGroupHom n 1 = MonoidHom.id _ := by ext i; simp [permFreeGroupHom]
    simp [hid]
  | sigma k =>
    rw [FlatVirtualBraidGroup.permHom_sigma]
    exact killYHom_comp_transposition n k (by simp [map_evalWord2]) (by simp [map_evalWord2])
      (fun i h1 h2 ↦ by simp [h1, h2]) (fun _ ↦ by simp) z
  | rho k =>
    rw [permHom_rho]
    exact killYHom_comp_transposition n k (by simp) (by simp)
      (fun i h1 h2 ↦ by simp [h1, h2]) (fun _ ↦ by simp) z
  | mul g₁ g₂ ih₁ ih₂ =>
    rw [map_mul, applyAut_mul, ih₂, ih₁]
    simpa only [MonoidHom.comp_apply, map_mul, mul_inv_rev] using
      DFunLike.congr_fun (permFreeGroupHom_comp n
        (FlatVirtualBraidGroup.permHom n g₁)⁻¹
        (FlatVirtualBraidGroup.permHom n g₂)⁻¹) (killYHom n z)
  | inv g₁ ih₁ =>
    have hstep := ih₁ (applyAut (thetaWM n w m g₁⁻¹) z)
    rw [map_inv, applyAut_applyAut_inv] at hstep
    have hc := congrArg (permFreeGroupHom n (FlatVirtualBraidGroup.permHom n g₁)) hstep
    have hid : permFreeGroupHom n
        (FlatVirtualBraidGroup.permHom n g₁ * (FlatVirtualBraidGroup.permHom n g₁)⁻¹) =
        MonoidHom.id _ := by
      rw [mul_inv_cancel]; ext i; simp [permFreeGroupHom]
    have hcomp := DFunLike.congr_fun
      (permFreeGroupHom_comp n (FlatVirtualBraidGroup.permHom n g₁)⁻¹
        (FlatVirtualBraidGroup.permHom n g₁))
      (killYHom n (applyAut (thetaWM n w m g₁)⁻¹ z))
    rw [MonoidHom.comp_apply, hid, MonoidHom.id_apply] at hcomp
    rw [hcomp] at hc; simpa only [map_inv, inv_inv] using hc.symm
/-- Modulo the normal closure of the $y$-generators, `thetaWM n w m g` permutes `xGen i` via
`(FlatVirtualBraidGroup.permHom n g)⁻¹`. -/
theorem killYHom_applyAut_thetaWM_xGen (g : FlatVirtualBraidGroup n) (i : Fin n) :
    killYHom n (applyAut (thetaWM n w m g) (xGen i)) =
      FreeGroup.of ((FlatVirtualBraidGroup.permHom n g)⁻¹ i) := by
  simpa [permFreeGroupHom] using killYHom_applyAut_thetaWM n w m g (xGen i)
/-- The kernel of $\Theta_n^{w,m}$ is contained in $X_n = FVP_n \cap FVK_n$. -/
theorem ker_thetaWM_le_XSubgroup : (thetaWM n w m).ker ≤ XSubgroup n := by
  intro g hg; rw [MonoidHom.mem_ker] at hg; rw [mem_XSubgroup]
  refine ⟨inv_eq_one.mp (Equiv.Perm.ext fun i ↦ ?_), inv_eq_one.mp (Equiv.Perm.ext fun i ↦ ?_)⟩
  · have hx := killYHom_applyAut_thetaWM_xGen n w m g i
    rw [hg, applyAut_one, killYHom_xGen] at hx; exact (FreeGroup.of_injective hx).symm
  · have hy := applyAut_thetaWM_yGen n w m g i
    rw [hg, applyAut_one, yGen_inj] at hy; exact hy.symm
/-- Specialization of `ker_thetaWM_le_XSubgroup` to $\Theta_n^w = \Theta_n^{w, 0}$. -/
theorem ker_thetaW_le_XSubgroup : (thetaW n w).ker ≤ XSubgroup n := by
  rw [thetaW_def]; exact ker_thetaWM_le_XSubgroup n w 0
/-- Specialization of `ker_thetaWM_le_XSubgroup` to $\eta_n = \Theta_n^B$. -/
theorem ker_etaHom_le_XSubgroup : (etaHom n).ker ≤ XSubgroup n := by
  rw [etaHom_def]; exact ker_thetaW_le_XSubgroup n wordB
end KernelInclusion

/-! ### 2. Action of $\Theta_n^w$ on Pure Generators $\lambda_{i,j}$ and $G_n$ Generators -/
section PureAndKernelAction
variable {n : ℕ} (w : FreeGroup (Fin 2))
private lemma applyAut_thetaW_lambda_all :
    ∀ (d : ℕ) (i j : Fin n) (hij : i < j), j.1 - i.1 - 1 = d →
      applyAut (thetaW n w (lambda i j hij)) (xGen i) =
        xGen i * (evalWord2 (yGen i) (yGen j) w)⁻¹ ∧
      applyAut (thetaW n w (lambda i j hij)) (xGen j) =
        xGen j * evalWord2 (yGen i) (yGen j) w ∧
      ∀ r : Fin n, r ≠ i → r ≠ j →
        applyAut (thetaW n w (lambda i j hij)) (xGen r) = xGen r := by
  intro d; induction d with
  | zero =>
    intro i j hij hd
    have hadj : j.1 = i.1 + 1 := by have := Fin.lt_def.mp hij; omega
    let s : Fin (n - 1) := ⟨i.1, by have := j.2; omega⟩
    have hsi : strand s = i := Fin.ext (by simp [s])
    have hsj : strandSucc s = j := Fin.ext (by simp [s, hadj])
    rw [show lambda i j hij = rho s * FlatVirtualBraidGroup.sigma s from
      lambda_adjacent i j hij hadj, map_mul]
    refine ⟨?_, ?_, fun r hri hrj ↦ ?_⟩
    · rw [← hsi, applyAut_mul, applyAut_thetaW_rho_xGen_strand,
        applyAut_thetaW_sigma_xGen_strandSucc, hsi, hsj]
    · rw [← hsj, applyAut_mul, applyAut_thetaW_rho_xGen_strandSucc,
        applyAut_thetaW_sigma_xGen_strand, hsi, hsj]
    · rw [← hsi] at hri; rw [← hsj] at hrj
      rw [applyAut_mul, applyAut_thetaW_rho_xGen_of_ne n w s hri hrj,
        applyAut_thetaW_sigma_xGen_of_ne n w s hri hrj]
  | succ d ih =>
    intro i j hij hd
    have hstep : i.1 + 1 < j.1 := by omega
    set s : Fin (n - 1) := ⟨j.1 - 1, by have := j.2; omega⟩
    set j' : Fin n := ⟨j.1 - 1, by have := j.2; omega⟩
    have hij' : i < j' := Fin.lt_def.mpr (by simp [j']; omega)
    have hsj' : strand s = j' := Fin.ext (by simp [s, j'])
    have hsj : strandSucc s = j := Fin.ext (by simp [s]; omega)
    have his1 : i ≠ strand s := Fin.ne_of_val_ne (by simp [s]; omega)
    have his2 : i ≠ strandSucc s := by rw [hsj]; exact hij.ne
    have hjj' : j ≠ j' := Fin.ne_of_val_ne (by simp [j']; omega)
    have hx_j' : applyAut (thetaW n w (rho s)) (xGen j') = xGen j := by
      rw [← hsj', applyAut_thetaW_rho_xGen_strand, hsj]
    have hx_j : applyAut (thetaW n w (rho s)) (xGen j) = xGen j' := by
      rw [← hsj, applyAut_thetaW_rho_xGen_strandSucc, hsj']
    have hy_j' : applyAut (thetaW n w (rho s)) (yGen j') = yGen j := by
      rw [applyAut_thetaW_rho_yGen, ← hsj', transposition_apply_strand, hsj]
    obtain ⟨ihi, ihj', ihr⟩ := ih i j' hij' (by simp [j']; omega)
    rw [lambda_step i j hij hstep, map_mul, map_mul]
    refine ⟨?_, ?_, fun r hri hrj ↦ ?_⟩
    · rw [applyAut_mul, applyAut_mul, applyAut_thetaW_rho_xGen_of_ne n w s his1 his2, ihi,
        applyAut_map_mul, applyAut_map_inv, applyAut_evalWord2,
        applyAut_thetaW_rho_xGen_of_ne n w s his1 his2, hy_j',
        applyAut_thetaW_rho_yGen, transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne his1 his2]
    · rw [applyAut_mul, applyAut_mul, hx_j, ihj', applyAut_map_mul, applyAut_evalWord2, hx_j',
        hy_j', applyAut_thetaW_rho_yGen, transposition_eq_swap,
        Equiv.swap_apply_of_ne_of_ne his1 his2]
    · rcases eq_or_ne r j' with rfl | hrj'
      · rw [applyAut_mul, applyAut_mul, hx_j', ihr j hij.ne.symm hjj', hx_j]
      · have hrs1 : r ≠ strand s := by rwa [hsj']
        have hrs2 : r ≠ strandSucc s := by rwa [hsj]
        rw [applyAut_mul, applyAut_mul, applyAut_thetaW_rho_xGen_of_ne n w s hrs1 hrs2,
          ihr r hri hrj', applyAut_thetaW_rho_xGen_of_ne n w s hrs1 hrs2]
/-- Action of $\Theta_n^w(\lambda_{i,j})$ on $x_i$ ($i < j$). -/
@[simp, grind =] theorem applyAut_thetaW_lambda_xGen_left (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (lambda i j hij)) (xGen i) =
      xGen i * (evalWord2 (yGen i) (yGen j) w)⁻¹ :=
  (applyAut_thetaW_lambda_all w _ i j hij rfl).1
/-- Action of $\Theta_n^w(\lambda_{i,j})$ on $x_j$ ($i < j$). -/
@[simp, grind =] theorem applyAut_thetaW_lambda_xGen_right (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (lambda i j hij)) (xGen j) =
      xGen j * evalWord2 (yGen i) (yGen j) w :=
  (applyAut_thetaW_lambda_all w _ i j hij rfl).2.1
/-- $\Theta_n^w(\lambda_{i,j})$ fixes $x_r$ for $r \neq i$ and $r \neq j$. -/
@[simp, grind =] theorem applyAut_thetaW_lambda_xGen_of_ne (i j : Fin n) (hij : i < j) {r : Fin n}
    (hri : r ≠ i) (hrj : r ≠ j) :
    applyAut (thetaW n w (lambda i j hij)) (xGen r) = xGen r :=
  (applyAut_thetaW_lambda_all w _ i j hij rfl).2.2 r hri hrj
/-- $\Theta_n^w(\lambda_{i,j})$ permutes $y_k$ via `Equiv.swap i j`. -/
@[simp, grind =] theorem applyAut_thetaW_lambda_yGen (i j : Fin n) (hij : i < j) (k : Fin n) :
    applyAut (thetaW n w (lambda i j hij)) (yGen k) = yGen (Equiv.swap i j k) := by
  rw [thetaW_def, applyAut_thetaWM_yGen, virtPermHom_lambda, Equiv.swap_inv]
/-- Action of $(\Theta_n^w(\lambda_{i,j}))^{-1}$ on $x_i$ ($i < j$). -/
@[simp, grind =] theorem applyAut_inv_thetaW_lambda_xGen_left (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (lambda i j hij))⁻¹ (xGen i) =
      xGen i * evalWord2 (yGen j) (yGen i) w := by
  have hf : applyAut (thetaW n w (lambda i j hij))
      (xGen i * evalWord2 (yGen j) (yGen i) w) = xGen i := by simp
  simpa only [applyAut_inv_applyAut] using
    (congrArg (applyAut (thetaW n w (lambda i j hij))⁻¹) hf).symm
/-- Action of $(\Theta_n^w(\lambda_{i,j}))^{-1}$ on $x_j$ ($i < j$). -/
@[simp, grind =] theorem applyAut_inv_thetaW_lambda_xGen_right (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (lambda i j hij))⁻¹ (xGen j) =
      xGen j * (evalWord2 (yGen j) (yGen i) w)⁻¹ := by
  have hf : applyAut (thetaW n w (lambda i j hij))
      (xGen j * (evalWord2 (yGen j) (yGen i) w)⁻¹) = xGen j := by simp
  simpa only [applyAut_inv_applyAut] using
    (congrArg (applyAut (thetaW n w (lambda i j hij))⁻¹) hf).symm
/-- $(\Theta_n^w(\lambda_{i,j}))^{-1}$ fixes $x_r$ for $r \neq i$ and $r \neq j$. -/
@[simp, grind =] theorem applyAut_inv_thetaW_lambda_xGen_of_ne (i j : Fin n) (hij : i < j)
    {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) :
    applyAut (thetaW n w (lambda i j hij))⁻¹ (xGen r) = xGen r := by
  have hf := applyAut_thetaW_lambda_xGen_of_ne w i j hij hri hrj
  simpa only [applyAut_inv_applyAut] using
    (congrArg (applyAut (thetaW n w (lambda i j hij))⁻¹) hf).symm
/-- $(\Theta_n^w(\lambda_{i,j}))^{-1}$ permutes $y_k$ via `Equiv.swap i j`. -/
@[simp, grind =] theorem applyAut_inv_thetaW_lambda_yGen (i j : Fin n) (hij : i < j) (k : Fin n) :
    applyAut (thetaW n w (lambda i j hij))⁻¹ (yGen k) = yGen (Equiv.swap i j k) := by
  rw [← map_inv, thetaW_def, applyAut_thetaWM_yGen, map_inv, inv_inv, virtPermHom_lambda]
/-- Action of $\Theta_n^w(t_{i,j})$ on $x_i$ ($i < j$). -/
@[simp, grind =] theorem applyAut_thetaW_tElem_xGen_left (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (tElem i j hij)) (xGen i) =
      xGen i * (evalWord2 (yGen i) (yGen j) w)⁻¹ * (evalWord2 (yGen j) (yGen i) w)⁻¹ := by
  rw [tElem_def, sq, map_mul, applyAut_mul]; simp [mul_assoc]
/-- Action of $\Theta_n^w(t_{i,j})$ on $x_j$ ($i < j$). -/
@[simp, grind =] theorem applyAut_thetaW_tElem_xGen_right (i j : Fin n) (hij : i < j) :
    applyAut (thetaW n w (tElem i j hij)) (xGen j) =
      xGen j * evalWord2 (yGen i) (yGen j) w * evalWord2 (yGen j) (yGen i) w := by
  rw [tElem_def, sq, map_mul, applyAut_mul]; simp [mul_assoc]
/-- $\Theta_n^w(t_{i,j})$ fixes $x_r$ for $r \neq i$ and $r \neq j$. -/
@[simp, grind =] theorem applyAut_thetaW_tElem_xGen_of_ne (i j : Fin n) (hij : i < j) {r : Fin n}
    (hri : r ≠ i) (hrj : r ≠ j) :
    applyAut (thetaW n w (tElem i j hij)) (xGen r) = xGen r := by
  rw [tElem_def, sq, map_mul, applyAut_mul]; simp [hri, hrj]
/-- $\Theta_n^w(t_{i,j})$ fixes every $y$-generator `yGen r`. -/
@[simp, grind =] theorem applyAut_thetaW_tElem_yGen (i j : Fin n) (hij : i < j) (r : Fin n) :
    applyAut (thetaW n w (tElem i j hij)) (yGen r) = yGen r := by
  rw [thetaW_def, applyAut_thetaWM_yGen, (mem_XSubgroup.mp (tElem_mem_XSubgroup i j hij)).2,
    inv_one, Equiv.Perm.one_apply]
/-- $\Theta_n^w(d_{i,j,k})$ fixes $x_i$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_dElem_xGen_first (i j k : Fin n) (hij : i < j)
    (hjk : j < k) : applyAut (thetaW n w (dElem i j k hij hjk)) (xGen i) = xGen i := by
  rw [dElem_def]; simp [hij.ne, (hij.trans hjk).ne, Equiv.swap_apply_of_ne_of_ne]
/-- Action of $\Theta_n^w(d_{i,j,k})$ on $x_j$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_dElem_xGen_second (i j k : Fin n) (hij : i < j)
    (hjk : j < k) :
    applyAut (thetaW n w (dElem i j k hij hjk)) (xGen j) =
      xGen j * (evalWord2 (yGen j) (yGen i) w)⁻¹ *
        (evalWord2 (yGen i) (yGen k) w)⁻¹ * evalWord2 (yGen j) (yGen k) w := by
  have hik := hij.trans hjk; rw [dElem_def]
  simp [Equiv.swap_apply_def, hij.ne, hij.ne.symm, hjk.ne, hjk.ne.symm, hik.ne, hik.ne.symm,
    mul_assoc]
/-- Action of $\Theta_n^w(d_{i,j,k})$ on $x_k$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_dElem_xGen_third (i j k : Fin n) (hij : i < j)
    (hjk : j < k) :
    applyAut (thetaW n w (dElem i j k hij hjk)) (xGen k) =
      xGen k * evalWord2 (yGen i) (yGen k) w *
        evalWord2 (yGen j) (yGen i) w * (evalWord2 (yGen j) (yGen k) w)⁻¹ := by
  have hik := hij.trans hjk; rw [dElem_def]
  simp [Equiv.swap_apply_def, hij.ne, hij.ne.symm, hjk.ne, hjk.ne.symm, hik.ne, hik.ne.symm,
    mul_assoc]
/-- $\Theta_n^w(d_{i,j,k})$ fixes $x_r$ for $r \notin \{i, j, k\}$. -/
@[simp, grind =] theorem applyAut_thetaW_dElem_xGen_of_ne (i j k : Fin n) (hij : i < j)
    (hjk : j < k) {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) (hrk : r ≠ k) :
    applyAut (thetaW n w (dElem i j k hij hjk)) (xGen r) = xGen r := by
  rw [dElem_def]; simp [hri, hrj, hrk]
/-- $\Theta_n^w(d_{i,j,k})$ fixes every $y$-generator `yGen r`. -/
@[simp, grind =] theorem applyAut_thetaW_dElem_yGen (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (r : Fin n) : applyAut (thetaW n w (dElem i j k hij hjk)) (yGen r) = yGen r := by
  rw [thetaW_def, applyAut_thetaWM_yGen, (mem_XSubgroup.mp (dElem_mem_XSubgroup i j k hij hjk)).2,
    inv_one, Equiv.Perm.one_apply]
/-- Action of $\Theta_n^w(e_{i,j,k})$ on $x_i$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_eElem_xGen_first (i j k : Fin n) (hij : i < j)
    (hjk : j < k) :
    applyAut (thetaW n w (eElem i j k hij hjk)) (xGen i) =
      xGen i * (evalWord2 (yGen i) (yGen j) w)⁻¹ *
        (evalWord2 (yGen j) (yGen k) w)⁻¹ * evalWord2 (yGen i) (yGen k) w := by
  have hik := hij.trans hjk; rw [eElem_def]
  simp [Equiv.swap_apply_def, hij.ne, hij.ne.symm, hjk.ne, hjk.ne.symm, hik.ne, hik.ne.symm,
    mul_assoc]
/-- Action of $\Theta_n^w(e_{i,j,k})$ on $x_j$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_eElem_xGen_second (i j k : Fin n) (hij : i < j)
    (hjk : j < k) :
    applyAut (thetaW n w (eElem i j k hij hjk)) (xGen j) =
      xGen j * evalWord2 (yGen i) (yGen j) w *
        (evalWord2 (yGen i) (yGen k) w)⁻¹ * evalWord2 (yGen j) (yGen k) w := by
  have hik := hij.trans hjk; rw [eElem_def]
  simp [Equiv.swap_apply_def, hij.ne.symm, hjk.ne, hjk.ne.symm, hik.ne.symm, mul_assoc]
/-- $\Theta_n^w(e_{i,j,k})$ fixes $x_k$ ($i < j < k$). -/
@[simp, grind =] theorem applyAut_thetaW_eElem_xGen_third (i j k : Fin n) (hij : i < j)
    (hjk : j < k) : applyAut (thetaW n w (eElem i j k hij hjk)) (xGen k) = xGen k := by
  have hik := hij.trans hjk; rw [eElem_def]
  simp [Equiv.swap_apply_def, hjk.ne.symm, hik.ne.symm]
/-- $\Theta_n^w(e_{i,j,k})$ fixes $x_r$ for $r \notin \{i, j, k\}$. -/
@[simp, grind =] theorem applyAut_thetaW_eElem_xGen_of_ne (i j k : Fin n) (hij : i < j)
    (hjk : j < k) {r : Fin n} (hri : r ≠ i) (hrj : r ≠ j) (hrk : r ≠ k) :
    applyAut (thetaW n w (eElem i j k hij hjk)) (xGen r) = xGen r := by
  rw [eElem_def]; simp [hri, hrj, hrk]
/-- $\Theta_n^w(e_{i,j,k})$ fixes every $y$-generator `yGen r`. -/
@[simp, grind =] theorem applyAut_thetaW_eElem_yGen (i j k : Fin n) (hij : i < j) (hjk : j < k)
    (r : Fin n) : applyAut (thetaW n w (eElem i j k hij hjk)) (yGen r) = yGen r := by
  rw [thetaW_def, applyAut_thetaWM_yGen, (mem_XSubgroup.mp (eElem_mem_XSubgroup i j k hij hjk)).2,
    inv_one, Equiv.Perm.one_apply]
private lemma applyAut_zpow_of_mul_fix {G : Type*} [Group G] (φ : AutLR G) (x u : G)
    (hx : applyAut φ x = x * u) (hu : applyAut φ u = u) (k : ℤ) :
    applyAut (φ ^ k) x = x * u ^ k := by
  have hu_inv : applyAut φ⁻¹ u = u := by
    simpa only [applyAut_inv_applyAut] using (congrArg (applyAut φ⁻¹) hu).symm
  have hx_inv : applyAut φ⁻¹ x = x * u⁻¹ := by
    have hf : applyAut φ (x * u⁻¹) = x := by
      rw [applyAut_map_mul, applyAut_map_inv, hx, hu]; group
    simpa only [applyAut_inv_applyAut] using (congrArg (applyAut φ⁻¹) hf).symm
  have hu_zpow : ∀ r : ℤ, applyAut (φ ^ r) u = u := fun r ↦ by
    induction r using Int.induction_on with
    | zero => simp
    | succ r ihr => rw [zpow_add_one, applyAut_mul, ihr, hu]
    | pred r ihr => rw [zpow_sub_one, applyAut_mul, ihr, hu_inv]
  induction k using Int.induction_on with
  | zero => simp
  | succ k ih =>
    rw [zpow_add_one, applyAut_mul, ih, applyAut_map_mul, hx, applyAut_map_zpow, hu,
      mul_assoc, ← zpow_one_add, Int.add_comm 1]
  | pred k ih =>
    have hk : (-↑k - 1 : ℤ) = -1 + -↑k := by omega
    rw [hk, zpow_add, zpow_neg_one, applyAut_mul, hx_inv, applyAut_map_mul, applyAut_map_inv,
      ih, hu_zpow, mul_assoc, ← zpow_sub_one, ← hk]
/-- $\Theta_2^{w,m}(t_{1,2}^k)$ fixes every $y$-generator `yGen r` for $k \in \mathbb{Z}$. -/
@[grind =] theorem applyAut_thetaWM_two_tElem_zpow_yGen (m : Fin 1 → ℤ) (k : ℤ)
    (r : Fin 2) :
    applyAut (thetaWM 2 w m (tElem (0 : Fin 2) (1 : Fin 2) (by decide) ^ k)) (yGen r) =
      yGen r := by
  have hmem : tElem (0 : Fin 2) (1 : Fin 2) (by decide) ^ k ∈ XSubgroup 2 :=
    (XSubgroup 2).zpow_mem (tElem_mem_XSubgroup 0 1 (by decide)) k
  rw [applyAut_thetaWM_yGen, (mem_XSubgroup.mp hmem).2, inv_one, Equiv.Perm.one_apply]
private lemma applyAut_thetaWM_two_tElem_xGen (m : Fin 1 → ℤ) :
    let t := tElem (0 : Fin 2) (1 : Fin 2) (by decide)
    applyAut (thetaWM 2 w m t) (xGen 0) =
      xGen 0 * ((evalWord2 (yGen 0) (yGen 1) w)⁻¹ * yGen 1 ^ m 0 *
        (evalWord2 (yGen 1) (yGen 0) w)⁻¹ * yGen 0 ^ m 0) ∧
    applyAut (thetaWM 2 w m t) (xGen 1) =
      xGen 1 * (evalWord2 (yGen 0) (yGen 1) w * yGen 0 ^ (-m 0) *
        evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0)) := by
  have hs0 : strand (0 : Fin 1) = (0 : Fin 2) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 1) = (1 : Fin 2) := Fin.ext (by simp)
  have hw0 : definingWordSeq (n := 2) w m 0 = w := definingWordSeq_zero (n := 2) w m (by decide)
  dsimp only; rw [tElem_def, lambda_adjacent 0 1 (by decide) rfl, sq]
  constructor <;> simp [thetaWM_sigma, thetaWM_rho, applyAut_localSigmaAut_xGen_strand,
    applyAut_localSigmaAut_xGen_strandSucc, applyAut_localRhoAut_xGen_strand,
    applyAut_localRhoAut_xGen_strandSucc, transposition_eq_swap, ← hs0, ← hs1, hw0, mul_assoc]
/-- General two-strand action of $\Theta_2^{w,m}(t_{1,2}^k)$ on $x_0$ for $k \in \mathbb{Z}$. -/
theorem applyAut_thetaWM_two_tElem_zpow_xGen_zero (m : Fin 1 → ℤ) (k : ℤ) :
    applyAut (thetaWM 2 w m (tElem (0 : Fin 2) (1 : Fin 2) (by decide) ^ k)) (xGen 0) =
      xGen 0 * ((evalWord2 (yGen 0) (yGen 1) w)⁻¹ * yGen 1 ^ m 0 *
        (evalWord2 (yGen 1) (yGen 0) w)⁻¹ * yGen 0 ^ m 0) ^ k := by
  have hy : ∀ r : Fin 2,
      applyAut (thetaWM 2 w m (tElem 0 1 (by decide))) (yGen r) = yGen r :=
    fun r ↦ by simpa using applyAut_thetaWM_two_tElem_zpow_yGen w m 1 r
  rw [map_zpow]
  exact applyAut_zpow_of_mul_fix _ _ _ (applyAut_thetaWM_two_tElem_xGen w m).1 (by simp [hy]) k
/-- General two-strand action of $\Theta_2^{w,m}(t_{1,2}^k)$ on $x_1$ for $k \in \mathbb{Z}$. -/
theorem applyAut_thetaWM_two_tElem_zpow_xGen_one (m : Fin 1 → ℤ) (k : ℤ) :
    applyAut (thetaWM 2 w m (tElem (0 : Fin 2) (1 : Fin 2) (by decide) ^ k)) (xGen 1) =
      xGen 1 * (evalWord2 (yGen 0) (yGen 1) w * yGen 0 ^ (-m 0) *
        evalWord2 (yGen 1) (yGen 0) w * yGen 1 ^ (-m 0)) ^ k := by
  have hy : ∀ r : Fin 2,
      applyAut (thetaWM 2 w m (tElem 0 1 (by decide))) (yGen r) = yGen r :=
    fun r ↦ by simpa using applyAut_thetaWM_two_tElem_zpow_yGen w m 1 r
  rw [map_zpow]
  exact applyAut_zpow_of_mul_fix _ _ _ (applyAut_thetaWM_two_tElem_xGen w m).2 (by simp [hy]) k
end PureAndKernelAction

end Papers.arxiv_2306_11239
