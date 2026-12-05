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

public import Papers.arxiv_2306_11239.SemidirectDecompositions

import Mathlib.Data.Fin.VecNotation
import Mathlib.GroupTheory.FreeGroup.CyclicallyReduced
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import TauCeti.GroupTheory.FreeGroup.Commuting

/-!
# Local Automorphism Representations of Flat Virtual Braid Groups

This module formalizes local representations $FVB_n \to \mathrm{Aut}(\mathbb{F}_{2n})$ on
$\mathbb{F}_{2n} = \langle x_1, \dots, x_n, y_1, \dots, y_n \rangle$, the classification of local
homomorphisms for $n \ge 3$ (`definesLocalHom_iff_of_three_le`,
`definesLocalHom_iff_definingWordSeq_of_three_le`) and $n = 2$ (`definesLocalHom_two_iff`,
`definesLocalHom_two_counterexample`, `not_definesLocalHom_necessity_two_le`), non-preservation of
the forbidden relations (`localAut_forbidden_one_ne`, `localAut_forbidden_two_ne`,
`localHom_forbidden_one_ne`, `localHom_forbidden_two_ne`), and the parameterized representations
`thetaWM` ($\Theta_n^{w,m}$), `thetaW` ($\Theta_n^w$), and `etaHom` ($\eta_n$) from
`main.tex` (`arXiv:2306.11239`, Sections 1–2), in Lean with standard
axioms.
-/

public section

open PaperLib.Braid
open PaperLib.Braid.FlatVirtualBraidGroup
open TauCeti.BraidGroup

namespace Papers.arxiv_2306_11239

/-! ### 1. Free Group $\mathbb{F}_{2n}$, Two-Letter Words, and Left-to-Right Automorphisms -/

section FreeGroup2nAndAutLR

/-- Injectivity of `xGen : Fin n → FreeGroup2n n`. -/
theorem xGen_injective (n : ℕ) : Function.Injective (xGen (n := n)) := fun _ _ h ↦
  Sum.inl.inj (FreeGroup.of_injective (by simpa only [xGen_def] using h))
/-- Injectivity of `yGen : Fin n → FreeGroup2n n`. -/
theorem yGen_injective (n : ℕ) : Function.Injective (yGen (n := n)) := fun _ _ h ↦
  Sum.inr.inj (FreeGroup.of_injective (by simpa only [yGen_def] using h))
/-- Two $x$-generators in `FreeGroup2n n` are equal iff their strand indices coincide. -/
@[simp, grind =] theorem xGen_inj {n : ℕ} {i j : Fin n} : xGen i = xGen j ↔ i = j :=
  (xGen_injective n).eq_iff
/-- Two $y$-generators in `FreeGroup2n n` are equal iff their strand indices coincide. -/
@[simp, grind =] theorem yGen_inj {n : ℕ} {i j : Fin n} : yGen i = yGen j ↔ i = j :=
  (yGen_injective n).eq_iff
/-- Every $x$-generator is distinct from every $y$-generator in `FreeGroup2n n`. -/
@[simp] theorem xGen_ne_yGen {n : ℕ} (i j : Fin n) : xGen i ≠ yGen j := fun h ↦
  Sum.inl_ne_inr (FreeGroup.of_injective (by simpa only [xGen_def, yGen_def] using h))
/-- Every $y$-generator is distinct from every $x$-generator in `FreeGroup2n n`. -/
@[simp] theorem yGen_ne_xGen {n : ℕ} (i j : Fin n) : yGen i ≠ xGen j :=
  (xGen_ne_yGen j i).symm

section GroupOps
variable {G : Type*} [Group G]
/-- `liftFreeGroup2n fx fy` sends `xGen i` to `fx i`. -/
@[simp, grind =] theorem liftFreeGroup2n_xGen {n : ℕ} (fx fy : Fin n → G) (i : Fin n) :
    liftFreeGroup2n fx fy (xGen i) = fx i := by
  rw [liftFreeGroup2n_def, xGen_def, FreeGroup.lift_apply_of, Sum.elim_inl]
/-- `liftFreeGroup2n fx fy` sends `yGen i` to `fy i`. -/
@[simp, grind =] theorem liftFreeGroup2n_yGen {n : ℕ} (fx fy : Fin n → G) (i : Fin n) :
    liftFreeGroup2n fx fy (yGen i) = fy i := by
  rw [liftFreeGroup2n_def, yGen_def, FreeGroup.lift_apply_of, Sum.elim_inr]
/-- Two homomorphisms out of `FreeGroup2n n` agree iff they agree on all `xGen i` and `yGen i`. -/
theorem freeGroup2n_hom_ext {n : ℕ} {φ ψ : FreeGroup2n n →* G}
    (hx : ∀ i : Fin n, φ (xGen i) = ψ (xGen i)) (hy : ∀ i : Fin n, φ (yGen i) = ψ (yGen i)) :
    φ = ψ := by
  ext g; cases g with | inl i => rw [← xGen_def]; exact hx i | inr i => rw [← yGen_def]; exact hy i
/-- Evaluating `1` gives `1`. -/
@[simp, grind =] theorem evalWord2_one (u v : G) : evalWord2 u v 1 = 1 := by
  simp only [evalWord2_def, map_one]
/-- `evalWord2 u v` preserves multiplication. -/
@[simp, grind =] theorem evalWord2_mul (u v : G) (w₁ w₂ : FreeGroup (Fin 2)) :
    evalWord2 u v (w₁ * w₂) = evalWord2 u v w₁ * evalWord2 u v w₂ := by
  simp only [evalWord2_def, map_mul]
/-- `evalWord2 u v` preserves inverses. -/
@[simp, grind =] theorem evalWord2_inv (u v : G) (w : FreeGroup (Fin 2)) :
    evalWord2 u v w⁻¹ = (evalWord2 u v w)⁻¹ := by simp only [evalWord2_def, map_inv]
/-- `evalWord2 u v` preserves integer powers. -/
@[simp, grind =] theorem evalWord2_zpow (u v : G) (w : FreeGroup (Fin 2)) (m : ℤ) :
    evalWord2 u v (w ^ m) = (evalWord2 u v w) ^ m := by simp only [evalWord2_def, map_zpow]
/-- Evaluating `wordA` at `(u, v)` yields `u`. -/
@[simp, grind =] theorem evalWord2_wordA (u v : G) : evalWord2 u v wordA = u := by
  rw [evalWord2_def, wordA_def, FreeGroup.lift_apply_of, Matrix.cons_val_zero]
/-- Evaluating `wordB` at `(u, v)` yields `v`. -/
@[simp, grind =] theorem evalWord2_wordB (u v : G) : evalWord2 u v wordB = v := by
  rw [evalWord2_def, wordB_def, FreeGroup.lift_apply_of, Matrix.cons_val_one, Matrix.cons_val_zero]
/-- Evaluating any two-letter word at `(1, 1)` yields `1`. -/
@[simp, grind =] theorem evalWord2_one_one (w : FreeGroup (Fin 2)) : evalWord2 (1 : G) 1 w = 1 := by
  rw [evalWord2_def]
  exact DFunLike.congr_fun (by ext x; fin_cases x <;> simp : FreeGroup.lift ![(1 : G), 1] = 1) w
/-- Group homomorphisms commute with `evalWord2`. -/
theorem map_evalWord2 {H : Type*} [Group H] (f : G →* H) (u v : G) (w : FreeGroup (Fin 2)) :
    f (evalWord2 u v w) = evalWord2 (f u) (f v) w := by
  rw [evalWord2_def, evalWord2_def]
  exact DFunLike.congr_fun
    (by ext x; fin_cases x <;> simp : f.comp (FreeGroup.lift ![u, v]) =
      FreeGroup.lift ![f u, f v]) w
end GroupOps

/-- Evaluating `w : FreeGroup (Fin 2)` at `(wordA, wordB)` recovers `w`. -/
@[simp, grind =] theorem evalWord2_wordA_wordB (w : FreeGroup (Fin 2)) :
    evalWord2 wordA wordB w = w := by
  rw [evalWord2_def]
  exact DFunLike.congr_fun (by ext x; fin_cases x <;> simp [wordA_def, wordB_def] :
    FreeGroup.lift ![wordA, wordB] = MonoidHom.id (FreeGroup (Fin 2))) w
/-- Substituting two distinct $y$-generators `yGen i` and `yGen j` (`i ≠ j`) is injective. -/
theorem evalWord2_yGen_injective {n : ℕ} {i j : Fin n} (hij : i ≠ j) :
    Function.Injective (evalWord2 (yGen (n := n) i) (yGen (n := n) j)) := by
  let π : FreeGroup2n n →* FreeGroup (Fin 2) :=
    liftFreeGroup2n (fun _ ↦ 1) (fun k ↦ if k = i then wordA else if k = j then wordB else 1)
  exact Function.LeftInverse.injective (g := π) fun w ↦ by rw [map_evalWord2]; simp [π, hij.symm]
/-- `swapWordAut` sends `wordA` to `wordB`. -/
@[simp, grind =] theorem swapWordAut_wordA : swapWordAut wordA = wordB := by
  rw [swapWordAut_def, wordA_def, wordB_def, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of]; rfl
/-- `swapWordAut` sends `wordB` to `wordA`. -/
@[simp, grind =] theorem swapWordAut_wordB : swapWordAut wordB = wordA := by
  rw [swapWordAut_def, wordA_def, wordB_def, FreeGroup.freeGroupCongr_apply, FreeGroup.map.of]; rfl
/-- `swapWordAut` is an involution. -/
@[simp, grind =] theorem swapWordAut_swapWordAut (w : FreeGroup (Fin 2)) :
    swapWordAut (swapWordAut w) = w :=
  DFunLike.congr_fun (by ext x; fin_cases x <;> simp [← wordA_def, ← wordB_def] :
    swapWordAut.toMonoidHom.comp swapWordAut.toMonoidHom = MonoidHom.id _) w
/-- Evaluating `swapWordAut w` at `(u, v)` swaps the arguments to `(v, u)`. -/
@[simp, grind =] theorem evalWord2_swapWordAut {G : Type*} [Group G] (u v : G)
    (w : FreeGroup (Fin 2)) : evalWord2 u v (swapWordAut w) = evalWord2 v u w := by
  rw [evalWord2_def, evalWord2_def, swapWordAut_def]
  exact DFunLike.congr_fun (by
    ext x; fin_cases x <;> simp [FreeGroup.freeGroupCongr_apply] :
    (FreeGroup.lift ![u, v]).comp (FreeGroup.freeGroupCongr (Equiv.swap 0 1)).toMonoidHom =
      FreeGroup.lift ![v, u]) w

section AutLROps
variable {G : Type*} [Group G]
/-- The identity automorphism in `AutLR G` acts as the identity on `G`. -/
@[simp, grind =] theorem applyAut_one (g : G) : applyAut 1 g = g := by rw [applyAut_def]; rfl
/-- Left-to-right composition law: `applyAut (φ * ψ) g = applyAut ψ (applyAut φ g)`. -/
@[simp, grind =] theorem applyAut_mul (φ ψ : AutLR G) (g : G) :
    applyAut (φ * ψ) g = applyAut ψ (applyAut φ g) := by simp only [applyAut_def]; rfl
/-- Applying `MulOpposite.op e` evaluates the underlying `MulAut` `e`. -/
@[simp, grind =] theorem applyAut_op (e : MulAut G) (g : G) :
    applyAut (MulOpposite.op e) g = e g := by rw [applyAut_def]; rfl
/-- Applying `φ⁻¹` after `φ` recovers `g`. -/
@[simp, grind =] theorem applyAut_inv_applyAut (φ : AutLR G) (g : G) :
    applyAut φ⁻¹ (applyAut φ g) = g := by rw [← applyAut_mul, mul_inv_cancel, applyAut_one]
/-- Applying `φ` after `φ⁻¹` recovers `g`. -/
@[simp, grind =] theorem applyAut_applyAut_inv (φ : AutLR G) (g : G) :
    applyAut φ (applyAut φ⁻¹ g) = g := by rw [← applyAut_mul, inv_mul_cancel, applyAut_one]
/-- Every `φ : AutLR G` preserves `1`. -/
@[simp, grind =] theorem applyAut_map_one (φ : AutLR G) : applyAut φ 1 = 1 := by
  rw [applyAut_def, map_one]
/-- Every `φ : AutLR G` preserves multiplication. -/
@[simp, grind =] theorem applyAut_map_mul (φ : AutLR G) (x y : G) :
    applyAut φ (x * y) = applyAut φ x * applyAut φ y := by simp only [applyAut_def, map_mul]
/-- Every `φ : AutLR G` preserves inverses. -/
@[simp, grind =] theorem applyAut_map_inv (φ : AutLR G) (x : G) :
    applyAut φ x⁻¹ = (applyAut φ x)⁻¹ := by simp only [applyAut_def, map_inv]
/-- Every `φ : AutLR G` preserves integer powers. -/
@[simp, grind =] theorem applyAut_map_zpow (φ : AutLR G) (x : G) (m : ℤ) :
    applyAut φ (x ^ m) = (applyAut φ x) ^ m := by simp only [applyAut_def, map_zpow]
/-- Every `φ : AutLR G` commutes with `evalWord2`. -/
@[simp, grind =] theorem applyAut_evalWord2 (φ : AutLR G) (u v : G) (w : FreeGroup (Fin 2)) :
    applyAut φ (evalWord2 u v w) = evalWord2 (applyAut φ u) (applyAut φ v) w := by
  simp only [applyAut_def]; exact map_evalWord2 φ.unop.toMonoidHom u v w
/-- Extensionality for left-to-right automorphisms in `AutLR G`. -/
theorem autLR_ext {φ ψ : AutLR G} (h : ∀ g : G, applyAut φ g = applyAut ψ g) : φ = ψ := by
  simp only [applyAut_def] at h; exact MulOpposite.unop_injective (MulEquiv.ext h)
end AutLROps

/-- Generator extensionality for automorphisms in `AutLR (FreeGroup2n n)`. -/
theorem autLR_freeGroup2n_ext {n : ℕ} {φ ψ : AutLR (FreeGroup2n n)}
    (hx : ∀ i : Fin n, applyAut φ (xGen i) = applyAut ψ (xGen i))
    (hy : ∀ i : Fin n, applyAut φ (yGen i) = applyAut ψ (yGen i)) : φ = ψ :=
  autLR_ext fun g ↦ by
    have h := DFunLike.congr_fun
      (freeGroup2n_hom_ext (φ := φ.unop.toMonoidHom) (ψ := ψ.unop.toMonoidHom)
        (fun i ↦ by simpa only [MulEquiv.coe_toMonoidHom, ← applyAut_def] using hx i)
        (fun i ↦ by simpa only [MulEquiv.coe_toMonoidHom, ← applyAut_def] using hy i)) g
    simpa only [MulEquiv.coe_toMonoidHom, ← applyAut_def] using h
end FreeGroup2nAndAutLR

/-! ### 2. General Local Generator Automorphisms -/

section LocalGenerators
variable {n : ℕ}

private lemma transposition_apply_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) : transposition i k = k := by
  rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne hk1 hk2]

private def condSwap (s : Bool) (w : FreeGroup (Fin 2)) : FreeGroup (Fin 2) :=
  if s then swapWordAut w else w

private def condPerm (s : Bool) (i : Fin (n - 1)) : Equiv.Perm (Fin n) :=
  if s then transposition i else 1

private def localGenEnd (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    FreeGroup2n n →* FreeGroup2n n :=
  liftFreeGroup2n
    (fun k ↦ if k = strand i then
        xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a i)
      else if k = strandSucc i then
        xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i)
      else xGen k)
    (fun k ↦ yGen (condPerm s i k))

private lemma localGenEnd_comp_inv (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) :
    (localGenEnd s (fun k ↦ (condSwap s (b k))⁻¹) (fun k ↦ (condSwap s (a k))⁻¹) i).comp
        (localGenEnd s a b i) = MonoidHom.id (FreeGroup2n n) := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  refine freeGroup2n_hom_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, localGenEnd, liftFreeGroup2n_xGen]
    by_cases hk1 : k = strand i
    · subst hk1; cases s <;> simp [condPerm, condSwap, hne.symm, map_evalWord2]
    by_cases hk2 : k = strandSucc i
    · subst hk2; cases s <;> simp [condPerm, condSwap, hne.symm, map_evalWord2]
    simp [hk1, hk2]
  · simp only [MonoidHom.comp_apply, MonoidHom.id_apply, localGenEnd, liftFreeGroup2n_yGen]
    cases s; · simp [condPerm]
    simp only [condPerm, ↓reduceIte]
    exact congrArg yGen (DFunLike.congr_fun (transposition_mul_self i) k)

private def localGenAut (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    AutLR (FreeGroup2n n) :=
  MulOpposite.op <| MonoidHom.toMulEquiv (localGenEnd s a b i)
    (localGenEnd s (fun k ↦ (condSwap s (b k))⁻¹) (fun k ↦ (condSwap s (a k))⁻¹) i)
    (localGenEnd_comp_inv s a b i)
    (by
      have ha : (fun k ↦ (condSwap s (condSwap s (a k))⁻¹)⁻¹) = a := by
        ext k; cases s <;> simp [condSwap]
      have hb : (fun k ↦ (condSwap s (condSwap s (b k))⁻¹)⁻¹) = b := by
        ext k; cases s <;> simp [condSwap]
      simpa only [ha, hb] using localGenEnd_comp_inv s
        (fun k ↦ (condSwap s (b k))⁻¹) (fun k ↦ (condSwap s (a k))⁻¹) i)

private lemma applyAut_localGenAut_xGen (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) (k : Fin n) :
    applyAut (localGenAut s a b i) (xGen k) =
      if k = strand i then
        xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a i)
      else if k = strandSucc i then
        xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i)
      else xGen k := by simp [localGenAut, localGenEnd]

private lemma applyAut_localGenAut_yGen (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) (k : Fin n) :
    applyAut (localGenAut s a b i) (yGen k) = yGen (condPerm s i k) := by
  simp [localGenAut, localGenEnd]

private lemma localGenAut_unique {φ : AutLR (FreeGroup2n n)} (s : Bool)
    (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1))
    (hx1 : applyAut φ (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a i))
    (hx2 : applyAut φ (xGen (strandSucc i)) =
      xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i))
    (hxn : ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → applyAut φ (xGen k) = xGen k)
    (hy : ∀ k : Fin n, applyAut φ (yGen k) = yGen (condPerm s i k)) :
    φ = localGenAut s a b i := by
  refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ by rw [hy k, applyAut_localGenAut_yGen])
  rw [applyAut_localGenAut_xGen]
  split_ifs with hk1 hk2
  · subst hk1; exact hx1
  · subst hk2; exact hx2
  · exact hxn k hk1 hk2

/-- Local flat-crossing automorphism $\Theta_n(\sigma_i) \in \mathrm{Aut}(\mathbb{F}_{2n})$. -/
def localSigmaAut (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    AutLR (FreeGroup2n n) := localGenAut false a b i
/-- Action of `localSigmaAut a b i` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_localSigmaAut_xGen_strand (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) : applyAut (localSigmaAut a b i) (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a i) := by
  simp [localSigmaAut, applyAut_localGenAut_xGen]
/-- Action of `localSigmaAut a b i` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_localSigmaAut_xGen_strandSucc
    (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    applyAut (localSigmaAut a b i) (xGen (strandSucc i)) =
      xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i) := by
  simp [localSigmaAut, applyAut_localGenAut_xGen, (strand_ne_strandSucc i).symm]
/-- `localSigmaAut a b i` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_localSigmaAut_xGen_of_ne (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) {k : Fin n} (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (localSigmaAut a b i) (xGen k) = xGen k := by
  simp [localSigmaAut, applyAut_localGenAut_xGen, hk1, hk2]
/-- `localSigmaAut a b i` fixes every $y$-generator `yGen k`. -/
@[simp, grind =] theorem applyAut_localSigmaAut_yGen (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) (k : Fin n) : applyAut (localSigmaAut a b i) (yGen k) = yGen k := by
  simp [localSigmaAut, applyAut_localGenAut_yGen, condPerm]
/-- Uniqueness of `localSigmaAut a b i` with the prescribed action on `xGen` and `yGen`. -/
theorem localSigmaAut_unique {φ : AutLR (FreeGroup2n n)}
    (a b : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1))
    (hx1 : applyAut φ (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a i))
    (hx2 : applyAut φ (xGen (strandSucc i)) =
      xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i))
    (hxn : ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → applyAut φ (xGen k) = xGen k)
    (hy : ∀ k : Fin n, applyAut φ (yGen k) = yGen k) : φ = localSigmaAut a b i :=
  localGenAut_unique false a b i hx1 hx2 hxn hy

/-- Local virtual-crossing automorphism $\Theta_n(\rho_i) \in \mathrm{Aut}(\mathbb{F}_{2n})$. -/
def localRhoAut (c d : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    AutLR (FreeGroup2n n) := localGenAut true c d i
/-- Action of `localRhoAut c d i` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_localRhoAut_xGen_strand (c d : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) : applyAut (localRhoAut c d i) (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (c i) := by
  simp [localRhoAut, applyAut_localGenAut_xGen]
/-- Action of `localRhoAut c d i` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_localRhoAut_xGen_strandSucc
    (c d : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1)) :
    applyAut (localRhoAut c d i) (xGen (strandSucc i)) =
      xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (d i) := by
  simp [localRhoAut, applyAut_localGenAut_xGen, (strand_ne_strandSucc i).symm]
/-- `localRhoAut c d i` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_localRhoAut_xGen_of_ne (c d : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) {k : Fin n} (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (localRhoAut c d i) (xGen k) = xGen k := by
  simp [localRhoAut, applyAut_localGenAut_xGen, hk1, hk2]
/-- `localRhoAut c d i` permutes the $y$-generators via `transposition i`. -/
@[simp, grind =] theorem applyAut_localRhoAut_yGen (c d : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) (k : Fin n) :
    applyAut (localRhoAut c d i) (yGen k) = yGen (transposition i k) := by
  simp [localRhoAut, applyAut_localGenAut_yGen, condPerm]
/-- Uniqueness of `localRhoAut c d i` with the prescribed action on `xGen` and `yGen`. -/
theorem localRhoAut_unique {φ : AutLR (FreeGroup2n n)}
    (c d : Fin (n - 1) → FreeGroup (Fin 2)) (i : Fin (n - 1))
    (hx1 : applyAut φ (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (c i))
    (hx2 : applyAut φ (xGen (strandSucc i)) =
      xGen (strand i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (d i))
    (hxn : ∀ k : Fin n, k ≠ strand i → k ≠ strandSucc i → applyAut φ (xGen k) = xGen k)
    (hy : ∀ k : Fin n, applyAut φ (yGen k) = yGen (transposition i k)) :
    φ = localRhoAut c d i :=
  localGenAut_unique true c d i hx1 hx2 hxn hy

/-- Predicate asserting that $\sigma_i \mapsto \mathrm{localSigmaAut}(a, b, i)$ and
$\rho_i \mapsto \mathrm{localRhoAut}(c, d, i)$ extend to a group homomorphism
$FVB_n \to \mathrm{Aut}(\mathbb{F}_{2n})$. -/
def DefinesLocalHom (a b c d : Fin (n - 1) → FreeGroup (Fin 2)) : Prop :=
  ∃ Θ : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n),
    (∀ i : Fin (n - 1), Θ (sigma i) = localSigmaAut a b i) ∧
    (∀ i : Fin (n - 1), Θ (rho i) = localRhoAut c d i)
/-- Definitional formula for `DefinesLocalHom`. -/
lemma DefinesLocalHom_def (a b c d : Fin (n - 1) → FreeGroup (Fin 2)) :
    DefinesLocalHom a b c d = ∃ Θ : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n),
      (∀ i : Fin (n - 1), Θ (sigma i) = localSigmaAut a b i) ∧
      (∀ i : Fin (n - 1), Θ (rho i) = localRhoAut c d i) := (rfl)
end LocalGenerators

/-! ### 3. Classification of Local Homomorphisms and Non-Preservation of Forbidden Relations -/

section ClassificationAndForbidden
variable {n : ℕ}

private lemma definesLocalHom_iff_relations (a b c d : Fin (n - 1) → FreeGroup (Fin 2)) :
    DefinesLocalHom a b c d ↔
      (∀ i : Fin (n - 1), localSigmaAut a b i * localSigmaAut a b i = 1) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 →
        localSigmaAut a b i * localSigmaAut a b j = localSigmaAut a b j * localSigmaAut a b i) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
        localSigmaAut a b i * localSigmaAut a b j * localSigmaAut a b i =
          localSigmaAut a b j * localSigmaAut a b i * localSigmaAut a b j) ∧
      (∀ i : Fin (n - 1), localRhoAut c d i * localRhoAut c d i = 1) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 →
        localRhoAut c d i * localRhoAut c d j = localRhoAut c d j * localRhoAut c d i) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
        localRhoAut c d i * localRhoAut c d j * localRhoAut c d i =
          localRhoAut c d j * localRhoAut c d i * localRhoAut c d j) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 < j.1 ∨ j.1 + 1 < i.1 →
        localSigmaAut a b i * localRhoAut c d j = localRhoAut c d j * localSigmaAut a b i) ∧
      (∀ {i j : Fin (n - 1)}, i.1 + 1 = j.1 →
        localRhoAut c d i * localRhoAut c d j * localSigmaAut a b i =
          localSigmaAut a b j * localRhoAut c d i * localRhoAut c d j) := by
  refine ⟨fun ⟨Θ, hσ, hρ⟩ ↦ ⟨fun i ↦ by rw [← hσ, ← map_mul, sigma_mul_self, map_one], ?_, ?_,
      fun i ↦ by rw [← hρ, ← map_mul, rho_mul_self, map_one], ?_, ?_, ?_, ?_⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7, h8⟩ ↦
      ⟨lift (localSigmaAut a b) (localRhoAut c d) h1 h2 h3 h4 h5 h6 h7 h8,
        fun i ↦ lift_sigma _ _ _ _ _ _ _ _ _ _ i, fun i ↦ lift_rho _ _ _ _ _ _ _ _ _ _ i⟩⟩
  all_goals intro i j hij; simp only [← hσ, ← hρ, ← map_mul]
  · exact congrArg Θ (FlatVirtualBraidGroup.sigma_mul_sigma_comm (Or.inl hij))
  · exact congrArg Θ (FlatVirtualBraidGroup.sigma_braid (Or.inl hij))
  · exact congrArg Θ (rho_mul_rho_comm (Or.inl hij))
  · exact congrArg Θ (rho_braid (Or.inl hij))
  · exact congrArg Θ (sigma_mul_rho_comm hij)
  · exact congrArg Θ (mixed_rel hij)

private lemma disjoint_strands_of_distant {i j : Fin (n - 1)} (h : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    strand i ≠ strand j ∧ strand i ≠ strandSucc j ∧
    strandSucc i ≠ strand j ∧ strandSucc i ≠ strandSucc j := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc] <;> omega

private lemma adj_strand_facts {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    strand j = strandSucc i ∧ strand i ≠ strandSucc i ∧
    strand i ≠ strandSucc j ∧ strandSucc i ≠ strandSucc j :=
  ⟨strand_eq_strandSucc_of_succ hij, strand_ne_strandSucc i, strand_ne_strandSucc_of_succ hij,
    strandSucc_ne_strandSucc (Fin.ne_of_val_ne (by omega))⟩

private lemma localGenAut_comm_of_distant (s₁ s₂ : Bool)
    (a₁ b₁ a₂ b₂ : Fin (n - 1) → FreeGroup (Fin 2)) {i j : Fin (n - 1)}
    (hij : i.1 + 1 < j.1 ∨ j.1 + 1 < i.1) :
    localGenAut s₁ a₁ b₁ i * localGenAut s₂ a₂ b₂ j =
      localGenAut s₂ a₂ b₂ j * localGenAut s₁ a₁ b₁ i := by
  obtain ⟨h1, h2, h3, h4⟩ := disjoint_strands_of_distant hij
  have hni : strandSucc i ≠ strand i := (strand_ne_strandSucc i).symm
  have hnj : strandSucc j ≠ strand j := (strand_ne_strandSucc j).symm
  have hc1 : ∀ {k}, k ≠ strand i → k ≠ strandSucc i → condPerm s₁ i k = k := fun hk1 hk2 ↦ by
    cases s₁ <;> simp [condPerm, transposition_apply_of_ne i hk1 hk2]
  have hc2 : ∀ {k}, k ≠ strand j → k ≠ strandSucc j → condPerm s₂ j k = k := fun hk1 hk2 ↦ by
    cases s₂ <;> simp [condPerm, transposition_apply_of_ne j hk1 hk2]
  refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hki : k = strand i
    · subst hki; simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, h1, h2, h3, h4, hc2]
    by_cases hki' : k = strandSucc i
    · subst hki'
      simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, hni, h1, h2, h3, h4, hc2]
    by_cases hkj : k = strand j
    · subst hkj
      simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, h1.symm, h2.symm, h3.symm,
        h4.symm, hc1]
    by_cases hkj' : k = strandSucc j
    · subst hkj'
      simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, hnj, h1.symm, h2.symm, h3.symm,
        h4.symm, hc1]
    simp [applyAut_localGenAut_xGen, hki, hki', hkj, hkj']
  · cases s₁ <;> cases s₂ <;> simp only [applyAut_mul, applyAut_localGenAut_yGen, condPerm,
      ↓reduceIte, Bool.false_eq_true, Equiv.Perm.one_apply]
    exact congrArg yGen (DFunLike.congr_fun
      (transposition_mul_transposition_comm (i := j) (j := i) (by omega)) k)

private lemma localGenAut_mul_self_eq_one_iff (s : Bool) (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) :
    localGenAut s a b i * localGenAut s a b i = 1 ↔ b i = (condSwap s (a i))⁻¹ := by
  have hne : strand i ≠ strandSucc i := strand_ne_strandSucc i
  constructor
  · intro h
    have hx := congrArg (fun φ ↦ applyAut φ (xGen (strand i))) h
    simp only [applyAut_mul, applyAut_one, applyAut_localGenAut_xGen, applyAut_localGenAut_yGen,
      applyAut_map_mul, applyAut_evalWord2, hne.symm, ite_true, ite_false, mul_assoc] at hx
    have hmul : evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (b i * condSwap s (a i)) =
        evalWord2 (yGen (strand i)) (yGen (strandSucc i)) 1 := by
      rw [evalWord2_mul, evalWord2_one]
      have hcs : evalWord2 (yGen (condPerm s i (strand i))) (yGen (condPerm s i (strandSucc i)))
          (a i) = evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (condSwap s (a i)) := by
        cases s <;> simp [condPerm, condSwap]
      rw [hcs] at hx; exact mul_left_cancel (hx.trans (mul_one _).symm)
    exact eq_inv_of_mul_eq_one_left (evalWord2_yGen_injective hne hmul)
  · intro hbi
    refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ ?_)
    · by_cases hk1 : k = strand i
      · subst hk1; cases s <;> simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, hne.symm,
          hbi, condPerm, condSwap]
      by_cases hk2 : k = strandSucc i
      · subst hk2; cases s <;> simp [applyAut_localGenAut_xGen, applyAut_localGenAut_yGen, hne.symm,
          hbi, condPerm, condSwap]
      simp [applyAut_localGenAut_xGen, hk1, hk2]
    · cases s <;> simp only [applyAut_mul, applyAut_one, applyAut_localGenAut_yGen, condPerm,
        ↓reduceIte, Bool.false_eq_true, Equiv.Perm.one_apply]
      exact congrArg yGen (DFunLike.congr_fun (transposition_mul_self i) k)

private lemma localSigmaAut_mul_self_eq_one_iff (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) : localSigmaAut a b i * localSigmaAut a b i = 1 ↔ b i = (a i)⁻¹ :=
  localGenAut_mul_self_eq_one_iff false a b i

private lemma localRhoAut_mul_self_eq_one_iff (c d : Fin (n - 1) → FreeGroup (Fin 2))
    (i : Fin (n - 1)) :
    localRhoAut c d i * localRhoAut c d i = 1 ↔ d i = (swapWordAut (c i))⁻¹ :=
  localGenAut_mul_self_eq_one_iff true c d i

private lemma localSigmaAut_braid_of_inv (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (hb : ∀ k : Fin (n - 1), b k = (a k)⁻¹) {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    localSigmaAut a b i * localSigmaAut a b j * localSigmaAut a b i =
      localSigmaAut a b j * localSigmaAut a b i * localSigmaAut a b j := by
  obtain ⟨hs, h01, h02, h12⟩ := adj_strand_facts hij
  refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ by simp)
  by_cases hk0 : k = strand i
  · subst hk0; simp only [applyAut_mul, localSigmaAut, applyAut_localGenAut_xGen, applyAut_map_mul,
      applyAut_evalWord2, applyAut_localGenAut_yGen, condPerm, Bool.false_eq_true,
      Equiv.Perm.one_apply, hs, h01, h02, h02.symm, h12.symm, ite_true, ite_false, mul_assoc]
  by_cases hk1 : k = strandSucc i
  · subst hk1; simp only [applyAut_mul, localSigmaAut, applyAut_localGenAut_xGen, applyAut_map_mul,
      applyAut_map_inv, applyAut_evalWord2, applyAut_localGenAut_yGen, condPerm, Bool.false_eq_true,
      Equiv.Perm.one_apply, hb, evalWord2_inv, hs, h01, h01.symm, h02, h02.symm, h12.symm, ite_true,
      ite_false]; group
  by_cases hk2 : k = strandSucc j
  · subst hk2; simp only [applyAut_mul, localSigmaAut, applyAut_localGenAut_xGen, applyAut_map_mul,
      applyAut_map_inv, applyAut_evalWord2, applyAut_localGenAut_yGen, condPerm, Bool.false_eq_true,
      Equiv.Perm.one_apply, hb, evalWord2_inv, hs, h01, h01.symm, h02, h02.symm, h12.symm, ite_true,
      ite_false, mul_assoc]
  have hkj : k ≠ strand j := by rwa [hs]
  simp [hk0, hk1, hk2, hkj]

private lemma exists_zpow_evalWord2_one_left (w : FreeGroup (Fin 2)) :
    ∃ k : ℤ, evalWord2 (1 : FreeGroup (Fin 2)) wordB w = wordB ^ k := by
  induction w using FreeGroup.induction_on with
  | one => exact ⟨0, by simp⟩
  | of x => fin_cases x; exacts [⟨0, by simp [← wordA_def]⟩, ⟨1, by simp [← wordB_def]⟩]
  | inv_of x _ => fin_cases x; exacts [⟨0, by simp [← wordA_def]⟩, ⟨-1, by simp [← wordB_def]⟩]
  | mul w₁ w₂ ih₁ ih₂ =>
    obtain ⟨k₁, hk₁⟩ := ih₁; obtain ⟨k₂, hk₂⟩ := ih₂
    exact ⟨k₁ + k₂, by rw [evalWord2_mul, hk₁, hk₂, zpow_add]⟩

private lemma eq_one_of_zpow_eq_one_freeGroup {α : Type*} {r : FreeGroup α} {k : ℤ}
    (hk : k ≠ 0) (hr : r ^ k = 1) : r = 1 := by
  have hnat : k.natAbs ≠ 0 := Int.natAbs_ne_zero.mpr hk
  have hpow : r ^ k.natAbs = (1 : FreeGroup α) ^ k.natAbs := by
    rcases Int.natAbs_eq k with hpos | hneg
    · rw [← zpow_natCast, hpos.symm, hr, one_pow]
    · rw [← zpow_natCast, show (k.natAbs : ℤ) = -k by omega, zpow_neg, hr, inv_one, one_pow]
  exact HasUniqueRoots.pow_left_injective hnat hpow

private def lift3 {G : Type*} [Group G] (a b c : G) : FreeGroup (Fin 3) →* G :=
  FreeGroup.lift ![a, b, c]
@[simp] private lemma lift3_zero {G : Type*} [Group G] (a b c : G) :
    lift3 a b c (FreeGroup.of 0) = a := by simp [lift3]
@[simp] private lemma lift3_one {G : Type*} [Group G] (a b c : G) :
    lift3 a b c (FreeGroup.of 1) = b := by simp [lift3]
@[simp] private lemma lift3_two {G : Type*} [Group G] (a b c : G) :
    lift3 a b c (FreeGroup.of 2) = c := by simp [lift3]

section ThreeGenComm
local notation "X₃" => (FreeGroup.of (0 : Fin 3))
local notation "Y₃" => (FreeGroup.of (1 : Fin 3))
local notation "Z₃" => (FreeGroup.of (2 : Fin 3))

private lemma eq_wordB_zpow_of_evalWord2_comm {u v : FreeGroup (Fin 2)}
    (hcomm : evalWord2 X₃ Z₃ u * evalWord2 Y₃ Z₃ v = evalWord2 Y₃ Z₃ u * evalWord2 X₃ Z₃ v) :
    (∃ p : ℤ, u = wordB ^ p) ∧ (∃ q : ℤ, v = wordB ^ q) := by
  obtain ⟨p, hp⟩ := exists_zpow_evalWord2_one_left u
  obtain ⟨q, hq⟩ := exists_zpow_evalWord2_one_left v
  have huZ : evalWord2 1 Z₃ u = Z₃ ^ p := by
    simpa [map_evalWord2, wordB_def] using congrArg (FreeGroup.lift ![1, Z₃]) hp
  have hvZ : evalWord2 1 Z₃ v = Z₃ ^ q := by
    simpa [map_evalWord2, wordB_def] using congrArg (FreeGroup.lift ![1, Z₃]) hq
  have hrelX : evalWord2 X₃ Z₃ u * Z₃ ^ q = Z₃ ^ p * evalWord2 X₃ Z₃ v := by
    simpa [map_evalWord2, huZ, hvZ] using congrArg (lift3 X₃ 1 Z₃) hcomm
  have hrelY : Z₃ ^ p * evalWord2 Y₃ Z₃ v = evalWord2 Y₃ Z₃ u * Z₃ ^ q := by
    simpa [map_evalWord2, huZ, hvZ] using congrArg (lift3 1 Y₃ Z₃) hcomm
  have hvX : evalWord2 X₃ Z₃ v = (Z₃ ^ p)⁻¹ * evalWord2 X₃ Z₃ u * Z₃ ^ q := by
    simpa [mul_assoc] using congrArg ((Z₃ ^ p)⁻¹ * ·) hrelX.symm
  have hvY : evalWord2 Y₃ Z₃ v = (Z₃ ^ p)⁻¹ * evalWord2 Y₃ Z₃ u * Z₃ ^ q := by
    simpa [mul_assoc] using congrArg ((Z₃ ^ p)⁻¹ * ·) hrelY
  let h : FreeGroup (Fin 2) := u * (wordB ^ p)⁻¹
  have hh_comm : Commute (evalWord2 X₃ Z₃ h) (evalWord2 Y₃ Z₃ h) := by
    rw [Commute, SemiconjBy]
    simp only [h, evalWord2_mul, evalWord2_inv, evalWord2_zpow, evalWord2_wordB]
    have hsub := hcomm; rw [hvX, hvY] at hsub
    have hcancel := mul_right_cancel (b := Z₃ ^ q) (by simpa only [← mul_assoc] using hsub)
    simpa only [mul_assoc] using congrArg (· * (Z₃ ^ p)⁻¹) hcancel
  obtain ⟨r, k₁, k₂, hk₁, hk₂⟩ := (IsFreeGroup.commute_iff_exists_common_zpow _ _).mp hh_comm
  have hh1 : evalWord2 1 Z₃ h = 1 := by simp [h, huZ]
  have hhX : evalWord2 X₃ Z₃ h = 1 := by
    by_cases hk₂0 : k₂ = 0
    · subst hk₂0; rw [zpow_zero] at hk₂; simpa [map_evalWord2] using congrArg (lift3 Y₃ X₃ Z₃) hk₂
    · have hrk : (lift3 X₃ 1 Z₃ r) ^ k₂ = 1 := by
        simpa [map_evalWord2, hh1] using (congrArg (lift3 X₃ 1 Z₃) hk₂).symm
      simpa [map_evalWord2, eq_one_of_zpow_eq_one_freeGroup hk₂0 hrk] using
        congrArg (lift3 X₃ 1 Z₃) hk₁
  have hu : u = wordB ^ p := eq_of_mul_inv_eq_one
    (by simpa [map_evalWord2] using congrArg (lift3 wordA 1 wordB) hhX)
  have hv : v = wordB ^ q := by
    have hp' := congrArg (lift3 wordA 1 wordB) hvX
    simp only [map_mul, map_inv, map_zpow, map_evalWord2, lift3_zero, lift3_two,
      evalWord2_wordA_wordB, hu] at hp'; simpa using hp'
  exact ⟨⟨p, hu⟩, ⟨q, hv⟩⟩
end ThreeGenComm

private lemma localRhoAut_braid_imp_wordB_zpow (c d : Fin (n - 1) → FreeGroup (Fin 2))
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1)
    (hbraid : localRhoAut c d i * localRhoAut c d j * localRhoAut c d i =
      localRhoAut c d j * localRhoAut c d i * localRhoAut c d j) :
    (∃ p : ℤ, c j = wordB ^ p) ∧ (∃ q : ℤ, c i = wordB ^ q) := by
  obtain ⟨hs, h01, h02, h12⟩ := adj_strand_facts hij
  have hx := congrArg (fun φ ↦ applyAut φ (xGen (strand i))) hbraid
  simp only [applyAut_mul, localRhoAut, applyAut_localGenAut_xGen, applyAut_map_mul,
    applyAut_evalWord2, applyAut_localGenAut_yGen, condPerm, ↓reduceIte, transposition_eq_swap,
    Equiv.swap_apply_def, hs, h01, h02, h02.symm, h12.symm, mul_assoc] at hx
  let π3 : FreeGroup2n n →* FreeGroup (Fin 3) := liftFreeGroup2n (fun _ ↦ 1) fun k ↦
    if k = strand i then FreeGroup.of 0 else if k = strandSucc i then FreeGroup.of 1
    else if k = strandSucc j then FreeGroup.of 2 else 1
  have hπ := congrArg π3 (mul_left_cancel hx)
  simp only [map_mul, map_evalWord2, π3, liftFreeGroup2n_yGen, ite_true, h01.symm, h02.symm,
    h12.symm, ite_false] at hπ
  exact eq_wordB_zpow_of_evalWord2_comm hπ

private lemma localRhoAut_braid_of_zpow (m : Fin (n - 1) → ℤ)
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) j *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i =
      localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) j *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) j := by
  obtain ⟨hs, h01, h02, h12⟩ := adj_strand_facts hij
  refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ ?_)
  · by_cases hk0 : k = strand i
    · subst hk0; simp only [applyAut_mul, localRhoAut, applyAut_localGenAut_xGen, applyAut_map_mul,
        evalWord2_zpow, evalWord2_wordB, applyAut_map_zpow, applyAut_localGenAut_yGen, condPerm,
        ↓reduceIte, transposition_eq_swap, Equiv.swap_apply_def, hs, h01, h02, h02.symm, h12.symm,
        mul_assoc]
    by_cases hk1 : k = strandSucc i
    · subst hk1; simp only [applyAut_mul, localRhoAut, applyAut_localGenAut_xGen, applyAut_map_mul,
        evalWord2_zpow, evalWord2_wordA, evalWord2_wordB, applyAut_map_zpow,
        applyAut_localGenAut_yGen, condPerm, ↓reduceIte, transposition_eq_swap,
        Equiv.swap_apply_def, hs, h01, h01.symm, h02, h02.symm, h12.symm]; group
    by_cases hk2 : k = strandSucc j
    · subst hk2; simp only [applyAut_mul, localRhoAut, applyAut_localGenAut_xGen, applyAut_map_mul,
        evalWord2_zpow, evalWord2_wordA, applyAut_map_zpow, applyAut_localGenAut_yGen, condPerm,
        ↓reduceIte, transposition_eq_swap, Equiv.swap_apply_def, hs, h01, h01.symm, h02, h02.symm,
        h12.symm, mul_assoc]
    have hkj : k ≠ strand j := by rwa [hs]
    simp [hk0, hk1, hk2, hkj]
  · simp only [applyAut_mul, applyAut_localRhoAut_yGen]
    exact congrArg yGen (DFunLike.congr_fun (transposition_braid (Or.inl hij)) k)

private lemma mixed_rel_iff_of_zpow (a b : Fin (n - 1) → FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) (hb : ∀ k : Fin (n - 1), b k = (a k)⁻¹)
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) j * localSigmaAut a b i =
      localSigmaAut a b j * localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i *
        localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) j ↔
      a j = wordB ^ m j * a i * wordA ^ (-m i) := by
  obtain ⟨hs, h01, h02, h12⟩ := adj_strand_facts hij
  constructor
  · intro hmix
    have hx := congrArg (fun φ ↦ applyAut φ (xGen (strandSucc i))) hmix
    simp only [applyAut_mul, localRhoAut, localSigmaAut, applyAut_localGenAut_xGen,
      applyAut_map_mul, applyAut_evalWord2, evalWord2_zpow, evalWord2_wordA, applyAut_map_zpow,
      applyAut_localGenAut_yGen, condPerm, ↓reduceIte, transposition_eq_swap,
      Equiv.swap_apply_def, hs, h01, h01.symm, h02, h02.symm, h12.symm, mul_assoc] at hx
    have heq' : evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (a j) =
        evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (wordB ^ m j * a i * wordA ^ (-m i)) := by
      simp only [evalWord2_mul, evalWord2_zpow, evalWord2_wordA, evalWord2_wordB]
      simpa [mul_assoc] using congrArg (yGen (strandSucc i) ^ m j * ·) (mul_left_cancel hx).symm
    exact evalWord2_yGen_injective h01 heq'
  · intro haj
    refine autLR_freeGroup2n_ext (fun k ↦ ?_) (fun k ↦ by simp)
    by_cases hk0 : k = strand i
    · subst hk0; simp only [applyAut_mul, localRhoAut, localSigmaAut, applyAut_localGenAut_xGen,
        applyAut_map_mul, evalWord2_zpow, evalWord2_wordB, applyAut_map_zpow,
        applyAut_localGenAut_yGen, condPerm, ↓reduceIte, Bool.false_eq_true, Equiv.Perm.one_apply,
        transposition_eq_swap, Equiv.swap_apply_def, hs, h01, h02, h02.symm, h12.symm]
    by_cases hk1 : k = strandSucc i
    · subst hk1; simp only [applyAut_mul, localRhoAut, localSigmaAut, applyAut_localGenAut_xGen,
        applyAut_map_mul, applyAut_evalWord2, haj, evalWord2_mul, evalWord2_zpow, evalWord2_wordA,
        evalWord2_wordB, applyAut_map_zpow, applyAut_localGenAut_yGen, condPerm, ↓reduceIte,
        Bool.false_eq_true, Equiv.Perm.one_apply, transposition_eq_swap, Equiv.swap_apply_def, hs,
        h01, h01.symm, h02, h02.symm, h12.symm]; group
    by_cases hk2 : k = strandSucc j
    · subst hk2; simp only [applyAut_mul, localRhoAut, localSigmaAut, applyAut_localGenAut_xGen,
        applyAut_map_mul, applyAut_map_inv, applyAut_evalWord2, hb, haj, evalWord2_inv,
        evalWord2_mul, evalWord2_zpow, evalWord2_wordA, evalWord2_wordB, applyAut_map_zpow,
        applyAut_localGenAut_yGen, condPerm, ↓reduceIte, Bool.false_eq_true, Equiv.Perm.one_apply,
        transposition_eq_swap, Equiv.swap_apply_def, hs, h01, h01.symm, h02, h02.symm,
        h12.symm]; group
    have hkj : k ≠ strand j := by rwa [hs]
    simp [hk0, hk1, hk2, hkj]

/-- Sufficiency of the recurrence conditions for `DefinesLocalHom` for all `n : ℕ` (including
`n = 2`). -/
theorem definesLocalHom_of_recurrence (a b c d : Fin (n - 1) → FreeGroup (Fin 2))
    (hb : ∀ i : Fin (n - 1), b i = (a i)⁻¹) (m : Fin (n - 1) → ℤ)
    (hc : ∀ i : Fin (n - 1), c i = wordB ^ m i)
    (hd : ∀ i : Fin (n - 1), d i = wordA ^ (-m i))
    (ha : ∀ (j : Fin (n - 1)) (_hj : 1 ≤ j.1),
      a j = wordB ^ m j * a ⟨j.1 - 1, by omega⟩ * wordA ^ (-m ⟨j.1 - 1, by omega⟩)) :
    DefinesLocalHom a b c d := by
  have hc_eq := funext hc; have hd_eq := funext hd; subst hc_eq hd_eq
  rw [definesLocalHom_iff_relations]
  refine ⟨fun i ↦ (localSigmaAut_mul_self_eq_one_iff a b i).mpr (hb i),
    fun hij ↦ localGenAut_comm_of_distant false false a b a b (Or.inl hij),
    fun hij ↦ localSigmaAut_braid_of_inv a b hb hij,
    fun i ↦ (localRhoAut_mul_self_eq_one_iff _ _ i).mpr (by simp [zpow_neg]),
    fun hij ↦ localGenAut_comm_of_distant true true _ _ _ _ (Or.inl hij),
    fun hij ↦ localRhoAut_braid_of_zpow m hij,
    fun hij ↦ localGenAut_comm_of_distant false true a b _ _ hij,
    fun {i j} hij ↦ ?_⟩
  have hi_eq : i = ⟨j.1 - 1, by omega⟩ := Fin.ext (by simp; omega)
  exact (mixed_rel_iff_of_zpow a b m hb hij).mpr (hi_eq ▸ ha j (by omega))

/-- Necessary and sufficient condition for $(a, b, c, d)$ to define a group homomorphism
$FVB_n \to \mathrm{Aut}(\mathbb{F}_{2n})$ when $n \ge 3$ (step-recurrence form). -/
theorem definesLocalHom_iff_of_three_le (hn : 3 ≤ n)
    (a b c d : Fin (n - 1) → FreeGroup (Fin 2)) :
    DefinesLocalHom a b c d ↔
      (∀ i : Fin (n - 1), b i = (a i)⁻¹) ∧
      ∃ m : Fin (n - 1) → ℤ,
        (∀ i : Fin (n - 1), c i = wordB ^ m i) ∧
        (∀ i : Fin (n - 1), d i = wordA ^ (-m i)) ∧
        ∀ (j : Fin (n - 1)) (_hj : 1 ≤ j.1),
          a j = wordB ^ m j * a ⟨j.1 - 1, by omega⟩ * wordA ^ (-m ⟨j.1 - 1, by omega⟩) := by
  refine ⟨fun hhom ↦ ?_, fun ⟨hb, m, hc, hd, ha⟩ ↦
    definesLocalHom_of_recurrence a b c d hb m hc hd ha⟩
  obtain ⟨h1, _, _, h4, _, h6, _, h8⟩ := (definesLocalHom_iff_relations a b c d).mp hhom
  have hb : ∀ i, b i = (a i)⁻¹ := fun i ↦ (localSigmaAut_mul_self_eq_one_iff a b i).mp (h1 i)
  have hd_s : ∀ i, d i = (swapWordAut (c i))⁻¹ :=
    fun i ↦ (localRhoAut_mul_self_eq_one_iff c d i).mp (h4 i)
  have hc_ex : ∀ i : Fin (n - 1), ∃ mi : ℤ, c i = wordB ^ mi := fun i ↦ by
    by_cases hi : i.1 + 1 < n - 1
    · exact (localRhoAut_braid_imp_wordB_zpow c d (i := i) (j := ⟨i.1 + 1, hi⟩) rfl (h6 rfl)).2
    · let i' : Fin (n - 1) := ⟨i.1 - 1, by omega⟩
      have hadj : i'.1 + 1 = i.1 := by simp [i']; omega
      exact (localRhoAut_braid_imp_wordB_zpow c d (i := i') (j := i) hadj (h6 hadj)).1
  classical
  let m : Fin (n - 1) → ℤ := fun i ↦ (hc_ex i).choose
  have hc : ∀ i, c i = wordB ^ m i := fun i ↦ (hc_ex i).choose_spec
  have hd : ∀ i, d i = wordA ^ (-m i) := fun i ↦ by
    rw [hd_s i, hc i, map_zpow, swapWordAut_wordB, ← zpow_neg]
  refine ⟨hb, m, hc, hd, fun j hj ↦ ?_⟩
  let i : Fin (n - 1) := ⟨j.1 - 1, by omega⟩
  have hij : i.1 + 1 = j.1 := by simp [i]; omega
  have h8' := h8 hij; rw [funext hc, funext hd] at h8'
  exact (mixed_rel_iff_of_zpow a b m hb hij).mp h8'

/-- Sharp characterization of local homomorphisms $FVB_2 \to \mathrm{Aut}(\mathbb{F}_4)$ on two
strands: `DefinesLocalHom (n := 2) a b c d` holds iff $b_0 = a_0^{-1}$ and
$d_0 = (\mathrm{swapWordAut}(c_0))^{-1}$. -/
theorem definesLocalHom_two_iff (a b c d : Fin 1 → FreeGroup (Fin 2)) :
    DefinesLocalHom (n := 2) a b c d ↔ b 0 = (a 0)⁻¹ ∧ d 0 = (swapWordAut (c 0))⁻¹ := by
  rw [definesLocalHom_iff_relations (n := 2)]
  refine ⟨fun ⟨h1, _, _, h4, _, _, _, _⟩ ↦
      ⟨(localSigmaAut_mul_self_eq_one_iff (n := 2) a b 0).mp (h1 0),
        (localRhoAut_mul_self_eq_one_iff (n := 2) c d 0).mp (h4 0)⟩,
    fun ⟨hb0, hd0⟩ ↦ ⟨fun i ↦ ?_, fun hij ↦ absurd hij (by omega),
      fun hij ↦ absurd hij (by omega), fun i ↦ ?_,
      fun hij ↦ absurd hij (by omega), fun hij ↦ absurd hij (by omega),
      fun hij ↦ absurd hij (by omega), fun hij ↦ absurd hij (by omega)⟩⟩
  · obtain rfl : i = 0 := Fin.ext (by omega)
    exact (localSigmaAut_mul_self_eq_one_iff (n := 2) a b 0).mpr hb0
  · obtain rfl : i = 0 := Fin.ext (by omega)
    exact (localRhoAut_mul_self_eq_one_iff (n := 2) c d 0).mpr hd0

/-- Explicit two-strand counterexample showing that for $n = 2$, a local homomorphism
$FVB_2 \to \mathrm{Aut}(\mathbb{F}_4)$ need not satisfy $c_0 = B^m$. -/
theorem definesLocalHom_two_counterexample :
    DefinesLocalHom (n := 2) (fun _ ↦ 1) (fun _ ↦ 1)
        (fun _ ↦ wordA * wordB) (fun _ ↦ wordA⁻¹ * wordB⁻¹) ∧
      ∀ m : ℤ, wordA * wordB ≠ wordB ^ m := by
  refine ⟨by rw [definesLocalHom_two_iff]; simp [mul_inv_rev], fun m hm ↦ ?_⟩
  let augA : FreeGroup (Fin 2) →* Multiplicative ℤ := FreeGroup.lift ![Multiplicative.ofAdd 1, 1]
  have haug := congrArg augA hm
  simp only [augA, wordA_def, wordB_def, map_mul, map_zpow, FreeGroup.lift_apply_of,
    Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, one_zpow] at haug
  exact absurd (Multiplicative.ofAdd.injective haug) (by decide)

/-- Refutation of the unrestricted $n \ge 2$ necessity claim in Theorem 1(1):
$c_i = y_{i+1}^{m_i}$ does not follow for all $n \ge 2$. -/
theorem not_definesLocalHom_necessity_two_le :
    ¬ ∀ (n : ℕ), 2 ≤ n → ∀ (a b c d : Fin (n - 1) → FreeGroup (Fin 2)),
      DefinesLocalHom a b c d →
        (∀ i : Fin (n - 1), b i = (a i)⁻¹) ∧
        ∃ m : Fin (n - 1) → ℤ,
          (∀ i : Fin (n - 1), c i = wordB ^ m i) ∧
          (∀ i : Fin (n - 1), d i = wordA ^ (-m i)) := by
  intro h
  obtain ⟨hhom, hne⟩ := definesLocalHom_two_counterexample
  obtain ⟨_, m, hc, _⟩ := h 2 (le_refl 2) _ _ _ _ hhom
  exact hne (m 0) (hc 0)

/-- Unconditional non-vacuity witness at $n = 3$ showing that `DefinesLocalHom` holds for a
nontrivial local homomorphism $FVB_3 \to \mathrm{Aut}(\mathbb{F}_6)$. -/
theorem definesLocalHom_three_witness :
    DefinesLocalHom (n := 3) (fun _ ↦ wordB) (fun _ ↦ wordB⁻¹) (fun _ ↦ 1) (fun _ ↦ 1) ∧
      ∀ Θ : FlatVirtualBraidGroup 3 →* AutLR (FreeGroup2n 3),
        (∀ i : Fin 2, Θ (sigma i) = localSigmaAut (fun _ ↦ wordB) (fun _ ↦ wordB⁻¹) i) →
        (∀ i : Fin 2, Θ (rho i) = localRhoAut (fun _ ↦ 1) (fun _ ↦ 1) i) → Θ ≠ 1 := by
  refine ⟨definesLocalHom_of_recurrence _ _ _ _ (fun _ ↦ rfl) (fun _ ↦ 0)
    (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ by simp), fun Θ hσ _ h1 ↦ ?_⟩
  let killY : FreeGroup2n 3 →* FreeGroup (Fin 3) := liftFreeGroup2n FreeGroup.of (fun _ ↦ 1)
  have hact := congrArg (fun f ↦ killY (applyAut (f (sigma 0)) (xGen 0))) h1
  have hs0 : strand (0 : Fin 2) = (0 : Fin 3) := Fin.ext (by simp)
  have hs1 : strandSucc (0 : Fin 2) = (1 : Fin 3) := Fin.ext (by simp)
  rw [hσ 0, ← hs0, applyAut_localSigmaAut_xGen_strand, hs0, hs1, evalWord2_wordB] at hact
  simp only [MonoidHom.one_apply, applyAut_one, map_mul, killY, liftFreeGroup2n_xGen,
    liftFreeGroup2n_yGen, mul_one] at hact
  exact absurd (FreeGroup.of_injective hact) (by decide)

/-- Non-preservation of $\rho_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \rho_{i+1}$. -/
theorem localAut_forbidden_one_ne (a b c d : Fin (n - 1) → FreeGroup (Fin 2))
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    localRhoAut c d i * localSigmaAut a b j * localSigmaAut a b i ≠
      localSigmaAut a b j * localSigmaAut a b i * localRhoAut c d j := by
  intro h
  have hy := congrArg (fun φ ↦ applyAut φ (yGen (strand i))) h
  have h0j : strand i ≠ strand j := by
    rw [strand_eq_strandSucc_of_succ hij]; exact strand_ne_strandSucc i
  simp only [applyAut_mul, applyAut_localRhoAut_yGen, transposition_apply_strand,
    applyAut_localSigmaAut_yGen,
    transposition_apply_of_ne j h0j (strand_ne_strandSucc_of_succ hij)] at hy
  exact strand_ne_strandSucc i (yGen_inj.mp hy).symm

/-- Non-preservation of $\rho_{i+1} \sigma_i \sigma_{i+1} = \sigma_i \sigma_{i+1} \rho_i$
(and `.symm` gives $\sigma_i \sigma_{i+1} \rho_i \neq \rho_{i+1} \sigma_i \sigma_{i+1}$). -/
theorem localAut_forbidden_two_ne (a b c d : Fin (n - 1) → FreeGroup (Fin 2))
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    localRhoAut c d j * localSigmaAut a b i * localSigmaAut a b j ≠
      localSigmaAut a b i * localSigmaAut a b j * localRhoAut c d i := by
  intro h
  have hy := congrArg (fun φ ↦ applyAut φ (yGen (strand i))) h
  have h0j : strand i ≠ strand j := by
    rw [strand_eq_strandSucc_of_succ hij]; exact strand_ne_strandSucc i
  simp only [applyAut_mul, applyAut_localRhoAut_yGen, transposition_apply_strand,
    applyAut_localSigmaAut_yGen,
    transposition_apply_of_ne j h0j (strand_ne_strandSucc_of_succ hij)] at hy
  exact strand_ne_strandSucc i (yGen_inj.mp hy)

/-- Any local homomorphism $\Theta_n$ satisfying `\label{eq12}` fails to preserve the first
forbidden relation $\rho_i \sigma_{i+1} \sigma_i = \sigma_{i+1} \sigma_i \rho_{i+1}$. -/
theorem localHom_forbidden_one_ne {Θ : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n)}
    {a b c d : Fin (n - 1) → FreeGroup (Fin 2)}
    (hσ : ∀ i : Fin (n - 1), Θ (FlatVirtualBraidGroup.sigma i) = localSigmaAut a b i)
    (hρ : ∀ i : Fin (n - 1), Θ (rho i) = localRhoAut c d i)
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    Θ (rho i * FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i) ≠
      Θ (FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i * rho j) := by
  simp only [map_mul, hσ, hρ]; exact localAut_forbidden_one_ne a b c d hij

/-- Any local homomorphism $\Theta_n$ satisfying `\label{eq12}` fails to preserve the second
forbidden relation $\rho_{i+1} \sigma_i \sigma_{i+1} = \sigma_i \sigma_{i+1} \rho_i$. -/
theorem localHom_forbidden_two_ne {Θ : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n)}
    {a b c d : Fin (n - 1) → FreeGroup (Fin 2)}
    (hσ : ∀ i : Fin (n - 1), Θ (FlatVirtualBraidGroup.sigma i) = localSigmaAut a b i)
    (hρ : ∀ i : Fin (n - 1), Θ (rho i) = localRhoAut c d i)
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    Θ (rho j * FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j) ≠
      Θ (FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j * rho i) := by
  simp only [map_mul, hσ, hρ]; exact localAut_forbidden_two_ne a b c d hij
end ClassificationAndForbidden

/-! ### 4. Parameterized Local Representations $\Theta_n^{w,m}$, $\Theta_n^w$, and $\eta_n$ -/

section ParameterizedRepresentations

private def definingWordSeqAux {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ) :
    ∀ (k : ℕ), k < n - 1 → FreeGroup (Fin 2)
  | 0, _ => w
  | k + 1, hk =>
      wordB ^ m ⟨k + 1, hk⟩ * definingWordSeqAux w m k (by omega) * wordA ^ (-m ⟨k, by omega⟩)

private lemma definingWordSeqAux_congr {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    {k₁ k₂ : ℕ} (h₁ : k₁ < n - 1) (h₂ : k₂ < n - 1) (heq : k₁ = k₂) :
    definingWordSeqAux w m k₁ h₁ = definingWordSeqAux w m k₂ h₂ := by subst heq; rfl

/-- Sequence of local words $a_i \in \mathbb{F}_2$ with $a_0 = w$ and
$a_{k+1} = B^{m_{k+1}} a_k A^{-m_k}$. -/
def definingWordSeq {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ) (i : Fin (n - 1)) :
    FreeGroup (Fin 2) := definingWordSeqAux w m i.1 i.2
/-- Initial value `definingWordSeq w m ⟨0, h0⟩ = w`. -/
@[simp, grind =] theorem definingWordSeq_zero {n : ℕ} (w : FreeGroup (Fin 2))
    (m : Fin (n - 1) → ℤ) (h0 : 0 < n - 1) : definingWordSeq w m ⟨0, h0⟩ = w := by
  simp only [definingWordSeq, definingWordSeqAux]
/-- Step recursion for `definingWordSeq` at any index `j` with `1 ≤ j.1`. -/
theorem definingWordSeq_succ {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    (j : Fin (n - 1)) (hj : 1 ≤ j.1) :
    definingWordSeq w m j =
      wordB ^ m j * definingWordSeq w m ⟨j.1 - 1, by omega⟩ * wordA ^ (-m ⟨j.1 - 1, by omega⟩) := by
  rw [definingWordSeq, definingWordSeqAux_congr w m j.2 (by omega)
    (show j.1 = (j.1 - 1) + 1 by omega)]
  simp only [definingWordSeqAux]
  have hj_eq : (⟨j.1 - 1 + 1, by omega⟩ : Fin (n - 1)) = j := Fin.ext (by simp; omega)
  rw [hj_eq, definingWordSeq]
/-- Adjacent-index recursion for `definingWordSeq` when `i.1 + 1 = j.1`. -/
theorem definingWordSeq_step {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    definingWordSeq w m j = wordB ^ m j * definingWordSeq w m i * wordA ^ (-m i) := by
  rw [definingWordSeq_succ w m j (by omega)]
  have hi : (⟨j.1 - 1, by omega⟩ : Fin (n - 1)) = i := Fin.ext (by simp; omega)
  rw [hi]
/-- Exact equivalence between `DefinesLocalHom` and parameterization by `definingWordSeq` when
`3 ≤ n`. -/
theorem definesLocalHom_iff_definingWordSeq_of_three_le {n : ℕ} (hn : 3 ≤ n)
    (a b c d : Fin (n - 1) → FreeGroup (Fin 2)) :
    DefinesLocalHom a b c d ↔
      ∃ (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ),
        (∀ i : Fin (n - 1), a i = definingWordSeq w m i) ∧
        (∀ i : Fin (n - 1), b i = (a i)⁻¹) ∧
        (∀ i : Fin (n - 1), c i = wordB ^ m i) ∧
        (∀ i : Fin (n - 1), d i = wordA ^ (-m i)) := by
  rw [definesLocalHom_iff_of_three_le hn]
  refine ⟨fun ⟨hb, m, hc, hd, ha⟩ ↦ ⟨a ⟨0, by omega⟩, m, fun ⟨k, hk⟩ ↦ ?_, hb, hc, hd⟩,
    fun ⟨w, m, ha, hb, hc, hd⟩ ↦ ⟨hb, m, hc, hd, fun j hj ↦ ?_⟩⟩
  · induction k with
    | zero => simp
    | succ k ih =>
      have hprev : (⟨(⟨k + 1, hk⟩ : Fin (n - 1)).1 - 1, by omega⟩ : Fin (n - 1)) =
          ⟨k, by omega⟩ := Fin.ext (by simp)
      rw [definingWordSeq_succ _ m ⟨k + 1, hk⟩ (by simp), hprev, ← ih (by omega)]
      exact ha ⟨k + 1, hk⟩ (by simp)
  · rw [ha j, ha ⟨j.1 - 1, by omega⟩, definingWordSeq_succ w m j hj]
/-- When `m = 0`, every entry of `definingWordSeq w 0` equals `w`. -/
@[simp, grind =] theorem definingWordSeq_zero_exp {n : ℕ} (w : FreeGroup (Fin 2))
    (i : Fin (n - 1)) : definingWordSeq (n := n) w 0 i = w := by
  rcases i with ⟨k, hk⟩; induction k with
  | zero => exact definingWordSeq_zero w 0 hk
  | succ k ih => rw [definingWordSeq_succ w 0 ⟨k + 1, hk⟩ (by simp)]; simpa using ih (by omega)
/-- Closed-form decreasing/increasing product formula for `definingWordSeq w m i`. -/
theorem definingWordSeq_eq_prod {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    (i : Fin (n - 1)) :
    definingWordSeq w m i =
      ((List.finRange i.1).reverse.map fun t ↦ wordB ^ m ⟨t.1 + 1, by omega⟩).prod * w *
        ((List.finRange i.1).map fun t ↦ wordA ^ (-m ⟨t.1, by omega⟩)).prod := by
  rcases i with ⟨k, hk⟩; induction k with
  | zero => simp
  | succ k ih =>
    rw [definingWordSeq_step w m (i := ⟨k, by omega⟩) (j := ⟨k + 1, hk⟩) rfl, ih (by omega)]
    simp only [List.finRange_succ_last, List.reverse_append, List.reverse_singleton,
      List.singleton_append, List.map_cons, List.prod_cons, ← List.map_reverse, List.map_map,
      List.map_append, List.prod_append, List.map_nil, List.prod_nil, mul_one, Function.comp_def,
      Fin.val_castSucc, Fin.val_last]; group

private lemma inv_prod_map_zpow {G α : Type*} [Group G] (u : G) (f : α → ℤ) (l : List α) :
    ((l.map fun t ↦ u ^ f t).prod)⁻¹ = (l.reverse.map fun t ↦ u ^ (-f t)).prod := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.map_cons, List.prod_cons, mul_inv_rev, ih, List.reverse_cons, List.map_append,
      List.prod_append, List.map_singleton, List.prod_singleton, zpow_neg]

/-- Closed-form decreasing/increasing product formula for `(definingWordSeq w m i)⁻¹`. -/
theorem definingWordSeq_inv_eq_prod {n : ℕ} (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)
    (i : Fin (n - 1)) :
    (definingWordSeq w m i)⁻¹ =
      ((List.finRange i.1).reverse.map fun t ↦ wordA ^ m ⟨t.1, by omega⟩).prod * w⁻¹ *
        ((List.finRange i.1).map fun t ↦ wordB ^ (-m ⟨t.1 + 1, by omega⟩)).prod := by
  rw [definingWordSeq_eq_prod, mul_inv_rev, mul_inv_rev, inv_prod_map_zpow, inv_prod_map_zpow,
    List.reverse_reverse, mul_assoc]; simp only [neg_neg]

section ThetaDefs
variable (n : ℕ) (w : FreeGroup (Fin 2)) (m : Fin (n - 1) → ℤ)

/-- Parameterized local representation
$\Theta_n^{w,m} : FVB_n \to \mathrm{Aut}(\mathbb{F}_{2n})$. -/
def thetaWM : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n) :=
  let a := definingWordSeq w m
  let b := fun i : Fin (n - 1) ↦ (a i)⁻¹
  let c := fun i : Fin (n - 1) ↦ wordB ^ m i
  let d := fun i : Fin (n - 1) ↦ wordA ^ (-m i)
  lift (localSigmaAut a b) (localRhoAut c d)
    (fun i ↦ (localSigmaAut_mul_self_eq_one_iff a b i).mpr rfl)
    (fun hij ↦ localGenAut_comm_of_distant false false a b a b (Or.inl hij))
    (fun hij ↦ localSigmaAut_braid_of_inv a b (fun _ ↦ rfl) hij)
    (fun i ↦ (localRhoAut_mul_self_eq_one_iff c d i).mpr (by simp [c, d, zpow_neg]))
    (fun hij ↦ localGenAut_comm_of_distant true true c d c d (Or.inl hij))
    (fun hij ↦ localRhoAut_braid_of_zpow m hij)
    (fun hij ↦ localGenAut_comm_of_distant false true a b c d hij)
    (fun hij ↦ (mixed_rel_iff_of_zpow a b m (fun _ ↦ rfl) hij).mpr (definingWordSeq_step w m hij))
/-- `thetaWM n w m` maps `sigma i` to `localSigmaAut (definingWordSeq w m) ... i`. -/
theorem thetaWM_sigma (i : Fin (n - 1)) : thetaWM n w m (sigma i) =
    localSigmaAut (definingWordSeq w m) (fun k ↦ (definingWordSeq w m k)⁻¹) i :=
  lift_sigma _ _ _ _ _ _ _ _ _ _ i
/-- `thetaWM n w m` maps `rho i` to `localRhoAut (B^m) (A^{-m}) i`. -/
theorem thetaWM_rho (i : Fin (n - 1)) : thetaWM n w m (rho i) =
    localRhoAut (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) i :=
  lift_rho _ _ _ _ _ _ _ _ _ _ i
/-- `(definingWordSeq w m, (definingWordSeq w m)⁻¹, B^m, A^{-m})` satisfies `DefinesLocalHom`. -/
theorem definesLocalHom_definingWordSeq :
    DefinesLocalHom (definingWordSeq w m) (fun k ↦ (definingWordSeq w m k)⁻¹)
      (fun k ↦ wordB ^ m k) (fun k ↦ wordA ^ (-m k)) :=
  ⟨thetaWM n w m, thetaWM_sigma n w m, thetaWM_rho n w m⟩
/-- Action of `thetaWM n w m (sigma i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_thetaWM_sigma_xGen_strand (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (sigma i)) (xGen (strand i)) =
      xGen (strandSucc i) *
        evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (definingWordSeq w m i) := by
  rw [thetaWM_sigma, applyAut_localSigmaAut_xGen_strand]
/-- Action of `thetaWM n w m (sigma i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_thetaWM_sigma_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (sigma i)) (xGen (strandSucc i)) =
      xGen (strand i) *
        (evalWord2 (yGen (strand i)) (yGen (strandSucc i)) (definingWordSeq w m i))⁻¹ := by
  rw [thetaWM_sigma, applyAut_localSigmaAut_xGen_strandSucc, evalWord2_inv]
/-- `thetaWM n w m (sigma i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_thetaWM_sigma_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (thetaWM n w m (sigma i)) (xGen k) = xGen k := by
  rw [thetaWM_sigma, applyAut_localSigmaAut_xGen_of_ne _ _ i hk1 hk2]
/-- `thetaWM n w m (sigma i)` fixes every `yGen k`. -/
@[simp, grind =] theorem applyAut_thetaWM_sigma_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (thetaWM n w m (sigma i)) (yGen k) = yGen k := by
  rw [thetaWM_sigma, applyAut_localSigmaAut_yGen]

private lemma evalWord2_prod_map {G α : Type*} [Group G] (u v : G) (g : α → FreeGroup (Fin 2))
    (l : List α) : evalWord2 u v (l.map g).prod = (l.map fun t ↦ evalWord2 u v (g t)).prod := by
  induction l with
  | nil => simp
  | cons x tl ih =>
    rw [List.map_cons, List.prod_cons, evalWord2_mul, ih, List.map_cons, List.prod_cons]

/-- Explicit rising/falling product formula for `thetaWM n w m (sigma i)` on `xGen (strand i)`. -/
theorem applyAut_thetaWM_sigma_xGen_strand_prod (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (sigma i)) (xGen (strand i)) =
      xGen (strandSucc i) *
        (((List.finRange i.1).reverse.map fun t : Fin i.1 ↦
            yGen (strandSucc i) ^ m ⟨t.1 + 1, by omega⟩).prod *
          evalWord2 (yGen (strand i)) (yGen (strandSucc i)) w *
          ((List.finRange i.1).map fun t : Fin i.1 ↦
            yGen (strand i) ^ (-m ⟨t.1, by omega⟩)).prod) := by
  rw [applyAut_thetaWM_sigma_xGen_strand, definingWordSeq_eq_prod, evalWord2_mul, evalWord2_mul,
    evalWord2_prod_map, evalWord2_prod_map]
  simp only [evalWord2_zpow, evalWord2_wordA, evalWord2_wordB]
/-- Explicit product formula for `thetaWM n w m (sigma i)` on `xGen (strandSucc i)`. -/
theorem applyAut_thetaWM_sigma_xGen_strandSucc_prod (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (sigma i)) (xGen (strandSucc i)) =
      xGen (strand i) *
        (((List.finRange i.1).reverse.map fun t : Fin i.1 ↦
            yGen (strand i) ^ m ⟨t.1, by omega⟩).prod *
          (evalWord2 (yGen (strand i)) (yGen (strandSucc i)) w)⁻¹ *
          ((List.finRange i.1).map fun t : Fin i.1 ↦
            yGen (strandSucc i) ^ (-m ⟨t.1 + 1, by omega⟩)).prod) := by
  rw [applyAut_thetaWM_sigma_xGen_strandSucc, ← evalWord2_inv, definingWordSeq_inv_eq_prod,
    evalWord2_mul, evalWord2_mul, evalWord2_inv, evalWord2_prod_map, evalWord2_prod_map]
  simp only [evalWord2_zpow, evalWord2_wordA, evalWord2_wordB]
/-- Action of `thetaWM n w m (rho i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_thetaWM_rho_xGen_strand (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (rho i)) (xGen (strand i)) =
      xGen (strandSucc i) * yGen (strandSucc i) ^ m i := by
  rw [thetaWM_rho, applyAut_localRhoAut_xGen_strand, evalWord2_zpow, evalWord2_wordB]
/-- Action of `thetaWM n w m (rho i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_thetaWM_rho_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (thetaWM n w m (rho i)) (xGen (strandSucc i)) =
      xGen (strand i) * yGen (strand i) ^ (-m i) := by
  rw [thetaWM_rho, applyAut_localRhoAut_xGen_strandSucc, evalWord2_zpow, evalWord2_wordA]
/-- `thetaWM n w m (rho i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_thetaWM_rho_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (thetaWM n w m (rho i)) (xGen k) = xGen k := by
  rw [thetaWM_rho, applyAut_localRhoAut_xGen_of_ne _ _ i hk1 hk2]
/-- `thetaWM n w m (rho i)` permutes `yGen k` via `transposition i`. -/
@[simp, grind =] theorem applyAut_thetaWM_rho_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (thetaWM n w m (rho i)) (yGen k) = yGen (transposition i k) := by
  rw [thetaWM_rho, applyAut_localRhoAut_yGen]

/-- Specialized local representation $\Theta_n^w = \Theta_n^{w, 0} : FVB_n \to
\mathrm{Aut}(\mathbb{F}_{2n})$. -/
def thetaW : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n) := thetaWM n w 0
/-- Definitional formula for `thetaW n w`. -/
lemma thetaW_def : thetaW n w = thetaWM n w 0 := (rfl)
/-- Action of `thetaW n w (sigma i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_thetaW_sigma_xGen_strand (i : Fin (n - 1)) :
    applyAut (thetaW n w (sigma i)) (xGen (strand i)) =
      xGen (strandSucc i) * evalWord2 (yGen (strand i)) (yGen (strandSucc i)) w := by
  simp [thetaW_def]
/-- Action of `thetaW n w (sigma i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_thetaW_sigma_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (thetaW n w (sigma i)) (xGen (strandSucc i)) =
      xGen (strand i) * (evalWord2 (yGen (strand i)) (yGen (strandSucc i)) w)⁻¹ := by
  simp [thetaW_def]
/-- `thetaW n w (sigma i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_thetaW_sigma_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (thetaW n w (sigma i)) (xGen k) = xGen k := by simp [thetaW_def, hk1, hk2]
/-- `thetaW n w (sigma i)` fixes every `yGen k`. -/
@[simp, grind =] theorem applyAut_thetaW_sigma_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (thetaW n w (sigma i)) (yGen k) = yGen k := by simp [thetaW_def]
/-- Action of `thetaW n w (rho i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_thetaW_rho_xGen_strand (i : Fin (n - 1)) :
    applyAut (thetaW n w (rho i)) (xGen (strand i)) = xGen (strandSucc i) := by simp [thetaW_def]
/-- Action of `thetaW n w (rho i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_thetaW_rho_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (thetaW n w (rho i)) (xGen (strandSucc i)) = xGen (strand i) := by simp [thetaW_def]
/-- `thetaW n w (rho i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_thetaW_rho_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (thetaW n w (rho i)) (xGen k) = xGen k := by simp [thetaW_def, hk1, hk2]
/-- `thetaW n w (rho i)` permutes `yGen k` via `transposition i`. -/
@[simp, grind =] theorem applyAut_thetaW_rho_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (thetaW n w (rho i)) (yGen k) = yGen (transposition i k) := by simp [thetaW_def]

/-- Canonical representation $\eta_n = \Theta_n^B : FVB_n \to \mathrm{Aut}(\mathbb{F}_{2n})$. -/
def etaHom : FlatVirtualBraidGroup n →* AutLR (FreeGroup2n n) := thetaW n wordB
/-- Definitional formula for `etaHom n`. -/
lemma etaHom_def : etaHom n = thetaW n wordB := (rfl)
/-- Action of `etaHom n (sigma i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_etaHom_sigma_xGen_strand (i : Fin (n - 1)) :
    applyAut (etaHom n (sigma i)) (xGen (strand i)) =
      xGen (strandSucc i) * yGen (strandSucc i) := by simp [etaHom_def]
/-- Action of `etaHom n (sigma i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_etaHom_sigma_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (etaHom n (sigma i)) (xGen (strandSucc i)) =
      xGen (strand i) * (yGen (strandSucc i))⁻¹ := by simp [etaHom_def]
/-- `etaHom n (sigma i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_etaHom_sigma_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (etaHom n (sigma i)) (xGen k) = xGen k := by simp [etaHom_def, hk1, hk2]
/-- `etaHom n (sigma i)` fixes every `yGen k`. -/
@[simp, grind =] theorem applyAut_etaHom_sigma_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (etaHom n (sigma i)) (yGen k) = yGen k := by simp [etaHom_def]
/-- Action of `etaHom n (rho i)` on `xGen (strand i)`. -/
@[simp, grind =] theorem applyAut_etaHom_rho_xGen_strand (i : Fin (n - 1)) :
    applyAut (etaHom n (rho i)) (xGen (strand i)) = xGen (strandSucc i) := by simp [etaHom_def]
/-- Action of `etaHom n (rho i)` on `xGen (strandSucc i)`. -/
@[simp, grind =] theorem applyAut_etaHom_rho_xGen_strandSucc (i : Fin (n - 1)) :
    applyAut (etaHom n (rho i)) (xGen (strandSucc i)) = xGen (strand i) := by simp [etaHom_def]
/-- `etaHom n (rho i)` fixes `xGen k` for `k ≠ strand i` and `k ≠ strandSucc i`. -/
@[simp, grind =] theorem applyAut_etaHom_rho_xGen_of_ne (i : Fin (n - 1)) {k : Fin n}
    (hk1 : k ≠ strand i) (hk2 : k ≠ strandSucc i) :
    applyAut (etaHom n (rho i)) (xGen k) = xGen k := by simp [etaHom_def, hk1, hk2]
/-- `etaHom n (rho i)` permutes `yGen k` via `transposition i`. -/
@[simp, grind =] theorem applyAut_etaHom_rho_yGen (i : Fin (n - 1)) (k : Fin n) :
    applyAut (etaHom n (rho i)) (yGen k) = yGen (transposition i k) := by simp [etaHom_def]

/-- `thetaWM n w m` separates $\rho_i \sigma_{i+1} \sigma_i$ and
$\sigma_{i+1} \sigma_i \rho_{i+1}$. -/
theorem thetaWM_forbidden_one_ne {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    thetaWM n w m (rho i * FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i) ≠
      thetaWM n w m (FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i * rho j) := by
  simp only [map_mul, thetaWM_sigma, thetaWM_rho]; exact localAut_forbidden_one_ne _ _ _ _ hij
/-- `thetaWM n w m` separates $\rho_{i+1} \sigma_i \sigma_{i+1}$ and
$\sigma_i \sigma_{i+1} \rho_i$. -/
theorem thetaWM_forbidden_two_ne {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    thetaWM n w m (rho j * FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j) ≠
      thetaWM n w m (FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j * rho i) := by
  simp only [map_mul, thetaWM_sigma, thetaWM_rho]; exact localAut_forbidden_two_ne _ _ _ _ hij
end ThetaDefs

/-- In `FlatVirtualBraidGroup n`, $\rho_i \sigma_{i+1} \sigma_i \neq
\sigma_{i+1} \sigma_i \rho_{i+1}$ for `i.1 + 1 = j.1`. -/
theorem forbidden_rel_one_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    rho i * FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i ≠
      FlatVirtualBraidGroup.sigma j * FlatVirtualBraidGroup.sigma i * rho j :=
  fun h ↦ thetaWM_forbidden_one_ne n 1 0 hij (congrArg (thetaWM n 1 0) h)
/-- In `FlatVirtualBraidGroup n`, $\rho_{i+1} \sigma_i \sigma_{i+1} \neq
\sigma_i \sigma_{i+1} \rho_i$ for `i.1 + 1 = j.1`. -/
theorem forbidden_rel_two_ne {n : ℕ} {i j : Fin (n - 1)} (hij : i.1 + 1 = j.1) :
    rho j * FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j ≠
      FlatVirtualBraidGroup.sigma i * FlatVirtualBraidGroup.sigma j * rho i :=
  fun h ↦ thetaWM_forbidden_two_ne n 1 0 hij (congrArg (thetaWM n 1 0) h)

end ParameterizedRepresentations

end Papers.arxiv_2306_11239
