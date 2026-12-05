module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Włodzimierz Fechner, Eszter Gselmann,
   Aleksandra Świątczak, "Operator relations characterizing higher-order differential
   operators", arXiv:2309.03572, https://arxiv.org/abs/2309.03572. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_03572.MultiIndexMoment

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Higher-Order Partial Differential Operators as Generalized Moment Sequences

This module formalizes the multi-index partial differential operators $D^\alpha$ on
$\mathscr{C}^N(\Omega)$, the general Leibniz rule (`\eqref{Eq_diff}`), and Remark 3 of
Fechner, Gselmann, and Świątczak (`arXiv:2309.03572`), working under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_03572.coordPartial`, `iterCoordPartial`, `multiIndexPartial`:
  coordinate partial derivatives $\partial/\partial x_i$, iterated univariate partials
  $\partial^{\alpha_i}/\partial x_i^{\alpha_i}$, and multi-index partial differential operators
  $D^\alpha$ on `EuclideanSpace ℝ (Fin r)`.
* `Papers.arxiv_2309_03572.multiIndexPartial_mul`: general multi-index Leibniz rule
  $D^\alpha(g_1 \cdot g_2) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
  D^\beta(g_1) \cdot D^{\alpha - \beta}(g_2)$ on an open set.
* `Papers.arxiv_2309_03572.partialDerivOp`: the operator
  $D^\alpha : C^N(\Omega) \to C(\Omega)$ for $|\alpha| \le N$.
* `Papers.arxiv_2309_03572.partialDerivOp_zero`, `partialDerivOp_mul`: identity property
  $D^0 = \mathrm{id}$ and the Leibniz rule on $C^N(\Omega)$.
* `Papers.arxiv_2309_03572.partialDerivOp_isGeneralizedMomentSeqOfOrder`: verification that
  $(D^\alpha)_{|\alpha| \le N}$ forms a generalized moment sequence of rank `r` and order `N`.

## Source correspondence

* Section 1 (`main.tex`, lines 107–131): definition of $D^\alpha$
  with $D^0 = \mathrm{id}$ and general Leibniz rule `\eqref{Eq_diff}` (line 119).
* Section 1, Remark 3 (`main.tex`, line 184): `(D^α)_{|α| ≤ N}`
  as a generalized moment sequence of rank `r` and order `N` from `C^N(Ω)` to `C(Ω)`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_03572

open scoped Manifold ContDiff Topology

section CoordinatePartials

variable {r : ℕ}

/-- First-order partial derivative $\partial g / \partial x_i$ in direction
`EuclideanSpace.single i 1` on `EuclideanSpace ℝ (Fin r)`. -/
noncomputable def coordPartial (i : Fin r) (g : EuclideanSpace ℝ (Fin r) → ℝ)
    (x : EuclideanSpace ℝ (Fin r)) : ℝ :=
  fderiv ℝ g x (EuclideanSpace.single i 1)

theorem coordPartial_def (i : Fin r) (g : EuclideanSpace ℝ (Fin r) → ℝ)
    (x : EuclideanSpace ℝ (Fin r)) :
    coordPartial i g x = fderiv ℝ g x (EuclideanSpace.single i 1) :=
  rfl

/-- Iterated $k$-th partial derivative $\partial^k g / \partial x_i^k$ along coordinate `i`. -/
noncomputable def iterCoordPartial (i : Fin r) :
    ℕ → (EuclideanSpace ℝ (Fin r) → ℝ) → (EuclideanSpace ℝ (Fin r) → ℝ)
  | 0, g => g
  | k + 1, g => coordPartial i (iterCoordPartial i k g)

@[simp]
theorem iterCoordPartial_zero (i : Fin r) (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    iterCoordPartial i 0 g = g :=
  rfl

@[simp]
theorem iterCoordPartial_succ (i : Fin r) (k : ℕ) (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    iterCoordPartial i (k + 1) g = coordPartial i (iterCoordPartial i k g) :=
  rfl

/-- Multi-index partial differential operator along a list of coordinates `l : List (Fin r)`. -/
noncomputable def listCoordPartial (l : List (Fin r)) (α : Fin r → ℕ)
    (g : EuclideanSpace ℝ (Fin r) → ℝ) : EuclideanSpace ℝ (Fin r) → ℝ :=
  l.foldr (fun i acc ↦ iterCoordPartial i (α i) ∘ acc) id g

/-- Multi-index partial differential operator
$D^\alpha = \frac{\partial^{|\alpha|}}{\partial x_1^{\alpha_1} \cdots \partial x_r^{\alpha_r}}$
defined by composing the coordinate partial derivatives over `List.finRange r`. -/
noncomputable def multiIndexPartial (α : Fin r → ℕ) (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    EuclideanSpace ℝ (Fin r) → ℝ :=
  listCoordPartial (List.finRange r) α g

@[simp]
theorem multiIndexPartial_zero (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    multiIndexPartial (0 : Fin r → ℕ) g = g := by
  unfold multiIndexPartial listCoordPartial
  induction List.finRange r with
  | nil => rfl
  | cons i l ih =>
    simp only [List.foldr_cons, Pi.zero_apply, iterCoordPartial_zero, Function.comp_apply]
    exact ih

theorem contDiffOn_coordPartial {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {m : ℕ} {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiffOn ℝ ((m + 1 : ℕ) : WithTop ℕ∞) g U)
    (i : Fin r) :
    ContDiffOn ℝ m (coordPartial i g) U := by
  intro x hx
  have hx' : ContDiffAt ℝ ((m : ℕ) + 1) g x := by
    simpa [Nat.cast_add, Nat.cast_one] using hg.contDiffAt (hU.mem_nhds hx)
  exact (hx'.fderiv_right_succ.clm_apply contDiffAt_const).contDiffWithinAt

theorem contDiffOn_iterCoordPartial {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {m k : ℕ} (hk : k ≤ m) {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiffOn ℝ m g U)
    (i : Fin r) :
    ContDiffOn ℝ ((m - k : ℕ) : WithTop ℕ∞) (iterCoordPartial i k g) U := by
  induction k generalizing m with
  | zero => simpa using hg
  | succ k ih =>
    obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le hk
    have hk' : k ≤ (m' + 1) + k := Nat.le_add_left k (m' + 1)
    have hprev : ContDiffOn ℝ (((m' + 1) + k - k : ℕ) : WithTop ℕ∞) (iterCoordPartial i k g) U :=
      ih hk' (hg.of_le (by exact_mod_cast (by omega : (m' + 1) + k ≤ k + 1 + m')))
    rw [Nat.add_sub_cancel] at hprev
    have heq : k + 1 + m' - (k + 1) = m' := by omega
    rw [heq, iterCoordPartial_succ]
    exact contDiffOn_coordPartial hU hprev i

theorem coordPartial_eq_of_eventuallyEq {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    {x : EuclideanSpace ℝ (Fin r)} (h : g₁ =ᶠ[𝓝 x] g₂) (i : Fin r) :
    coordPartial i g₁ x = coordPartial i g₂ x := by
  simp only [coordPartial_def, h.fderiv_eq]

theorem coordPartial_eqOn_of_eqOn {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ} (h : Set.EqOn g₁ g₂ U) (i : Fin r) :
    Set.EqOn (coordPartial i g₁) (coordPartial i g₂) U := fun _ hx ↦
  coordPartial_eq_of_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) i

theorem iterCoordPartial_eventuallyEq {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    {x : EuclideanSpace ℝ (Fin r)} (h : g₁ =ᶠ[𝓝 x] g₂) (i : Fin r) (k : ℕ) :
    iterCoordPartial i k g₁ =ᶠ[𝓝 x] iterCoordPartial i k g₂ := by
  induction k with
  | zero => exact h
  | succ k ih =>
    exact ih.eventuallyEq_nhds.mono fun y hy ↦ coordPartial_eq_of_eventuallyEq hy i

theorem iterCoordPartial_eqOn_of_eqOn {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ} (h : Set.EqOn g₁ g₂ U) (i : Fin r) (k : ℕ) :
    Set.EqOn (iterCoordPartial i k g₁) (iterCoordPartial i k g₂) U := fun _ hx ↦
  (iterCoordPartial_eventuallyEq (Filter.eventuallyEq_of_mem (hU.mem_nhds hx) h) i k).self_of_nhds

theorem multiIndexPartial_eqOn_of_eqOn {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ} (h : Set.EqOn g₁ g₂ U) (α : Fin r → ℕ) :
    Set.EqOn (multiIndexPartial α g₁) (multiIndexPartial α g₂) U := by
  unfold multiIndexPartial listCoordPartial
  induction List.finRange r with
  | nil => exact h
  | cons i l ih =>
    intro x hx
    exact iterCoordPartial_eqOn_of_eqOn hU ih i (α i) hx

theorem coordPartial_add {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    {x : EuclideanSpace ℝ (Fin r)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (i : Fin r) :
    coordPartial i (g₁ + g₂) x = coordPartial i g₁ x + coordPartial i g₂ x := by
  simp only [coordPartial_def, fderiv_add hg₁ hg₂]
  rfl

theorem coordPartial_nsmul {g : EuclideanSpace ℝ (Fin r) → ℝ}
    {x : EuclideanSpace ℝ (Fin r)} (hg : DifferentiableAt ℝ g x) (c : ℕ) (i : Fin r) :
    coordPartial i (c • g) x = c • coordPartial i g x := by
  have hfn : (c • g : EuclideanSpace ℝ (Fin r) → ℝ) = (c : ℝ) • g := by
    ext y; simp
  rw [coordPartial_def, hfn, fderiv_const_smul hg]
  simp [coordPartial_def, nsmul_eq_mul]

theorem coordPartial_mul {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    {x : EuclideanSpace ℝ (Fin r)} (hg₁ : DifferentiableAt ℝ g₁ x)
    (hg₂ : DifferentiableAt ℝ g₂ x) (i : Fin r) :
    coordPartial i (g₁ * g₂) x = coordPartial i g₁ x * g₂ x + g₁ x * coordPartial i g₂ x := by
  simp only [coordPartial_def, fderiv_mul hg₁ hg₂]
  change g₁ x • (fderiv ℝ g₂ x) (EuclideanSpace.single i 1) +
      g₂ x • (fderiv ℝ g₁ x) (EuclideanSpace.single i 1) =
    (fderiv ℝ g₁ x) (EuclideanSpace.single i 1) * g₂ x +
      g₁ x * (fderiv ℝ g₂ x) (EuclideanSpace.single i 1)
  simp only [smul_eq_mul]
  ring

theorem iterCoordPartial_add {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {m k : ℕ} (hk : k ≤ m) {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    (hg₁ : ContDiffOn ℝ m g₁ U) (hg₂ : ContDiffOn ℝ m g₂ U) (i : Fin r) :
    Set.EqOn (iterCoordPartial i k (g₁ + g₂))
      (iterCoordPartial i k g₁ + iterCoordPartial i k g₂) U := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have h1 : ContDiffOn ℝ ((m - k : ℕ) : WithTop ℕ∞) (iterCoordPartial i k g₁) U :=
      contDiffOn_iterCoordPartial hU hk' hg₁ i
    have h2 : ContDiffOn ℝ ((m - k : ℕ) : WithTop ℕ∞) (iterCoordPartial i k g₂) U :=
      contDiffOn_iterCoordPartial hU hk' hg₂ i
    have hmk : ((m - k : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m - k ≠ 0)
    intro x hx
    have heq := coordPartial_eqOn_of_eqOn hU (ih hk') i hx
    simp only [iterCoordPartial_succ] at heq ⊢
    rw [heq, coordPartial_add
      ((h1 x hx).differentiableWithinAt hmk |>.differentiableAt (hU.mem_nhds hx))
      ((h2 x hx).differentiableWithinAt hmk |>.differentiableAt (hU.mem_nhds hx)) i]
    rfl

theorem iterCoordPartial_nsmul {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {m k : ℕ} (hk : k ≤ m) {g : EuclideanSpace ℝ (Fin r) → ℝ}
    (hg : ContDiffOn ℝ m g U) (c : ℕ) (i : Fin r) :
    Set.EqOn (iterCoordPartial i k (c • g)) (c • iterCoordPartial i k g) U := by
  induction k with
  | zero => intro x _; rfl
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have h1 : ContDiffOn ℝ ((m - k : ℕ) : WithTop ℕ∞) (iterCoordPartial i k g) U :=
      contDiffOn_iterCoordPartial hU hk' hg i
    have hmk : ((m - k : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m - k ≠ 0)
    intro x hx
    have heq := coordPartial_eqOn_of_eqOn hU (ih hk') i hx
    simp only [iterCoordPartial_succ] at heq ⊢
    rw [heq, coordPartial_nsmul
      ((h1 x hx).differentiableWithinAt hmk |>.differentiableAt (hU.mem_nhds hx)) c i]
    rfl

theorem iterCoordPartial_sum {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {ι : Type*} (s : Finset ι) {m k : ℕ} (hk : k ≤ m)
    {f : ι → EuclideanSpace ℝ (Fin r) → ℝ}
    (hf : ∀ j ∈ s, ContDiffOn ℝ m (f j) U) (i : Fin r) :
    Set.EqOn (iterCoordPartial i k (∑ j ∈ s, f j))
      (∑ j ∈ s, iterCoordPartial i k (f j)) U := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    have hzero : ∀ d : ℕ, Set.EqOn (iterCoordPartial i d 0) (0 : EuclideanSpace ℝ (Fin r) → ℝ)
        Set.univ := by
      intro d
      induction d with
      | zero => intro x _; rfl
      | succ d ihd =>
        intro x _
        have heq := coordPartial_eqOn_of_eqOn isOpen_univ ihd i (by trivial : x ∈ Set.univ)
        simp only [iterCoordPartial_succ] at heq ⊢
        rw [heq]
        simp [coordPartial_def]
    intro x _
    simp only [Finset.sum_empty]
    exact hzero k (by trivial : x ∈ Set.univ)
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    have ha_cd : ContDiffOn ℝ m (f a) U := hf a (Finset.mem_insert_self a s)
    have hs_cd : ContDiffOn ℝ m (∑ j ∈ s, f j) U := by
      have hsum : ContDiffOn ℝ m (fun y ↦ ∑ j ∈ s, f j y) U :=
        ContDiffOn.sum fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
      have heq : (∑ j ∈ s, f j) = fun y ↦ ∑ j ∈ s, f j y := by
        ext y; simp
      rwa [heq]
    intro x hx
    rw [iterCoordPartial_add hU hk ha_cd hs_cd i hx]
    simp only [Pi.add_apply]
    rw [ih (fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)) hx]

theorem coordPartial_sum {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {ι : Type*} (s : Finset ι) {m : ℕ} (hm : 1 ≤ m)
    {f : ι → EuclideanSpace ℝ (Fin r) → ℝ}
    (hf : ∀ j ∈ s, ContDiffOn ℝ m (f j) U) (i : Fin r) :
    Set.EqOn (coordPartial i (∑ j ∈ s, f j)) (∑ j ∈ s, coordPartial i (f j)) U :=
  iterCoordPartial_sum hU s hm hf i

/-- Univariate iterated Leibniz rule along coordinate `i`:
$\partial_i^k(g_1 \cdot g_2)(x) =
\sum_{j=0}^k \binom{k}{j} \partial_i^j g_1(x) \cdot \partial_i^{k-j} g_2(x)$. -/
theorem iterCoordPartial_mul {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {m k : ℕ} (hk : k ≤ m) {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    (hg₁ : ContDiffOn ℝ m g₁ U) (hg₂ : ContDiffOn ℝ m g₂ U) (i : Fin r)
    (x : EuclideanSpace ℝ (Fin r)) (hx : x ∈ U) :
    iterCoordPartial i k (g₁ * g₂) x =
      ∑ j ∈ Finset.range (k + 1),
        Nat.choose k j • (iterCoordPartial i j g₁ x * iterCoordPartial i (k - j) g₂ x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := Nat.le_of_succ_le hk
    have hsum_eq : Set.EqOn (iterCoordPartial i k (g₁ * g₂))
        (∑ j ∈ Finset.range (k + 1),
          Nat.choose k j • (iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂)) U := by
      intro y hy
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
      exact ih hk' y hy
    have heq := coordPartial_eqOn_of_eqOn hU hsum_eq i hx
    simp only [iterCoordPartial_succ] at heq ⊢
    rw [heq]
    have hterm_cd : ∀ j ∈ Finset.range (k + 1),
        ContDiffOn ℝ (1 : ℕ)
          (Nat.choose k j • (iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂)) U := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : ContDiffOn ℝ ((m - j : ℕ) : WithTop ℕ∞) (iterCoordPartial i j g₁) U :=
        contDiffOn_iterCoordPartial hU (le_trans hjk hk') hg₁ i
      have h2 : ContDiffOn ℝ ((m - (k - j) : ℕ) : WithTop ℕ∞) (iterCoordPartial i (k - j) g₂) U :=
        contDiffOn_iterCoordPartial hU (le_trans (Nat.sub_le k j) hk') hg₂ i
      have h1' : ContDiffOn ℝ (1 : ℕ) (iterCoordPartial i j g₁) U :=
        h1.of_le (by exact_mod_cast (by omega : 1 ≤ m - j))
      have h2' : ContDiffOn ℝ (1 : ℕ) (iterCoordPartial i (k - j) g₂) U :=
        h2.of_le (by exact_mod_cast (by omega : 1 ≤ m - (k - j)))
      have hprod :
          ContDiffOn ℝ (1 : ℕ) (iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂) U :=
        h1'.mul h2'
      have hfn : (Nat.choose k j • (iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂)) =
          fun y ↦ (Nat.choose k j : ℝ) •
            ((iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂) y) := by
        ext y; simp
      rw [hfn]
      exact hprod.const_smul (Nat.choose k j : ℝ)
    rw [coordPartial_sum hU (Finset.range (k + 1)) le_rfl hterm_cd i hx]
    simp only [Finset.sum_apply]
    have hterm_eval : ∀ j ∈ Finset.range (k + 1),
        coordPartial i
          (Nat.choose k j • (iterCoordPartial i j g₁ * iterCoordPartial i (k - j) g₂)) x =
          Nat.choose k j •
            (coordPartial i (iterCoordPartial i j g₁) x * iterCoordPartial i (k - j) g₂ x +
              iterCoordPartial i j g₁ x * coordPartial i (iterCoordPartial i (k - j) g₂) x) := by
      intro j hj
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have h1 : ContDiffOn ℝ ((m - j : ℕ) : WithTop ℕ∞) (iterCoordPartial i j g₁) U :=
        contDiffOn_iterCoordPartial hU (le_trans hjk hk') hg₁ i
      have h2 : ContDiffOn ℝ ((m - (k - j) : ℕ) : WithTop ℕ∞) (iterCoordPartial i (k - j) g₂) U :=
        contDiffOn_iterCoordPartial hU (le_trans (Nat.sub_le k j) hk') hg₂ i
      have hm1 : ((m - j : ℕ) : WithTop ℕ∞) ≠ 0 := by exact_mod_cast (by omega : m - j ≠ 0)
      have hm2 : ((m - (k - j) : ℕ) : WithTop ℕ∞) ≠ 0 := by
        exact_mod_cast (by omega : m - (k - j) ≠ 0)
      have hd1 : DifferentiableAt ℝ (iterCoordPartial i j g₁) x :=
        ((h1 x hx).differentiableWithinAt hm1).differentiableAt (hU.mem_nhds hx)
      have hd2 : DifferentiableAt ℝ (iterCoordPartial i (k - j) g₂) x :=
        ((h2 x hx).differentiableWithinAt hm2).differentiableAt (hU.mem_nhds hx)
      rw [coordPartial_nsmul (hd1.mul hd2) (Nat.choose k j) i, coordPartial_mul hd1 hd2 i]
    rw [Finset.sum_congr rfl hterm_eval]
    simp only [nsmul_eq_mul, mul_add]
    rw [Finset.sum_add_distrib]
    have hleft : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (coordPartial i (iterCoordPartial i j g₁) x *
          iterCoordPartial i (k - j) g₂ x) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose k (j - 1) : ℝ) * (if j = 0 then (0 : ℝ) else
            iterCoordPartial i j g₁ x * iterCoordPartial i (k + 1 - j) g₂ x) := by
      conv_rhs => rw [Finset.sum_range_succ']
      simp only [↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [Nat.succ_sub_succ]
    have hright : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * (iterCoordPartial i j g₁ x *
          coordPartial i (iterCoordPartial i (k - j) g₂) x) =
        ∑ j ∈ Finset.range (k + 2),
          (Nat.choose k j : ℝ) * (if j = k + 1 then (0 : ℝ) else
            iterCoordPartial i j g₁ x * iterCoordPartial i (k + 1 - j) g₂ x) := by
      conv_rhs => rw [Finset.sum_range_succ]
      simp only [↓reduceIte, mul_zero, add_zero]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hne : j ≠ k + 1 := by omega
      have hsub : k + 1 - j = (k - j) + 1 := by omega
      simp [hne, hsub]
    rw [hleft, hright, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hjle : j ≤ k + 1 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    rcases j with _ | j
    · simp
    · by_cases hjk : j = k
      · subst hjk
        simp
      · have hjlt : j < k := Nat.lt_of_le_of_ne (Nat.succ_le_succ_iff.mp hjle) hjk
        have hne : j + 1 ≠ k + 1 := by omega
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.succ_sub_one, hne]
        rw [Nat.choose_succ_succ, Nat.cast_add]
        ring

/-- Height of a multi-index restricted to a list `l` of coordinates. -/
def listMultiIndexHeight (l : List (Fin r)) (α : Fin r → ℕ) : ℕ :=
  (l.map α).sum

theorem listMultiIndexHeight_le_of_forall_le (l : List (Fin r)) {α β : Fin r → ℕ}
    (h : ∀ k ∈ l, β k ≤ α k) :
    listMultiIndexHeight l β ≤ listMultiIndexHeight l α := by
  induction l with
  | nil => simp [listMultiIndexHeight]
  | cons i l ih =>
    simp only [listMultiIndexHeight, List.map_cons, List.sum_cons]
    exact Nat.add_le_add (h i List.mem_cons_self)
      (ih fun k hk ↦ h k (List.mem_cons_of_mem i hk))

/-- Binomial coefficient of multi-indices restricted to a list `l` of coordinates. -/
def listMultiIndexBinom (l : List (Fin r)) (α β : Fin r → ℕ) : ℕ :=
  (l.map fun i ↦ Nat.choose (α i) (β i)).prod

/-- Multi-indices bounded by `α` on `l` and zero outside `l`. -/
def listMultiIndexIic (l : List (Fin r)) (α : Fin r → ℕ) : Finset (Fin r → ℕ) :=
  Fintype.piFinset fun i ↦ if i ∈ l then Finset.Iic (α i) else {0}

theorem contDiffOn_listCoordPartial {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    (l : List (Fin r)) {m : ℕ} {α : Fin r → ℕ} (hα : listMultiIndexHeight l α ≤ m)
    {g : EuclideanSpace ℝ (Fin r) → ℝ} (hg : ContDiffOn ℝ m g U) :
    ContDiffOn ℝ ((m - listMultiIndexHeight l α : ℕ) : WithTop ℕ∞) (listCoordPartial l α g) U := by
  induction l generalizing m with
  | nil =>
    simpa [listCoordPartial, listMultiIndexHeight] using hg
  | cons i l ih =>
    have hα' : α i + listMultiIndexHeight l α ≤ m := by
      simpa [listMultiIndexHeight] using hα
    have hl : listMultiIndexHeight l α ≤ m := Nat.le_of_add_left_le hα'
    have hprev := ih hl hg
    have hai : α i ≤ m - listMultiIndexHeight l α := by omega
    have hstep := contDiffOn_iterCoordPartial hU hai hprev i
    have heq : m - listMultiIndexHeight l α - α i = m - listMultiIndexHeight (i :: l) α := by
      simp only [listMultiIndexHeight, List.map_cons, List.sum_cons]
      omega
    rw [heq] at hstep
    exact hstep

theorem listCoordPartial_eqOn_of_eqOn {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    (l : List (Fin r)) (α : Fin r → ℕ) {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    (h : Set.EqOn g₁ g₂ U) :
    Set.EqOn (listCoordPartial l α g₁) (listCoordPartial l α g₂) U := by
  induction l with
  | nil => exact h
  | cons i l ih => exact iterCoordPartial_eqOn_of_eqOn hU ih i (α i)

theorem listCoordPartial_congr_alpha (l : List (Fin r)) {α β : Fin r → ℕ}
    (h : ∀ i ∈ l, α i = β i) (g : EuclideanSpace ℝ (Fin r) → ℝ) :
    listCoordPartial l α g = listCoordPartial l β g := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have h' : ∀ j ∈ l, α j = β j := fun j hj ↦ h j (List.mem_cons_of_mem i hj)
    have htail := ih h'
    simp only [listCoordPartial, List.foldr_cons, Function.comp_apply]
    rw [h i List.mem_cons_self]
    change iterCoordPartial i (β i) (listCoordPartial l α g) =
      iterCoordPartial i (β i) (listCoordPartial l β g)
    rw [htail]

theorem listCoordPartial_mul {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    (l : List (Fin r)) (hl : l.Nodup) {m : ℕ} {α : Fin r → ℕ}
    (hα : listMultiIndexHeight l α ≤ m) {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ}
    (hg₁ : ContDiffOn ℝ m g₁ U) (hg₂ : ContDiffOn ℝ m g₂ U)
    (x : EuclideanSpace ℝ (Fin r)) (hx : x ∈ U) :
    listCoordPartial l α (g₁ * g₂) x =
      ∑ β ∈ listMultiIndexIic l α,
        listMultiIndexBinom l α β •
          (listCoordPartial l β g₁ x * listCoordPartial l (α - β) g₂ x) := by
  classical
  induction l generalizing x with
  | nil =>
    have hIic : listMultiIndexIic ([] : List (Fin r)) α = {0} := by
      ext β
      simp [listMultiIndexIic, funext_iff]
    simp [listCoordPartial, listMultiIndexBinom, hIic]
  | cons i l ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨hil, hl'⟩ := hl
    have hα' : α i + listMultiIndexHeight l α ≤ m := by
      simpa [listMultiIndexHeight] using hα
    have hl_le : listMultiIndexHeight l α ≤ m := Nat.le_of_add_left_le hα'
    have hprev_eq : Set.EqOn (listCoordPartial l α (g₁ * g₂))
        (∑ β ∈ listMultiIndexIic l α,
          listMultiIndexBinom l α β •
            (listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂)) U := by
      intro y hy
      simp only [Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
      exact ih hl' hl_le y hy
    change iterCoordPartial i (α i) (listCoordPartial l α (g₁ * g₂)) x = _
    rw [iterCoordPartial_eqOn_of_eqOn hU hprev_eq i (α i) hx]
    have hterm_cd : ∀ β ∈ listMultiIndexIic l α,
        ContDiffOn ℝ ((m - listMultiIndexHeight l α : ℕ) : WithTop ℕ∞)
          (listMultiIndexBinom l α β •
            (listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂)) U := by
      intro β hβ
      have hβle : ∀ k ∈ l, β k ≤ α k := by
        intro k hk
        have hk' := Fintype.mem_piFinset.mp hβ k
        simpa [hk] using hk'
      have hβ_le : listMultiIndexHeight l β ≤ listMultiIndexHeight l α :=
        listMultiIndexHeight_le_of_forall_le l hβle
      have hsub_le : listMultiIndexHeight l (α - β) ≤ listMultiIndexHeight l α :=
        listMultiIndexHeight_le_of_forall_le l fun k _ ↦ Nat.sub_le _ _
      have h1 := (contDiffOn_listCoordPartial hU l (le_trans hβ_le hl_le) hg₁).of_le
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hβ_le m))
      have h2 := (contDiffOn_listCoordPartial hU l (le_trans hsub_le hl_le) hg₂).of_le
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hsub_le m))
      have hfn : (listMultiIndexBinom l α β •
          (listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂)) =
          fun y ↦ (listMultiIndexBinom l α β : ℝ) •
            ((listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂) y) := by
        ext y; simp
      rw [hfn]
      exact (h1.mul h2).const_smul (listMultiIndexBinom l α β : ℝ)
    have hai : α i ≤ m - listMultiIndexHeight l α := by omega
    rw [iterCoordPartial_sum hU (listMultiIndexIic l α) hai hterm_cd i hx]
    simp only [Finset.sum_apply]
    have hterm_expand : ∀ β ∈ listMultiIndexIic l α,
        iterCoordPartial i (α i)
          (listMultiIndexBinom l α β •
            (listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂)) x =
          ∑ j ∈ Finset.range (α i + 1),
            listMultiIndexBinom (i :: l) α (Function.update β i j) •
              (listCoordPartial (i :: l) (Function.update β i j) g₁ x *
                listCoordPartial (i :: l) (α - Function.update β i j) g₂ x) := by
      intro β hβ
      have hβi : β i = 0 := by
        have hk' := Fintype.mem_piFinset.mp hβ i
        simpa [hil] using hk'
      have hβle : ∀ k ∈ l, β k ≤ α k := by
        intro k hk
        have hk' := Fintype.mem_piFinset.mp hβ k
        simpa [hk] using hk'
      have hβ_le : listMultiIndexHeight l β ≤ listMultiIndexHeight l α :=
        listMultiIndexHeight_le_of_forall_le l hβle
      have hsub_le : listMultiIndexHeight l (α - β) ≤ listMultiIndexHeight l α :=
        listMultiIndexHeight_le_of_forall_le l fun k _ ↦ Nat.sub_le _ _
      have h1 := (contDiffOn_listCoordPartial hU l (le_trans hβ_le hl_le) hg₁).of_le
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hβ_le m))
      have h2 := (contDiffOn_listCoordPartial hU l (le_trans hsub_le hl_le) hg₂).of_le
        (Nat.cast_le.mpr (Nat.sub_le_sub_left hsub_le m))
      have h12 : ContDiffOn ℝ ((m - listMultiIndexHeight l α : ℕ) : WithTop ℕ∞)
          (listCoordPartial l β g₁ * listCoordPartial l (α - β) g₂) U := h1.mul h2
      rw [iterCoordPartial_nsmul hU hai h12 (listMultiIndexBinom l α β) i hx]
      simp only [Pi.smul_apply]
      rw [iterCoordPartial_mul hU hai h1 h2 i x hx, Finset.smul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have hbinom : listMultiIndexBinom l α β * Nat.choose (α i) j =
          listMultiIndexBinom (i :: l) α (Function.update β i j) := by
        simp only [listMultiIndexBinom, List.map_cons, List.prod_cons, Function.update_self]
        rw [mul_comm]
        congr 2
        refine List.map_congr_left fun k hk ↦ ?_
        have hki : k ≠ i := fun hki ↦ hil (hki ▸ hk)
        simp [Function.update_of_ne hki]
      have hg₁_eq : iterCoordPartial i j (listCoordPartial l β g₁) x =
          listCoordPartial (i :: l) (Function.update β i j) g₁ x := by
        rw [listCoordPartial_congr_alpha l (β := Function.update β i j) (fun k hk ↦ by
          have hki : k ≠ i := fun hki ↦ hil (hki ▸ hk)
          simp [hki]) g₁]
        simp [listCoordPartial]
      have hg₂_eq : iterCoordPartial i (α i - j) (listCoordPartial l (α - β) g₂) x =
          listCoordPartial (i :: l) (α - Function.update β i j) g₂ x := by
        rw [listCoordPartial_congr_alpha l (β := α - Function.update β i j) (fun k hk ↦ by
          have hki : k ≠ i := fun hki ↦ hil (hki ▸ hk)
          simp [hki]) g₂]
        simp [listCoordPartial]
      rw [← mul_smul, hbinom, hg₁_eq, hg₂_eq]
    rw [Finset.sum_congr rfl hterm_expand, ← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ Function.update p.1 i p.2) ?_ ?_ ?_ ?_
    · intro p hp
      obtain ⟨hp1, hp2⟩ := Finset.mem_product.mp hp
      refine Fintype.mem_piFinset.mpr fun k ↦ ?_
      by_cases hki : k = i
      · subst hki
        simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hp2)]
      · have hk' := Fintype.mem_piFinset.mp hp1 k
        simpa [hki] using hk'
    · intro p₁ hp₁ p₂ hp₂ heq
      obtain ⟨hp1_1, _⟩ := Finset.mem_product.mp hp₁
      obtain ⟨hp2_1, _⟩ := Finset.mem_product.mp hp₂
      have hj : p₁.2 = p₂.2 := by
        simpa using congr_fun heq i
      have hβ : p₁.1 = p₂.1 := by
        ext k
        by_cases hki : k = i
        · subst hki
          have h1 : p₁.1 k = 0 := by simpa [hil] using Fintype.mem_piFinset.mp hp1_1 k
          have h2 : p₂.1 k = 0 := by simpa [hil] using Fintype.mem_piFinset.mp hp2_1 k
          rw [h1, h2]
        · simpa [hki] using congr_fun heq k
      exact Prod.ext hβ hj
    · intro γ hγ
      refine ⟨(Function.update γ i 0, γ i), Finset.mem_product.mpr ⟨?_, ?_⟩, ?_⟩
      · refine Fintype.mem_piFinset.mpr fun k ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp [hil]
        · have hk' := Fintype.mem_piFinset.mp hγ k
          simpa [hki] using hk'
      · have hi' := Fintype.mem_piFinset.mp hγ i
        simp only [List.mem_cons, true_or, ↓reduceIte, Finset.mem_Iic] at hi'
        exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr hi')
      · ext k
        by_cases hki : k = i
        · subst hki; simp
        · simp [hki]
    · intro p _
      rfl

/-- **Equation `\eqref{Eq_diff}`**: General multi-index Leibniz rule for `multiIndexPartial` on
an open set `U ⊂ ℝ^r`. -/
theorem multiIndexPartial_mul {U : Set (EuclideanSpace ℝ (Fin r))} (hU : IsOpen U)
    {N : ℕ} {α : Fin r → ℕ} (hα : multiIndexHeight α ≤ N)
    {g₁ g₂ : EuclideanSpace ℝ (Fin r) → ℝ} (hg₁ : ContDiffOn ℝ N g₁ U) (hg₂ : ContDiffOn ℝ N g₂ U)
    (x : EuclideanSpace ℝ (Fin r)) (hx : x ∈ U) :
    multiIndexPartial α (g₁ * g₂) x =
      ∑ β ∈ multiIndexIic α,
        multiIndexBinom α β • (multiIndexPartial β g₁ x * multiIndexPartial (α - β) g₂ x) := by
  have hheight : listMultiIndexHeight (List.finRange r) α = multiIndexHeight α := by
    rw [multiIndexHeight_def]
    simp [listMultiIndexHeight, Fin.sum_univ_def]
  have hIic : listMultiIndexIic (List.finRange r) α = multiIndexIic α := by
    ext β
    rw [mem_multiIndexIic]
    simp [listMultiIndexIic, Pi.le_def]
  have hbinom : ∀ β, listMultiIndexBinom (List.finRange r) α β = multiIndexBinom α β := fun β ↦ by
    rw [multiIndexBinom_def]
    simp [listMultiIndexBinom, Fin.prod_univ_def]
  rw [multiIndexPartial, listCoordPartial_mul hU (List.finRange r) (List.nodup_finRange r)
    (hheight ▸ hα) hg₁ hg₂ x hx, hIic]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  rw [hbinom β]
  rfl

end CoordinatePartials

section ManifoldOperators

/-- Any `C^N` function `f : C^N⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯` on an open subset `Ω ⊂ ℝ^r` extends by `0`
outside `Ω` to a function satisfying `ContDiffOn ℝ N _ Ω`. -/
theorem contDiffOn_extend_of_contMDiff {r N : ℕ}
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : C^N⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    ContDiffOn ℝ N (Function.extend Subtype.val f 0) Ω := by
  intro y hy
  let x : Ω := ⟨y, hy⟩
  have hsub : (fun z : Ω ↦ Function.extend Subtype.val f 0 z.1) = f := by
    ext z
    exact Subtype.val_injective.extend_apply f 0 z
  have hmdiff : ContMDiffAt (𝓡 r) 𝓘(ℝ, ℝ) N (Function.extend Subtype.val f 0) x.1 := by
    refine contMDiffAt_subtype_iff.mp ?_
    rw [hsub]
    exact f.contMDiff x
  exact (contMDiffAt_iff_contDiffAt.mp hmdiff).contDiffWithinAt

/-- The higher-order partial differential operator $D^\alpha : C^N(\Omega) \to C(\Omega)$
for $|\alpha| \le N$. -/
noncomputable def partialDerivOp (r N : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (α : Fin r → ℕ) (hα : multiIndexHeight α ≤ N)
    (f : C^N⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯) : C(Ω, ℝ) where
  toFun x := multiIndexPartial α (Function.extend Subtype.val f 0) x.1
  continuous_toFun := by
    have hheight : listMultiIndexHeight (List.finRange r) α = multiIndexHeight α := by
      rw [multiIndexHeight_def]
      simp [listMultiIndexHeight, Fin.sum_univ_def]
    have hcd : ContDiffOn ℝ ((N - multiIndexHeight α : ℕ) : WithTop ℕ∞)
        (multiIndexPartial α (Function.extend Subtype.val f 0)) Ω := by
      rw [← hheight]
      exact contDiffOn_listCoordPartial Ω.isOpen (List.finRange r)
        (hheight ▸ hα) (contDiffOn_extend_of_contMDiff Ω f)
    exact hcd.continuousOn.comp_continuous continuous_subtype_val fun x ↦ x.2

@[simp]
theorem partialDerivOp_zero (r N : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (f : C^N⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯) (x : Ω) :
    partialDerivOp r N Ω 0 (by simp) f x = f x := by
  simp only [partialDerivOp, ContinuousMap.coe_mk, multiIndexPartial_zero]
  exact Subtype.val_injective.extend_apply f 0 x

/-- **Equation `\eqref{Eq_diff}` on `C^N(Ω)`**:
$D^\alpha(f \cdot g) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
D^\beta(f) \cdot D^{\alpha - \beta}(g)$. -/
theorem partialDerivOp_mul (r N : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (α : Fin r → ℕ) (hα : multiIndexHeight α ≤ N)
    (f g : C^N⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯) :
    partialDerivOp r N Ω α hα (f * g) =
      ∑ β ∈ (multiIndexIic α).attach,
        multiIndexBinom α β.1 •
          (partialDerivOp r N Ω β.1
              (le_trans (multiIndexHeight_le_of_le (mem_multiIndexIic.mp β.2)) hα) f *
            partialDerivOp r N Ω (α - β.1) (by
              rw [multiIndexHeight_sub (mem_multiIndexIic.mp β.2)]
              exact le_trans (Nat.sub_le _ _) hα) g) := by
  ext x
  simp only [partialDerivOp, ContinuousMap.coe_mk, ContinuousMap.coe_sum, ContinuousMap.coe_nsmul,
    ContinuousMap.coe_mul, Finset.sum_apply, Pi.smul_apply, Pi.mul_apply]
  have hmul_eqOn : Set.EqOn (Function.extend Subtype.val (f * g) 0)
      (Function.extend Subtype.val f 0 * Function.extend Subtype.val g 0) Ω := by
    intro y hy
    let z : Ω := ⟨y, hy⟩
    change Function.extend Subtype.val (f * g) 0 z.1 =
      Function.extend Subtype.val f 0 z.1 * Function.extend Subtype.val g 0 z.1
    rw [Subtype.val_injective.extend_apply (f * g) 0 z,
      Subtype.val_injective.extend_apply f 0 z,
      Subtype.val_injective.extend_apply g 0 z]
    rfl
  rw [multiIndexPartial_eqOn_of_eqOn Ω.isOpen hmul_eqOn α x.2,
    multiIndexPartial_mul Ω.isOpen hα (contDiffOn_extend_of_contMDiff Ω f)
      (contDiffOn_extend_of_contMDiff Ω g) x.1 x.2,
    ← Finset.sum_attach (multiIndexIic α)]

/-- **Remark 3**: Extending `D^α` by `0` for `|α| > N`, the family
`α ↦ if h : multiIndexHeight α ≤ N then partialDerivOp r N Ω α h else 0` forms a generalized
moment sequence of rank `r` and order `N` from `C^N(Ω)` to `C(Ω)`. -/
theorem partialDerivOp_isGeneralizedMomentSeqOfOrder (r N : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r))) :
    IsGeneralizedMomentSeqOfOrder r N
      (fun α ↦ if h : multiIndexHeight α ≤ N then partialDerivOp r N Ω α h else 0) := by
  intro α hα f g
  dsimp only
  rw [dite_eq_left_of_eq_true (eq_true hα), partialDerivOp_mul r N Ω α hα f g,
    ← Finset.sum_attach (multiIndexIic α)]
  refine Finset.sum_congr rfl fun β _ ↦ ?_
  have hβα : β.1 ≤ α := mem_multiIndexIic.mp β.2
  have hβN : multiIndexHeight β.1 ≤ N := le_trans (multiIndexHeight_le_of_le hβα) hα
  have hsubN : multiIndexHeight (α - β.1) ≤ N := by
    rw [multiIndexHeight_sub hβα]
    exact le_trans (Nat.sub_le _ _) hα
  rw [dite_eq_left_of_eq_true (eq_true hβN), dite_eq_left_of_eq_true (eq_true hsubN)]

end ManifoldOperators

end Papers.arxiv_2309_03572
