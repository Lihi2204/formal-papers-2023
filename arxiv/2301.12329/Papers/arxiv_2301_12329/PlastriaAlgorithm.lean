module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Orestes Bueno, John Cotrina, Yboon García,
   "Existence and uniqueness of maximal elements for preference relations: Variational
   approach", arXiv:2301.12329 (v1), https://arxiv.org/abs/2301.12329v1. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_12329/README.md.
-/

public import Papers.arxiv_2301_12329.PlastriaNormalCone
public import PaperLib.Optimization.QuasiFejer.QuasiFejer

import Mathlib.Analysis.PSeries
import Mathlib.NumberTheory.Real.Irrational

/-!
# Steepest-Descent Algorithm for Maximal Elements

This module formalizes Section 4.2 (`main.tex` lines 743–832, `arXiv:2301.12329v1`) of Orestes
Bueno, John Cotrina, and Yboon García, *"Existence and uniqueness of maximal elements for
preference relations: Variational approach"*. It bridges Bauschke–Combettes quasi-Fejér
monotonicity convergence in Hilbert spaces and formalizes the generalized steepest-descent
algorithm using the Plastria-like normal cone $N_f(x)$, together with its convergence theorem on
$\mathbb{R}^n$, an explicit non-degenerate convergence witness, and the quasiconcave Lipschitz
utility specialization.

## Main declarations

- `quasiFejerMonotone_isBounded`, `quasiFejerMonotone_exists_tendsto_toWeakSpace`,
  `quasiFejerMonotone_exists_tendsto_euclideanSpace`: boundedness and weak/strong convergence of
  quasi-Fejér monotone sequences (Theorem 4.6).
- `IsPlastriaDescentSetup`, `IsPlastriaDescentSeq`, `example47Rel`,
  `isPlastriaDescentSetup_example47_real`, `plastriaDescent_tendsto`, `plastriaDescent_dichotomy`,
  `exists_plastriaDescentSeq_ne_zero_not_tendsto`, `isPlastriaDescentSetup_utility`,
  `exists_nondegenerate_plastriaDescent_witness`: the steepest-descent setup, non-complete
  examples on $\mathbb{R}$ and $\mathbb{R}^2$ (Example 4.7), convergence to a global maximal
  element on $\mathbb{R}^n$ (Theorem 4.8), unconditional termination-or-convergence dichotomy,
  divergence counterexample when maximal iterates are permitted with $x_k^* \ne 0$, quasiconcave
  Lipschitz utility specialization (Remark 4.9), and a concrete non-terminating convergence
  witness on $\mathbb{R}^1$.

## Source correspondence

Formalizes Section 4.2 (`main.tex` lines 743–832, `arXiv:2301.12329v1`):
- Theorem 4.6 (, lines 745–758): `quasiFejerMonotone_isBounded`,
  `quasiFejerMonotone_exists_tendsto_toWeakSpace`,
  `quasiFejerMonotone_exists_tendsto_euclideanSpace`.
- Algorithm conditions, iteration, and remark (lines 760–788): `IsPlastriaDescentSetup`,
  `IsPlastriaDescentSeq`, `IsPlastriaDescentSetup.strictPart_of_lt`,
  `isTrans_strictPart_of_setup_cond_d`, `isTrans_of_setup_cond_d_of_complete`,
  `exists_setup_conds_not_isTrans`.
- Example 4.7 (, lines 789–791): `example47Rel`,
  `strictUpperContourSet_example47Rel`, `prefMaximalSet_univ_example47Rel`,
  `not_complete_example47Rel`, `isPlastriaDescentSetup_example47Rel`,
  `isPlastriaDescentSetup_example47_real`.
- Theorem 4.8 (lines 793–826):
  `IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet`,
  `IsPlastriaDescentSeq.isQuasiFejerMonotone_prefMaximalSet`, `plastriaDescent_tendsto`,
  `plastriaDescent_dichotomy`, `exists_plastriaDescentSeq_ne_zero_not_tendsto`,
  `exists_nondegenerate_plastriaDescent_witness`.
- Remark 4.9 (lines 829–831): `isPlastriaDescentSetup_utility`,
  `isPlastriaDescentSetup_utility_euclideanSpace`.

## Formalization Notes

- In the remark after the algorithm description (`arXiv:2301.12329v1`, line 788), the text asserts
  that items (2)(b) and (2)(d) imply transitivity of $\succeq$. Without completeness of $\succeq$,
  items (2)(b) and (2)(d) imply transitivity of the strict preference part $\succ$
  (`isTrans_strictPart_of_setup_cond_d`), whereas $\succeq$ itself need not be transitive: for
  instance, a symmetric non-transitive relation with $f \equiv 0$ satisfies (2)(a)–(e) while
  $\succeq$ is not transitive (`exists_setup_conds_not_isTrans`). Under completeness of $\succeq$,
  items (2)(b) and (2)(d) imply transitivity of $\succeq$ (`isTrans_of_setup_cond_d_of_complete`).
- Before Theorem 4.8 (`arXiv:2301.12329v1`, line 793), the text phrases non-termination of the
  algorithm as "$x_k^* \ne 0$, for all $k \in \mathbb{N}$" and then uses $U^s(x_k) \ne \emptyset$
  (i.e. $x_k \notin \mathscr{ME}_\succeq(\mathbb{R}^n)$). When
  $x_k \in \mathscr{ME}_\succeq(\mathbb{R}^n)$, $N_f(x_k) = \mathbb{R}^n$ allows choosing
  $x_k^* \ne 0$ and the sequence can diverge (for example, $u \equiv 0$ on $\mathbb{R}^1$ with
  $x_0 = 0$, $x_k^* = 1$, and $\theta_k = 1 / (k + 1)$:
  `exists_plastriaDescentSeq_ne_zero_not_tendsto`). Assuming
  $x_k \notin \mathscr{ME}_\succeq(\mathbb{R}^n)$ for all $k$ yields convergence
  (`plastriaDescent_tendsto`), and unconditionally either some iterate is maximal or the sequence
  converges to a maximal element (`plastriaDescent_dichotomy`).
-/

@[expose] public section

namespace Papers.arxiv_2301_12329

open Order

open Filter Set Topology
open scoped InnerProductSpace

/-! ### Quasi-Fejér monotone convergence and the steepest-descent algorithm -/

section PlastriaAlgorithm

/-- **Theorem 4.6, Item 1** (Bauschke–Combettes Theorem 5.33(i)): A sequence in a real normed
space that is quasi-Fejér monotone with respect to a non-empty subset $C$ is bounded. -/
theorem quasiFejerMonotone_isBounded {H : Type*} [NormedAddCommGroup H]
    {C : Set H} {x : ℕ → H} (hC : C.Nonempty) (hx : Optimization.IsQuasiFejerMonotone C x) :
    Bornology.IsBounded (Set.range x) :=
  hx.isBounded_range hC

/-- **Theorem 4.6, Item 2** (Bauschke–Combettes Theorem 5.33(ii)): If $\{x_k\}$ in a real Hilbert
space $H$ is quasi-Fejér monotone with respect to a non-empty set $C$ and every weak sequential
cluster point of $\{x_k\}$ belongs to $C$, then $\{x_k\}$ converges weakly to a point in $C$. -/
theorem quasiFejerMonotone_exists_tendsto_toWeakSpace {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] {C : Set H} {x : ℕ → H} (hC : C.Nonempty)
    (hx : Optimization.IsQuasiFejerMonotone C x) (hcl : Optimization.weakSeqClusterSet x ⊆ C) :
    ∃ xHat ∈ C, Tendsto (fun k ↦ toWeakSpace ℝ H (x k)) atTop (𝓝 (toWeakSpace ℝ H xHat)) :=
  (hx.exists_mem_and_tendsto_toWeakSpace_iff_clusterSet_subset hC).mpr hcl

private lemma tendsto_euclideanSpace_of_tendsto_toWeakSpace {n : ℕ}
    {y : ℕ → EuclideanSpace ℝ (Fin n)} {yHat : EuclideanSpace ℝ (Fin n)}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) (y k)) atTop
      (𝓝 (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) yHat))) :
    Tendsto y atTop (𝓝 yHat) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hcoord : ∀ i : Fin n, Tendsto (fun k ↦ ‖(y k - yHat) i‖ ^ 2) atTop (𝓝 0) := by
    intro i
    let f : StrongDual ℝ (EuclideanSpace ℝ (Fin n)) := PiLp.proj 2 (fun _ : Fin n ↦ ℝ) i
    have heval : Continuous (WeakBilin.eval (topDualPairing ℝ (EuclideanSpace ℝ (Fin n))).flip f) :=
      WeakBilin.eval_continuous (topDualPairing ℝ (EuclideanSpace ℝ (Fin n))).flip f
    have hi : Tendsto (fun k ↦ y k i) atTop (𝓝 (yHat i)) :=
      (heval.tendsto (toWeakSpace ℝ (EuclideanSpace ℝ (Fin n)) yHat)).comp hweak
    have hsub : Tendsto (fun k ↦ (y k - yHat) i) atTop (𝓝 0) := by
      simpa only [PiLp.sub_apply, sub_self] using hi.sub_const (yHat i)
    simpa only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] using
      (hsub.norm.pow 2)
  have hsum_finset : ∀ s : Finset (Fin n),
      Tendsto (fun k ↦ ∑ i ∈ s, ‖(y k - yHat) i‖ ^ 2) atTop (𝓝 0) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      simp only [Finset.sum_insert ha]
      simpa only [add_zero] using (hcoord a).add ih
  have hsqrt : Tendsto (fun k ↦ √(∑ i : Fin n, ‖(y k - yHat) i‖ ^ 2)) atTop (𝓝 0) := by
    simpa only [Real.sqrt_zero] using (hsum_finset Finset.univ).sqrt
  simpa only [EuclideanSpace.norm_eq] using hsqrt

/-- Finite-dimensional specialization of Theorem 4.6(2) on $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`): weak convergence yields norm convergence to a point in $C$. -/
theorem quasiFejerMonotone_exists_tendsto_euclideanSpace {n : ℕ}
    {C : Set (EuclideanSpace ℝ (Fin n))} {x : ℕ → EuclideanSpace ℝ (Fin n)}
    (hC : C.Nonempty) (hx : Optimization.IsQuasiFejerMonotone C x)
    (hcl : Optimization.weakSeqClusterSet x ⊆ C) :
    ∃ xHat ∈ C, Tendsto x atTop (𝓝 xHat) := by
  obtain ⟨xHat, hxHat, hweak⟩ := quasiFejerMonotone_exists_tendsto_toWeakSpace hC hx hcl
  exact ⟨xHat, hxHat, tendsto_euclideanSpace_of_tendsto_toWeakSpace hweak⟩

/-! #### Algorithm conditions (1), (2)(a)–(e), (3), and iteration -/

/-- Structural assumptions (1), (2)(a)–(e), and (3) for the steepest-descent algorithm on a real
inner product space $E$ with bifunction $f : E \to E \to \mathbb{R}$ and Lipschitz bound
$L > 0$:
1. $R$ is strictly-contour convex ($\text{convex}^s$).
2. (a) $f(x, y) < 0 \iff y \in U_R^s(x)$;
   (b) $f(x, y) > 0 \iff x \in U_R^s(y)$;
   (c) $L > 0$ and $|f(x, y)| \le L \|x - y\|$ for all $x, y \in E$;
   (d) $x \succ_R y \iff (\forall z,\, f(y, z) < f(x, z)) \iff (\exists z,\, f(y, z) < f(x, z))$;
   (e) $f(\cdot, y)$ is upper semicontinuous for every $y \in E$.
3. $\mathscr{ME}_\succeq(E)$ is non-empty. -/
def IsPlastriaDescentSetup {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → Prop) (f : E → E → ℝ) (L : ℝ) : Prop :=
  IsStrictConvexPreferenceRel R ∧
    (∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x) ∧
    (∀ x y : E, 0 < f x y ↔ x ∈ strictUpperContourSet R y) ∧
    (0 < L ∧ ∀ x y : E, |f x y| ≤ L * ‖x - y‖) ∧
    ((∀ x y : E, StrictPart R x y ↔ ∀ z : E, f y z < f x z) ∧
      (∀ x y : E, StrictPart R x y ↔ ∃ z : E, f y z < f x z)) ∧
    (∀ y : E, UpperSemicontinuous (fun x ↦ f x y)) ∧
    (prefMaximalSet univ R).Nonempty

/-- Definitional equality expanding `IsPlastriaDescentSetup`. -/
lemma isPlastriaDescentSetup_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → Prop) (f : E → E → ℝ) (L : ℝ) :
    IsPlastriaDescentSetup R f L =
      (IsStrictConvexPreferenceRel R ∧
        (∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x) ∧
        (∀ x y : E, 0 < f x y ↔ x ∈ strictUpperContourSet R y) ∧
        (0 < L ∧ ∀ x y : E, |f x y| ≤ L * ‖x - y‖) ∧
        ((∀ x y : E, StrictPart R x y ↔ ∀ z : E, f y z < f x z) ∧
          (∀ x y : E, StrictPart R x y ↔ ∃ z : E, f y z < f x z)) ∧
        (∀ y : E, UpperSemicontinuous (fun x ↦ f x y)) ∧
        (prefMaximalSet univ R).Nonempty) := rfl

@[simp, grind =]
lemma isPlastriaDescentSetup_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ} :
    IsPlastriaDescentSetup R f L ↔
      IsStrictConvexPreferenceRel R ∧
        (∀ x y : E, f x y < 0 ↔ y ∈ strictUpperContourSet R x) ∧
        (∀ x y : E, 0 < f x y ↔ x ∈ strictUpperContourSet R y) ∧
        (0 < L ∧ ∀ x y : E, |f x y| ≤ L * ‖x - y‖) ∧
        ((∀ x y : E, StrictPart R x y ↔ ∀ z : E, f y z < f x z) ∧
          (∀ x y : E, StrictPart R x y ↔ ∃ z : E, f y z < f x z)) ∧
        (∀ y : E, UpperSemicontinuous (fun x ↦ f x y)) ∧
        (prefMaximalSet univ R).Nonempty := Iff.rfl

/-- An iteration sequence $(x_k, \theta_k, x_k^*)_{k \in \mathbb{N}}$ generated by the
Plastria-like normal-cone steepest-descent algorithm:
$x_{k+1} = x_k - \theta_k x_k^*$, $\theta_k > 0$, $\sum \theta_k = \infty$,
$\sum \theta_k^2 < \infty$, $x_k^* \in N_f(x_k)$, and $\|x_k^*\| \le L$. -/
def IsPlastriaDescentSeq {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → Prop) (f : E → E → ℝ) (L : ℝ)
    (x : ℕ → E) (θ : ℕ → ℝ) (xStar : ℕ → E) : Prop :=
  (∀ k : ℕ, x (k + 1) = x k - θ k • xStar k) ∧
    (∀ k : ℕ, 0 < θ k) ∧
    ¬ Summable θ ∧
    Summable (fun k ↦ θ k ^ 2) ∧
    (∀ k : ℕ, xStar k ∈ plastriaNormalCone R f (x k)) ∧
    (∀ k : ℕ, ‖xStar k‖ ≤ L)

/-- Definitional equality expanding `IsPlastriaDescentSeq`. -/
lemma isPlastriaDescentSeq_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (R : E → E → Prop) (f : E → E → ℝ) (L : ℝ)
    (x : ℕ → E) (θ : ℕ → ℝ) (xStar : ℕ → E) :
    IsPlastriaDescentSeq R f L x θ xStar =
      ((∀ k : ℕ, x (k + 1) = x k - θ k • xStar k) ∧
        (∀ k : ℕ, 0 < θ k) ∧
        ¬ Summable θ ∧
        Summable (fun k ↦ θ k ^ 2) ∧
        (∀ k : ℕ, xStar k ∈ plastriaNormalCone R f (x k)) ∧
        (∀ k : ℕ, ‖xStar k‖ ≤ L)) := rfl

@[simp, grind =]
lemma isPlastriaDescentSeq_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    {x : ℕ → E} {θ : ℕ → ℝ} {xStar : ℕ → E} :
    IsPlastriaDescentSeq R f L x θ xStar ↔
      (∀ k : ℕ, x (k + 1) = x k - θ k • xStar k) ∧
        (∀ k : ℕ, 0 < θ k) ∧
        ¬ Summable θ ∧
        Summable (fun k ↦ θ k ^ 2) ∧
        (∀ k : ℕ, xStar k ∈ plastriaNormalCone R f (x k)) ∧
        (∀ k : ℕ, ‖xStar k‖ ≤ L) := Iff.rfl

/-- Condition (2)(d) of `IsPlastriaDescentSetup` immediately yields hypothesis (1) of
Proposition 4.4. -/
theorem IsPlastriaDescentSetup.strictPart_of_lt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    (hsetup : IsPlastriaDescentSetup R f L) (x y z : E) (h : f y z < f x z) :
    StrictPart R x y :=
  (hsetup.2.2.2.2.1.2 x y).mpr ⟨z, h⟩

/-- Condition (2)(d) on any nonempty type (in particular any real inner product space) implies
transitivity of the strict preference part $\succ_R$. -/
theorem isTrans_strictPart_of_setup_cond_d {E : Type*} [Nonempty E] {R : E → E → Prop}
    {f : E → E → ℝ}
    (hd : (∀ x y : E, StrictPart R x y ↔ ∀ z : E, f y z < f x z) ∧
      (∀ x y : E, StrictPart R x y ↔ ∃ z : E, f y z < f x z)) :
    IsTrans E (StrictPart R) := by
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  obtain ⟨w⟩ := ‹Nonempty E›
  exact (hd.2 x z).mpr ⟨w, lt_trans ((hd.1 y z).mp hyz w) ((hd.1 x y).mp hxy w)⟩

/-- Under completeness of $R$, condition (2)(d) implies transitivity of $R$ itself
(`IsTrans E R`). -/
theorem isTrans_of_setup_cond_d_of_complete {E : Type*} [Nonempty E] {R : E → E → Prop}
    {f : E → E → ℝ} (hcomp : ∀ x y : E, R x y ∨ R y x)
    (hd : (∀ x y : E, StrictPart R x y ↔ ∀ z : E, f y z < f x z) ∧
      (∀ x y : E, StrictPart R x y ↔ ∃ z : E, f y z < f x z)) :
    IsTrans E R := by
  obtain ⟨w⟩ := ‹Nonempty E›
  refine ⟨fun x y z hxy hyz ↦ ?_⟩
  rcases hcomp x z with hxz | hzx
  · exact hxz
  · by_contra hnot
    have hstrict_zx : StrictPart R z x := strictPart_iff.mpr ⟨hzx, hnot⟩
    have hf_xz : f x w < f z w := (hd.1 z x).mp hstrict_zx w
    have hnot_yx : ¬ StrictPart R y x := fun h ↦ (strictPart_iff.mp h).2 hxy
    have hnot_zy : ¬ StrictPart R z y := fun h ↦ (strictPart_iff.mp h).2 hyz
    have hf_xy : f y w ≤ f x w := not_lt.mp fun hlt ↦ hnot_yx ((hd.2 y x).mpr ⟨w, hlt⟩)
    have hf_yz : f z w ≤ f y w := not_lt.mp fun hlt ↦ hnot_zy ((hd.2 z y).mpr ⟨w, hlt⟩)
    linarith

/-- Without completeness of $R$, conditions (2)(a)–(e) do not imply transitivity of $R$: the
symmetric relation $x \sim y \iff |x - y| \le 1$ on $\mathbb{R}$ with $f \equiv 0$ satisfies all
conditions (2)(a)–(e), yet $R$ is not transitive. -/
theorem exists_setup_conds_not_isTrans :
    ∃ (R : ℝ → ℝ → Prop) (f : ℝ → ℝ → ℝ),
      (∀ x y : ℝ, f x y < 0 ↔ y ∈ strictUpperContourSet R x) ∧
      (∀ x y : ℝ, 0 < f x y ↔ x ∈ strictUpperContourSet R y) ∧
      ((∀ x y : ℝ, StrictPart R x y ↔ ∀ z : ℝ, f y z < f x z) ∧
        (∀ x y : ℝ, StrictPart R x y ↔ ∃ z : ℝ, f y z < f x z)) ∧
      ¬ IsTrans ℝ R := by
  let R : ℝ → ℝ → Prop := fun x y ↦ |x - y| ≤ 1
  have hsymm : ∀ x y : ℝ, R x y → R y x := fun x y h ↦ by
    simpa only [R, abs_sub_comm] using h
  have hstrict : ∀ x y : ℝ, ¬ StrictPart R x y :=
    fun x y h ↦ (strictPart_iff.mp h).2 (hsymm x y (strictPart_iff.mp h).1)
  refine ⟨R, fun _ _ ↦ 0, ?_, ?_, ⟨?_, ?_⟩, ?_⟩
  · intro x y
    rw [mem_strictUpperContourSet_iff]
    exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hyx ↦ (hstrict y x hyx).elim⟩
  · intro x y
    rw [mem_strictUpperContourSet_iff]
    exact ⟨fun h0 ↦ (lt_irrefl (0 : ℝ) h0).elim, fun hxy ↦ (hstrict x y hxy).elim⟩
  · intro x y
    exact ⟨fun hxy ↦ (hstrict x y hxy).elim, fun hz ↦ (lt_irrefl (0 : ℝ) (hz 0)).elim⟩
  · intro x y
    exact ⟨fun hxy ↦ (hstrict x y hxy).elim, fun ⟨_, hz⟩ ↦ (lt_irrefl (0 : ℝ) hz).elim⟩
  · intro htr
    have h01 : R 0 1 := by norm_num [R]
    have h12 : R 1 2 := by norm_num [R]
    have h02 := htr.trans 0 1 2 h01 h12
    norm_num [R] at h02

/-! #### Example 4.7: Non-complete relation satisfying algorithm conditions -/

/-- The non-complete binary relation on $\mathbb{R}^2$ from Example 4.7:
$p \succeq q \iff p = 0 \wedge q = 0$. -/
def example47Rel (p q : EuclideanSpace ℝ (Fin 2)) : Prop := p = 0 ∧ q = 0

/-- Definitional equality expanding `example47Rel`. -/
lemma example47Rel_def (p q : EuclideanSpace ℝ (Fin 2)) :
    example47Rel p q = (p = 0 ∧ q = 0) := rfl

@[simp, grind =]
lemma example47Rel_iff {p q : EuclideanSpace ℝ (Fin 2)} :
    example47Rel p q ↔ p = 0 ∧ q = 0 := Iff.rfl

/-- For `example47Rel`, every strict upper contour set $U^s(p)$ is empty. -/
theorem strictUpperContourSet_example47Rel (p : EuclideanSpace ℝ (Fin 2)) :
    strictUpperContourSet example47Rel p = ∅ := by
  ext q
  simp only [mem_strictUpperContourSet_iff, strictPart_iff, example47Rel_iff, mem_empty_iff_false,
    iff_false]
  rintro ⟨⟨rfl, rfl⟩, hnot⟩
  exact hnot ⟨rfl, rfl⟩

/-- Every point of $\mathbb{R}^2$ is a global maximal element for `example47Rel`. -/
theorem prefMaximalSet_univ_example47Rel :
    prefMaximalSet univ example47Rel = univ := by
  ext p
  simp only [prefMaximalSet_univ_iff, strictUpperContourSet_example47Rel, mem_univ]

/-- `example47Rel` is not complete on $\mathbb{R}^2$. -/
theorem not_complete_example47Rel :
    ¬ ∀ p q : EuclideanSpace ℝ (Fin 2), example47Rel p q ∨ example47Rel q p := by
  intro hcomp
  have h := hcomp !₂[1, 0] !₂[1, 0]
  simp only [example47Rel_iff, or_self] at h
  have h0 : (!₂[(1 : ℝ), 0] : EuclideanSpace ℝ (Fin 2)) 0 = (0 : EuclideanSpace ℝ (Fin 2)) 0 :=
    congrArg (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) h.1
  change (1 : ℝ) = 0 at h0
  norm_num at h0

/-- **Example 4.7** (on $\mathbb{R}^2$): `example47Rel` on $\mathbb{R}^2$ together with $f \equiv 0$
and $L = 1$ satisfies all algorithm conditions `IsPlastriaDescentSetup`, despite failing
completeness. -/
theorem isPlastriaDescentSetup_example47Rel :
    IsPlastriaDescentSetup example47Rel (fun _ _ ↦ 0) 1 := by
  rw [isPlastriaDescentSetup_iff]
  refine ⟨?_, ?_, ?_, ⟨zero_lt_one, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro p
    rw [strictUpperContourSet_example47Rel]
    exact convex_empty
  · intro p q
    simp [strictUpperContourSet_example47Rel]
  · intro p q
    simp [strictUpperContourSet_example47Rel]
  · intro p q
    simp [norm_nonneg]
  · intro p q
    rw [← mem_strictUpperContourSet_iff, strictUpperContourSet_example47Rel]
    simp
  · intro p q
    rw [← mem_strictUpperContourSet_iff, strictUpperContourSet_example47Rel]
    simp
  · intro _
    exact continuous_const.upperSemicontinuous
  · rw [prefMaximalSet_univ_example47Rel]
    exact univ_nonempty

/-- **Example 4.7** (on $\mathbb{R}$, with $f \equiv 0$ on $\mathbb{R} \times \mathbb{R}$):
the relation $x \succeq y \iff x = 0 \wedge y = 0$ of Remark 3.13 is non-complete on $\mathbb{R}$,
yet with $f \equiv 0$ on $\mathbb{R} \times \mathbb{R}$ and $L = 1$ satisfies all algorithm
conditions `IsPlastriaDescentSetup`. -/
theorem isPlastriaDescentSetup_example47_real :
    let R : ℝ → ℝ → Prop := fun x y ↦ x = 0 ∧ y = 0
    (¬ ∀ x y : ℝ, R x y ∨ R y x) ∧ IsPlastriaDescentSetup R (fun _ _ ↦ 0) 1 := by
  intro R
  have hU : ∀ x : ℝ, strictUpperContourSet R x = ∅ := fun x ↦ by
    ext y
    simp only [mem_strictUpperContourSet_iff, strictPart_iff, R, mem_empty_iff_false, iff_false]
    rintro ⟨⟨rfl, rfl⟩, hnot⟩
    exact hnot ⟨rfl, rfl⟩
  have hmax : prefMaximalSet univ R = univ := by
    ext x
    simp only [prefMaximalSet_univ_iff, hU, mem_univ]
  refine ⟨fun hcomp ↦ ?_, ?_⟩
  · have h := hcomp 1 1
    simp only [R, one_ne_zero, and_self, or_self] at h
  · rw [isPlastriaDescentSetup_iff]
    refine ⟨fun x ↦ hU x ▸ convex_empty, fun x y ↦ by simp [hU], fun x y ↦ by simp [hU],
      ⟨zero_lt_one, fun x y ↦ by simp⟩,
      ⟨fun x y ↦ by rw [← mem_strictUpperContourSet_iff, hU]; simp,
       fun x y ↦ by rw [← mem_strictUpperContourSet_iff, hU]; simp⟩,
      fun _ ↦ continuous_const.upperSemicontinuous, by rw [hmax]; exact univ_nonempty⟩

/-! #### Theorem 4.8: Convergence of the steepest-descent algorithm -/

/-- Under `IsPlastriaDescentSetup`, every global maximal element belongs to the strict upper
contour set of every non-maximal point:
$\mathscr{ME}_\succeq(E) \subseteq U_R^s(x)$ whenever $x \notin \mathscr{ME}_\succeq(E)$. -/
theorem IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ} (hsetup : IsPlastriaDescentSetup R f L)
    {x xHat : E} (hx : x ∉ prefMaximalSet univ R) (hxHat : xHat ∈ prefMaximalSet univ R) :
    xHat ∈ strictUpperContourSet R x := by
  obtain ⟨_, ha, hb, _, hd, _, _⟩ : IsPlastriaDescentSetup R f L := hsetup
  obtain ⟨y, hy⟩ := nonempty_iff_ne_empty.mpr (mt (prefMaximalSet_univ_iff).mpr hx)
  have hfy_xHat : f x xHat < f y xHat :=
    (hd.1 y x).mp (mem_strictUpperContourSet_iff.mp hy) xHat
  have hnot_strict : ¬ StrictPart R y xHat :=
    (mem_prefMaximalSet_iff.mp hxHat).2 y (mem_univ y)
  have hfy_nonpos : f y xHat ≤ 0 := not_lt.mp (mt (hb y xHat).mp hnot_strict)
  exact (ha x xHat).mp (lt_of_lt_of_le hfy_xHat hfy_nonpos)

private lemma plastriaDescent_summable_step_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    {x : ℕ → E} {θ : ℕ → ℝ} {xStar : ℕ → E}
    (hL : 0 < L) (hseq : IsPlastriaDescentSeq R f L x θ xStar) :
    Summable (fun k ↦ ‖x (k + 1) - x k‖ ^ 2) := by
  obtain ⟨hstep, hθ_pos, _, hθ_sq, _, hxStar_norm⟩ := hseq
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun k ↦ ?_) (hθ_sq.mul_left (L ^ 2))
  have hdiff : x (k + 1) - x k = - (θ k • xStar k) := by
    rw [hstep k]
    abel
  rw [hdiff, norm_neg, norm_smul, Real.norm_of_nonneg (hθ_pos k).le]
  calc
    (θ k * ‖xStar k‖) ^ 2 = θ k ^ 2 * ‖xStar k‖ ^ 2 := by ring
    _ ≤ θ k ^ 2 * L ^ 2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by
        rw [abs_of_nonneg (norm_nonneg _), abs_of_pos hL]
        exact hxStar_norm k)) (sq_nonneg _)
    _ = L ^ 2 * θ k ^ 2 := by ring

private lemma plastriaDescent_norm_sub_sq_eq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {x x' xStar : E} {θ : ℝ} (hstep : x' = x - θ • xStar) (u : E) :
    ‖x' - u‖ ^ 2 = ‖x - u‖ ^ 2 + ‖x' - x‖ ^ 2 + 2 * θ * ⟪xStar, u - x⟫_ℝ := by
  have hsub1 : x' - u = (x - u) - θ • xStar := by
    rw [hstep]
    abel
  have hsub2 : x' - x = - (θ • xStar) := by
    rw [hstep]
    abel
  rw [hsub1, hsub2, norm_sub_sq_real, norm_neg, real_inner_smul_right]
  have hsym : ⟪x - u, xStar⟫_ℝ = - ⟪xStar, u - x⟫_ℝ := by
    rw [real_inner_comm]
    have hneg : x - u = - (u - x) := (neg_sub u x).symm
    rw [hneg, inner_neg_right]
  rw [hsym]
  ring

/-- Every non-terminating sequence generated by the steepest-descent algorithm is quasi-Fejér
monotone with respect to $\mathscr{ME}_\succeq(E)$. -/
theorem IsPlastriaDescentSeq.isQuasiFejerMonotone_prefMaximalSet
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    {x : ℕ → E} {θ : ℕ → ℝ} {xStar : ℕ → E}
    (hsetup : IsPlastriaDescentSetup R f L) (hseq : IsPlastriaDescentSeq R f L x θ xStar)
    (hnonmax : ∀ k : ℕ, x k ∉ prefMaximalSet univ R) :
    Optimization.IsQuasiFejerMonotone (prefMaximalSet univ R) x := by
  obtain ⟨_, ha, _, ⟨hL, _⟩, _, _, _⟩ := id hsetup
  obtain ⟨hstep, hθ_pos, _, _, hxStar_mem, _⟩ := id hseq
  have hsum_step := plastriaDescent_summable_step_sq hL hseq
  rw [Optimization.isQuasiFejerMonotone_iff]
  intro xHat hxHat
  refine ⟨fun k ↦ ‖x (k + 1) - x k‖ ^ 2, fun _ ↦ sq_nonneg _, hsum_step, fun k ↦ ?_⟩
  have hxHat_U : xHat ∈ strictUpperContourSet R (x k) :=
    IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet
      hsetup (hnonmax k) hxHat
  have hinner_le : ⟪xStar k, xHat - x k⟫_ℝ ≤ f (x k) xHat :=
    mem_plastriaNormalCone_iff.mp (hxStar_mem k) xHat hxHat_U
  have hf_neg : f (x k) xHat < 0 := (ha (x k) xHat).mpr hxHat_U
  have hid := plastriaDescent_norm_sub_sq_eq (hstep k) xHat
  have hneg_term : 2 * θ k * ⟪xStar k, xHat - x k⟫_ℝ ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (by linarith [hθ_pos k]) (hinner_le.trans hf_neg.le)
  linarith

private lemma plastriaDescent_summable_theta_mul_neg_f
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    {x : ℕ → E} {θ : ℕ → ℝ} {xStar : ℕ → E}
    (hsetup : IsPlastriaDescentSetup R f L) (hseq : IsPlastriaDescentSeq R f L x θ xStar)
    (hnonmax : ∀ k : ℕ, x k ∉ prefMaximalSet univ R)
    {xHat : E} (hxHat : xHat ∈ prefMaximalSet univ R) :
    Summable (fun k ↦ θ k * (- f (x k) xHat)) := by
  obtain ⟨_, ha, _, ⟨hL, _⟩, _, _, _⟩ := id hsetup
  obtain ⟨hstep, hθ_pos, _, _, hxStar_mem, _⟩ := id hseq
  have hsum_step := plastriaDescent_summable_step_sq hL hseq
  have hterm_nonneg : ∀ k : ℕ, 0 ≤ 2 * θ k * (- f (x k) xHat) := by
    intro k
    have hxHat_U := IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet
      hsetup (hnonmax k) hxHat
    have hf_neg : f (x k) xHat < 0 := (ha (x k) xHat).mpr hxHat_U
    exact mul_nonneg (by linarith [hθ_pos k]) (neg_nonneg.mpr hf_neg.le)
  have hterm_le : ∀ k : ℕ,
      2 * θ k * (- f (x k) xHat) ≤
        (‖x k - xHat‖ ^ 2 - ‖x (k + 1) - xHat‖ ^ 2) + ‖x (k + 1) - x k‖ ^ 2 := by
    intro k
    have hxHat_U := IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet
      hsetup (hnonmax k) hxHat
    have hinner_le : ⟪xStar k, xHat - x k⟫_ℝ ≤ f (x k) xHat :=
      mem_plastriaNormalCone_iff.mp (hxStar_mem k) xHat hxHat_U
    have hid := plastriaDescent_norm_sub_sq_eq (hstep k) xHat
    have hmul_le : 2 * θ k * ⟪xStar k, xHat - x k⟫_ℝ ≤ 2 * θ k * f (x k) xHat :=
      mul_le_mul_of_nonneg_left hinner_le (by linarith [hθ_pos k])
    linarith
  have hsum2 : Summable (fun k ↦ 2 * θ k * (- f (x k) xHat)) := by
    refine summable_of_sum_range_le
      (c := ‖x 0 - xHat‖ ^ 2 + ∑' k, ‖x (k + 1) - x k‖ ^ 2) hterm_nonneg fun N ↦ ?_
    calc
      ∑ k ∈ Finset.range N, 2 * θ k * (- f (x k) xHat)
        ≤ ∑ k ∈ Finset.range N,
            ((‖x k - xHat‖ ^ 2 - ‖x (k + 1) - xHat‖ ^ 2) + ‖x (k + 1) - x k‖ ^ 2) :=
          Finset.sum_le_sum fun k _ ↦ hterm_le k
      _ = (∑ k ∈ Finset.range N, (‖x k - xHat‖ ^ 2 - ‖x (k + 1) - xHat‖ ^ 2)) +
            ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 := Finset.sum_add_distrib
      _ = (‖x 0 - xHat‖ ^ 2 - ‖x N - xHat‖ ^ 2) +
            ∑ k ∈ Finset.range N, ‖x (k + 1) - x k‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun k ↦ ‖x k - xHat‖ ^ 2) N]
      _ ≤ ‖x 0 - xHat‖ ^ 2 + ∑' k, ‖x (k + 1) - x k‖ ^ 2 := by
          linarith [sq_nonneg ‖x N - xHat‖,
            hsum_step.sum_le_tsum (Finset.range N) (fun _ _ ↦ sq_nonneg _)]
  have hdiv : (fun k ↦ θ k * (- f (x k) xHat)) =
      fun k ↦ (1 / 2 : ℝ) * (2 * θ k * (- f (x k) xHat)) := by
    ext k
    ring
  rw [hdiv]
  exact hsum2.mul_left (1 / 2)

private lemma sum_Ico_eq_sum_range_add {α : Type*} [AddCommMonoid α] (g : ℕ → α) (k₀ d : ℕ) :
    ∑ j ∈ Finset.Ico k₀ (k₀ + d), g j = ∑ i ∈ Finset.range d, g (i + k₀) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d), Finset.sum_range_succ, ih,
      add_comm d k₀]

private lemma plastriaDescent_nonneg_f_of_subseq_tendsto
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {R : E → E → Prop} {f : E → E → ℝ} {L : ℝ}
    {x : ℕ → E} {θ : ℕ → ℝ} {xStar : ℕ → E}
    (hsetup : IsPlastriaDescentSetup R f L) (hseq : IsPlastriaDescentSeq R f L x θ xStar)
    (hnonmax : ∀ k : ℕ, x k ∉ prefMaximalSet univ R)
    {xHat x₀ : E} (hxHat : xHat ∈ prefMaximalSet univ R)
    {φ : ℕ → ℕ} (hφ : StrictMono φ) (hlim : Tendsto (x ∘ φ) atTop (𝓝 x₀)) :
    0 ≤ f x₀ xHat := by
  by_contra hlt0
  push Not at hlt0
  have hsum_f := plastriaDescent_summable_theta_mul_neg_f hsetup hseq hnonmax hxHat
  obtain ⟨_, ha, _, ⟨hL, _⟩, _, he, _⟩ := id hsetup
  obtain ⟨hstep, hθ_pos, hθ_not_sum, _, _, hxStar_norm⟩ :
    IsPlastriaDescentSeq R f L x θ xStar := hseq
  let δ : ℝ := - f x₀ xHat / 2
  have hδ_pos : 0 < δ := by
    dsimp [δ]
    linarith
  have hU_open : IsOpen {z : E | f z xHat < - δ} :=
    upperSemicontinuous_iff_isOpen_preimage.mp (he xHat) (- δ)
  have hx₀_U : x₀ ∈ {z : E | f z xHat < - δ} := by
    simp only [mem_ofPred_eq]
    dsimp [δ]
    linarith
  obtain ⟨r, hr_pos, hr_ball⟩ := Metric.isOpen_iff.mp hU_open x₀ hx₀_U
  let B : ℝ := δ * (r / (2 * L))
  have hB_pos : 0 < B := by
    dsimp [B]
    positivity
  have hnonneg_f : ∀ k : ℕ, 0 ≤ θ k * (- f (x k) xHat) := fun k ↦
    mul_nonneg (hθ_pos k).le (by
      have hxHat_U := IsPlastriaDescentSetup.mem_strictUpperContourSet_of_not_mem_prefMaximalSet
        hsetup (hnonmax k) hxHat
      exact neg_nonneg.mpr ((ha (x k) xHat).mpr hxHat_U).le)
  have htail : Tendsto (fun n ↦ ∑' k, θ (k + n) * (- f (x (k + n)) xHat)) atTop (𝓝 0) := by
    have hsplit : (fun n ↦ ∑' k, θ (k + n) * (- f (x (k + n)) xHat)) =
        fun n ↦ (∑' k, θ k * (- f (x k) xHat)) -
          ∑ k ∈ Finset.range n, θ k * (- f (x k) xHat) := by
      ext n
      linarith [hsum_f.sum_add_tsum_nat_add n]
    rw [hsplit]
    simpa only [sub_self] using
      (tendsto_const_nhds (x := ∑' k, θ k * (- f (x k) xHat))).sub hsum_f.tendsto_sum_tsum_nat
  obtain ⟨N₀, hN₀⟩ := eventually_atTop.mp (htail.eventually (gt_mem_nhds hB_pos))
  obtain ⟨M₁, hM₁⟩ :=
    eventually_atTop.mp (hlim.eventually (Metric.ball_mem_nhds x₀ (half_pos hr_pos)))
  let m : ℕ := max M₁ N₀
  have hφ_ge : N₀ ≤ φ m := le_trans (le_max_right M₁ N₀) (hφ.id_le m)
  let k₀ : ℕ := φ m
  have hk₀_ball : x k₀ ∈ Metric.ball x₀ (r / 2) := hM₁ m (le_max_left M₁ N₀)
  by_cases hall : ∀ k : ℕ, k₀ ≤ k → x k ∈ Metric.ball x₀ r
  · have hle_shift : ∀ k : ℕ, δ * θ (k + k₀) ≤ θ (k + k₀) * (- f (x (k + k₀)) xHat) := by
      intro k
      have hk_U : x (k + k₀) ∈ {z : E | f z xHat < - δ} :=
        hr_ball (hall (k + k₀) (Nat.le_add_left k₀ k))
      simp only [mem_ofPred_eq] at hk_U
      calc
        δ * θ (k + k₀) = θ (k + k₀) * δ := mul_comm _ _
        _ ≤ θ (k + k₀) * (- f (x (k + k₀)) xHat) :=
          mul_le_mul_of_nonneg_left (by linarith) (hθ_pos (k + k₀)).le
    have hsum_shift : Summable (fun k ↦ θ (k + k₀)) := by
      have hsum_δ : Summable (fun k ↦ δ * θ (k + k₀)) :=
        Summable.of_nonneg_of_le (fun k ↦ mul_nonneg hδ_pos.le (hθ_pos (k + k₀)).le)
          hle_shift ((summable_nat_add_iff k₀).mpr hsum_f)
      have hdiv : (fun k ↦ θ (k + k₀)) = fun k ↦ δ⁻¹ * (δ * θ (k + k₀)) := by
        ext k
        field_simp [hδ_pos.ne']
      rw [hdiv]
      exact hsum_δ.mul_left δ⁻¹
    exact hθ_not_sum ((summable_nat_add_iff k₀).mp hsum_shift)
  · push Not at hall
    classical
    let k₁ : ℕ := Nat.find hall
    have hk₁_spec : k₀ ≤ k₁ ∧ x k₁ ∉ Metric.ball x₀ r := Nat.find_spec hall
    have hk₀_lt_k₁ : k₀ < k₁ := by
      refine lt_of_le_of_ne hk₁_spec.1 fun h ↦ ?_
      rw [← h] at hk₁_spec
      exact hk₁_spec.2 (Metric.ball_subset_ball (by linarith) hk₀_ball)
    have hstep_dist : ∀ j : ℕ, dist (x (j + 1)) (x j) ≤ L * θ j := by
      intro j
      rw [dist_eq_norm, hstep j, sub_sub_cancel_left, norm_neg, norm_smul,
        Real.norm_of_nonneg (hθ_pos j).le, mul_comm L (θ j)]
      exact mul_le_mul_of_nonneg_left (hxStar_norm j) (hθ_pos j).le
    have htri : ∀ d : ℕ, dist (x (k₀ + d)) (x k₀) ≤
        ∑ j ∈ Finset.Ico k₀ (k₀ + d), dist (x (j + 1)) (x j) := by
      intro d
      induction d with
      | zero => simp
      | succ d ih =>
        rw [Nat.add_succ, Finset.sum_Ico_succ_top (Nat.le_add_right k₀ d)]
        exact (dist_triangle (x (k₀ + d + 1)) (x (k₀ + d)) (x k₀)).trans
          (by linarith)
    have hk₁_eq : k₀ + (k₁ - k₀) = k₁ := Nat.add_sub_of_le hk₁_spec.1
    have hdist_k₁ : r ≤ dist (x k₁) x₀ := by
      simpa only [Metric.mem_ball, not_lt] using hk₁_spec.2
    have hdist_k₀ : dist (x k₀) x₀ < r / 2 := Metric.mem_ball.mp hk₀_ball
    have hsum_dist : r / 2 < ∑ j ∈ Finset.Ico k₀ k₁, L * θ j := by
      have h1 : dist (x k₁) x₀ ≤ dist (x k₁) (x k₀) + dist (x k₀) x₀ :=
        dist_triangle (x k₁) (x k₀) x₀
      have h2 : dist (x k₁) (x k₀) ≤ ∑ j ∈ Finset.Ico k₀ k₁, dist (x (j + 1)) (x j) := by
        have h := htri (k₁ - k₀)
        rwa [hk₁_eq] at h
      have h3 : ∑ j ∈ Finset.Ico k₀ k₁, dist (x (j + 1)) (x j) ≤
          ∑ j ∈ Finset.Ico k₀ k₁, L * θ j :=
        Finset.sum_le_sum fun j _ ↦ hstep_dist j
      linarith
    have hsum_θ : r / (2 * L) < ∑ j ∈ Finset.Ico k₀ k₁, θ j := by
      rw [← Finset.mul_sum] at hsum_dist
      rw [div_lt_iff₀ (by linarith)]
      linarith
    have hsum_lower : B < ∑ j ∈ Finset.Ico k₀ k₁, θ j * (- f (x j) xHat) := by
      calc
        B = δ * (r / (2 * L)) := rfl
        _ < δ * ∑ j ∈ Finset.Ico k₀ k₁, θ j := mul_lt_mul_of_pos_left hsum_θ hδ_pos
        _ = ∑ j ∈ Finset.Ico k₀ k₁, δ * θ j := Finset.mul_sum _ _ _
        _ ≤ ∑ j ∈ Finset.Ico k₀ k₁, θ j * (- f (x j) xHat) := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [Finset.mem_Ico] at hj
          have hj_ball : x j ∈ Metric.ball x₀ r := by
            by_contra hj_not
            exact Nat.find_min hall hj.2 ⟨hj.1, hj_not⟩
          have hj_U := hr_ball hj_ball
          simp only [mem_ofPred_eq] at hj_U
          calc
            δ * θ j = θ j * δ := mul_comm _ _
            _ ≤ θ j * (- f (x j) xHat) := mul_le_mul_of_nonneg_left (by linarith) (hθ_pos j).le
    have hsum_upper : ∑ j ∈ Finset.Ico k₀ k₁, θ j * (- f (x j) xHat) < B := by
      have hshift_eq : ∑ j ∈ Finset.Ico k₀ k₁, θ j * (- f (x j) xHat) =
          ∑ i ∈ Finset.range (k₁ - k₀), θ (i + k₀) * (- f (x (i + k₀)) xHat) := by
        calc
          ∑ j ∈ Finset.Ico k₀ k₁, θ j * (- f (x j) xHat)
            = ∑ j ∈ Finset.Ico k₀ (k₀ + (k₁ - k₀)), θ j * (- f (x j) xHat) := by rw [hk₁_eq]
          _ = ∑ i ∈ Finset.range (k₁ - k₀), θ (i + k₀) * (- f (x (i + k₀)) xHat) :=
              sum_Ico_eq_sum_range_add (fun j ↦ θ j * (- f (x j) xHat)) k₀ (k₁ - k₀)
      rw [hshift_eq]
      have hsum_k₀ : Summable (fun i ↦ θ (i + k₀) * (- f (x (i + k₀)) xHat)) :=
        (summable_nat_add_iff k₀).mpr hsum_f
      have hle_tsum := hsum_k₀.sum_le_tsum (Finset.range (k₁ - k₀)) fun i _ ↦ hnonneg_f (i + k₀)
      exact lt_of_le_of_lt hle_tsum (hN₀ k₀ hφ_ge)
    linarith

/-- **Theorem 4.8**: Under `IsPlastriaDescentSetup`, any non-terminating sequence generated by
the steepest-descent algorithm on $\mathbb{R}^n$ (`EuclideanSpace ℝ (Fin n)`) converges to a
global maximal element $\hat{x} \in \mathscr{ME}_\succeq(\mathbb{R}^n)$. -/
theorem plastriaDescent_tendsto {n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {θ : ℕ → ℝ}
    {xStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hsetup : IsPlastriaDescentSetup R f L) (hseq : IsPlastriaDescentSeq R f L x θ xStar)
    (hnonmax : ∀ k : ℕ, x k ∉ prefMaximalSet univ R) :
    ∃ xHat ∈ prefMaximalSet univ R, Tendsto x atTop (𝓝 xHat) := by
  have hC : (prefMaximalSet univ R).Nonempty := hsetup.2.2.2.2.2.2
  obtain ⟨xHat₀, hxHat₀⟩ := id hC
  have hqf : Optimization.IsQuasiFejerMonotone (prefMaximalSet univ R) x :=
    hseq.isQuasiFejerMonotone_prefMaximalSet hsetup hnonmax
  refine quasiFejerMonotone_exists_tendsto_euclideanSpace hC hqf fun x₀ hx₀ ↦ ?_
  rw [Optimization.mem_weakSeqClusterSet_iff] at hx₀
  obtain ⟨φ, hφ, hweak_φ⟩ := hx₀
  have hlim_φ : Tendsto (x ∘ φ) atTop (𝓝 x₀) :=
    tendsto_euclideanSpace_of_tendsto_toWeakSpace hweak_φ
  have hf_nonneg : 0 ≤ f x₀ xHat₀ :=
    plastriaDescent_nonneg_f_of_subseq_tendsto hsetup hseq hnonmax hxHat₀ hφ hlim_φ
  by_contra hx₀_not_max
  obtain ⟨z, hz⟩ := nonempty_iff_ne_empty.mpr (mt (prefMaximalSet_univ_iff).mpr hx₀_not_max)
  have hfz : f x₀ xHat₀ < f z xHat₀ :=
    (hsetup.2.2.2.2.1.1 z x₀).mp (mem_strictUpperContourSet_iff.mp hz) xHat₀
  have hz_strict_xHat₀ : StrictPart R z xHat₀ :=
    (hsetup.2.2.1 z xHat₀).mp (lt_of_le_of_lt hf_nonneg hfz)
  exact (mem_prefMaximalSet_iff.mp hxHat₀).2 z (mem_univ z) hz_strict_xHat₀

/-- **Unconditional dichotomy for Theorem 4.8**: Every sequence generated by the steepest-descent
algorithm on $\mathbb{R}^n$ either hits a global maximal element at some finite iterate $k$ or
converges to a global maximal element $\hat{x} \in \mathscr{ME}_\succeq(\mathbb{R}^n)$. -/
theorem plastriaDescent_dichotomy {n : ℕ}
    {R : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → Prop}
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ} {L : ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {θ : ℕ → ℝ}
    {xStar : ℕ → EuclideanSpace ℝ (Fin n)}
    (hsetup : IsPlastriaDescentSetup R f L) (hseq : IsPlastriaDescentSeq R f L x θ xStar) :
    (∃ k : ℕ, x k ∈ prefMaximalSet univ R) ∨
      (∃ xHat ∈ prefMaximalSet univ R, Tendsto x atTop (𝓝 xHat)) := by
  by_cases hhit : ∃ k : ℕ, x k ∈ prefMaximalSet univ R
  · exact Or.inl hhit
  · push Not at hhit
    exact Or.inr (plastriaDescent_tendsto hsetup hseq hhit)

private lemma harmonic_step_props :
    let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
    (∀ k : ℕ, 0 < θ k) ∧ ¬ Summable θ ∧ Summable (fun k ↦ θ k ^ 2) := by
  intro θ
  refine ⟨fun k ↦ by dsimp [θ]; positivity, fun hsum ↦ ?_, ?_⟩
  · have hshift : Summable (fun k : ℕ ↦ 1 / (k : ℝ)) := by
      rw [← summable_nat_add_iff 1]
      convert hsum using 1
      ext k
      simp [θ, Nat.cast_add]
    exact Real.not_summable_one_div_natCast hshift
  · have hp : Summable (fun k : ℕ ↦ 1 / (k : ℝ) ^ (2 : ℕ)) := by
      simpa only [one_div] using Real.summable_nat_pow_inv.mpr (by norm_num : 1 < 2)
    rw [← summable_nat_add_iff 1] at hp
    convert hp using 1
    ext k
    simp [θ, Nat.cast_add]

/-- **Counterexample to $x_k^* \ne 0$ alone**: If maximal iterates
$x_k \in \mathscr{ME}_\succeq(\mathbb{R}^n)$ are allowed, then requiring $x_k^* \ne 0$ for all $k$
does not guarantee convergence: for $u \equiv 0$ on $\mathbb{R}^1$ (`EuclideanSpace ℝ (Fin 1)`),
$x_0 = 0$, $x_k^* = 1$, and $\theta_k = 1 / (k + 1)$, all algorithm assumptions hold and
$x_k^* \ne 0$ for all $k$, yet $\{x_k\}$ diverges. -/
theorem exists_plastriaDescentSeq_ne_zero_not_tendsto :
    ∃ (R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) (L : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (θ : ℕ → ℝ)
      (xStar : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsPlastriaDescentSetup R f L ∧
      IsPlastriaDescentSeq R f L x θ xStar ∧
      (∀ k : ℕ, xStar k ≠ 0) ∧
      ¬ ∃ xHat : EuclideanSpace ℝ (Fin 1), Tendsto x atTop (𝓝 xHat) := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun _ ↦ 0
  let R := utilityRel u
  let f := utilityDiffFunc u
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let xStar : ℕ → EuclideanSpace ℝ (Fin 1) := fun _ ↦ !₂[(1 : ℝ)]
  let x : ℕ → EuclideanSpace ℝ (Fin 1) := fun k ↦ !₂[- ∑ j ∈ Finset.range k, θ j]
  have hmax : prefMaximalSet univ R = univ := by
    ext p
    simp [prefMaximalSet_univ_iff, R, u]
  have hsetup : IsPlastriaDescentSetup R f 1 := by
    rw [isPlastriaDescentSetup_iff]
    refine ⟨?_, ?_, ?_, ⟨zero_lt_one, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
    · intro p
      have hU_empty : strictUpperContourSet R p = ∅ := by
        ext q
        simp [R, u]
      rw [hU_empty]
      exact convex_empty
    · intro p q
      simp [f, R, u]
    · intro p q
      simp [f, R, u]
    · intro p q
      simp [f, u, norm_nonneg]
    · intro p q
      simp [f, R, u]
    · intro p q
      simp [f, R, u]
    · intro _
      simp only [f, u]
      exact continuous_const.upperSemicontinuous
    · rw [hmax]
      exact univ_nonempty
  obtain ⟨hθ_pos, hθ_not_sum, hθ_sq⟩ := harmonic_step_props
  have hseq : IsPlastriaDescentSeq R f 1 x θ xStar := by
    rw [isPlastriaDescentSeq_iff]
    refine ⟨fun k ↦ ?_, hθ_pos, hθ_not_sum, hθ_sq, fun k ↦ ?_, fun k ↦ ?_⟩
    · ext i
      fin_cases i
      simp only [x, xStar, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_range_succ]
      change - (∑ j ∈ Finset.range k, θ j + θ k) = - ∑ j ∈ Finset.range k, θ j - θ k * 1
      ring
    · rw [plastriaNormalCone_of_mem_prefMaximalSet_univ (by rw [hmax]; exact mem_univ (x k))]
      exact mem_univ _
    · dsimp [xStar]
      rw [EuclideanSpace.norm_eq]
      simp
  have hxStar_ne : ∀ k : ℕ, xStar k ≠ 0 := by
    intro k h0
    have h1 : (xStar k) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) h0
    change (1 : ℝ) = 0 at h1
    norm_num at h1
  refine ⟨R, f, 1, x, θ, xStar, hsetup, hseq, hxStar_ne, ?_⟩
  rintro ⟨xHat, hlim⟩
  have hlim0 : Tendsto (fun k ↦ (x k) 0) atTop (𝓝 (xHat 0)) :=
    (PiLp.continuous_apply 2 (fun _ : Fin 1 ↦ ℝ) 0).continuousAt.tendsto.comp hlim
  have hlim_sum : Tendsto (fun k ↦ ∑ j ∈ Finset.range k, θ j) atTop (𝓝 (- xHat 0)) := by
    have hneg := hlim0.neg
    simpa only [x, Matrix.cons_val_zero, neg_neg] using hneg
  have hmono : Monotone (fun k ↦ ∑ j ∈ Finset.range k, θ j) :=
    monotone_nat_of_le_succ fun k ↦ by
      rw [Finset.sum_range_succ]
      linarith [hθ_pos k]
  exact hθ_not_sum (summable_of_sum_range_le (fun k ↦ (hθ_pos k).le) fun n ↦
    hmono.ge_of_tendsto hlim_sum n)

/-! #### Remark 4.9: Quasiconcave Lipschitz utility functions -/

/-- **Remark 4.9**: If $u : E \to \mathbb{R}$ is quasiconcave, globally $L$-Lipschitz with
$L > 0$, and attains a global maximum on $E$, then $R_u(x, y) \iff u(y) \le u(x)$ and
$f_u(x, y) = u(x) - u(y)$ satisfy all assumptions `IsPlastriaDescentSetup` of the algorithm. -/
theorem isPlastriaDescentSetup_utility {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u : E → ℝ} (hqc : QuasiconcaveOn ℝ univ u) {L : ℝ} (hL : 0 < L)
    (hlip : LipschitzWith ⟨L, hL.le⟩ u) (hmax : ∃ x₀ : E, ∀ y : E, u y ≤ u x₀) :
    IsPlastriaDescentSetup (utilityRel u) (utilityDiffFunc u) L := by
  rw [isPlastriaDescentSetup_iff]
  refine ⟨?_, ?_, ?_, ⟨hL, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro x y₁ hy₁ y₂ hy₂ a b ha hb hab
    simp only [strictUpperContourSet_utilityRel, mem_ofPred_eq] at hy₁ hy₂ ⊢
    let c : ℝ := min (u y₁) (u y₂)
    have hc_gt : u x < c := lt_min hy₁ hy₂
    have hy₁_c : y₁ ∈ univ ∩ {z : E | c ≤ u z} :=
      ⟨mem_univ _, show c ≤ u y₁ from min_le_left _ _⟩
    have hy₂_c : y₂ ∈ univ ∩ {z : E | c ≤ u z} :=
      ⟨mem_univ _, show c ≤ u y₂ from min_le_right _ _⟩
    have hcomb := hqc c hy₁_c hy₂_c ha hb hab
    exact lt_of_lt_of_le hc_gt hcomb.2
  · intro x y
    simp only [utilityDiffFunc_apply, sub_lt_zero, strictUpperContourSet_utilityRel, mem_ofPred_eq]
  · intro x y
    simp only [utilityDiffFunc_apply, sub_pos, strictUpperContourSet_utilityRel, mem_ofPred_eq]
  · exact (utilityDiffFunc_abs_le_iff_lipschitz u hL).mpr hlip
  · intro x y
    simp only [strictPart_utilityRel_iff, utilityDiffFunc_apply]
    exact ⟨fun h _ ↦ sub_lt_sub_right h _, fun h ↦ by linarith [h 0]⟩
  · intro x y
    simp only [strictPart_utilityRel_iff, utilityDiffFunc_apply]
    exact ⟨fun h ↦ ⟨0, sub_lt_sub_right h (u 0)⟩, fun ⟨z, hz⟩ ↦ by linarith⟩
  · intro y
    exact (hlip.continuous.sub continuous_const).upperSemicontinuous
  · obtain ⟨x₀, hx₀⟩ := hmax
    refine ⟨x₀, mem_prefMaximalSet_iff.mpr ⟨mem_univ x₀, fun y _ ↦ ?_⟩⟩
    rw [strictPart_utilityRel_iff]
    exact not_lt_of_ge (hx₀ y)

/-- Specialization of `isPlastriaDescentSetup_utility` to $\mathbb{R}^n$
(`EuclideanSpace ℝ (Fin n)`). -/
theorem isPlastriaDescentSetup_utility_euclideanSpace {n : ℕ}
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hqc : QuasiconcaveOn ℝ univ u) {L : ℝ} (hL : 0 < L)
    (hlip : LipschitzWith ⟨L, hL.le⟩ u)
    (hmax : ∃ x₀ : EuclideanSpace ℝ (Fin n), ∀ y : EuclideanSpace ℝ (Fin n), u y ≤ u x₀) :
    IsPlastriaDescentSetup (utilityRel u) (utilityDiffFunc u) L :=
  isPlastriaDescentSetup_utility hqc hL hlip hmax

private noncomputable def descentWitnessCoord : ℕ → ℝ
  | 0 => Real.sqrt 2
  | k + 1 =>
    descentWitnessCoord k -
      (1 / ((k : ℝ) + 1)) * (if 0 ≤ descentWitnessCoord k then 1 else -1)

private lemma descentWitnessCoord_ne_zero (k : ℕ) : descentWitnessCoord k ≠ 0 := by
  have hrat : ∀ n : ℕ, ∃ q : ℚ, descentWitnessCoord n = Real.sqrt 2 + (q : ℝ) := by
    intro n
    induction n with
    | zero => exact ⟨0, by simp [descentWitnessCoord]⟩
    | succ n ih =>
      obtain ⟨q, hq⟩ := ih
      simp only [descentWitnessCoord, hq]
      split_ifs
      · refine ⟨q - 1 / ((n : ℚ) + 1), ?_⟩
        push_cast
        ring
      · refine ⟨q + 1 / ((n : ℚ) + 1), ?_⟩
        push_cast
        ring
  obtain ⟨q, hq⟩ := hrat k
  intro h0
  exact irrational_sqrt_two ⟨-q, by push_cast; linarith⟩

/-- **Non-vacuity witness for Theorem 4.8**: For $u(p) = -|p_0|$ on $\mathbb{R}^1$
(`EuclideanSpace ℝ (Fin 1)`), $L = 1$, $x_0 = (\sqrt{2})$, $\theta_k = 1 / (k + 1)$, and
$x_k^* = \mathrm{sgn}(x_k) \in \{\pm 1\}$, all hypotheses of `plastriaDescent_tendsto`
(`IsPlastriaDescentSetup`, `IsPlastriaDescentSeq`, and non-termination
$\forall k,\, x_k \notin \mathscr{ME}_\succeq(\mathbb{R}^1)$) hold simultaneously with unique
global maximum $\mathscr{ME}_\succeq(\mathbb{R}^1) = \{0\}$ and $x_k \to 0$. -/
theorem exists_nondegenerate_plastriaDescent_witness :
    ∃ (R : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → Prop)
      (f : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) → ℝ) (L : ℝ)
      (x : ℕ → EuclideanSpace ℝ (Fin 1)) (θ : ℕ → ℝ)
      (xStar : ℕ → EuclideanSpace ℝ (Fin 1)),
      IsPlastriaDescentSetup R f L ∧
      IsPlastriaDescentSeq R f L x θ xStar ∧
      (∀ k : ℕ, x k ∉ prefMaximalSet univ R) ∧
      prefMaximalSet univ R = {0} ∧
      (strictUpperContourSet R (x 0)).Nonempty ∧
      Tendsto x atTop (𝓝 0) := by
  let u : EuclideanSpace ℝ (Fin 1) → ℝ := fun p ↦ - |p 0|
  let R := utilityRel u
  let f := utilityDiffFunc u
  let θ : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 1)
  let x : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ descentWitnessCoord k)
  let xStar : ℕ → EuclideanSpace ℝ (Fin 1) :=
    fun k ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ if 0 ≤ descentWitnessCoord k then (1 : ℝ) else -1)
  have hqc : QuasiconcaveOn ℝ univ u := by
    intro c y₁ hy₁ y₂ hy₂ a b ha hb hab
    refine ⟨mem_univ _, ?_⟩
    have h1 : |y₁ 0| ≤ -c := by linarith [hy₁.2]
    have h2 : |y₂ 0| ≤ -c := by linarith [hy₂.2]
    have hcomb : |(a • y₁ + b • y₂) 0| ≤ -c := by
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      calc
        |a * y₁ 0 + b * y₂ 0| ≤ |a * y₁ 0| + |b * y₂ 0| := abs_add_le _ _
        _ = a * |y₁ 0| + b * |y₂ 0| := by
          rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * (-c) + b * (-c) :=
          add_le_add (mul_le_mul_of_nonneg_left h1 ha) (mul_le_mul_of_nonneg_left h2 hb)
        _ = (a + b) * (-c) := by ring
        _ = -c := by rw [hab, one_mul]
    change c ≤ - |(a • y₁ + b • y₂) 0|
    linarith
  have hlip : LipschitzWith ⟨1, zero_le_one⟩ u := by
    rw [← utilityDiffFunc_abs_le_iff_lipschitz u zero_lt_one]
    intro p q
    simp only [utilityDiffFunc_apply, u, one_mul]
    have hdiff : - |p 0| - (- |q 0|) = |q 0| - |p 0| := by ring
    rw [hdiff]
    calc
      |(|q 0| - |p 0|)| ≤ |q 0 - p 0| := abs_abs_sub_abs_le_abs_sub (q 0) (p 0)
      _ = ‖(p - q) 0‖ := by rw [Real.norm_eq_abs, PiLp.sub_apply, abs_sub_comm]
      _ ≤ ‖p - q‖ := PiLp.norm_apply_le (p - q) 0
  have hsetup : IsPlastriaDescentSetup R f 1 :=
    isPlastriaDescentSetup_utility_euclideanSpace hqc zero_lt_one hlip
      ⟨0, fun y ↦ by simp [u]⟩
  have hmax : prefMaximalSet univ R = {0} := by
    ext p
    simp only [mem_prefMaximalSet_iff, mem_univ, forall_const, true_and, R,
      strictPart_utilityRel_iff, u, neg_lt_neg_iff, not_lt, mem_singleton_iff]
    refine ⟨fun hp ↦ ?_, fun h q ↦ by subst h; simp⟩
    have h0 : |p 0| ≤ 0 := by simpa using hp 0
    have hp0 : p 0 = 0 := abs_eq_zero.mp (le_antisymm h0 (abs_nonneg _))
    ext i
    fin_cases i
    exact hp0
  have hnonmax : ∀ k : ℕ, x k ∉ prefMaximalSet univ R := by
    intro k hk
    rw [hmax, mem_singleton_iff] at hk
    have h0 : (x k) 0 = (0 : EuclideanSpace ℝ (Fin 1)) 0 :=
      congrArg (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) hk
    exact descentWitnessCoord_ne_zero k (by simpa [x] using h0)
  obtain ⟨hθ_pos, hθ_not_sum, hθ_sq⟩ := harmonic_step_props
  have hseq : IsPlastriaDescentSeq R f 1 x θ xStar := by
    rw [isPlastriaDescentSeq_iff]
    refine ⟨fun k ↦ ?_, hθ_pos, hθ_not_sum, hθ_sq, fun k ↦ ?_, fun k ↦ ?_⟩
    · ext i
      fin_cases i
      simp only [x, xStar, θ, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, descentWitnessCoord]
    · rw [plastriaNormalCone_utilityRel]
      intro y _
      rw [PiLp.inner_apply, Fin.sum_univ_one]
      simp only [x, xStar, u, PiLp.sub_apply, RCLike.inner_apply, conj_trivial]
      split_ifs with hs
      · rw [abs_of_nonneg hs]
        linarith [le_abs_self (y 0)]
      · rw [abs_of_neg (lt_of_not_ge hs)]
        linarith [neg_le_abs (y 0)]
    · rw [EuclideanSpace.norm_eq, Fin.sum_univ_one]
      simp only [xStar]
      split_ifs <;> norm_num
  have hU0 : (strictUpperContourSet R (x 0)).Nonempty := by
    refine ⟨0, ?_⟩
    simp only [R, strictUpperContourSet_utilityRel, mem_ofPred_eq, u, x, descentWitnessCoord,
      PiLp.zero_apply, abs_zero, neg_zero, neg_lt_zero]
    exact abs_pos.mpr (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  obtain ⟨xHat, hxHat_mem, hlim⟩ := plastriaDescent_tendsto hsetup hseq hnonmax
  rw [hmax, mem_singleton_iff] at hxHat_mem
  subst hxHat_mem
  exact ⟨R, f, 1, x, θ, xStar, hsetup, hseq, hnonmax, hmax, hU0, hlim⟩

end PlastriaAlgorithm

end Papers.arxiv_2301_12329
