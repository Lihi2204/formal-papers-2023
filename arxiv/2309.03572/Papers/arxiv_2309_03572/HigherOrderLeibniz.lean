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

public import Papers.arxiv_2309_03572.LeibnizCharacterization

import Mathlib.Algebra.MvPolynomial.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Geometry.Manifold.ContMDiff.Basic

/-!
# Second-Order Leibniz Operators and Exponential Bell Polynomials

This module formalizes Proposition 2 (`prop_KonMil2`) of Fechner, Gselmann, and Świątczak
(`arXiv:2309.03572`), including explicit counterexamples to its $k = 0$ subcase, the sharp
repaired $k = 0$ theorems, and the truncated exponential Bell / Faà di Bruno polynomials
$\Phi_\alpha(v, u)$ governing higher-order moment sequences on $C(\Omega, \mathbb{R})$, under
standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

* `Papers.arxiv_2309_03572.IsSecondOrderLeibnizOp`: the second-order Leibniz relation
  $T(f \cdot g) = T(f) \cdot g + f \cdot T(g) + 2 A(f) \cdot A(g)$ on $C^k(\Omega, \mathbb{R})$.
* `Papers.arxiv_2309_03572.unitIntervalOpen`, `unitIntervalMidpoint`,
  `unitIntervalOpen_isConnected`: the domain $\Omega = (0, 1) \subset \mathbb{R}$ used for
  explicit counterexamples.
* `Papers.arxiv_2309_03572.prop2_k0_counterexample_linear`,
  `Papers.arxiv_2309_03572.prop2_k0_counterexample_logSq`: explicit counterexamples on
  $C^0((0, 1))$ refuting the $k = 0$ claim of Proposition 2 that $A \equiv 0$ and
  $T(f)(x) = a(x) f(x) \ln |f(x)|$.
* `Papers.arxiv_2309_03572.secondOrderLeibnizOp_zero_of_A_eq_zero`,
  `Papers.arxiv_2309_03572.secondOrderLeibnizOp_leibnizA_iff`: sharp $k = 0$ characterization
  when $A = 0$ (recovering Proposition 2's formula) and when $A$ is a Leibniz operator.
* `Papers.arxiv_2309_03572.bellGenPoly`, `Papers.arxiv_2309_03572.bellPoly`,
  `Papers.arxiv_2309_03572.bellPoly_add`: truncated exponential Bell / Faà di Bruno
  polynomials $\Phi_\alpha(v, u)$ and their additive binomial identity.

## Source correspondence

* Section 2 (`main.tex`, lines 448–475): Proposition 2
  (`prop_KonMil2`, line 448).
* Section 2 (`main.tex`, lines 479–537): Bell polynomial
  combinatorics for Theorem 2 (`thm2`, line 479).

## Formalization Notes

See `README.md#formalization-notes`: in Proposition 2 (`prop_KonMil2`, line 471), for
$k = 0$, $A$ need not vanish and $T(f)(x)$ need not have the form $a(x) f(x) \ln |f(x)|$.
-/

@[expose] public section

namespace Papers.arxiv_2309_03572

open scoped Manifold ContDiff Topology

section Proposition2

/-- **Second-order Leibniz relation** (Proposition 2, line 451): operators
$T, A : C^k(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$ satisfy
$T(f \cdot g) = T(f) \cdot g + f \cdot T(g) + 2 A(f) \cdot A(g)$ for all
$f, g \in C^k(\Omega, \mathbb{R})$. -/
def IsSecondOrderLeibnizOp (k r : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T A : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯ → C(Ω, ℝ)) : Prop :=
  ∀ f g : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯,
    T (f * g) =
      T f * ContinuousMap.mk g g.contMDiff.continuous +
      ContinuousMap.mk f f.contMDiff.continuous * T g +
      (2 : ℝ) • (A f * A g)

theorem isSecondOrderLeibnizOp_iff (k r : ℕ)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T A : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯ → C(Ω, ℝ)) :
    IsSecondOrderLeibnizOp k r Ω T A ↔
      ∀ (f g : C^k⟮𝓡 r, Ω; 𝓘(ℝ, ℝ), ℝ⟯) (x : Ω),
        T (f * g) x = T f x * g x + f x * T g x + 2 * A f x * A g x := by
  constructor
  · intro h f g x
    have hx := DFunLike.congr_fun (h f g) x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul] at hx
    linarith
  · intro h f g
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
      ContinuousMap.smul_apply, smul_eq_mul]
    linarith [h f g x]

/-- The open unit interval $\Omega = (0, 1) \subset \mathbb{R}^1$ as a nonempty connected open
subset of `EuclideanSpace ℝ (Fin 1)`. -/
def unitIntervalOpen : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin 1)) :=
  ⟨{x : EuclideanSpace ℝ (Fin 1) | 0 < x 0 ∧ x 0 < 1},
    (isOpen_lt continuous_const (EuclideanSpace.proj (0 : Fin 1)).continuous).inter
      (isOpen_lt (EuclideanSpace.proj (0 : Fin 1)).continuous continuous_const)⟩

/-- The canonical midpoint $1/2 \in (0, 1)$. -/
noncomputable def unitIntervalMidpoint : unitIntervalOpen :=
  ⟨WithLp.toLp 2 (fun _ : Fin 1 ↦ (1 / 2 : ℝ)), by
    change 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    norm_num⟩

theorem unitIntervalOpen_isConnected :
    IsConnected (unitIntervalOpen : Set (EuclideanSpace ℝ (Fin 1))) := by
  refine Convex.isConnected ?_ ⟨unitIntervalMidpoint.1, unitIntervalMidpoint.2⟩
  intro x hx y hy a b ha hb hab
  change 0 < (a • x + b • y).ofLp 0 ∧ (a • x + b • y).ofLp 0 < 1
  change 0 < x.ofLp 0 ∧ x.ofLp 0 < 1 at hx
  change 0 < y.ofLp 0 ∧ y.ofLp 0 < 1 at hy
  simp only [WithLp.ofLp_add, WithLp.ofLp_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1
    constructor <;> linarith [hy.1, hy.2]
  · have hax : 0 < a * x.ofLp 0 := mul_pos ha' hx.1
    have hby : 0 ≤ b * y.ofLp 0 := mul_nonneg hb hy.1.le
    have ha1x : 0 < a * (1 - x.ofLp 0) := mul_pos ha' (by linarith [hx.2])
    have hb1y : 0 ≤ b * (1 - y.ofLp 0) := mul_nonneg hb (by linarith [hy.2])
    constructor <;> linarith

/-- **Counterexample 2a to Proposition 2 (`prop_KonMil2`, $k = 0$)**:
On $r = 1$, $k = 0$, $\Omega = (0, 1)$, the pair $T(f) = -2f$ and $A(f) = f$ on
$C^0(\Omega, \mathbb{R})$ satisfies the second-order Leibniz equation
$T(f \cdot g) = T(f) \cdot g + f \cdot T(g) + 2 A(f) \cdot A(g)$, while $A \neq 0$ and $T$ is
not of the form $T(f)(x) = a(x) f(x) \ln |f(x)|$ (which vanishes at $f = 1$). -/
theorem prop2_k0_counterexample_linear :
    let T : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ → C(unitIntervalOpen, ℝ) :=
      fun f ↦ (-2 : ℝ) • ContinuousMap.mk f f.contMDiff.continuous
    let A : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ → C(unitIntervalOpen, ℝ) :=
      fun f ↦ ContinuousMap.mk f f.contMDiff.continuous
    IsSecondOrderLeibnizOp 0 1 unitIntervalOpen T A ∧
      A 1 unitIntervalMidpoint ≠ 0 ∧
      ¬ ∃ a : C(unitIntervalOpen, ℝ),
        ∀ (f : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯) (x : unitIntervalOpen),
          T f x = a x * f x * Real.log |f x| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine (isSecondOrderLeibnizOp_iff 0 1 unitIntervalOpen _ _).mpr fun f g x ↦ ?_
    change -2 * (f x * g x) = -2 * f x * g x + f x * (-2 * g x) + 2 * f x * g x
    ring
  · simp
  · rintro ⟨a, ha⟩
    have h1 := ha 1 unitIntervalMidpoint
    simp at h1

/-- **Counterexample 2b to Proposition 2 (`prop_KonMil2`, $k = 0$)**:
On $r = 1$, $k = 0$, $\Omega = (0, 1)$, the pair $T(f)(x) = f(x)(\ln |f(x)|)^2$ and
$A(f)(x) = f(x)\ln |f(x)|$ on $C^0(\Omega, \mathbb{R})$ satisfies $A(1) = 0$ and the second-order
Leibniz equation, while $A \neq 0$ and $T$ is not of the form $T(f)(x) = a(x) f(x) \ln |f(x)|$. -/
theorem prop2_k0_counterexample_logSq :
    let T : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ → C(unitIntervalOpen, ℝ) :=
      fun f ↦ ⟨fun x ↦ realLogPow 2 (f x),
        (continuous_realLogPow 2).comp f.contMDiff.continuous⟩
    let A : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ → C(unitIntervalOpen, ℝ) :=
      fun f ↦ ⟨fun x ↦ realLogPow 1 (f x),
        (continuous_realLogPow 1).comp f.contMDiff.continuous⟩
    IsSecondOrderLeibnizOp 0 1 unitIntervalOpen T A ∧
      A ⟨ContinuousMap.const unitIntervalOpen (Real.exp 1),
          contMDiff_zero_iff.mpr continuous_const⟩
        unitIntervalMidpoint ≠ 0 ∧
      ¬ ∃ a : C(unitIntervalOpen, ℝ),
        ∀ (f : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯) (x : unitIntervalOpen),
          T f x = a x * f x * Real.log |f x| := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · refine (isSecondOrderLeibnizOp_iff 0 1 unitIntervalOpen _ _).mpr fun f g x ↦ ?_
    change realLogPow 2 (f x * g x) =
      realLogPow 2 (f x) * g x + f x * realLogPow 2 (g x) +
        2 * realLogPow 1 (f x) * realLogPow 1 (g x)
    have hmul := realLogPow_mul 2 (f x) (g x)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, zero_add, Nat.sub_zero, Nat.sub_self,
      realLogPow_zero_order, nsmul_eq_mul, Nat.cast_ofNat] at hmul
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub] at hmul
    rw [hmul]
    ring
  · simp only [ContinuousMap.coe_mk]
    rw [realLogPow_def]
    simp [Real.exp_ne_zero, abs_of_pos (Real.exp_pos 1)]
  · rintro ⟨a, ha⟩
    let f1 : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨ContinuousMap.const unitIntervalOpen (Real.exp 1), contMDiff_zero_iff.mpr continuous_const⟩
    let f2 : C^0⟮𝓡 1, unitIntervalOpen; 𝓘(ℝ, ℝ), ℝ⟯ :=
      ⟨ContinuousMap.const unitIntervalOpen (Real.exp 2), contMDiff_zero_iff.mpr continuous_const⟩
    have h1 := ha f1 unitIntervalMidpoint
    have h2 := ha f2 unitIntervalMidpoint
    change realLogPow 2 (Real.exp 1) = a unitIntervalMidpoint * Real.exp 1 * Real.log |Real.exp 1|
      at h1
    change realLogPow 2 (Real.exp 2) = a unitIntervalMidpoint * Real.exp 2 * Real.log |Real.exp 2|
      at h2
    rw [realLogPow_def] at h1 h2
    simp only [Real.exp_ne_zero, ↓reduceIte, abs_of_pos (Real.exp_pos _), Real.log_exp] at h1 h2
    have hexp1_ne : Real.exp 1 ≠ 0 := Real.exp_ne_zero 1
    have hexp2_ne : Real.exp 2 ≠ 0 := Real.exp_ne_zero 2
    have ha_val : a unitIntervalMidpoint = 1 := by
      have h1' : Real.exp 1 * (a unitIntervalMidpoint - 1) = 0 := by linear_combination -h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h1').resolve_left hexp1_ne)
    rw [ha_val] at h2
    have h2' : Real.exp 2 * 2 = 0 := by linear_combination h2
    have h20 : (2 : ℝ) = 0 := (mul_eq_zero.mp h2').resolve_left hexp2_ne
    norm_num at h20

/-- **Sharp repaired $k = 0$ case of Proposition 2 (`prop_KonMil2`) when $A = 0$**:
If $T : C(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$ satisfies the second-order Leibniz
relation with $A = 0$ (corresponding to $b \equiv 0, c \equiv 0$), then
$T(f)(x) = a(x) f(x) \ln |f(x)|$ for a unique $a \in C(\Omega, \mathbb{R})$. -/
theorem secondOrderLeibnizOp_zero_of_A_eq_zero {r : ℕ} (hr : 0 < r)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T : C(Ω, ℝ) → C(Ω, ℝ))
    (hTA : ∀ f g : C(Ω, ℝ), T (f * g) = T f * g + f * T g + (2 : ℝ) • ((0 : C(Ω, ℝ)) * 0)) :
    ∃ a : C(Ω, ℝ), ∀ (f : C(Ω, ℝ)) (x : Ω), T f x = a x * f x * Real.log |f x| := by
  have hLeib : IsLeibnizOp Ω T := by
    intro f g
    have h := hTA f g
    simpa [add_comm] using h
  exact (leibnizOp_iff_exists_continuous_log hr Ω T).mp hLeib

/-- **Sharp repaired $k = 0$ characterization when $A$ is a Leibniz operator**:
If $T, A : C(\Omega, \mathbb{R}) \to C(\Omega, \mathbb{R})$ satisfy
$T(f \cdot g) = T(f) \cdot g + f \cdot T(g) + 2 A(f) \cdot A(g)$ and $A$ satisfies the first-order
Leibniz rule, then there exist $a, c_A \in C(\Omega, \mathbb{R})$ such that
$A(f)(x) = c_A(x) f(x) \ln |f(x)|$ and
$T(f)(x) = a(x) f(x) \ln |f(x)| + c_A(x)^2 f(x) (\ln |f(x)|)^2$. -/
theorem secondOrderLeibnizOp_leibnizA_iff {r : ℕ} (hr : 0 < r)
    (Ω : TopologicalSpace.Opens (EuclideanSpace ℝ (Fin r)))
    (T A : C(Ω, ℝ) → C(Ω, ℝ)) (hA : IsLeibnizOp Ω A) :
    (∀ f g : C(Ω, ℝ), T (f * g) = T f * g + f * T g + (2 : ℝ) • (A f * A g)) ↔
      ∃ a cA : C(Ω, ℝ),
        (∀ (f : C(Ω, ℝ)) (x : Ω), A f x = cA x * f x * Real.log |f x|) ∧
        (∀ (f : C(Ω, ℝ)) (x : Ω),
          T f x = a x * f x * Real.log |f x| + cA x ^ 2 * realLogPow 2 (f x)) := by
  constructor
  · intro hTA
    obtain ⟨cA, hcA⟩ := (leibnizOp_iff_exists_continuous_log hr Ω A).mp hA
    let S : C(Ω, ℝ) → C(Ω, ℝ) := fun f ↦
      ⟨fun x ↦ T f x - cA x ^ 2 * realLogPow 2 (f x),
        (T f).continuous.sub ((cA.continuous.pow 2).mul
          ((continuous_realLogPow 2).comp f.continuous))⟩
    have hS : IsLeibnizOp Ω S := by
      intro f g
      ext x
      have h1 := DFunLike.congr_fun (hTA f g) x
      simp only [S, ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.coe_mk,
        ContinuousMap.smul_apply, smul_eq_mul, hcA] at h1 ⊢
      have hmul := realLogPow_mul 2 (f x) (g x)
      simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
        Nat.choose_one_right, Nat.choose_self, zero_add, Nat.sub_zero, Nat.sub_self,
        realLogPow_zero_order, nsmul_eq_mul, Nat.cast_ofNat] at hmul
      have hsub : 2 - 1 = 1 := rfl
      rw [hsub] at hmul
      by_cases hfx : f x = 0
      · simp [hfx, h1]
      by_cases hgx : g x = 0
      · simp [hgx, h1]
      rw [realLogPow_one_order (f x), realLogPow_one_order (g x)] at hmul
      linear_combination h1 - cA x ^ 2 * hmul
    obtain ⟨a, ha⟩ := (leibnizOp_iff_exists_continuous_log hr Ω S).mp hS
    refine ⟨a, cA, hcA, fun f x ↦ ?_⟩
    have hx := ha f x
    simp only [S, ContinuousMap.coe_mk] at hx
    linarith
  · rintro ⟨a, cA, hcA, hT⟩ f g
    ext x
    simp only [ContinuousMap.add_apply, ContinuousMap.mul_apply, ContinuousMap.smul_apply,
      smul_eq_mul, hcA, hT]
    have hmul := realLogPow_mul 2 (f x) (g x)
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.choose_zero_right,
      Nat.choose_one_right, Nat.choose_self, zero_add, Nat.sub_zero, Nat.sub_self,
      realLogPow_zero_order, nsmul_eq_mul, Nat.cast_ofNat] at hmul
    have hsub : 2 - 1 = 1 := rfl
    rw [hsub] at hmul
    by_cases hfx : f x = 0
    · simp [hfx]
    by_cases hgx : g x = 0
    · simp [hgx]
    rw [realLogPow_one_order (f x), realLogPow_one_order (g x)] at hmul
    rw [abs_mul, Real.log_mul (abs_ne_zero.mpr hfx) (abs_ne_zero.mpr hgx)]
    linear_combination cA x ^ 2 * hmul

end Proposition2

section BellPolynomials

/-- Conversion of a multi-index `Fin r → ℕ` to `Fin r →₀ ℕ`. -/
noncomputable def multiIndexToFinsupp {r : ℕ} (α : Fin r → ℕ) : Fin r →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm α

theorem multiIndexToFinsupp_apply {r : ℕ} (α : Fin r → ℕ) (i : Fin r) :
    multiIndexToFinsupp α i = α i :=
  rfl

@[simp]
theorem multiIndexToFinsupp_zero (r : ℕ) : multiIndexToFinsupp (0 : Fin r → ℕ) = 0 := by
  ext i; rfl

theorem multiIndexToFinsupp_injective {r : ℕ} : Function.Injective (@multiIndexToFinsupp r) :=
  Finsupp.equivFunOnFinite.symm.injective

theorem coeff_mul_multiIndexToFinsupp {r : ℕ} (P Q : MvPolynomial (Fin r) ℝ) (α : Fin r → ℕ) :
    (P * Q).coeff (multiIndexToFinsupp α) =
      ∑ β ∈ multiIndexIic α,
        P.coeff (multiIndexToFinsupp β) * Q.coeff (multiIndexToFinsupp (α - β)) := by
  rw [MvPolynomial.coeff_mul]
  let f : (Fin r → ℕ) → (Fin r →₀ ℕ) × (Fin r →₀ ℕ) :=
    fun β ↦ (multiIndexToFinsupp β, multiIndexToFinsupp (α - β))
  let e : (Fin r → ℕ) ↪ (Fin r →₀ ℕ) × (Fin r →₀ ℕ) :=
    ⟨f, fun β₁ β₂ h ↦ multiIndexToFinsupp_injective (Prod.mk.inj h).1⟩
  have hmap : (multiIndexIic α).map e = Finset.antidiagonal (multiIndexToFinsupp α) := by
    ext pq
    simp only [Finset.mem_map, mem_multiIndexIic, e, f,
      Finset.mem_antidiagonal, Prod.ext_iff, Finsupp.ext_iff, Finsupp.add_apply,
      multiIndexToFinsupp_apply, Pi.le_def]
    constructor
    · rintro ⟨β, hβ, hp, hq⟩ i
      rw [← hp i, ← hq i]
      exact Nat.add_sub_of_le (hβ i)
    · intro hpq
      refine ⟨fun i ↦ pq.1 i, fun i ↦ ?_, fun _ ↦ rfl, fun i ↦ ?_⟩
      · have hi : pq.1 i + pq.2 i = α i := hpq i
        dsimp only
        omega
      · have hi : pq.1 i + pq.2 i = α i := hpq i
        change α i - pq.1 i = pq.2 i
        omega
  rw [← hmap, Finset.sum_map]
  rfl

/-- The finite set of non-zero multi-indices $\beta \in \mathbb{N}^r$ with $0 < |\beta| \le N$. -/
def multiIndexPosIicN (r N : ℕ) : Finset (Fin r → ℕ) :=
  (Fintype.piFinset fun _ : Fin r ↦ Finset.Iic N).filter fun β ↦
    0 < multiIndexHeight β ∧ multiIndexHeight β ≤ N

@[simp]
theorem mem_multiIndexPosIicN {r N : ℕ} {β : Fin r → ℕ} :
    β ∈ multiIndexPosIicN r N ↔ β ≠ 0 ∧ multiIndexHeight β ≤ N := by
  simp only [multiIndexPosIicN, Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_Iic,
    multiIndexHeight_pos_iff]
  constructor
  · rintro ⟨_, hβ0, hβN⟩
    exact ⟨hβ0, hβN⟩
  · rintro ⟨hβ0, hβN⟩
    refine ⟨fun i ↦ ?_, hβ0, hβN⟩
    calc
      β i ≤ ∑ j : Fin r, β j := Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      _ = multiIndexHeight β := rfl
      _ ≤ N := hβN

/-- Generating polynomial $P(v) = \sum_{0 < |\beta| \le N} \frac{v(\beta)}{\beta!} X^\beta$ in
`MvPolynomial (Fin r) ℝ`. -/
noncomputable def bellGenPoly (r N : ℕ) (v : (Fin r → ℕ) → ℝ) : MvPolynomial (Fin r) ℝ :=
  ∑ β ∈ multiIndexPosIicN r N,
    MvPolynomial.monomial (multiIndexToFinsupp β) (v β / (multiIndexFactorial β : ℝ))

theorem bellGenPoly_def (r N : ℕ) (v : (Fin r → ℕ) → ℝ) :
    bellGenPoly r N v =
      ∑ β ∈ multiIndexPosIicN r N,
        MvPolynomial.monomial (multiIndexToFinsupp β) (v β / (multiIndexFactorial β : ℝ)) :=
  rfl

theorem bellGenPoly_coeff_multiIndexToFinsupp (r N : ℕ) (v : (Fin r → ℕ) → ℝ) (α : Fin r → ℕ) :
    (bellGenPoly r N v).coeff (multiIndexToFinsupp α) =
      if α ∈ multiIndexPosIicN r N then v α / (multiIndexFactorial α : ℝ) else 0 := by
  classical
  simp only [bellGenPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial,
    multiIndexToFinsupp_injective.eq_iff, Finset.sum_ite_eq', mem_multiIndexPosIicN]

private lemma bellGenPoly_coeff_ne_zero_exists (r N : ℕ) (v : (Fin r → ℕ) → ℝ) (d : Fin r →₀ ℕ)
    (hd : (bellGenPoly r N v).coeff d ≠ 0) :
    ∃ β ∈ multiIndexPosIicN r N, multiIndexToFinsupp β = d := by
  classical
  simp only [bellGenPoly, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial] at hd
  obtain ⟨β, hβmem, hβne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
  split_ifs at hβne with hβeq
  · exact ⟨β, hβmem, hβeq⟩
  · exact absurd rfl hβne

private lemma bellGenPoly_pow_coeff_height_le (r N : ℕ) (v : (Fin r → ℕ) → ℝ) :
    ∀ (m : ℕ) (d : Fin r →₀ ℕ),
      ((bellGenPoly r N v) ^ m).coeff d ≠ 0 → m ≤ ∑ i : Fin r, d i
  | 0, _, _ => Nat.zero_le _
  | m + 1, d, hd => by
    rw [pow_succ, MvPolynomial.coeff_mul] at hd
    obtain ⟨pq, hpq, hne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hd
    rw [Finset.mem_antidiagonal] at hpq
    have hm := bellGenPoly_pow_coeff_height_le r N v m pq.1 (left_ne_zero_of_mul hne)
    obtain ⟨β, hβmem, hβeq⟩ :=
      bellGenPoly_coeff_ne_zero_exists r N v pq.2 (right_ne_zero_of_mul hne)
    have hβpos : 1 ≤ multiIndexHeight β :=
      multiIndexHeight_pos_iff.mpr (mem_multiIndexPosIicN.mp hβmem).1
    have hsum_d : ∑ i : Fin r, d i = ∑ i : Fin r, pq.1 i + multiIndexHeight β := by
      rw [← hpq, ← hβeq]
      simp [multiIndexHeight_def, Finset.sum_add_distrib, multiIndexToFinsupp_apply]
    omega

theorem bellGenPoly_pow_coeff_eq_zero_of_lt {r N : ℕ} (v : (Fin r → ℕ) → ℝ)
    {α : Fin r → ℕ} {m : ℕ} (hm : multiIndexHeight α < m) :
    ((bellGenPoly r N v) ^ m).coeff (multiIndexToFinsupp α) = 0 := by
  by_contra hne
  have hle := bellGenPoly_pow_coeff_height_le r N v m (multiIndexToFinsupp α) hne
  have heq : ∑ i : Fin r, multiIndexToFinsupp α i = multiIndexHeight α := rfl
  omega

theorem bellGenPoly_pow_coeff_congr_of_lt {r N : ℕ} {v₁ v₂ : (Fin r → ℕ) → ℝ}
    {B : ℕ} (h : ∀ β : Fin r → ℕ, β ≠ 0 → multiIndexHeight β < B → v₁ β = v₂ β) :
    ∀ (j : ℕ) (d : Fin r →₀ ℕ),
      ∑ i : Fin r, d i < B →
      ((bellGenPoly r N v₁) ^ j).coeff d = ((bellGenPoly r N v₂) ^ j).coeff d
  | 0, _, _ => rfl
  | j + 1, d, hd => by
    rw [pow_succ, pow_succ, MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
    refine Finset.sum_congr rfl fun pq hpq ↦ ?_
    rw [Finset.mem_antidiagonal] at hpq
    have hd1 : ∑ i : Fin r, pq.1 i < B := by
      have hsum_d : ∑ i : Fin r, d i = ∑ i : Fin r, pq.1 i + ∑ i : Fin r, pq.2 i := by
        rw [← hpq]; simp [Finset.sum_add_distrib]
      omega
    rw [bellGenPoly_pow_coeff_congr_of_lt h j pq.1 hd1]
    congr 1
    by_cases h1 : (bellGenPoly r N v₁).coeff pq.2 = 0
    · by_cases h2 : (bellGenPoly r N v₂).coeff pq.2 = 0
      · rw [h1, h2]
      · obtain ⟨β, hβmem, hβeq⟩ := bellGenPoly_coeff_ne_zero_exists r N v₂ pq.2 h2
        rw [← hβeq]
        have hβlt : multiIndexHeight β < B := by
          have hsum_d : ∑ i : Fin r, d i = ∑ i : Fin r, pq.1 i + multiIndexHeight β := by
            rw [← hpq, ← hβeq]
            simp [multiIndexHeight_def, Finset.sum_add_distrib, multiIndexToFinsupp_apply]
          omega
        have hβ0 : β ≠ 0 := (mem_multiIndexPosIicN.mp hβmem).1
        simp only [bellGenPoly_coeff_multiIndexToFinsupp, hβmem, ↓reduceIte, h β hβ0 hβlt]
    · obtain ⟨β, hβmem, hβeq⟩ := bellGenPoly_coeff_ne_zero_exists r N v₁ pq.2 h1
      rw [← hβeq]
      have hβlt : multiIndexHeight β < B := by
        have hsum_d : ∑ i : Fin r, d i = ∑ i : Fin r, pq.1 i + multiIndexHeight β := by
          rw [← hpq, ← hβeq]
          simp [multiIndexHeight_def, Finset.sum_add_distrib, multiIndexToFinsupp_apply]
        omega
      have hβ0 : β ≠ 0 := (mem_multiIndexPosIicN.mp hβmem).1
      simp only [bellGenPoly_coeff_multiIndexToFinsupp, hβmem, ↓reduceIte, h β hβ0 hβlt]

theorem bellGenPoly_pow_coeff_congr {r N : ℕ} {v₁ v₂ : (Fin r → ℕ) → ℝ}
    {α : Fin r → ℕ}
    (h : ∀ β : Fin r → ℕ, β ≠ 0 → multiIndexHeight β < multiIndexHeight α → v₁ β = v₂ β) :
    ∀ m : ℕ, 2 ≤ m →
      ((bellGenPoly r N v₁) ^ m).coeff (multiIndexToFinsupp α) =
        ((bellGenPoly r N v₂) ^ m).coeff (multiIndexToFinsupp α) := by
  intro m hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
  rw [show 2 + k = (k + 1) + 1 by omega]
  rw [pow_succ (bellGenPoly r N v₁), pow_succ (bellGenPoly r N v₂),
    MvPolynomial.coeff_mul, MvPolynomial.coeff_mul]
  refine Finset.sum_congr rfl fun pq hpq ↦ ?_
  rw [Finset.mem_antidiagonal] at hpq
  have hsum_α : multiIndexHeight α = ∑ i : Fin r, pq.1 i + ∑ i : Fin r, pq.2 i := by
    have h0 : ∑ i : Fin r, multiIndexToFinsupp α i = ∑ i : Fin r, (pq.1 + pq.2) i := by
      rw [hpq]
    simpa [multiIndexHeight_def, Finset.sum_add_distrib, multiIndexToFinsupp_apply] using h0
  by_cases hsum_lt : ∑ i : Fin r, pq.1 i < multiIndexHeight α
  · rw [bellGenPoly_pow_coeff_congr_of_lt h (k + 1) pq.1 hsum_lt]
    by_cases hk_zero : ((bellGenPoly r N v₂) ^ (k + 1)).coeff pq.1 = 0
    · rw [hk_zero, zero_mul, zero_mul]
    · congr 1
      have hge := bellGenPoly_pow_coeff_height_le r N v₂ (k + 1) pq.1 hk_zero
      by_cases h1 : (bellGenPoly r N v₁).coeff pq.2 = 0
      · by_cases h2 : (bellGenPoly r N v₂).coeff pq.2 = 0
        · rw [h1, h2]
        · obtain ⟨β, hβmem, hβeq⟩ := bellGenPoly_coeff_ne_zero_exists r N v₂ pq.2 h2
          rw [← hβeq]
          have hpq2_eq : ∑ i : Fin r, pq.2 i = multiIndexHeight β := by
            rw [← hβeq]; rfl
          have hβlt : multiIndexHeight β < multiIndexHeight α := by omega
          have hβ0 : β ≠ 0 := (mem_multiIndexPosIicN.mp hβmem).1
          simp only [bellGenPoly_coeff_multiIndexToFinsupp, hβmem, ↓reduceIte, h β hβ0 hβlt]
      · obtain ⟨β, hβmem, hβeq⟩ := bellGenPoly_coeff_ne_zero_exists r N v₁ pq.2 h1
        rw [← hβeq]
        have hpq2_eq : ∑ i : Fin r, pq.2 i = multiIndexHeight β := by
          rw [← hβeq]; rfl
        have hβlt : multiIndexHeight β < multiIndexHeight α := by omega
        have hβ0 : β ≠ 0 := (mem_multiIndexPosIicN.mp hβmem).1
        simp only [bellGenPoly_coeff_multiIndexToFinsupp, hβmem, ↓reduceIte, h β hβ0 hβlt]
  · have hpq2_zero : pq.2 = 0 := by
      ext i
      have hi : pq.2 i ≤ ∑ j : Fin r, pq.2 j :=
        Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
      simp only [Finsupp.coe_zero, Pi.zero_apply]
      omega
    have hcoeff0 : ∀ v : (Fin r → ℕ) → ℝ, (bellGenPoly r N v).coeff 0 = 0 := fun v ↦ by
      rw [← multiIndexToFinsupp_zero r, bellGenPoly_coeff_multiIndexToFinsupp]
      simp
    rw [hpq2_zero, hcoeff0 v₁, hcoeff0 v₂, mul_zero, mul_zero]

/-- **Truncated exponential Bell / Faà di Bruno polynomial** $\Phi_\alpha(v, u)$ of rank $r$ and
order $N$:
$$\Phi_\alpha(v, u) = \alpha! \sum_{m=0}^N \frac{u^m}{m!}
  \left[\left(\sum_{0 < |\beta| \le N} \frac{v(\beta)}{\beta!} X^\beta\right)^m\right]_\alpha.$$ -/
noncomputable def bellPoly (r N : ℕ) (v : (Fin r → ℕ) → ℝ) (α : Fin r → ℕ) (u : ℝ) : ℝ :=
  (multiIndexFactorial α : ℝ) *
    ∑ m ∈ Finset.range (N + 1),
      (u ^ m / (m.factorial : ℝ)) * ((bellGenPoly r N v) ^ m).coeff (multiIndexToFinsupp α)

theorem bellPoly_def (r N : ℕ) (v : (Fin r → ℕ) → ℝ) (α : Fin r → ℕ) (u : ℝ) :
    bellPoly r N v α u =
      (multiIndexFactorial α : ℝ) *
        ∑ m ∈ Finset.range (N + 1),
          (u ^ m / (m.factorial : ℝ)) * ((bellGenPoly r N v) ^ m).coeff (multiIndexToFinsupp α) :=
  rfl

@[simp]
theorem bellPoly_zero (r N : ℕ) (v : (Fin r → ℕ) → ℝ) (u : ℝ) :
    bellPoly r N v 0 u = 1 := by
  unfold bellPoly
  rw [Finset.sum_eq_single 0]
  · simp [multiIndexToFinsupp_zero]
  · intro m _ hm0
    have hcoeff : ((bellGenPoly r N v) ^ m).coeff (multiIndexToFinsupp (0 : Fin r → ℕ)) = 0 :=
      bellGenPoly_pow_coeff_eq_zero_of_lt v (by simpa using Nat.pos_of_ne_zero hm0)
    rw [hcoeff, mul_zero]
  · intro hnot
    exact absurd (Finset.mem_range.mpr (Nat.zero_lt_succ N)) hnot

/-- Decomposition of $\Phi_\alpha(v, u)$ for $0 < |\alpha| \le N$ into the linear term
$v(\alpha) \cdot u$ and the higher-degree Bell remainder $R_\alpha(v, u)$ (which depends only
on $v(\beta)$ with $0 < |\beta| < |\alpha|$). -/
theorem bellPoly_split_linear {r N : ℕ} (v : (Fin r → ℕ) → ℝ) {α : Fin r → ℕ}
    (hα0 : α ≠ 0) (hαN : multiIndexHeight α ≤ N) (u : ℝ) :
    bellPoly r N v α u =
      v α * u +
        (multiIndexFactorial α : ℝ) *
          ∑ m ∈ Finset.Icc 2 N,
            (u ^ m / (m.factorial : ℝ)) *
              ((bellGenPoly r N v) ^ m).coeff (multiIndexToFinsupp α) := by
  have hN1 : 1 ≤ N := le_trans (multiIndexHeight_pos_iff.mpr hα0) hαN
  unfold bellPoly
  have hrange : Finset.range (N + 1) = insert 0 (insert 1 (Finset.Icc 2 N)) := by
    ext m
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  rw [hrange, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
  have h0 : (u ^ 0 / ((0 : ℕ).factorial : ℝ)) *
      ((bellGenPoly r N v) ^ 0).coeff (multiIndexToFinsupp α) = 0 := by
    have hc : (1 : MvPolynomial (Fin r) ℝ).coeff (multiIndexToFinsupp α) = 0 := by
      rw [MvPolynomial.coeff_one]
      refine ite_eq_right_iff.mpr fun h ↦ ?_
      have h0' : multiIndexToFinsupp α = multiIndexToFinsupp (0 : Fin r → ℕ) := by
        rw [← h, multiIndexToFinsupp_zero]
      exact absurd (multiIndexToFinsupp_injective h0') hα0
    simpa using hc
  have hmem : α ∈ multiIndexPosIicN r N := mem_multiIndexPosIicN.mpr ⟨hα0, hαN⟩
  have h1 : (u ^ 1 / ((1 : ℕ).factorial : ℝ)) *
      ((bellGenPoly r N v) ^ 1).coeff (multiIndexToFinsupp α) =
      u * (v α / (multiIndexFactorial α : ℝ)) := by
    simp [bellGenPoly_coeff_multiIndexToFinsupp, hmem]
  rw [h0, h1, zero_add, mul_add]
  have hfac_ne : (multiIndexFactorial α : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (multiIndexFactorial_pos α).ne'
  congr 1
  calc
    (multiIndexFactorial α : ℝ) * (u * (v α / (multiIndexFactorial α : ℝ))) =
        v α * u * ((multiIndexFactorial α : ℝ) / (multiIndexFactorial α : ℝ)) := by ring
    _ = v α * u := by rw [div_self hfac_ne, mul_one]

/-- **Additive binomial identity for exponential Bell polynomials**:
$$\Phi_\alpha(v, u_1 + u_2) = \sum_{\beta \le \alpha} \binom{\alpha}{\beta}
  \Phi_\beta(v, u_1) \, \Phi_{\alpha - \beta}(v, u_2)$$
for all $|\alpha| \le N$ and $u_1, u_2 \in \mathbb{R}$. -/
theorem bellPoly_add {r N : ℕ} (v : (Fin r → ℕ) → ℝ) {α : Fin r → ℕ}
    (hαN : multiIndexHeight α ≤ N) (u₁ u₂ : ℝ) :
    bellPoly r N v α (u₁ + u₂) =
      ∑ β ∈ multiIndexIic α,
        (multiIndexBinom α β : ℝ) * bellPoly r N v β u₁ * bellPoly r N v (α - β) u₂ := by
  let P : MvPolynomial (Fin r) ℝ := bellGenPoly r N v
  have hvanish : ∀ m : ℕ, N < m → (P ^ m).coeff (multiIndexToFinsupp α) = 0 := fun m hm ↦
    bellGenPoly_pow_coeff_eq_zero_of_lt v (lt_of_le_of_lt hαN hm)
  have hsum_lhs :
      ∑ m ∈ Finset.range (N + 1),
        ((u₁ + u₂) ^ m / (m.factorial : ℝ)) * (P ^ m).coeff (multiIndexToFinsupp α) =
      ∑ j ∈ Finset.range (N + 1), ∑ l ∈ Finset.range (N + 1),
        (u₁ ^ j / (j.factorial : ℝ)) * (u₂ ^ l / (l.factorial : ℝ)) *
          (P ^ (j + l)).coeff (multiIndexToFinsupp α) := by
    have h1 :
        ∑ m ∈ Finset.range (N + 1),
          ((u₁ + u₂) ^ m / (m.factorial : ℝ)) * (P ^ m).coeff (multiIndexToFinsupp α) =
        ∑ m ∈ Finset.range (N + 1), ∑ j ∈ Finset.range (m + 1),
          (u₁ ^ j / (j.factorial : ℝ)) * (u₂ ^ (m - j) / ((m - j).factorial : ℝ)) *
            (P ^ m).coeff (multiIndexToFinsupp α) := by
      refine Finset.sum_congr rfl fun m _ ↦ ?_
      rw [add_pow, Finset.sum_div, Finset.sum_mul]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjm : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
      have hchoose : (m.factorial : ℝ) =
          (Nat.choose m j : ℝ) * (j.factorial : ℝ) * ((m - j).factorial : ℝ) := by
        exact_mod_cast (Nat.choose_mul_factorial_mul_factorial hjm).symm
      have hj_ne : (j.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)
      have hmj_ne : ((m - j).factorial : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (m - j))
      have hc_ne : (Nat.choose m j : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.choose_pos hjm).ne'
      rw [hchoose]
      field_simp
    rw [h1, Finset.sum_sigma', Finset.sum_sigma']
    let S₁ : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (N + 1)).sigma fun m ↦ Finset.range (m + 1)
    let S₂ : Finset (Σ _ : ℕ, ℕ) :=
      (Finset.range (N + 1)).sigma fun _ ↦ Finset.range (N + 1)
    rw [← Finset.sum_filter_add_sum_filter_not S₂ (fun jl : Σ _ : ℕ, ℕ ↦ jl.1 + jl.2 ≤ N)]
    have hzero_tail :
        ∑ jl ∈ S₂.filter (fun jl : Σ _ : ℕ, ℕ ↦ ¬jl.1 + jl.2 ≤ N),
          (u₁ ^ jl.1 / (jl.1.factorial : ℝ)) * (u₂ ^ jl.2 / (jl.2.factorial : ℝ)) *
            (P ^ (jl.1 + jl.2)).coeff (multiIndexToFinsupp α) = 0 := by
      refine Finset.sum_eq_zero fun jl hjl ↦ ?_
      simp only [Finset.mem_filter] at hjl
      simp [hvanish (jl.1 + jl.2) (by omega)]
    rw [hzero_tail, add_zero]
    refine Finset.sum_nbij (fun p : Σ _ : ℕ, ℕ ↦ (⟨p.2, p.1 - p.2⟩ : Σ _ : ℕ, ℕ)) ?_ ?_ ?_ ?_
    · intro p hp
      dsimp only [S₁, S₂] at hp ⊢
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_range] at hp ⊢
      rcases hp with ⟨hp1, hp2⟩
      refine ⟨⟨by omega, by omega⟩, by omega⟩
    · intro p hp q hq h
      simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range] at hp hq
      simp only [Sigma.mk.inj_iff, heq_eq_eq] at h
      rcases p with ⟨m₁, j₁⟩
      rcases q with ⟨m₂, j₂⟩
      dsimp at hp hq h
      obtain ⟨rfl, hsub⟩ := h
      have hm : m₁ = m₂ := by omega
      subst hm; rfl
    · intro jl hjl
      simp only [Finset.mem_coe, Finset.mem_filter] at hjl
      refine ⟨(⟨jl.1 + jl.2, jl.1⟩ : Σ _ : ℕ, ℕ), ?_, ?_⟩
      · simp only [Finset.mem_coe, Finset.mem_sigma, Finset.mem_range]
        exact ⟨Nat.lt_succ_iff.mpr hjl.2, Nat.lt_succ_iff.mpr (Nat.le_add_right _ _)⟩
      · simp
    · intro p hp
      simp only [Finset.mem_sigma, Finset.mem_range] at hp
      have hjm : p.2 ≤ p.1 := Nat.lt_succ_iff.mp hp.2
      simp [Nat.add_sub_of_le hjm]
  unfold bellPoly
  dsimp only [P] at hsum_lhs
  rw [hsum_lhs, Finset.mul_sum]
  have hcoeff_split : ∀ j l : ℕ,
      ((bellGenPoly r N v) ^ (j + l)).coeff (multiIndexToFinsupp α) =
        ∑ β ∈ multiIndexIic α,
          ((bellGenPoly r N v) ^ j).coeff (multiIndexToFinsupp β) *
            ((bellGenPoly r N v) ^ l).coeff (multiIndexToFinsupp (α - β)) := by
    intro j l
    rw [pow_add, coeff_mul_multiIndexToFinsupp]
  simp_rw [hcoeff_split, Finset.mul_sum]
  have hswap_inner : ∀ j : ℕ,
      (∑ l ∈ Finset.range (N + 1), ∑ β ∈ multiIndexIic α,
        (multiIndexFactorial α : ℝ) *
          ((u₁ ^ j / (j.factorial : ℝ)) * (u₂ ^ l / (l.factorial : ℝ)) *
            (((bellGenPoly r N v) ^ j).coeff (multiIndexToFinsupp β) *
              ((bellGenPoly r N v) ^ l).coeff (multiIndexToFinsupp (α - β))))) =
      ∑ β ∈ multiIndexIic α, ∑ l ∈ Finset.range (N + 1),
        (multiIndexFactorial α : ℝ) *
          ((u₁ ^ j / (j.factorial : ℝ)) * (u₂ ^ l / (l.factorial : ℝ)) *
            (((bellGenPoly r N v) ^ j).coeff (multiIndexToFinsupp β) *
              ((bellGenPoly r N v) ^ l).coeff (multiIndexToFinsupp (α - β)))) :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap_inner]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun β hβ ↦ ?_
  have hβα : β ≤ α := mem_multiIndexIic.mp hβ
  have hfac : (multiIndexFactorial α : ℝ) =
      (multiIndexBinom α β : ℝ) * (multiIndexFactorial β : ℝ) *
        (multiIndexFactorial (α - β) : ℝ) := by
    exact_mod_cast (multiIndexBinom_mul_factorial hβα).symm
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [hfac]
  ring

end BellPolynomials

end Papers.arxiv_2309_03572
