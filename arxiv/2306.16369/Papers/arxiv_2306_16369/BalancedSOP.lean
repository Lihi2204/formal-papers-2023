module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Amy, "Complete Equational Theories
   for the Sum-Over-Paths with Unbalanced Amplitudes", arXiv:2306.16369,
   https://arxiv.org/abs/2306.16369, DOI: https://doi.org/10.4204/EPTCS.384.8. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Papers.arxiv_2306_16369.MultiplicativeComplete
public import Papers.arxiv_2306_16369.UnbalancedComplete

import Mathlib.Algebra.BigOperators.Pi
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Balanced Sum-Over-Paths, Paper Examples, and Non-Degenerate Witnesses

Formalizes Section 2 of Matthew Amy, *Complete Equational Theories for the
Sum-Over-Paths with Unbalanced Amplitudes* (`arXiv:2306.16369`), including:

- Definition 2.1 (`BalancedSOP`, `main.tex:167-173`): balanced path sums
  `𝒩 ∑_{y⃗ ∈ ℤ₂^k} e^{2πi P(x⃗, y⃗)} |f(x⃗, y⃗)⟩` over `ℂ`, together with
  symbolic Boolean lifting (`liftRExpr`, `main.tex:181-185`) and tensor
  product composition (`main.tex:186-190`).
- Soundness of the Clifford rules `(E)`, `(H)`, `(ω)` (`fig:cliffrewrite`,
  `main.tex:247-255`), the variable-change rule (`main.tex:262`), and the
  Toffoli+Hadamard rules `(Hgen)`, `(Hrel)`, `(Z)` (`fig:threwrite`,
  `main.tex:293-301`).
- Worked examples from Sections 2–3:
  - Clifford+T gates `X`, `T`, and `TX` (`ex:cliffordt2`, `main.tex:191-202`).
  - Controlled-Hadamard `Λ(H)` as a balanced sum (`main.tex:206-218`), as an
    unbalanced sum (`main.tex:354-359`), and in channel-state normal form
    (`main.tex:393-399`), proving all three representations agree.
  - ZX-calculus Hadamard (`main.tex:231`) and ZH-calculus generalized
    `H`-box (`main.tex:380`).
- Unconditional non-degenerate intended-domain joint-hypothesis witnesses for
  the main completeness and normalization theorems on `n = 2` systems over `ℚ`
  and `ℤ`.

## Main definitions

- `Papers.arxiv_2306_16369.BalancedSOP`: balanced sum-over-paths over `ℂ`.
- `Papers.arxiv_2306_16369.omega`: primitive eighth root of unity
  `ω = e^{2πi/8}`.
- `Papers.arxiv_2306_16369.liftRExpr`: symbolic lifting of Boolean
  expressions into `RExpr R` (`main.tex:181-185`).
- `Papers.arxiv_2306_16369.controlledHadamardMat`,
  `Papers.arxiv_2306_16369.balancedControlledHadamard`,
  `Papers.arxiv_2306_16369.unbalancedControlledHadamard`,
  `Papers.arxiv_2306_16369.normalFormControlledHadamard`.

## Main results

- `Papers.arxiv_2306_16369.BalancedSOP.ruleE_sound`, `ruleH_sound`,
  `ruleOmega_sound`, `ruleHgen_sound`, `ruleHrel_sound`, `ruleZ_sound`.
- `Papers.arxiv_2306_16369.txGate_comp_eq`: composition `T ∘ X = TX`.
- `Papers.arxiv_2306_16369.balancedControlledHadamard_toLinearMap`,
  `Papers.arxiv_2306_16369.unbalancedControlledHadamard_toLinearMap`,
  `Papers.arxiv_2306_16369.balancedControlledHadamard_eq_unbalanced`.
- `Papers.arxiv_2306_16369.unbalanced_complete_nondegenerate_witness`,
  `Papers.arxiv_2306_16369.multiplicative_complete_nondegenerate_witness`.
-/

public section

namespace Papers.arxiv_2306_16369

/-! ### Eighth root of unity `ω` and symbolic lifting (`main.tex:181-196`) -/

/-- Primitive eighth root of unity `ω = e^{2πi/8} = e^{iπ/4}` (`main.tex:196`). -/
noncomputable def omega : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I / 8)

/-- `ω = (1 + i) / √2`. -/
theorem omega_eq_div_sqrt_two :
    omega = (1 + Complex.I) / (Real.sqrt 2 : ℂ) := by
  have harg : (2 * Real.pi * Complex.I / 8 : ℂ) = ((Real.pi / 4 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [omega, harg, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  push_cast
  field_simp [hsq]
  linear_combination (1 + Complex.I) * hsq2

/-- `ω⁻¹ = (1 - i) / √2`. -/
theorem omega_inv_eq_div_sqrt_two :
    omega⁻¹ = (1 - Complex.I) / (Real.sqrt 2 : ℂ) := by
  rw [omega_eq_div_sqrt_two]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h1i : (1 + Complex.I : ℂ) ≠ 0 := by
    intro h
    have := congrArg Complex.re h
    norm_num at this
  field_simp [hsq, h1i]
  have hI2 : Complex.I ^ 2 = -1 := Complex.I_sq
  linear_combination hsq2 + hI2

/-- `(ω + ω⁻¹) / √2 = 1` (`main.tex:215, 263`). -/
theorem omega_add_inv_div_sqrt_two :
    (omega + omega⁻¹) / (Real.sqrt 2 : ℂ) = 1 := by
  rw [omega_inv_eq_div_sqrt_two, omega_eq_div_sqrt_two]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  have hsq2 : (Real.sqrt 2 : ℂ) ^ 2 = 2 := by
    exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  field_simp [hsq]
  linear_combination -hsq2

/-- `ω * √2 = 1 + i`, used in Rule `(ω)` (`main.tex:251`). -/
theorem omega_mul_sqrt_two : omega * (Real.sqrt 2 : ℂ) = 1 + Complex.I := by
  rw [omega_eq_div_sqrt_two]
  have hsq : (Real.sqrt 2 : ℂ) ≠ 0 := by
    exact_mod_cast (Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 2)).ne'
  exact div_mul_cancel₀ _ hsq

/-- `e^{2πi * (1/2)} = -1`. -/
theorem exp_two_pi_I_half : Complex.exp (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = -1 := by
  have h : (2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ)) = (Real.pi : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_pi_mul_I]

/-- `e^{2πi * (1/4)} = i`. -/
theorem exp_two_pi_I_quarter :
    Complex.exp (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) = Complex.I := by
  have h : (2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ)) =
      ((Real.pi / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [h, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
  simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- `e^{2πi * (-1/4)} = -i`. -/
theorem exp_two_pi_I_neg_quarter :
    Complex.exp (2 * Real.pi * Complex.I * ((-1 / 4 : ℝ) : ℂ)) = -Complex.I := by
  have h : (2 * Real.pi * Complex.I * ((-1 / 4 : ℝ) : ℂ)) =
      -(((Real.pi / 2 : ℝ) : ℂ) * Complex.I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg]
  have hq : Complex.exp (((Real.pi / 2 : ℝ) : ℂ) * Complex.I) = Complex.I := by
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    simp [Real.cos_pi_div_two, Real.sin_pi_div_two]
  rw [hq, Complex.inv_I]

/-- Symbolic lifting of a Boolean expression into `RExpr R` (`main.tex:181-185`):
`0 ↦ 0`, `1 ↦ 1`, `x ↦ 0^{¬x}`, `f·g ↦ f̄·ḡ`, `f⊕g ↦ f̄ + ḡ - 2·f̄·ḡ`. -/
def liftRExpr {R : Type*} [CommRing R] : BoolExpr → RExpr R
  | .zero => .const 0
  | .one => .const 1
  | .var x => .pow (.const 0) (BoolExpr.var x).neg
  | .mul f g => .mul (liftRExpr f) (liftRExpr g)
  | .xor f g =>
      .sub (.add (liftRExpr f) (liftRExpr g))
        (.mul (.const 2) (.mul (liftRExpr f) (liftRExpr g)))

/-- `liftRExpr f` evaluates to `if f.eval env then 1 else 0` in any commutative ring `R`. -/
@[simp] theorem eval_liftRExpr {R : Type*} [CommRing R] (env : ℕ → Bool) (f : BoolExpr) :
    (liftRExpr (R := R) f).eval env = if f.eval env then 1 else 0 := by
  induction f with
  | zero => simp [liftRExpr]
  | one => simp [liftRExpr]
  | var x =>
    simp only [liftRExpr, RExpr.eval_pow, RExpr.eval_const, BoolExpr.eval_neg, BoolExpr.eval_var]
    cases env x <;> simp
  | mul f g ihf ihg =>
    simp only [liftRExpr, RExpr.eval_mul, ihf, ihg, BoolExpr.eval_mul]
    cases f.eval env <;> cases g.eval env <;> simp
  | xor f g ihf ihg =>
    simp only [liftRExpr, RExpr.eval_sub, RExpr.eval_add, RExpr.eval_mul, RExpr.eval_const,
      ihf, ihg, BoolExpr.eval_xor]
    cases f.eval env <;> cases g.eval env <;> simp
    ring

/-- `liftRExpr f` agrees with `BoolExpr.lift` (`main.tex:181-185`). -/
theorem eval_liftRExpr_eq_lift {R : Type*} [CommRing R] (env : ℕ → Bool) (f : BoolExpr) :
    (liftRExpr (R := R) f).eval env = f.lift env := by
  rw [eval_liftRExpr, BoolExpr.lift_eq_eval]

/-- `liftRExpr f` has the exact same free variables as `f`. -/
@[simp] theorem fv_liftRExpr {R : Type*} [CommRing R] (f : BoolExpr) :
    (liftRExpr (R := R) f).fv = f.fv := by
  induction f with
  | zero => simp [liftRExpr]
  | one => simp [liftRExpr]
  | var x => simp [liftRExpr]
  | mul f g ihf ihg => simp [liftRExpr, ihf, ihg]
  | xor f g ihf ihg =>
    simp [liftRExpr, ihf, ihg]

/-! ### Definition 2.1: Balanced sum-over-paths (`main.tex:167-190`) -/

/-- Balanced sum-over-paths expression (`main.tex:167-173`):
`Ψ|x⃗⟩ = 𝒩 ∑_{y⃗ ∈ ℤ₂^k} e^{2πi P(x⃗, y⃗)} |f(x⃗, y⃗)⟩`. -/
@[ext]
structure BalancedSOP (n : ℕ) where
  /-- Global normalization factor `𝒩 ∈ ℂ`. -/
  norm : ℂ
  /-- List of summed (bound) Boolean variables `y⃗`. -/
  boundVars : List ℕ
  /-- Symbolic real-valued phase polynomial `P(x⃗, y⃗)`. -/
  phase : RExpr ℝ
  /-- Output basis state `|f(x⃗, y⃗)⟩`. -/
  ket : Fin n → BoolExpr

namespace BalancedSOP

/-- Variables occurring in the phase polynomial or output ket. -/
def bodyFv {n : ℕ} (Ψ : BalancedSOP n) : Finset ℕ :=
  Ψ.phase.fv ∪ Finset.univ.biUnion fun i => (Ψ.ket i).fv

/-- Free variables `FV(Ψ)` of a balanced sum-over-paths. -/
def fv {n : ℕ} (Ψ : BalancedSOP n) : Finset ℕ :=
  Ψ.bodyFv \ Ψ.boundVars.toFinset

/-- A balanced sum-over-paths is closed iff `FV(Ψ) = ∅`. -/
def IsClosed {n : ℕ} (Ψ : BalancedSOP n) : Prop :=
  Ψ.fv = ∅

/-- Unnormalized path sum helper `∑_{ys} e^{2πi P(env)} |ket(env)⟩`. -/
noncomputable def evalAux {n : ℕ} :
    List ℕ → RExpr ℝ → (Fin n → BoolExpr) → (ℕ → Bool) → (Fin n → Bool) → ℂ
  | [], phase, ket, env, b =>
      if (fun i => (ket i).eval env) = b then
        Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (phase.eval env))
      else 0
  | y :: ys, phase, ket, env, b =>
      evalAux ys phase ket (Function.update env y false) b +
      evalAux ys phase ket (Function.update env y true) b

/-- Vector semantics of a balanced sum-over-paths under environment `env`. -/
noncomputable def eval {n : ℕ} (env : ℕ → Bool) (Ψ : BalancedSOP n) : (Fin n → Bool) → ℂ :=
  fun b => Ψ.norm * evalAux Ψ.boundVars Ψ.phase Ψ.ket env b

/-- Denotation of a closed balanced sum-over-paths as a vector in `ℂ^{2^n}`. -/
noncomputable def denote {n : ℕ} (Ψ : BalancedSOP n) : (Fin n → Bool) → ℂ :=
  Ψ.eval (fun _ => false)

/-- Linear operator `ℂ^{2^n} →ₗ[ℂ] ℂ^{2^m}` denoted by an open balanced sum `Ψ`
with free input variables `inputVars : Fin n → ℕ`. -/
noncomputable def toLinearMap {n m : ℕ} (inputVars : Fin n → ℕ) (Ψ : BalancedSOP m) :
    ((Fin n → Bool) → ℂ) →ₗ[ℂ] ((Fin m → Bool) → ℂ) where
  toFun v := ∑ x : Fin n → Bool, v x • Ψ.eval (UnbalancedSOP.inputEnv inputVars x)
  map_add' u v := by
    simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c v := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_smul, Finset.smul_sum]

/-- Tensor product (parallel composition) of balanced sums (`main.tex:186-190`),
assuming disjoint bound and free variable scopes. -/
def tensorProd {n m : ℕ} (Ψ : BalancedSOP n) (Φ : BalancedSOP m) : BalancedSOP (n + m) where
  norm := Ψ.norm * Φ.norm
  boundVars := Ψ.boundVars ++ Φ.boundVars
  phase := .add Ψ.phase Φ.phase
  ket := Fin.append Ψ.ket Φ.ket

@[simp] theorem evalAux_nil {n : ℕ} (phase : RExpr ℝ) (ket : Fin n → BoolExpr)
    (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux [] phase ket env b =
      if (fun i => (ket i).eval env) = b then
        Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (phase.eval env))
      else 0 := by
  rfl

@[simp] theorem evalAux_cons {n : ℕ} (y : ℕ) (ys : List ℕ) (phase : RExpr ℝ)
    (ket : Fin n → BoolExpr) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux (y :: ys) phase ket env b =
      evalAux ys phase ket (Function.update env y false) b +
      evalAux ys phase ket (Function.update env y true) b := by
  rfl

theorem eval_apply {n : ℕ} (env : ℕ → Bool) (Ψ : BalancedSOP n) (b : Fin n → Bool) :
    Ψ.eval env b = Ψ.norm * evalAux Ψ.boundVars Ψ.phase Ψ.ket env b := by
  rfl

theorem toLinearMap_apply {n m : ℕ} (inputVars : Fin n → ℕ) (Ψ : BalancedSOP m)
    (v : (Fin n → Bool) → ℂ) :
    Ψ.toLinearMap inputVars v =
      ∑ x : Fin n → Bool, v x • Ψ.eval (UnbalancedSOP.inputEnv inputVars x) := by
  rfl

theorem toLinearMap_single {n m : ℕ} (inputVars : Fin n → ℕ) (Ψ : BalancedSOP m)
    (x : Fin n → Bool) :
    Ψ.toLinearMap inputVars (Pi.single x 1) = Ψ.eval (UnbalancedSOP.inputEnv inputVars x) := by
  rw [toLinearMap_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Pi.single_eq_of_ne hyx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- `evalAux` depends only on variables in `phase.fv ∪ ⋃ i, (ket i).fv` not in `ys`. -/
theorem evalAux_congr {n : ℕ} (ys : List ℕ) (phase : RExpr ℝ) (ket : Fin n → BoolExpr)
    {env₁ env₂ : ℕ → Bool}
    (hphase : ∀ v ∈ phase.fv \ ys.toFinset, env₁ v = env₂ v)
    (hket : ∀ i v, v ∈ (ket i).fv \ ys.toFinset → env₁ v = env₂ v) :
    evalAux ys phase ket env₁ = evalAux ys phase ket env₂ := by
  induction ys generalizing env₁ env₂ with
  | nil =>
    funext b
    simp only [evalAux_nil]
    have hp : phase.eval env₁ = phase.eval env₂ :=
      RExpr.eval_congr fun v hv => hphase v (by simp [hv])
    have hk : (fun i => (ket i).eval env₁) = fun i => (ket i).eval env₂ := by
      funext i
      exact BoolExpr.eval_congr fun v hv => hket i v (by simp [hv])
    rw [hp, hk]
  | cons y ys ih =>
    funext b
    simp only [evalAux_cons]
    have hupd (c : Bool) :
        evalAux ys phase ket (Function.update env₁ y c) =
        evalAux ys phase ket (Function.update env₂ y c) := by
      apply ih
      · intro v hv
        by_cases hvy : v = y
        · subst hvy; simp
        · simp only [Function.update_of_ne hvy]
          apply hphase
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv ⊢
          exact ⟨hv.1, hvy, hv.2⟩
      · intro i v hv
        by_cases hvy : v = y
        · subst hvy; simp
        · simp only [Function.update_of_ne hvy]
          apply hket i
          simp only [Finset.mem_sdiff, List.mem_toFinset, List.mem_cons, not_or] at hv ⊢
          exact ⟨hv.1, hvy, hv.2⟩
    rw [hupd false, hupd true]

/-- Multiplying the phase by an additive term `p` whose variables are disjoint from `ys`
factors `e^{2πi p(env)}` out of `evalAux`. -/
theorem evalAux_add_phase_disjoint {n : ℕ} (ys : List ℕ) (p phase : RExpr ℝ)
    (ket : Fin n → BoolExpr) (hp : Disjoint p.fv ys.toFinset) (env : ℕ → Bool)
    (b : Fin n → Bool) :
    evalAux ys (.add p phase) ket env b =
      Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal (p.eval env)) *
        evalAux ys phase ket env b := by
  induction ys generalizing env with
  | nil =>
    simp only [evalAux_nil, RExpr.eval_add]
    split_ifs with h
    · push_cast
      rw [mul_add, Complex.exp_add]
    · simp
  | cons y ys ih =>
    have hy : y ∉ p.fv := fun hm =>
      Finset.disjoint_left.mp hp hm (by simp)
    have hdisj : Disjoint p.fv ys.toFinset :=
      Finset.disjoint_right.mpr fun v hv =>
        Finset.disjoint_right.mp hp (by simp [hv])
    simp only [evalAux_cons]
    rw [ih hdisj, ih hdisj, RExpr.eval_update_of_notMem hy, RExpr.eval_update_of_notMem hy,
      ← mul_add]

/-- Substituting a Boolean expression `g` for variable `x` inside `evalAux` when `x`
and `g.fv` are disjoint from `ys`. -/
theorem evalAux_subst {n : ℕ} (ys : List ℕ) (phase : RExpr ℝ) (ket : Fin n → BoolExpr)
    (x : ℕ) (g : BoolExpr) (hx : x ∉ ys) (hg : Disjoint g.fv ys.toFinset)
    (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux ys (phase.subst x g) (fun i => (ket i).subst x g) env b =
      evalAux ys phase ket (Function.update env x (g.eval env)) b := by
  induction ys generalizing env with
  | nil =>
    simp only [evalAux_nil, RExpr.eval_subst, BoolExpr.eval_subst]
  | cons y ys ih =>
    have hxy : x ≠ y := fun h => hx (by simp [h])
    have hx' : x ∉ ys := fun h => hx (by simp [h])
    have hy : y ∉ g.fv := fun hm => Finset.disjoint_left.mp hg hm (by simp)
    have hg' : Disjoint g.fv ys.toFinset :=
      Finset.disjoint_right.mpr fun v hv => Finset.disjoint_right.mp hg (by simp [hv])
    simp only [evalAux_cons]
    rw [ih hx' hg', ih hx' hg', BoolExpr.eval_update_of_notMem hy,
      BoolExpr.eval_update_of_notMem hy, Function.update_comm hxy, Function.update_comm hxy]

/-! ### Soundness of Clifford (`fig:cliffrewrite`) & TH (`fig:threwrite`) rules -/

/-- Soundness of Rule `(E)` (`fig:cliffrewrite`, `main.tex:249`):
`∑_{y ∈ ℤ₂} |Ψ⟩ = 2 |Ψ⟩` when `y ∉ FV(Ψ)`. -/
theorem ruleE_sound {n : ℕ} (y : ℕ) (Ψ : BalancedSOP n) (hy : y ∉ Ψ.fv) (env : ℕ → Bool) :
    ({ norm := Ψ.norm, boundVars := y :: Ψ.boundVars, phase := Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := 2 * Ψ.norm, boundVars := Ψ.boundVars, phase := Ψ.phase,
         ket := Ψ.ket } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hupd (c : Bool) :
      evalAux Ψ.boundVars Ψ.phase Ψ.ket (Function.update env y c) =
      evalAux Ψ.boundVars Ψ.phase Ψ.ket env := by
    apply evalAux_congr
    · intro v hv
      have hvy : v ≠ y := by
        intro h
        subst h
        simp only [Finset.mem_sdiff, List.mem_toFinset] at hv
        exact hy (Finset.mem_sdiff.mpr ⟨Finset.mem_union_left _ hv.1, by simp [hv.2]⟩)
      exact Function.update_of_ne hvy _ _
    · intro i v hv
      have hvy : v ≠ y := by
        intro h
        subst h
        simp only [Finset.mem_sdiff, List.mem_toFinset] at hv
        exact hy (Finset.mem_sdiff.mpr
          ⟨Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, hv.1⟩),
           by simp [hv.2]⟩)
      exact Function.update_of_ne hvy _ _
  rw [hupd false, hupd true]
  ring

/-- Updating a variable absent from `Ψ.bodyFv` does not change `evalAux`. -/
private theorem evalAux_update_of_notMem_bodyFv {n : ℕ} (Ψ : BalancedSOP n) {v : ℕ}
    (hv : v ∉ Ψ.bodyFv) (c : Bool) (env : ℕ → Bool) (b : Fin n → Bool) :
    evalAux Ψ.boundVars Ψ.phase Ψ.ket (Function.update env v c) b =
      evalAux Ψ.boundVars Ψ.phase Ψ.ket env b := by
  have := evalAux_congr Ψ.boundVars Ψ.phase Ψ.ket (env₁ := Function.update env v c) (env₂ := env)
    (fun w hw => Function.update_of_ne (fun h => by
      subst h; exact hv (Finset.mem_union_left _ (Finset.mem_sdiff.mp hw).1)) _ _)
    (fun i w hw => Function.update_of_ne (fun h => by
      subst h
      exact hv (Finset.mem_union_right _
        (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ _, (Finset.mem_sdiff.mp hw).1⟩))) _ _)
  exact congrFun this b

/-- Soundness of Rule `(H)` (`fig:cliffrewrite`, `main.tex:250`):
`∑_{x,y ∈ ℤ₂} (-1)^{y(x ⊕ f)} |Ψ(x)⟩ = 2 |Ψ(f)⟩` when `x, y ∉ FV(f)`, `y ∉ FV(Ψ)`,
and `x, y, FV(f)` are disjoint from `Ψ.boundVars`. -/
theorem ruleH_sound {n : ℕ} (x y : ℕ) (f : BoolExpr) (Ψ : BalancedSOP n)
    (hxy : x ≠ y) (hxf : x ∉ f.fv) (hyf : y ∉ f.fv)
    (hyΨ : y ∉ Ψ.bodyFv) (hx_b : x ∉ Ψ.boundVars) (hy_b : y ∉ Ψ.boundVars)
    (hf_b : Disjoint f.fv Ψ.boundVars.toFinset) (env : ℕ → Bool) :
    ({ norm := Ψ.norm,
       boundVars := x :: y :: Ψ.boundVars,
       phase := .add (.mul (.const (1 / 2 : ℝ)) (liftRExpr (.mul (.var y) (.xor (.var x) f))))
         Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := 2 * Ψ.norm,
         boundVars := Ψ.boundVars,
         phase := Ψ.phase.subst x f,
         ket := fun i => (Ψ.ket i).subst x f } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hdisj :
      Disjoint (RExpr.mul (.const (1 / 2 : ℝ))
        (liftRExpr (.mul (.var y) (.xor (.var x) f)))).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr, BoolExpr.fv_mul,
      BoolExpr.fv_var, BoolExpr.fv_xor, Finset.disjoint_union_left,
      Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, hx_b, hf_b⟩
  have hdisj_y (c : Bool) (env' : ℕ → Bool) :=
    evalAux_update_of_notMem_bodyFv Ψ hyΨ c env' b
  rw [evalAux_add_phase_disjoint _ _ _ _ hdisj, evalAux_add_phase_disjoint _ _ _ _ hdisj,
    evalAux_add_phase_disjoint _ _ _ _ hdisj, evalAux_add_phase_disjoint _ _ _ _ hdisj]
  rw [hdisj_y false, hdisj_y true, hdisj_y false, hdisj_y true]
  rw [evalAux_subst _ _ _ _ _ hx_b hf_b]
  have hf_upd (cx cy : Bool) :
      f.eval (Function.update (Function.update env x cx) y cy) = f.eval env := by
    rw [BoolExpr.eval_update_of_notMem hyf, BoolExpr.eval_update_of_notMem hxf]
  have hx_upd (cx cy : Bool) :
      Function.update (Function.update env x cx) y cy x = cx := by
    rw [Function.update_of_ne hxy, Function.update_self]
  simp only [RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr, BoolExpr.eval_mul,
    BoolExpr.eval_var, BoolExpr.eval_xor, Function.update_self, hf_upd, hx_upd]
  cases hf : f.eval env <;>
    simp only [Bool.false_and, Bool.true_and, Bool.xor_false, Bool.xor_true, Bool.not_false,
      Bool.not_true, ↓reduceIte, Bool.false_eq_true, mul_zero, mul_one, Complex.ofReal_zero,
      Complex.exp_zero, exp_two_pi_I_half] <;> ring

/-- Soundness of Rule `(ω)` (`fig:cliffrewrite`, `main.tex:251`):
`∑_{y ∈ ℤ₂} i^y (-1)^{y f} |Ψ⟩ = ω √2 (-i)^{\overline{f}} |Ψ⟩` when `y ∉ FV(f) ∪ FV(Ψ)`. -/
theorem ruleOmega_sound {n : ℕ} (y : ℕ) (f : BoolExpr) (Ψ : BalancedSOP n)
    (hyf : y ∉ f.fv) (hyΨ : y ∉ Ψ.bodyFv) (hy_b : y ∉ Ψ.boundVars)
    (hf_b : Disjoint f.fv Ψ.boundVars.toFinset) (env : ℕ → Bool) :
    ({ norm := Ψ.norm,
       boundVars := y :: Ψ.boundVars,
       phase := .add
         (.add (.mul (.const (1 / 4 : ℝ)) (liftRExpr (.var y)))
           (.mul (.const (1 / 2 : ℝ)) (liftRExpr (.mul (.var y) f))))
         Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := omega * (Real.sqrt 2 : ℂ) * Ψ.norm,
         boundVars := Ψ.boundVars,
         phase := .add (.mul (.const (-1 / 4 : ℝ)) (liftRExpr f)) Ψ.phase,
         ket := Ψ.ket } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hdisjL :
      Disjoint (RExpr.add (.mul (.const (1 / 4 : ℝ)) (liftRExpr (.var y)))
        (.mul (.const (1 / 2 : ℝ)) (liftRExpr (.mul (.var y) f)))).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_add, RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr,
      BoolExpr.fv_var, BoolExpr.fv_mul, Finset.disjoint_union_left,
      Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, hy_b, hf_b⟩
  have hdisjR :
      Disjoint (RExpr.mul (.const (-1 / 4 : ℝ)) (liftRExpr f)).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr]
    exact hf_b
  rw [evalAux_add_phase_disjoint _ _ _ _ hdisjL, evalAux_add_phase_disjoint _ _ _ _ hdisjL,
    evalAux_add_phase_disjoint _ _ _ _ hdisjR]
  have hupd (c : Bool) := evalAux_update_of_notMem_bodyFv Ψ hyΨ c env b
  rw [hupd false, hupd true, omega_mul_sqrt_two]
  simp only [RExpr.eval_add, RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr,
    BoolExpr.eval_var, BoolExpr.eval_mul, Function.update_self,
    BoolExpr.eval_update_of_notMem hyf]
  cases hf : f.eval env
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, mul_zero, add_zero,
      mul_one, Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_quarter]
    ring
  · simp only [Bool.false_eq_true, ↓reduceIte, Bool.false_and, Bool.true_and, mul_zero, add_zero,
      mul_one, Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_neg_quarter]
    have h34 : Complex.exp (2 * Real.pi * Complex.I * Complex.ofReal ((1 / 4 : ℝ) + 1 / 2)) =
        -Complex.I := by
      have harg : (2 * Real.pi * Complex.I * Complex.ofReal ((1 / 4 : ℝ) + 1 / 2)) =
          2 * Real.pi * Complex.I * ((1 / 4 : ℝ) : ℂ) +
          2 * Real.pi * Complex.I * ((1 / 2 : ℝ) : ℂ) := by
        push_cast
        ring
      rw [harg, Complex.exp_add, exp_two_pi_I_quarter, exp_two_pi_I_half]
      ring
    rw [h34]
    have hI2 : Complex.I * Complex.I = -1 := Complex.I_mul_I
    linear_combination Ψ.norm * evalAux Ψ.boundVars Ψ.phase Ψ.ket env b * hI2

/-- Soundness of the Toffoli+Hadamard rule `(Z)` (`fig:threwrite`, `main.tex:297`):
`∑_{y, x ∈ ℤ₂} (-1)^y |Ψ⟩ = 0 |Ψ⟩` when `y ∉ FV(Ψ)`. -/
theorem ruleZ_sound {n : ℕ} (y x : ℕ) (Ψ : BalancedSOP n)
    (hyΨ : y ∉ Ψ.bodyFv) (hy_b : y ∉ Ψ.boundVars) (env : ℕ → Bool) :
    ({ norm := Ψ.norm,
       boundVars := y :: x :: Ψ.boundVars,
       phase := .add (.mul (.const (1 / 2 : ℝ)) (liftRExpr (.var y))) Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := 0, boundVars := Ψ.boundVars, phase := Ψ.phase,
         ket := Ψ.ket } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons, zero_mul]
  have hdisj : Disjoint (RExpr.mul (.const (1 / 2 : ℝ)) (liftRExpr (.var y))).fv
      Ψ.boundVars.toFinset := by
    simp [hy_b]
  rw [evalAux_add_phase_disjoint _ _ _ _ hdisj, evalAux_add_phase_disjoint _ _ _ _ hdisj,
    evalAux_add_phase_disjoint _ _ _ _ hdisj, evalAux_add_phase_disjoint _ _ _ _ hdisj]
  have hupd_y (c : Bool) (env' : ℕ → Bool) :=
    evalAux_update_of_notMem_bodyFv Ψ hyΨ c env' b
  by_cases hxy : y = x
  · subst hxy
    simp only [hupd_y, RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr, BoolExpr.eval_var,
      Function.update_self, Bool.false_eq_true, ↓reduceIte, mul_zero, mul_one,
      Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_half]
    ring
  · have hcomm (c₁ c₂ : Bool) :
        Function.update (Function.update env y c₁) x c₂ =
        Function.update (Function.update env x c₂) y c₁ :=
      Function.update_comm hxy c₁ c₂ env
    rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true]
    simp only [hupd_y, RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr, BoolExpr.eval_var,
      Function.update_self, Bool.false_eq_true, ↓reduceIte,
      mul_zero, mul_one, Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_half]
    ring

/-- Soundness of the Toffoli+Hadamard rule `(Hrel)` (`fig:threwrite`, `main.tex:296`):
`∑_{y, x ∈ ℤ₂} (-1)^{y·f + x·g} |Ψ⟩ = 2 ∑_{y ∈ ℤ₂} (-1)^{y(f + g + f·g)} |Ψ⟩`. -/
theorem ruleHrel_sound {n : ℕ} (y x : ℕ) (f g : BoolExpr) (Ψ : BalancedSOP n)
    (hxy : x ≠ y) (hxf : x ∉ f.fv) (hyf : y ∉ f.fv) (hxg : x ∉ g.fv) (hyg : y ∉ g.fv)
    (hxΨ : x ∉ Ψ.bodyFv) (hyΨ : y ∉ Ψ.bodyFv) (hx_b : x ∉ Ψ.boundVars) (hy_b : y ∉ Ψ.boundVars)
    (hf_b : Disjoint f.fv Ψ.boundVars.toFinset) (hg_b : Disjoint g.fv Ψ.boundVars.toFinset)
    (env : ℕ → Bool) :
    ({ norm := Ψ.norm,
       boundVars := y :: x :: Ψ.boundVars,
       phase := .add (.mul (.const (1 / 2 : ℝ))
         (liftRExpr (.xor (.mul (.var y) f) (.mul (.var x) g)))) Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := 2 * Ψ.norm,
         boundVars := y :: Ψ.boundVars,
         phase := .add (.mul (.const (1 / 2 : ℝ))
           (liftRExpr (.mul (.var y) (.xor (.xor f g) (.mul f g))))) Ψ.phase,
         ket := Ψ.ket } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hdisjL : Disjoint (RExpr.mul (.const (1 / 2 : ℝ))
      (liftRExpr (.xor (.mul (.var y) f) (.mul (.var x) g)))).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr, BoolExpr.fv_xor,
      BoolExpr.fv_mul, BoolExpr.fv_var, Finset.disjoint_union_left,
      Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨⟨hy_b, hf_b⟩, ⟨hx_b, hg_b⟩⟩
  have hdisjR : Disjoint (RExpr.mul (.const (1 / 2 : ℝ))
      (liftRExpr (.mul (.var y) (.xor (.xor f g) (.mul f g))))).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr, BoolExpr.fv_mul,
      BoolExpr.fv_var, BoolExpr.fv_xor, Finset.disjoint_union_left,
      Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, ⟨hf_b, hg_b⟩, ⟨hf_b, hg_b⟩⟩
  rw [evalAux_add_phase_disjoint _ _ _ _ hdisjL, evalAux_add_phase_disjoint _ _ _ _ hdisjL,
    evalAux_add_phase_disjoint _ _ _ _ hdisjL, evalAux_add_phase_disjoint _ _ _ _ hdisjL,
    evalAux_add_phase_disjoint _ _ _ _ hdisjR, evalAux_add_phase_disjoint _ _ _ _ hdisjR]
  have hupd_y (c : Bool) (env' : ℕ → Bool) :=
    evalAux_update_of_notMem_bodyFv Ψ hyΨ c env' b
  have hupd_x (c : Bool) (env' : ℕ → Bool) :=
    evalAux_update_of_notMem_bodyFv Ψ hxΨ c env' b
  simp only [hupd_x, hupd_y, RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr, BoolExpr.eval_xor,
    BoolExpr.eval_mul, BoolExpr.eval_var, Function.update_self,
    Function.update_of_ne (Ne.symm hxy), BoolExpr.eval_update_of_notMem hxf,
    BoolExpr.eval_update_of_notMem hyf, BoolExpr.eval_update_of_notMem hxg,
    BoolExpr.eval_update_of_notMem hyg]
  cases f.eval env <;> cases g.eval env <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mul_zero,
      mul_one, Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_half] <;> ring

/-- Soundness of the Toffoli+Hadamard rule `(Hgen)` (`fig:threwrite`, `main.tex:295`):
`∑_{y, x ∈ ℤ₂} (-1)^{y(x·g + g·f + 1)} |Ψ(x)⟩ = ∑_{y ∈ ℤ₂} (-1)^{y(g + 1)} |Ψ(1 + f)⟩`. -/
theorem ruleHgen_sound {n : ℕ} (y x : ℕ) (f g : BoolExpr) (Ψ : BalancedSOP n)
    (hxy : x ≠ y) (hxf : x ∉ f.fv) (hyf : y ∉ f.fv) (hxg : x ∉ g.fv) (hyg : y ∉ g.fv)
    (hyΨ : y ∉ Ψ.bodyFv) (hx_b : x ∉ Ψ.boundVars) (hy_b : y ∉ Ψ.boundVars)
    (hf_b : Disjoint f.fv Ψ.boundVars.toFinset) (hg_b : Disjoint g.fv Ψ.boundVars.toFinset)
    (env : ℕ → Bool) :
    ({ norm := Ψ.norm,
       boundVars := y :: x :: Ψ.boundVars,
       phase := .add (.mul (.const (1 / 2 : ℝ))
         (liftRExpr (.mul (.var y) (.xor (.xor (.mul (.var x) g) (.mul g f)) .one)))) Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := Ψ.norm,
         boundVars := y :: Ψ.boundVars,
         phase := .add (.mul (.const (1 / 2 : ℝ))
           (liftRExpr (.mul (.var y) (.xor g .one)))) (Ψ.phase.subst x (.xor .one f)),
         ket := fun i => (Ψ.ket i).subst x (.xor .one f) } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hdisjL : Disjoint (RExpr.mul (.const (1 / 2 : ℝ))
      (liftRExpr (.mul (.var y) (.xor (.xor (.mul (.var x) g) (.mul g f)) .one)))).fv
      Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr, BoolExpr.fv_mul,
      BoolExpr.fv_var, BoolExpr.fv_xor, BoolExpr.fv_one, Finset.union_empty,
      Finset.disjoint_union_left, Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, ⟨hx_b, hg_b⟩, ⟨hg_b, hf_b⟩⟩
  have hdisjR : Disjoint (RExpr.mul (.const (1 / 2 : ℝ))
      (liftRExpr (.mul (.var y) (.xor g .one)))).fv Ψ.boundVars.toFinset := by
    simp only [RExpr.fv_mul, RExpr.fv_const, Finset.empty_union, fv_liftRExpr, BoolExpr.fv_mul,
      BoolExpr.fv_var, BoolExpr.fv_xor, BoolExpr.fv_one, Finset.union_empty,
      Finset.disjoint_union_left, Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, hg_b⟩
  have h1f_b : Disjoint (BoolExpr.xor .one f).fv Ψ.boundVars.toFinset := by
    simpa [BoolExpr.fv_xor, BoolExpr.fv_one] using hf_b
  rw [evalAux_add_phase_disjoint _ _ _ _ hdisjL, evalAux_add_phase_disjoint _ _ _ _ hdisjL,
    evalAux_add_phase_disjoint _ _ _ _ hdisjL, evalAux_add_phase_disjoint _ _ _ _ hdisjL,
    evalAux_add_phase_disjoint _ _ _ _ hdisjR, evalAux_add_phase_disjoint _ _ _ _ hdisjR,
    evalAux_subst _ _ _ _ _ hx_b h1f_b, evalAux_subst _ _ _ _ _ hx_b h1f_b]
  have hupd_y (c : Bool) (env' : ℕ → Bool) :=
    evalAux_update_of_notMem_bodyFv Ψ hyΨ c env' b
  have hcomm (cy cx : Bool) :
      Function.update (Function.update env y cy) x cx =
      Function.update (Function.update env x cx) y cy :=
    Function.update_comm (Ne.symm hxy) cy cx env
  rw [hcomm false false, hcomm false true, hcomm true false, hcomm true true,
    hupd_y false, hupd_y true, hupd_y false, hupd_y true]
  simp only [BoolExpr.eval_xor, BoolExpr.eval_one, BoolExpr.eval_update_of_notMem hyf]
  rw [hcomm false, hcomm true, hupd_y false, hupd_y true]
  simp only [RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr, BoolExpr.eval_mul,
    BoolExpr.eval_var, BoolExpr.eval_xor, BoolExpr.eval_one, Function.update_self,
    Function.update_of_ne hxy, BoolExpr.eval_update_of_notMem hxf,
    BoolExpr.eval_update_of_notMem hyf, BoolExpr.eval_update_of_notMem hxg,
    BoolExpr.eval_update_of_notMem hyg]
  cases hf : f.eval env <;> cases hg : g.eval env <;>
    simp only [Bool.and_false, Bool.and_true, Bool.xor_false,
      Bool.xor_true, Bool.not_false, Bool.not_true, ↓reduceIte, Bool.false_eq_true, mul_zero,
      mul_one, Complex.ofReal_zero, Complex.exp_zero, exp_two_pi_I_half] <;> ring

/-- Soundness of the variable-change rule (`main.tex:262`):
`∑_{y ∈ ℤ₂} |Ψ(y)⟩ = ∑_{y ∈ ℤ₂} |Ψ(y ⊕ f)⟩` whenever `y ∉ FV(f)` and `y, FV(f)`
are disjoint from `Ψ.boundVars`. -/
theorem variable_change_sound {n : ℕ} (y : ℕ) (f : BoolExpr) (Ψ : BalancedSOP n)
    (hyf : y ∉ f.fv) (hy_b : y ∉ Ψ.boundVars) (hf_b : Disjoint f.fv Ψ.boundVars.toFinset)
    (env : ℕ → Bool) :
    ({ norm := Ψ.norm, boundVars := y :: Ψ.boundVars, phase := Ψ.phase,
       ket := Ψ.ket } : BalancedSOP n).eval env =
      ({ norm := Ψ.norm, boundVars := y :: Ψ.boundVars,
         phase := Ψ.phase.subst y (.xor (.var y) f),
         ket := fun i => (Ψ.ket i).subst y (.xor (.var y) f) } : BalancedSOP n).eval env := by
  funext b
  simp only [eval_apply, evalAux_cons]
  have hdisj : Disjoint (BoolExpr.xor (.var y) f).fv Ψ.boundVars.toFinset := by
    simp only [BoolExpr.fv_xor, BoolExpr.fv_var, Finset.disjoint_union_left,
      Finset.disjoint_singleton_left, List.mem_toFinset]
    exact ⟨hy_b, hf_b⟩
  rw [evalAux_subst _ _ _ _ _ hy_b hdisj, evalAux_subst _ _ _ _ _ hy_b hdisj]
  simp only [BoolExpr.eval_xor, BoolExpr.eval_var, Function.update_self,
    BoolExpr.eval_update_of_notMem hyf, Function.update_idem]
  cases f.eval env <;> simp [add_comm]

end BalancedSOP

/-! ### Worked Examples from Sections 2–3 (`main.tex:191-399`) -/

/-- `X` gate as a balanced sum-over-paths: `X|x⟩ = |1 ⊕ x⟩` (`ex:cliffordt2`, `main.tex:195`). -/
def xGateSOP : BalancedSOP 1 :=
  ⟨1, [], .const 0, fun _ => .xor .one (.var 0)⟩

/-- `T` gate as a balanced sum-over-paths: `T|y⟩ = ω^y |y⟩` (`ex:cliffordt2`, `main.tex:196`). -/
noncomputable def tGateSOP : BalancedSOP 1 :=
  ⟨1, [], .mul (.const (1 / 8 : ℝ)) (liftRExpr (.var 0)), fun _ => .var 0⟩

/-- Composed `TX` gate as a balanced sum-over-paths:
`TX|x⟩ = ω^{1 - x} |1 ⊕ x⟩` (`ex:cliffordt2`, `main.tex:200`). -/
noncomputable def txGateSOP : BalancedSOP 1 :=
  ⟨1, [], .mul (.const (1 / 8 : ℝ)) (.sub (.const 1) (liftRExpr (.var 0))),
   fun _ => .xor .one (.var 0)⟩

/-- Verification of Example `ex:cliffordt2` (`main.tex:191-202`):
the linear operator of `TX` equals the composition `T ∘ X`. -/
theorem txGate_comp_eq :
    txGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ) =
      (tGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ)).comp
        (xGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ)) := by
  apply LinearMap.ext
  intro v
  have hbasis (x : Fin 1 → Bool) :
      txGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ) (Pi.single x 1) =
        tGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ)
          (xGateSOP.toLinearMap (Fin.val : Fin 1 → ℕ) (Pi.single x 1)) := by
    rw [BalancedSOP.toLinearMap_single, BalancedSOP.toLinearMap_single]
    have hx_eval :
        xGateSOP.eval (UnbalancedSOP.inputEnv (Fin.val : Fin 1 → ℕ) x) =
          Pi.single (fun _ : Fin 1 => !(x 0)) (1 : ℂ) := by
      funext y
      simp only [BalancedSOP.eval_apply, xGateSOP, BalancedSOP.evalAux_nil, BoolExpr.eval_xor,
        BoolExpr.eval_one, BoolExpr.eval_var, RExpr.eval_const, Complex.ofReal_zero, mul_zero,
        Complex.exp_zero, one_mul, Bool.true_xor]
      have h0 : UnbalancedSOP.inputEnv (Fin.val : Fin 1 → ℕ) x 0 = x 0 :=
        UnbalancedSOP.inputEnv_apply Fin.val_injective x 0
      rw [h0]
      by_cases h : (fun _ : Fin 1 => !(x 0)) = y
      · subst h; simp
      · simp [h]
    rw [hx_eval, BalancedSOP.toLinearMap_single]
    funext out
    simp only [BalancedSOP.eval_apply, txGateSOP, tGateSOP, BalancedSOP.evalAux_nil,
      BoolExpr.eval_xor, BoolExpr.eval_one, BoolExpr.eval_var, Bool.true_xor, RExpr.eval_mul,
      RExpr.eval_const, RExpr.eval_sub, eval_liftRExpr, one_mul]
    have h0 : UnbalancedSOP.inputEnv (Fin.val : Fin 1 → ℕ) x 0 = x 0 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective x 0
    have h0' :
        UnbalancedSOP.inputEnv (Fin.val : Fin 1 → ℕ) (fun _ => !(x 0)) 0 = !(x 0) :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective (fun _ => !(x 0)) 0
    rw [h0, h0']
    cases x 0 <;> simp
  have hv : v = ∑ x : Fin 1 → Bool, v x • Pi.single x (1 : ℂ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, LinearMap.comp_apply, hbasis]

/-- Exact linear operator of the controlled-Hadamard gate `Λ(H)` (`main.tex:209`):
`Λ(H) = |0⟩⟨0| ⊗ I + |1⟩⟨1| ⊗ H`. -/
noncomputable def controlledHadamardMat :
    ((Fin 2 → Bool) → ℂ) →ₗ[ℂ] ((Fin 2 → Bool) → ℂ) where
  toFun v b :=
    if b 0 = false then v b
    else (1 / (Real.sqrt 2 : ℂ)) *
      (v (Fin.cons true (fun _ => false)) +
        (if b 1 = true then -1 else 1) * v (Fin.cons true (fun _ => true)))
  map_add' u v := by
    funext b
    simp only [Pi.add_apply]
    split_ifs <;> ring
  map_smul' c v := by
    funext b
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]
    split_ifs <;> ring

/-- Balanced sum-over-paths representation of `Λ(H)` (`main.tex:213`):
`1/√2 ∑_{y ∈ ℤ₂} ω^{(1-x₁)(2y-1)} (-1)^{x₁ x₂ y} |x₁, (1⊕x₁)x₂ ⊕ x₁ y⟩`. -/
noncomputable def balancedControlledHadamard : BalancedSOP 2 where
  norm := 1 / (Real.sqrt 2 : ℂ)
  boundVars := [2]
  phase :=
    .add
      (.mul (.const (1 / 8 : ℝ))
        (.mul (.sub (.const 1) (liftRExpr (.var 0)))
          (.sub (.mul (.const 2) (liftRExpr (.var 2))) (.const 1))))
      (.mul (.const (1 / 2 : ℝ))
        (liftRExpr (.mul (.mul (.var 0) (.var 1)) (.var 2))))
  ket := ![.var 0, .xor (.mul (BoolExpr.var 0).neg (.var 1)) (.mul (.var 0) (.var 2))]

/-- Unbalanced sum-over-paths representation of `Λ(H)` (`main.tex:357`):
`∑_{y ∈ ℤ₂} 0^{¬x₁ (x₂ ⊕ y)} (1/√2)^{x₁} (-1)^{x₁ x₂ y} |x₁, y⟩`. -/
noncomputable def unbalancedControlledHadamard : UnbalancedSOP ℂ 2 where
  boundVars := [2]
  amp :=
    .mul
      (.mul
        (.pow (.const 0) (.mul (BoolExpr.var 0).neg (.xor (.var 1) (.var 2))))
        (.pow (.const (1 / (Real.sqrt 2 : ℂ))) (.var 0)))
      (.pow (.const (-1)) (.mul (.mul (.var 0) (.var 1)) (.var 2)))
  ket := ![.var 0, .var 2]

/-- Verification of the balanced `Λ(H)` representation (`main.tex:206-218`). -/
theorem balancedControlledHadamard_toLinearMap :
    balancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) = controlledHadamardMat := by
  apply LinearMap.ext
  intro v
  have hbasis (x : Fin 2 → Bool) :
      balancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) (Pi.single x 1) =
        controlledHadamardMat (Pi.single x 1) := by
    rw [BalancedSOP.toLinearMap_single]
    funext b
    simp only [BalancedSOP.eval_apply, balancedControlledHadamard, BalancedSOP.evalAux_cons,
      BalancedSOP.evalAux_nil, controlledHadamardMat, LinearMap.coe_mk, AddHom.coe_mk]
    have hx0 : UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) x 0 = x 0 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective x 0
    have hx1 : UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) x 1 = x 1 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective x 1
    have hfun (c : Bool) :
        (fun i : Fin 2 =>
          ((![BoolExpr.var 0,
              BoolExpr.xor (.mul (BoolExpr.var 0).neg (.var 1))
                (.mul (.var 0) (.var 2))]) i).eval
            (Function.update (UnbalancedSOP.inputEnv Fin.val x) 2 c)) =
        ![x 0, (!x 0 && x 1) ^^ (x 0 && c)] := by
      funext i
      fin_cases i
      · simp [hx0]
      · simp [hx0, hx1]
    rw [hfun false, hfun true]
    have hpi (w : Fin 2 → Bool) :
        (Pi.single x (1 : ℂ) : (Fin 2 → Bool) → ℂ) w = if w = x then 1 else 0 := by
      simp [Pi.single_apply]
    simp only [hpi, RExpr.eval_add, RExpr.eval_mul, RExpr.eval_const, RExpr.eval_sub,
      eval_liftRExpr, BoolExpr.eval_var, BoolExpr.eval_mul,
      Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), hx0, hx1]
    have hfin_eq : ∀ a₁ a₂ b₁ b₂ : Bool,
        ((![a₁, a₂] : Fin 2 → Bool) = ![b₁, b₂]) ↔ (a₁ = b₁ ∧ a₂ = b₂) := by
      intro a₁ a₂ b₁ b₂
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have hx_vec : x = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    have hb_vec : b = ![b 0, b 1] := by
      funext i; fin_cases i <;> rfl
    have hcons (c : Bool) : Fin.cons true (fun _ : Fin 1 => c) = ![true, c] := by
      funext i; fin_cases i <;> rfl
    have hhalf_c : Complex.exp (2 * Real.pi * Complex.I * (1 / 2 : ℂ)) = -1 := by
      simpa using exp_two_pi_I_half
    have hneg_omega :
        Complex.exp (-(2 * Real.pi * Complex.I * (1 / 8 : ℂ))) = omega⁻¹ := by
      rw [omega, ← Complex.exp_neg]
      congr 1
      ring
    have hpos_omega :
        Complex.exp (2 * Real.pi * Complex.I * (1 / 8 : ℂ)) = omega := by
      rw [omega]
      congr 1
      ring
    rw [hcons false, hcons true]
    conv_lhs => rw [hb_vec]
    conv_rhs => rw [hb_vec, hx_vec]
    cases hx0_val : x 0 <;> cases hx1_val : x 1 <;> cases hb0_val : b 0 <;> cases hb1_val : b 1
    all_goals
      simp only [hfin_eq, Bool.false_eq_true, Bool.true_eq_false, Bool.not_false, Bool.not_true,
        Bool.and_false, Bool.and_true, Bool.xor_false, Bool.xor_true, and_self, and_false,
        false_and, ↓reduceIte, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      norm_num [hhalf_c, hneg_omega, hpos_omega]
    · have hsum := omega_add_inv_div_sqrt_two
      calc
        (Real.sqrt 2 : ℂ)⁻¹ * (omega⁻¹ + omega) =
            (omega + omega⁻¹) / (Real.sqrt 2 : ℂ) := by ring
        _ = 1 := hsum
    · have hsum := omega_add_inv_div_sqrt_two
      calc
        (Real.sqrt 2 : ℂ)⁻¹ * (omega⁻¹ + omega) =
            (omega + omega⁻¹) / (Real.sqrt 2 : ℂ) := by ring
        _ = 1 := hsum
  have hv : v = ∑ x : Fin 2 → Bool, v x • Pi.single x (1 : ℂ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, hbasis]

/-- Evaluation of `UnbalancedSOP.toLinearMap` on a computational basis vector `Pi.single x 1`. -/
theorem unbalanced_toLinearMap_single {R : Type*} [CommRing R] {n m : ℕ}
    (inputVars : Fin n → ℕ) (Ψ : UnbalancedSOP R m) (x : Fin n → Bool) :
    Ψ.toLinearMap inputVars (Pi.single x 1) = Ψ.eval (UnbalancedSOP.inputEnv inputVars x) := by
  rw [UnbalancedSOP.toLinearMap_apply]
  rw [Finset.sum_eq_single x]
  · simp
  · intro y _ hyx
    simp [Pi.single_eq_of_ne hyx]
  · intro hx
    exact absurd (Finset.mem_univ x) hx

/-- Verification of the unbalanced `Λ(H)` representation (`main.tex:354-359`). -/
theorem unbalancedControlledHadamard_toLinearMap :
    unbalancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) = controlledHadamardMat := by
  apply LinearMap.ext
  intro v
  have hbasis (x : Fin 2 → Bool) :
      unbalancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) (Pi.single x 1) =
        controlledHadamardMat (Pi.single x 1) := by
    rw [unbalanced_toLinearMap_single]
    funext b
    simp only [UnbalancedSOP.eval_eq_evalAux, unbalancedControlledHadamard,
      UnbalancedSOP.evalAux_cons, UnbalancedSOP.evalAux_nil, controlledHadamardMat,
      LinearMap.coe_mk, AddHom.coe_mk]
    have hx0 : UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) x 0 = x 0 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective x 0
    have hx1 : UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) x 1 = x 1 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective x 1
    have hfun (c : Bool) :
        (fun i : Fin 2 =>
          ((![BoolExpr.var 0, BoolExpr.var 2]) i).eval
            (Function.update (UnbalancedSOP.inputEnv Fin.val x) 2 c)) = ![x 0, c] := by
      funext i
      fin_cases i
      · simp [hx0]
      · simp
    rw [hfun false, hfun true]
    have hpi (w : Fin 2 → Bool) :
        (Pi.single x (1 : ℂ) : (Fin 2 → Bool) → ℂ) w = if w = x then 1 else 0 := by
      simp [Pi.single_apply]
    simp only [hpi, RExpr.eval_mul, RExpr.eval_pow, RExpr.eval_const, BoolExpr.eval_mul,
      BoolExpr.eval_neg, BoolExpr.eval_var, BoolExpr.eval_xor, Function.update_self,
      Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2), hx0, hx1]
    have hfin_eq : ∀ a₁ a₂ b₁ b₂ : Bool,
        ((![a₁, a₂] : Fin 2 → Bool) = ![b₁, b₂]) ↔ (a₁ = b₁ ∧ a₂ = b₂) := by
      intro a₁ a₂ b₁ b₂
      constructor
      · intro h
        exact ⟨congrFun h 0, congrFun h 1⟩
      · rintro ⟨rfl, rfl⟩
        rfl
    have hx_vec : x = ![x 0, x 1] := by
      funext i; fin_cases i <;> rfl
    have hb_vec : b = ![b 0, b 1] := by
      funext i; fin_cases i <;> rfl
    have hcons (c : Bool) : Fin.cons true (fun _ : Fin 1 => c) = ![true, c] := by
      funext i; fin_cases i <;> rfl
    rw [hcons false, hcons true]
    conv_lhs => rw [hb_vec]
    conv_rhs => rw [hb_vec, hx_vec]
    cases hx0_val : x 0 <;> cases hx1_val : x 1 <;> cases hb0_val : b 0 <;> cases hb1_val : b 1 <;>
      simp [hfin_eq]
  have hv : v = ∑ x : Fin 2 → Bool, v x • Pi.single x (1 : ℂ) := by
    funext x
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hv]
  conv_rhs => rw [hv]
  simp only [map_sum, map_smul, hbasis]

/-- The balanced and unbalanced sum-over-paths representations of `Λ(H)`
denote the exact same linear operator (`main.tex:213, 357`). -/
theorem balancedControlledHadamard_eq_unbalanced :
    balancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) =
      unbalancedControlledHadamard.toLinearMap (Fin.val : Fin 2 → ℕ) := by
  rw [balancedControlledHadamard_toLinearMap, unbalancedControlledHadamard_toLinearMap]

/-- Channel-state normal form of `Λ(H)` (`main.tex:393-399`):
input bits are `x₁, x₂` (indices `0, 1`) and output bits are `x₃, x₄` (indices `2, 3`). -/
noncomputable def normalFormControlledHadamard : UnbalancedSOP ℂ 4 :=
  UnbalancedSOP.normalForm fun b : Fin 4 → Bool =>
    controlledHadamardMat (Pi.single ![b 0, b 1] 1) ![b 2, b 3]

/-- The channel-state normal form of `Λ(H)` evaluates to the exact matrix entries
listed in `main.tex:396`: `1` on `0000`, `0101`; `1/√2` on `1010`, `1011`, `1110`;
`-1/√2` on `1111`; and `0` elsewhere. -/
theorem normalFormControlledHadamard_entries :
    normalFormControlledHadamard.denote ![false, false, false, false] = 1 ∧
    normalFormControlledHadamard.denote ![false, true, false, true] = 1 ∧
    normalFormControlledHadamard.denote ![true, false, true, false] = 1 / (Real.sqrt 2 : ℂ) ∧
    normalFormControlledHadamard.denote ![true, false, true, true] = 1 / (Real.sqrt 2 : ℂ) ∧
    normalFormControlledHadamard.denote ![true, true, true, false] = 1 / (Real.sqrt 2 : ℂ) ∧
    normalFormControlledHadamard.denote ![true, true, true, true] = -(1 / (Real.sqrt 2 : ℂ)) ∧
    normalFormControlledHadamard.denote ![false, false, true, false] = 0 := by
  simp only [normalFormControlledHadamard, UnbalancedSOP.denote_normalForm, controlledHadamardMat,
    LinearMap.coe_mk, AddHom.coe_mk, Pi.single_apply]
  have hcons (c : Bool) : Fin.cons true (fun _ : Fin 1 => c) = ![true, c] := by
    funext i; fin_cases i <;> rfl
  have hfin_eq : ∀ a₁ a₂ b₁ b₂ : Bool,
      ((![a₁, a₂] : Fin 2 → Bool) = ![b₁, b₂]) ↔ (a₁ = b₁ ∧ a₂ = b₂) := by
    intro a₁ a₂ b₁ b₂
    constructor
    · intro h
      exact ⟨congrFun h 0, congrFun h 1⟩
    · rintro ⟨rfl, rfl⟩
      rfl
  rw [hcons false, hcons true]
  simp [hfin_eq]

/-- ZX-calculus Hadamard gate as a balanced sum-over-paths (`main.tex:231`):
`H|x⟩ = 1/√2 ∑_{y ∈ ℤ₂} (-1)^{x y} |y⟩`. -/
noncomputable def zxHadamard : BalancedSOP 1 where
  norm := 1 / (Real.sqrt 2 : ℂ)
  boundVars := [1]
  phase := .mul (.const (1 / 2 : ℝ)) (liftRExpr (.mul (.var 0) (.var 1)))
  ket := fun _ => .var 1

/-- Evaluation of the ZX Hadamard balanced sum on basis states (`main.tex:231`). -/
theorem zxHadamard_eval (x b : Fin 1 → Bool) :
    zxHadamard.toLinearMap (Fin.val : Fin 1 → ℕ) (Pi.single x 1) b =
      (1 / (Real.sqrt 2 : ℂ)) * (if x 0 && b 0 then -1 else 1) := by
  rw [BalancedSOP.toLinearMap_single]
  simp only [BalancedSOP.eval_apply, zxHadamard, BalancedSOP.evalAux_cons,
    BalancedSOP.evalAux_nil, RExpr.eval_mul, RExpr.eval_const, eval_liftRExpr,
    BoolExpr.eval_mul, BoolExpr.eval_var, Function.update_self,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1)]
  have h0 : UnbalancedSOP.inputEnv (Fin.val : Fin 1 → ℕ) x 0 = x 0 :=
    UnbalancedSOP.inputEnv_apply Fin.val_injective x 0
  rw [h0]
  have hb : b = fun _ => b 0 := by funext i; fin_cases i; rfl
  conv_lhs => rw [hb]
  have hconst_eq : ∀ c₁ c₂ : Bool,
      ((fun _ : Fin 1 => c₁) = (fun _ : Fin 1 => c₂)) ↔ c₁ = c₂ := by
    intro c₁ c₂
    exact ⟨fun h => congrFun h 0, fun h => h ▸ rfl⟩
  have hhalf : Complex.exp (2 * Real.pi * Complex.I * (2 : ℂ)⁻¹) = -1 := by
    simpa using exp_two_pi_I_half
  cases x 0 <;> cases b 0 <;>
    simp [hconst_eq, hhalf]

/-- ZH-calculus generalized `H`-box as an unbalanced sum-over-paths (`main.tex:380`):
`H_α|x⃗⟩ = ∑_{y⃗ ∈ ℤ₂^m} α^{x₁⋯xₙ y₁⋯yₘ} |y⃗⟩` over any commutative ring `R`. -/
def zhHBox {R : Type*} (α : R) (n m : ℕ) : UnbalancedSOP R m where
  boundVars := (List.finRange m).map fun j => n + j.val
  amp :=
    .pow (.const α)
      (.mul
        (((List.finRange n).map fun i => BoolExpr.var i.val).foldr BoolExpr.mul .one)
        (((List.finRange m).map fun j => BoolExpr.var (n + j.val)).foldr BoolExpr.mul .one))
  ket := fun j => .var (n + j.val)

/-- Matrix entry evaluation of the ZH-calculus `H`-box (`main.tex:380`):
`⟨y⃗ | H_α | x⃗⟩ = α` if all bits of `x⃗` and `y⃗` are `1`, and `1` otherwise. -/
theorem zhHBox_entry {R : Type*} [CommRing R] (α : R) (n m : ℕ)
    (x : Fin n → Bool) (y : Fin m → Bool) :
    (zhHBox α n m).toLinearMap (Fin.val : Fin n → ℕ) (Pi.single x 1) y =
      if (∀ i, x i = true) ∧ (∀ j, y j = true) then α else 1 := by
  rw [unbalanced_toLinearMap_single, UnbalancedSOP.eval_eq_evalAux]
  let outVars : Fin m → ℕ := fun j => n + j.val
  have hout_inj : Function.Injective outVars :=
    fun j₁ j₂ h => Fin.ext (Nat.add_left_cancel h)
  change UnbalancedSOP.evalAux ((List.finRange m).map outVars)
    (zhHBox α n m).amp (fun j => .var (outVars j))
    (UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x) y = _
  rw [UnbalancedSOP.evalAux_var_ket_list (List.finRange m) (List.nodup_finRange m)
    outVars hout_inj]
  have hall : ∀ j : Fin m, j ∉ List.finRange m →
      UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x (outVars j) = y j :=
    fun j hj => (hj (List.mem_finRange j)).elim
  rw [ite_eq_left hall]
  have eval_foldr (env : ℕ → Bool) (fs : List BoolExpr) :
      (fs.foldr BoolExpr.mul .one).eval env = fs.all (BoolExpr.eval env) := by
    induction fs with
    | nil => simp
    | cons f fs ih =>
      simp only [List.foldr_cons, BoolExpr.eval_mul, List.all_cons, ih]
  let env' : ℕ → Bool := fun v =>
    match (List.finRange m).find? (fun j => decide (outVars j = v)) with
    | some j => y j
    | none => UnbalancedSOP.inputEnv (Fin.val : Fin n → ℕ) x v
  change (zhHBox α n m).amp.eval env' = _
  simp only [zhHBox, RExpr.eval_pow, RExpr.eval_const, BoolExpr.eval_mul, eval_foldr]
  have hx_all :
      (((List.finRange n).map fun i => BoolExpr.var i.val).all (BoolExpr.eval env')) =
      decide (∀ i : Fin n, x i = true) := by
    have hnone (i : Fin n) :
        (List.finRange m).find? (fun j => decide (outVars j = i.val)) = none := by
      rw [List.find?_eq_none]
      intro j _
      simp only [decide_eq_true_eq, outVars]
      omega
    rw [Bool.eq_iff_iff, List.all_map, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro h i
      have hi := h i (List.mem_finRange i)
      simp only [Function.comp_apply, BoolExpr.eval_var, env', hnone i] at hi
      rwa [UnbalancedSOP.inputEnv_apply Fin.val_injective x i] at hi
    · intro h i _
      simp only [Function.comp_apply, BoolExpr.eval_var, env', hnone i]
      rw [UnbalancedSOP.inputEnv_apply Fin.val_injective x i]
      exact h i
  have hy_all :
      (((List.finRange m).map fun j => BoolExpr.var (n + j.val)).all (BoolExpr.eval env')) =
      decide (∀ j : Fin m, y j = true) := by
    have hsome (j : Fin m) :
        (List.finRange m).find? (fun j' => decide (outVars j' = n + j.val)) = some j := by
      cases hfind : (List.finRange m).find? (fun j' => decide (outVars j' = n + j.val)) with
      | none =>
        have h := List.find?_eq_none.mp hfind j (List.mem_finRange j)
        simp [outVars] at h
      | some j' =>
        have h := List.find?_some hfind
        simp only [decide_eq_true_eq, outVars] at h
        have heq : j' = j := Fin.ext (Nat.add_left_cancel h)
        rw [heq]
    rw [Bool.eq_iff_iff, List.all_map, List.all_eq_true, decide_eq_true_iff]
    constructor
    · intro h j
      have hj := h j (List.mem_finRange j)
      simpa only [Function.comp_apply, BoolExpr.eval_var, env', hsome j] using hj
    · intro h j _
      simpa only [Function.comp_apply, BoolExpr.eval_var, env', hsome j] using h j
  rw [hx_all, hy_all]
  by_cases hx : ∀ i : Fin n, x i = true <;> by_cases hy : ∀ j : Fin m, y j = true <;>
    simp [hx, hy]

/-! ### Unconditional Non-Degenerate Intended-Domain Witnesses -/

/-- Unconditional non-degenerate witness for Theorem 3.11 (`unbalanced_complete`):
over `ℚ` with `n = 2` qubits, constructs genuinely distinct closed unbalanced sums
`Ψ ≠ Φ` (where `Ψ` has 3 bound variables including an interfering internal variable
and unbalanced amplitudes `3, -1/2`) satisfying all hypotheses of `unbalanced_complete`
and concluding `REquiv Ψ Φ`. -/
theorem unbalanced_complete_nondegenerate_witness :
    ∃ Ψ Φ : UnbalancedSOP ℚ 2,
      IsUnit (2 : ℚ) ∧ Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ ≠ Φ ∧
      Ψ.denote = Φ.denote ∧ REquiv Ψ Φ := by
  let Ψ : UnbalancedSOP ℚ 2 :=
    ⟨[0, 1, 2],
     .add (.pow (.const (3 : ℚ)) (.var 0))
       (.mul (.const (-1 / 2 : ℚ))
         (.pow (.const (-1 : ℚ)) (.mul (.var 2) (.xor (.var 0) (.var 1))))),
     ![.var 0, .var 1]⟩
  let Φ : UnbalancedSOP ℚ 2 := UnbalancedSOP.normalForm Ψ.denote
  have h2 : IsUnit (2 : ℚ) := isUnit_iff_ne_zero.mpr (by norm_num)
  have hΨc : Ψ.IsClosed := by
    rw [UnbalancedSOP.isClosed_iff]
    intro v hv
    simp only [Ψ, RExpr.fv_add, RExpr.fv_pow, RExpr.fv_const, RExpr.fv_mul, BoolExpr.fv_var,
      BoolExpr.fv_mul, BoolExpr.fv_xor, Finset.empty_union, Finset.mem_union,
      Finset.mem_singleton, List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with (rfl | rfl | rfl | rfl) | ⟨i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · fin_cases i <;> simp at hi <;> omega
  have hΦc : Φ.IsClosed := UnbalancedSOP.isClosed_normalForm Ψ.denote
  have hne : Ψ ≠ Φ := by
    intro h
    have hlen := congrArg (fun s => s.boundVars.length) h
    rw [show Φ = UnbalancedSOP.normalFormWith Fin.val Ψ.denote from
      UnbalancedSOP.normalForm_eq_normalFormWith Ψ.denote] at hlen
    simp [Ψ] at hlen
  have hden : Ψ.denote = Φ.denote := by
    rw [UnbalancedSOP.denote_normalForm]
  exact ⟨Ψ, Φ, h2, hΨc, hΦc, hne, hden, unbalanced_complete h2 hΨc hΦc hden⟩

/-- Unconditional non-degenerate witness for Theorem 4.3 (`multiplicative_complete`):
over `ℚ` with `n = 2` qubits, constructs genuinely distinct closed multiplicative sums
`Ψ ≠ Φ` (with 3 bound variables including an interfering internal variable and
unbalanced multiplicative amplitudes `3, -1, 1/2`) satisfying all hypotheses of
`multiplicative_complete` and concluding `FEquiv Ψ Φ`. -/
theorem multiplicative_complete_nondegenerate_witness :
    ∃ Ψ Φ : MultSOP ℚ 2,
      (2 : ℚ) ≠ 0 ∧ Ψ.IsClosed ∧ Φ.IsClosed ∧ Ψ ≠ Φ ∧
      Ψ.denote = Φ.denote ∧ FEquiv Ψ Φ := by
  let Ψ : MultSOP ℚ 2 :=
    ⟨[0, 1, 2],
     .mul (.const (1 / 2 : ℚ))
       (.mul (.pow (.const (3 : ℚ)) (.var 0))
         (.pow (.const (-1 : ℚ)) (.mul (.var 2) (.xor (.var 0) (.var 1))))),
     ![.var 0, .var 1]⟩
  let Φ : MultSOP ℚ 2 := MultSOP.normalForm Ψ.denote
  have h2 : (2 : ℚ) ≠ 0 := by norm_num
  have hΨc : Ψ.IsClosed := by
    rw [MultSOP.isClosed_iff]
    intro v hv
    simp only [Ψ, FExpr.fv_mul, FExpr.fv_const, FExpr.fv_pow, BoolExpr.fv_var, BoolExpr.fv_mul,
      BoolExpr.fv_xor, Finset.empty_union, Finset.mem_union, Finset.mem_singleton,
      List.mem_cons, List.not_mem_nil, or_false] at hv ⊢
    rcases hv with (rfl | rfl | rfl | rfl) | ⟨i, hi⟩
    · exact Or.inl rfl
    · exact Or.inr (Or.inr rfl)
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · fin_cases i <;> simp at hi <;> omega
  have hΦc : Φ.IsClosed := MultSOP.isClosed_normalForm Ψ.denote
  have hne : Ψ ≠ Φ := by
    intro h
    have hlen := congrArg (fun s => s.boundVars.length) h
    rw [show Φ = MultSOP.normalFormWith Fin.val Ψ.denote from
      MultSOP.normalForm_eq_normalFormWith Ψ.denote] at hlen
    simp [Ψ] at hlen
  have hden : Ψ.denote = Φ.denote := by
    rw [MultSOP.denote_normalForm]
  exact ⟨Ψ, Φ, h2, hΨc, hΦc, hne, hden, multiplicative_complete h2 hΨc hΦc hden⟩

/-- Unconditional non-degenerate witness for Proposition 3.10 (`rexpr_normalization`)
over `ℤ` with `k = 2` variables, verifying all four distinct nonzero normal-form
coefficients `(2, 8, 6, 4)`. -/
theorem rexpr_normalization_nondegenerate_witness :
    ∃ r : RExpr ℤ,
      r.fv ⊆ Finset.univ.image (Fin.val : Fin 2 → ℕ) ∧
      ∃ coeff : (Fin 2 → Bool) → ℤ,
        RExprEquiv r (RExpr.normalForm Fin.val coeff) ∧
        coeff ![false, false] = 2 ∧ coeff ![true, false] = 8 ∧
        coeff ![false, true] = 6 ∧ coeff ![true, true] = 4 := by
  let r : RExpr ℤ :=
    .add (.pow (.const (3 : ℤ)) (.var 0))
      (.pow (.const (5 : ℤ)) (.xor (.var 0) (.var 1)))
  have hsub : r.fv ⊆ Finset.univ.image (Fin.val : Fin 2 → ℕ) := by
    intro v hv
    simp only [r, RExpr.fv_add, RExpr.fv_pow, RExpr.fv_const, BoolExpr.fv_var, BoolExpr.fv_xor,
      Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hv with rfl | rfl | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
  rcases RExprEquiv.rexpr_normalization (Fin.val : Fin 2 → ℕ) Fin.val_injective r hsub with
    ⟨coeff, heq⟩
  have hval (b : Fin 2 → Bool) :
      coeff b = r.eval (UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b) := by
    have hs := RExprEquiv.sound heq (UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b)
    rw [RExpr.eval_normalForm] at hs
    have harg : (fun i : Fin 2 => UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b i.val) = b := by
      funext i
      exact UnbalancedSOP.inputEnv_apply Fin.val_injective b i
    rw [harg] at hs
    exact hs.symm
  refine ⟨r, hsub, coeff, heq, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hval]
    have h0 (b : Fin 2 → Bool) :
        UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b 0 = b 0 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective b 0
    have h1 (b : Fin 2 → Bool) :
        UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b 1 = b 1 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective b 1
    simp [r, h0, h1]

/-- Unconditional non-degenerate witness for Proposition 4.2 (`fexpr_normalization`)
over `ℚ` with `k = 2` variables, exercising both distinct nonzero amplitudes and
zero bases in the multiplicative fragment. -/
theorem fexpr_normalization_nondegenerate_witness :
    ∃ a : FExpr ℚ,
      a.fv ⊆ Finset.univ.image (Fin.val : Fin 2 → ℕ) ∧
      ∃ coeff : (Fin 2 → Bool) → ℚ,
        FExprEquiv a (FExpr.normalForm Fin.val coeff) ∧
        coeff ![false, false] = 1 ∧ coeff ![false, true] = 3 ∧
        coeff ![true, false] = 0 ∧ coeff ![true, true] = 0 := by
  let a : FExpr ℚ :=
    .mul (.pow (.const (3 : ℚ)) (.xor (.var 0) (.var 1)))
      (.pow (.const (0 : ℚ)) (.var 0))
  have hsub : a.fv ⊆ Finset.univ.image (Fin.val : Fin 2 → ℕ) := by
    intro v hv
    simp only [a, FExpr.fv_mul, FExpr.fv_pow, FExpr.fv_const, BoolExpr.fv_var, BoolExpr.fv_xor,
      Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at hv
    simp only [Finset.mem_image, Finset.mem_univ, true_and]
    rcases hv with (rfl | rfl) | rfl
    · exact ⟨0, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨0, rfl⟩
  rcases FExprEquiv.fexpr_normalization (Fin.val : Fin 2 → ℕ) Fin.val_injective a hsub with
    ⟨coeff, heq⟩
  have hval (b : Fin 2 → Bool) :
      coeff b = a.eval (UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b) := by
    have hs := FExprEquiv.sound heq (UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b)
    rw [FExpr.eval_normalForm] at hs
    have harg : (fun i : Fin 2 => UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b i.val) = b := by
      funext i
      exact UnbalancedSOP.inputEnv_apply Fin.val_injective b i
    rw [harg] at hs
    exact hs.symm
  refine ⟨a, hsub, coeff, heq, ?_, ?_, ?_, ?_⟩
  all_goals
    rw [hval]
    have h0 (b : Fin 2 → Bool) :
        UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b 0 = b 0 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective b 0
    have h1 (b : Fin 2 → Bool) :
        UnbalancedSOP.inputEnv (Fin.val : Fin 2 → ℕ) b 1 = b 1 :=
      UnbalancedSOP.inputEnv_apply Fin.val_injective b 1
    simp [a, h0, h1]

end Papers.arxiv_2306_16369
