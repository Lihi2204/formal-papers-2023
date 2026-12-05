module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xu Du, Jingzhe Wang, Xiaohua Zhou, Yijie
   Mao, "A Bi-level Globalization Strategy for Non-convex Consensus ADMM and ALADIN",
   arXiv:2309.02660, https://arxiv.org/abs/2309.02660. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_02660/README.md.
-/

public import Papers.arxiv_2309_02660.Algorithms

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Topology.Order.DenselyOrdered
import Mathlib.Topology.Order.LeftRight

/-!
# Lower-Level Merit Function Directional Derivatives and Descent Guarantees

Formalization of Section 4.1 and Appendices B–D of Xu Du, Jingzhe Wang,
Xiaohua Zhou, and Yijie Mao, *"A Bi-level Globalization Strategy for Non-convex Consensus ADMM and
ALADIN"* (`arXiv:2309.02660`), proved under standard Lean axioms:

1. **One-sided directional derivatives (`\eqref{eq: directional derivative1}`)**: `HasDirDerivAt`,
   `dirDeriv`, `HasDirDerivAt.dirDeriv_eq`, linearity (`HasDirDerivAt.add`,
   `HasDirDerivAt.const_mul`, `HasDirDerivAt.sum`), and compatibility with Fréchet gradients
   (`HasGradientAt.hasDirDerivAt`).
2. **Directional derivatives of $\ell_1$ penalty gaps (`\eqref{eq: directional derivative2}`)**:
   `hasDirDerivAt_l1Norm_sub` and `hasDirDerivAt_l1Norm_sub_towards`.
3. **Lemma 1 (`\label{Lemma: directional derivative}`, Appendix B `\eqref{eq: linear}`–
   `\eqref{eq: directional derivative}`)**: finite-$t$ linearization remainder identity
   `meritFun_consensusIncrement_taylor_eq` and the directional derivative formula
   `hasDirDerivAt_meritFun_consensusIncrement` / `dirDeriv_meritFun_consensusIncrement`.
4. **Directional derivative at consensus**: `hasDirDerivAt_meritFun_const` and
   `dirDeriv_meritFun_const`.
5. **Theorem 1 (`\label{theorem: decrease1}`, Appendix C `\eqref{eq: NLP approx}`–
   `\eqref{eq: NLP inequality}`)**: `dirDeriv_meritFun_localStepCaladin_eq`,
   `theorem_decrease1_caladin`, and the CADMM-Prox specialization `theorem_decrease1_cadmm`.
6. **Theorem 2 (`\label{theorem: decrease}`, Appendix D `\eqref{eq: global inequality}`) &
   Remark 3 (`\eqref{eq: lower}`)**: `dirDeriv_meritFun_consensusIncrement_le_of_stationarity`,
   `theorem_decrease2_nonpos`, `theorem_decrease2_strict`, and
   `meritFun_const_lt_self_of_lowerLevelObj_lt`.

## Main declarations

- `HasDirDerivAt`, `dirDeriv`, `HasDirDerivAt.dirDeriv_eq`, `HasDirDerivAt.add`,
  `HasDirDerivAt.const_mul`, `HasDirDerivAt.sum`, `HasGradientAt.hasDirDerivAt`.
- `hasDirDerivAt_l1Norm_sub`, `hasDirDerivAt_l1Norm_sub_towards`.
- `meritFun_consensusIncrement_taylor_eq`, `hasDirDerivAt_meritFun_consensusIncrement`,
  `dirDeriv_meritFun_consensusIncrement`.
- `hasDirDerivAt_meritFun_const`, `dirDeriv_meritFun_const`.
- `dirDeriv_meritFun_localStepCaladin_eq`, `theorem_decrease1_caladin`,
  `theorem_decrease1_cadmm`.
- `dirDeriv_meritFun_consensusIncrement_le_of_stationarity`, `theorem_decrease2_nonpos`,
  `theorem_decrease2_strict`, `meritFun_const_lt_self_of_lowerLevelObj_lt`.

## Source correspondence

- `\eqref{eq: directional derivative1}`: `HasDirDerivAt`, `dirDeriv`, `HasDirDerivAt.dirDeriv_eq`.
- `\eqref{eq: directional derivative2}`: `hasDirDerivAt_l1Norm_sub`,
  `hasDirDerivAt_l1Norm_sub_towards`.
- `\label{Lemma: directional derivative}`, `\eqref{eq: linear}`,
  `\eqref{eq: directional derivative0}`, `\eqref{eq: directional derivative}`:
  `meritFun_consensusIncrement_taylor_eq`, `hasDirDerivAt_meritFun_consensusIncrement`,
  `dirDeriv_meritFun_consensusIncrement`.
- `\label{theorem: decrease1}`, `\eqref{eq: purpose}`, `\eqref{eq: assumption}`,
  `\eqref{eq: NLP inequality}`: `dirDeriv_meritFun_localStepCaladin_eq`,
  `theorem_decrease1_caladin`, `theorem_decrease1_cadmm`.
- `\label{theorem: decrease}`, `\eqref{eq: consensus descent}`, `\eqref{eq: condition}`,
  `\eqref{eq: global inequality}`: `dirDeriv_meritFun_consensusIncrement_le_of_stationarity`,
  `theorem_decrease2_nonpos`, `theorem_decrease2_strict`.
- `\eqref{eq: lower}`, `\label{remark: lower}`: `meritFun_const_lt_self_of_lowerLevelObj_lt`.

## Formalization Notes

None in this module (Theorem 2 strict inequality requires non-zero consensus increment
$\Delta\tilde{x} \neq 0$, formalized explicitly in `theorem_decrease2_strict`).
-/

@[expose] public section

namespace Papers.arxiv_2309_02660

open Filter Matrix Set
open scoped BigOperators Gradient InnerProductSpace Topology

/-! ### 1. One-Sided Directional Derivatives -/

section DirectionalDerivative

section AlgebraicDirDeriv

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- One-sided directional derivative `\eqref{eq: directional derivative1}`:
$\mathrm{D}\Lambda(\xi)[p] = \lim_{t \to 0^+} \frac{\Lambda(\xi + t p) - \Lambda(\xi)}{t}$. -/
def HasDirDerivAt (Λ : E → ℝ) (d : ℝ) (ξ p : E) : Prop :=
  Filter.Tendsto (fun t : ℝ ↦ (Λ (ξ + t • p) - Λ ξ) / t) (𝓝[>] 0) (𝓝 d)

lemma hasDirDerivAt_def (Λ : E → ℝ) (d : ℝ) (ξ p : E) :
    HasDirDerivAt Λ d ξ p =
      Filter.Tendsto (fun t : ℝ ↦ (Λ (ξ + t • p) - Λ ξ) / t) (𝓝[>] 0) (𝓝 d) := rfl

/-- Value of the one-sided directional derivative `\eqref{eq: directional derivative1}` along
`𝓝[>] 0`. -/
noncomputable def dirDeriv (Λ : E → ℝ) (ξ p : E) : ℝ :=
  limUnder (𝓝[>] 0) (fun t : ℝ ↦ (Λ (ξ + t • p) - Λ ξ) / t)

lemma dirDeriv_def (Λ : E → ℝ) (ξ p : E) :
    dirDeriv Λ ξ p = limUnder (𝓝[>] 0) (fun t : ℝ ↦ (Λ (ξ + t • p) - Λ ξ) / t) := rfl

lemma HasDirDerivAt.dirDeriv_eq {Λ : E → ℝ} {d : ℝ} {ξ p : E} (h : HasDirDerivAt Λ d ξ p) :
    dirDeriv Λ ξ p = d :=
  h.limUnder_eq

lemma HasDirDerivAt.add {Λ₁ Λ₂ : E → ℝ} {d₁ d₂ : ℝ} {ξ p : E}
    (h₁ : HasDirDerivAt Λ₁ d₁ ξ p) (h₂ : HasDirDerivAt Λ₂ d₂ ξ p) :
    HasDirDerivAt (fun x ↦ Λ₁ x + Λ₂ x) (d₁ + d₂) ξ p := by
  rw [hasDirDerivAt_def]
  have hfun : (fun t : ℝ ↦ ((Λ₁ (ξ + t • p) + Λ₂ (ξ + t • p)) - (Λ₁ ξ + Λ₂ ξ)) / t) =
      fun t : ℝ ↦ (Λ₁ (ξ + t • p) - Λ₁ ξ) / t + (Λ₂ (ξ + t • p) - Λ₂ ξ) / t := by
    ext t; ring
  rw [hfun]
  exact Filter.Tendsto.add h₁ h₂

lemma HasDirDerivAt.const_mul {Λ : E → ℝ} {d : ℝ} {ξ p : E} (c : ℝ)
    (h : HasDirDerivAt Λ d ξ p) :
    HasDirDerivAt (fun x ↦ c * Λ x) (c * d) ξ p := by
  rw [hasDirDerivAt_def]
  have hfun : (fun t : ℝ ↦ (c * Λ (ξ + t • p) - c * Λ ξ) / t) =
      fun t : ℝ ↦ c * ((Λ (ξ + t • p) - Λ ξ) / t) := by
    ext t; ring
  rw [hfun]
  exact Filter.Tendsto.const_mul c h

lemma HasDirDerivAt.sum {α : Type*} (s : Finset α) {Λ : α → E → ℝ} {d : α → ℝ} {ξ p : E}
    (h : ∀ i ∈ s, HasDirDerivAt (Λ i) (d i) ξ p) :
    HasDirDerivAt (fun x ↦ ∑ i ∈ s, Λ i x) (∑ i ∈ s, d i) ξ p := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp [hasDirDerivAt_def]
  | insert a s ha ih =>
    have hfn : (fun x ↦ ∑ i ∈ insert a s, Λ i x) = fun x ↦ Λ a x + ∑ i ∈ s, Λ i x := by
      ext x; exact Finset.sum_insert ha
    rw [hfn, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

lemma HasDirDerivAt.comp_eval {ι : Type*} (i : ι) {g : E → ℝ} {d : ℝ} {x p : ι → E}
    (h : HasDirDerivAt g d (x i) (p i)) :
    HasDirDerivAt (fun w : ι → E ↦ g (w i)) d x p :=
  h

lemma HasDirDerivAt.sum_coord {ι : Type*} (s : Finset ι) {g : ι → E → ℝ} {d : ι → ℝ}
    {x p : ι → E} (h : ∀ i ∈ s, HasDirDerivAt (g i) (d i) (x i) (p i)) :
    HasDirDerivAt (fun w : ι → E ↦ ∑ i ∈ s, g i (w i)) (∑ i ∈ s, d i) x p :=
  HasDirDerivAt.sum s fun i hi ↦ HasDirDerivAt.comp_eval i (h i hi)

end AlgebraicDirDeriv

lemma HasFDerivAt.hasDirDerivAt {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : F → ℝ} {L : F →L[ℝ] ℝ} {ξ p : F} (h : HasFDerivAt f L ξ) :
    HasDirDerivAt f (L p) ξ p := by
  have hline : HasDerivAt (fun t : ℝ ↦ ξ + t • p) p 0 := by
    simpa using ((hasDerivAt_id (0 : ℝ)).smul_const p).const_add ξ
  have h0 : ξ + (0 : ℝ) • p = ξ := by simp
  have h' : HasFDerivAt f L (ξ + (0 : ℝ) • p) := h0.symm ▸ h
  have hcomp : HasDerivAt (fun t : ℝ ↦ f (ξ + t • p)) (L p) 0 :=
    h'.comp_hasDerivAt (0 : ℝ) hline
  have hslope := hasDerivAt_iff_tendsto_slope.mp hcomp
  rw [hasDirDerivAt_def]
  refine (hslope.mono_left (nhdsGT_le_nhdsNE (0 : ℝ))).congr fun t ↦ ?_
  simp [slope_def_field]

lemma HasGradientAt.hasDirDerivAt {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [CompleteSpace F] {f : F → ℝ} {g ξ p : F} (h : HasGradientAt f g ξ) :
    HasDirDerivAt f ⟪g, p⟫_ℝ ξ p := by
  simpa only [InnerProductSpace.toDual_apply_apply] using HasFDerivAt.hasDirDerivAt h.hasFDerivAt

end DirectionalDerivative

/-! ### 2. Directional Derivatives of $\ell_1$-Norm Gaps -/

section L1GapDirDeriv

variable {κ : Type*} [Fintype κ]

/-- Directional derivative `\eqref{eq: directional derivative2}` of $x \mapsto \|x - y\|_1$ at
$x = y$ in direction $p$: $\mathrm{D}(\|\cdot - y\|_1)(y)[p] = \|p\|_1$. -/
theorem hasDirDerivAt_l1Norm_sub (y p : EuclideanSpace ℝ κ) :
    HasDirDerivAt (fun x ↦ l1Norm (x - y)) (l1Norm p) y p := by
  rw [hasDirDerivAt_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  rw [add_sub_cancel_left, sub_self, l1Norm_zero, sub_zero, l1Norm_smul, abs_of_pos ht,
    mul_div_cancel_left₀ _ ht.ne']

@[simp, grind =] theorem dirDeriv_l1Norm_sub (y p : EuclideanSpace ℝ κ) :
    dirDeriv (fun x ↦ l1Norm (x - y)) y p = l1Norm p :=
  (hasDirDerivAt_l1Norm_sub y p).dirDeriv_eq

/-- Directional derivative of $x \mapsto \|x - y^+\|_1$ at $x^+$ toward $y^+$ (direction
$y^+ - x^+$): $\mathrm{D}(\|\cdot - y^+\|_1)(x^+)[y^+ - x^+] = -\|y^+ - x^+\|_1$. -/
theorem hasDirDerivAt_l1Norm_sub_towards (xPlus yPlus : EuclideanSpace ℝ κ) :
    HasDirDerivAt (fun x ↦ l1Norm (x - yPlus))
      (-l1Norm (yPlus - xPlus)) xPlus (yPlus - xPlus) := by
  rw [hasDirDerivAt_def]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
  have hvec : xPlus + t • (yPlus - xPlus) - yPlus = (1 - t) • (xPlus - yPlus) := by
    module
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  rw [hvec, l1Norm_smul, abs_of_pos h1t, show yPlus - xPlus = -(xPlus - yPlus) by abel,
    l1Norm_neg, sub_mul, one_mul, sub_sub_cancel_left, neg_div,
    mul_div_cancel_left₀ _ ht.1.ne']

@[simp, grind =] theorem dirDeriv_l1Norm_sub_towards (xPlus yPlus : EuclideanSpace ℝ κ) :
    dirDeriv (fun x ↦ l1Norm (x - yPlus)) xPlus (yPlus - xPlus) = -l1Norm (yPlus - xPlus) :=
  (hasDirDerivAt_l1Norm_sub_towards xPlus yPlus).dirDeriv_eq

end L1GapDirDeriv

/-! ### 3. Lemma 1: Directional Derivative of the Lower-Level Merit Function -/

section MeritDirDeriv

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Finite-$t$ linearization remainder identity `\eqref{eq: linear}` from Appendix B on
$t \in (0, 1)$:
$\Phi^{(z, y^+)}(x^+ + t\Delta\tilde{x}) = \Phi^{(z, y^+)}(x^+) +
t\bigl(\sum_i \langle \nabla F_i^z(x_i^+), \Delta\tilde{x}_i \rangle -
\sum_i \sigma_i \|\Delta\tilde{x}_i\|_1\bigr) +
\sum_i \bigl(F_i^z(x_i^+ + t\Delta\tilde{x}_i) - F_i^z(x_i^+) -
t \langle \nabla F_i^z(x_i^+), \Delta\tilde{x}_i \rangle\bigr)$. -/
theorem meritFun_consensusIncrement_taylor_eq
    (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (yPlus : EuclideanSpace ℝ κ) (xPlus : ι → EuclideanSpace ℝ κ)
    {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    meritFun f z γ σ yPlus (xPlus + t • ΔxTilde) =
      meritFun f z γ σ yPlus xPlus +
        t * (∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ -
          ∑ i : ι, σ i * l1Norm (ΔxTilde i)) +
        ∑ i : ι, (proxObj (f i) z γ (xPlus i + t • ΔxTilde i) -
          proxObj (f i) z γ (xPlus i) -
          t * ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ) := by
  dsimp only
  set ΔxTilde := consensusIncrement yPlus xPlus
  have h1t : 0 < 1 - t := sub_pos.mpr ht.2
  have hl1 : ∀ i : ι, l1Norm ((xPlus + t • ΔxTilde) i - yPlus) =
      l1Norm (xPlus i - yPlus) - t * l1Norm (ΔxTilde i) := fun i ↦ by
    have hvec : (xPlus + t • ΔxTilde) i - yPlus = (1 - t) • (xPlus i - yPlus) := by
      simp only [Pi.add_apply, Pi.smul_apply, ΔxTilde, consensusIncrement_apply]
      module
    rw [hvec, l1Norm_smul, abs_of_pos h1t, sub_mul, one_mul,
      show ΔxTilde i = -(xPlus i - yPlus) by simp [ΔxTilde, consensusIncrement_apply],
      l1Norm_neg]
  have hsum_l1 : ∑ i : ι, σ i * l1Norm ((xPlus + t • ΔxTilde) i - yPlus) =
      ∑ i : ι, σ i * l1Norm (xPlus i - yPlus) - t * ∑ i : ι, σ i * l1Norm (ΔxTilde i) := by
    simp only [hl1, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hsum_prox : ∑ i : ι, proxObj (f i) z γ ((xPlus + t • ΔxTilde) i) =
      ∑ i : ι, proxObj (f i) z γ (xPlus i) +
        t * ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ +
        ∑ i : ι, (proxObj (f i) z γ (xPlus i + t • ΔxTilde i) -
          proxObj (f i) z γ (xPlus i) -
          t * ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ) := by
    simp only [Pi.add_apply, Pi.smul_apply, Finset.sum_sub_distrib, ← Finset.mul_sum]
    ring
  rw [meritFun_def, meritFun_def, hsum_prox, hsum_l1]
  ring

private lemma hasDirDerivAt_sum_piLp {ι κ : Type*} (s : Finset ι)
    {g : ι → EuclideanSpace ℝ κ → ℝ} {d : ι → ℝ} {x p : ι → EuclideanSpace ℝ κ}
    (h : ∀ i ∈ s, HasDirDerivAt (g i) (d i) (x i) (p i)) :
    HasDirDerivAt (fun w : ι → EuclideanSpace ℝ κ ↦ ∑ i ∈ s, g i (w i)) (∑ i ∈ s, d i) x p := by
  rw [hasDirDerivAt_def]
  have hfun : (fun t : ℝ ↦ ((∑ i ∈ s, g i ((x + t • p) i)) - ∑ i ∈ s, g i (x i)) / t) =
      fun t : ℝ ↦ ∑ i ∈ s, (g i (x i + t • p i) - g i (x i)) / t := by
    ext t
    simp only [Pi.add_apply, Pi.smul_apply, ← Finset.sum_sub_distrib, Finset.sum_div]
  rw [hfun]
  clear hfun
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have hsum : (fun t : ℝ ↦ ∑ i ∈ insert a s, (g i (x i + t • p i) - g i (x i)) / t) =
        fun t : ℝ ↦ (g a (x a + t • p a) - g a (x a)) / t +
          ∑ i ∈ s, (g i (x i + t • p i) - g i (x i)) / t := by
      ext t; exact Finset.sum_insert ha
    rw [hsum, Finset.sum_insert ha]
    exact Filter.Tendsto.add (h a (Finset.mem_insert_self a s))
      (ih fun i hi ↦ h i (Finset.mem_insert_of_mem hi))

/-- Lemma 1 (`\label{Lemma: directional derivative}`, `\eqref{eq: directional derivative0}`):
one-sided directional derivative of $\Phi^{(z, y^+)}$ at $x^+$ along
$\Delta\tilde{x} = y^+ - x^+$. -/
theorem hasDirDerivAt_meritFun_consensusIncrement
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (yPlus : EuclideanSpace ℝ κ) {xPlus : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) (xPlus i)) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    HasDirDerivAt (meritFun f z γ σ yPlus)
      (∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ -
        ∑ i : ι, σ i * l1Norm (ΔxTilde i))
      xPlus ΔxTilde := by
  dsimp only
  set ΔxTilde := consensusIncrement yPlus xPlus
  have hfn : meritFun f z γ σ yPlus =
      fun x : ι → EuclideanSpace ℝ κ ↦ ∑ i : ι, subMerit (f i) z γ (σ i) yPlus (x i) :=
    funext fun x ↦ meritFun_eq_sum_subMerit f z γ σ yPlus x
  have hsum : ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ -
      ∑ i : ι, σ i * l1Norm (ΔxTilde i) =
      ∑ i : ι, (⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ +
        σ i * (-l1Norm (ΔxTilde i))) := by
    simp only [Finset.sum_add_distrib, mul_neg, Finset.sum_neg_distrib, sub_eq_add_neg]
  rw [hfn, hsum]
  refine hasDirDerivAt_sum_piLp Finset.univ fun i _ ↦ ?_
  have h1 := HasGradientAt.hasDirDerivAt
    (differentiableAt_proxObj (z := z) γ (hf i)).hasGradientAt (p := ΔxTilde i)
  have h2 := (hasDirDerivAt_l1Norm_sub_towards (xPlus i) yPlus).const_mul (σ i)
  exact h1.add h2

/-- Value form of Lemma 1:
$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] =
\sum_i \langle \nabla F_i^z(x_i^+), \Delta\tilde{x}_i \rangle -
\sum_i \sigma_i \|\Delta\tilde{x}_i\|_1$. -/
theorem dirDeriv_meritFun_consensusIncrement
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (yPlus : EuclideanSpace ℝ κ) {xPlus : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) (xPlus i)) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    dirDeriv (meritFun f z γ σ yPlus) xPlus ΔxTilde =
      ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ -
        ∑ i : ι, σ i * l1Norm (ΔxTilde i) :=
  (hasDirDerivAt_meritFun_consensusIncrement z γ σ yPlus hf).dirDeriv_eq

/-- Exact one-sided directional derivative of $\Phi^{(z, y)}$ at consensus $(y, \dots, y)$ in an
arbitrary direction $p$:
$\mathrm{D}\Phi^{(z, y)}(y, \dots, y)[p] =
\sum_i \langle \nabla F_i^z(y), p_i \rangle + \sum_i \sigma_i \|p_i\|_1$. -/
theorem hasDirDerivAt_meritFun_const
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) {y : EuclideanSpace ℝ κ} (hf : ∀ i : ι, DifferentiableAt ℝ (f i) y)
    (p : ι → EuclideanSpace ℝ κ) :
    HasDirDerivAt (meritFun f z γ σ y)
      (∑ i : ι, ⟪∇ (proxObj (f i) z γ) y, p i⟫_ℝ + ∑ i : ι, σ i * l1Norm (p i))
      (fun _ ↦ y) p := by
  have hfn : meritFun f z γ σ y =
      fun x : ι → EuclideanSpace ℝ κ ↦ ∑ i : ι, subMerit (f i) z γ (σ i) y (x i) :=
    funext fun x ↦ meritFun_eq_sum_subMerit f z γ σ y x
  have hsum : ∑ i : ι, ⟪∇ (proxObj (f i) z γ) y, p i⟫_ℝ + ∑ i : ι, σ i * l1Norm (p i) =
      ∑ i : ι, (⟪∇ (proxObj (f i) z γ) y, p i⟫_ℝ + σ i * l1Norm (p i)) := by
    rw [Finset.sum_add_distrib]
  rw [hfn, hsum]
  refine hasDirDerivAt_sum_piLp Finset.univ fun i _ ↦ ?_
  have h1 := HasGradientAt.hasDirDerivAt
    (differentiableAt_proxObj (z := z) γ (hf i)).hasGradientAt (p := p i)
  have h2 := (hasDirDerivAt_l1Norm_sub y (p i)).const_mul (σ i)
  exact h1.add h2

/-- Value form of the directional derivative of $\Phi^{(z, y)}$ at consensus $(y, \dots, y)$ in
direction $p$. -/
theorem dirDeriv_meritFun_const
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) {y : EuclideanSpace ℝ κ} (hf : ∀ i : ι, DifferentiableAt ℝ (f i) y)
    (p : ι → EuclideanSpace ℝ κ) :
    dirDeriv (meritFun f z γ σ y) (fun _ ↦ y) p =
      ∑ i : ι, ⟪∇ (proxObj (f i) z γ) y, p i⟫_ℝ + ∑ i : ι, σ i * l1Norm (p i) :=
  (hasDirDerivAt_meritFun_const z γ σ hf p).dirDeriv_eq

end MeritDirDeriv

/-! ### 4. Theorem 1: Merit Function Descent at the Local NLP Update Step -/

section Theorem1LocalStep

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Exact directional derivative identity `\eqref{eq: NLP inequality}` for the linearized
CALADIN-Prox local step `\eqref{eq: local update}`:
$\mathrm{D}\Phi^{(z, y)}(y)[\Delta x] =
-\sum_i \langle \lambda_i, \Delta x_i \rangle - \sum_i \|\Delta x_i\|_{B_i}^2 +
\sum_i \sigma_i \|\Delta x_i\|_1$. -/
theorem dirDeriv_meritFun_localStepCaladin_eq [DecidableEq κ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    {B : ι → Matrix κ κ ℝ} (hB : ∀ i : ι, (B i).PosDef) {y : EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) y) (lam : ι → EuclideanSpace ℝ κ)
    (σ : ι → ℝ) :
    let Δx := localIncrement (localStepCaladin f z γ B y lam) y
    dirDeriv (meritFun f z γ σ y) (fun _ ↦ y) Δx =
      -∑ i : ι, ⟪lam i, Δx i⟫_ℝ - ∑ i : ι, quadForm (B i) (Δx i) +
        ∑ i : ι, σ i * l1Norm (Δx i) := by
  dsimp only
  set Δx := localIncrement (localStepCaladin f z γ B y lam) y
  have hgrad : ∀ i : ι, ⟪∇ (proxObj (f i) z γ) y, Δx i⟫_ℝ =
      -⟪lam i, Δx i⟫_ℝ - quadForm (B i) (Δx i) := fun i ↦ by
    have hopt := localStepCaladin_optimality_eq (z := z) (γ := γ) (lam := lam) (hB i) (hf i)
    have hgeq : ∇ (proxObj (f i) z γ) y = -(lam i + mulVecLp (B i) (Δx i)) :=
      eq_neg_of_add_eq_zero_left (by simpa [Δx, localIncrement_apply, add_assoc] using hopt)
    rw [hgeq, inner_neg_left, inner_add_left, real_inner_comm (Δx i) (mulVecLp (B i) (Δx i)),
      ← quadForm_eq_inner (B i) (Δx i)]
    ring
  rw [dirDeriv_meritFun_const z γ σ hf Δx]
  simp only [hgrad, sub_eq_add_neg, Finset.sum_add_distrib, Finset.sum_neg_distrib]

/-- Theorem 1 (`\label{theorem: decrease1}`, `\eqref{eq: purpose}`–`\eqref{eq: assumption}`):
under $\sum_i \sigma_i \|\Delta x_i\|_1 < \sum_i \langle \lambda_i, \Delta x_i \rangle +
\sum_i \|\Delta x_i\|_{B_i}^2$, the CALADIN-Prox local increment $\Delta x$ is a strict descent
direction of $\Phi^{(z, y)}$ at consensus $(y, \dots, y)$. -/
theorem theorem_decrease1_caladin [DecidableEq κ]
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    {B : ι → Matrix κ κ ℝ} (hB : ∀ i : ι, (B i).PosDef) {y : EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) y) (lam : ι → EuclideanSpace ℝ κ)
    (σ : ι → ℝ)
    (hassump : let Δx := localIncrement (localStepCaladin f z γ B y lam) y
      ∑ i : ι, σ i * l1Norm (Δx i) <
        ∑ i : ι, ⟪lam i, Δx i⟫_ℝ + ∑ i : ι, quadForm (B i) (Δx i)) :
    let Δx := localIncrement (localStepCaladin f z γ B y lam) y
    dirDeriv (meritFun f z γ σ y) (fun _ ↦ y) Δx < 0 := by
  dsimp only at hassump ⊢
  rw [dirDeriv_meritFun_localStepCaladin_eq z γ hB hf lam σ]
  linarith

/-- Theorem 1 specialization to CADMM-Prox (`\eqref{eq: local update3}`, $B_i = \rho I$ with
$\rho > 0$): under $\sum_i \sigma_i \|\Delta x_i\|_1 < \sum_i \langle \lambda_i, \Delta x_i \rangle
+ \rho \sum_i \|\Delta x_i\|^2$, $\mathrm{D}\Phi^{(z, y)}(y)[\Delta x] < 0$. -/
theorem theorem_decrease1_cadmm
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    {ρ : ℝ} (hρ : 0 < ρ) {y : EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) y) (lam : ι → EuclideanSpace ℝ κ)
    (σ : ι → ℝ)
    (hassump : let Δx := localIncrement (localStepCadmm f z γ ρ y lam) y
      ∑ i : ι, σ i * l1Norm (Δx i) <
        ∑ i : ι, ⟪lam i, Δx i⟫_ℝ + ρ * ∑ i : ι, ‖Δx i‖ ^ 2) :
    let Δx := localIncrement (localStepCadmm f z γ ρ y lam) y
    dirDeriv (meritFun f z γ σ y) (fun _ ↦ y) Δx < 0 := by
  classical
  dsimp only at hassump ⊢
  have hstep : localIncrement (localStepCaladin f z γ (fun _ ↦ ρ • (1 : Matrix κ κ ℝ)) y lam) y =
      localIncrement (localStepCadmm f z γ ρ y lam) y := by
    rw [localStepCaladin_smul_one_eq_localStepCadmm f z γ hρ.ne' y lam]
  have hquad : ∑ i : ι, quadForm (ρ • (1 : Matrix κ κ ℝ))
      (localIncrement (localStepCadmm f z γ ρ y lam) y i) =
      ρ * ∑ i : ι, ‖localIncrement (localStepCadmm f z γ ρ y lam) y i‖ ^ 2 := by
    simp only [quadForm_smul_one, ← Finset.mul_sum]
  rw [← hstep]
  refine theorem_decrease1_caladin z γ (fun _ ↦ Matrix.PosDef.one.smul hρ) hf lam σ ?_
  dsimp only
  rwa [hstep, hquad]

end Theorem1LocalStep

/-! ### 5. Theorem 2: Merit Function Descent at the Consensus QP Update Step -/

section Theorem2ConsensusStep

variable {ι κ : Type*} [Fintype ι] [Fintype κ]

/-- Upper bound `\eqref{eq: global inequality}` from Appendix D on the directional derivative of
$\Phi^{(z, y^+)}$ at $x^+$ along $\Delta\tilde{x} = y^+ - x^+$ for any dual-stationarity triple
$(g, \Delta\tilde{x}, \lambda^+)$ satisfying $B_i \Delta\tilde{x}_i + \lambda_i^+ + g_i = 0$. -/
theorem dirDeriv_meritFun_consensusIncrement_le_of_stationarity
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (B : ι → Matrix κ κ ℝ) (g : ι → EuclideanSpace ℝ κ)
    (yPlus : EuclideanSpace ℝ κ) {xPlus : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) (xPlus i))
    (lamPlus : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ)
    (hstat : let ΔxTilde := consensusIncrement yPlus xPlus
      ∀ i : ι, mulVecLp (B i) (ΔxTilde i) + lamPlus i + g i = 0) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    dirDeriv (meritFun f z γ σ yPlus) xPlus ΔxTilde ≤
      ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i) - g i, ΔxTilde i⟫_ℝ -
        ∑ i : ι, quadForm (B i) (ΔxTilde i) -
        ∑ i : ι, (σ i - lInfNorm (lamPlus i)) * l1Norm (ΔxTilde i) := by
  dsimp only at hstat ⊢
  set ΔxTilde := consensusIncrement yPlus xPlus
  have hterm : ∀ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ -
      σ i * l1Norm (ΔxTilde i) ≤
      ⟪∇ (proxObj (f i) z γ) (xPlus i) - g i, ΔxTilde i⟫_ℝ - quadForm (B i) (ΔxTilde i) -
        (σ i - lInfNorm (lamPlus i)) * l1Norm (ΔxTilde i) := fun i ↦ by
    have hgi : g i = -(mulVecLp (B i) (ΔxTilde i) + lamPlus i) :=
      eq_neg_of_add_eq_zero_right (hstat i)
    have hsplit : ⟪∇ (proxObj (f i) z γ) (xPlus i), ΔxTilde i⟫_ℝ =
        ⟪∇ (proxObj (f i) z γ) (xPlus i) - g i, ΔxTilde i⟫_ℝ + ⟪g i, ΔxTilde i⟫_ℝ := by
      rw [inner_sub_left, sub_add_cancel]
    have hg_inner : ⟪g i, ΔxTilde i⟫_ℝ =
        -quadForm (B i) (ΔxTilde i) - ⟪lamPlus i, ΔxTilde i⟫_ℝ := by
      rw [hgi, inner_neg_left, inner_add_left,
        real_inner_comm (ΔxTilde i) (mulVecLp (B i) (ΔxTilde i)),
        ← quadForm_eq_inner (B i) (ΔxTilde i)]
      ring
    have hhold : -⟪lamPlus i, ΔxTilde i⟫_ℝ ≤ lInfNorm (lamPlus i) * l1Norm (ΔxTilde i) :=
      (neg_le_abs _).trans (abs_inner_le_lInfNorm_mul_l1Norm (lamPlus i) (ΔxTilde i))
    linarith [hsplit, hg_inner, hhold]
  rw [dirDeriv_meritFun_consensusIncrement z γ σ yPlus hf]
  have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦ hterm i
  simp only [Finset.sum_sub_distrib] at hsum ⊢
  exact hsum

/-- Theorem 2 (non-positive form): when
$g_i = \nabla F_i^z(x_i^+)$, $B_i \succ 0$, and $\sigma_i > \|\lambda_i^+\|_\infty$
(`\eqref{eq: condition}`), $\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] \le 0$. -/
theorem theorem_decrease2_nonpos
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    {B : ι → Matrix κ κ ℝ} (hB : ∀ i : ι, (B i).PosDef)
    (g : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ)
    {xPlus : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) (xPlus i))
    (hg : ∀ i : ι, g i = ∇ (proxObj (f i) z γ) (xPlus i))
    (lamPlus : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ)
    (hstat : let ΔxTilde := consensusIncrement yPlus xPlus
      ∀ i : ι, mulVecLp (B i) (ΔxTilde i) + lamPlus i + g i = 0)
    (hcond : ∀ i : ι, lInfNorm (lamPlus i) < σ i) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    dirDeriv (meritFun f z γ σ yPlus) xPlus ΔxTilde ≤ 0 := by
  dsimp only at hstat ⊢
  set ΔxTilde := consensusIncrement yPlus xPlus
  have hub := dirDeriv_meritFun_consensusIncrement_le_of_stationarity z γ B g yPlus hf lamPlus σ
    hstat
  have hzero : ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i) - g i, ΔxTilde i⟫_ℝ = 0 := by
    simp [hg]
  have hquad_nn : 0 ≤ ∑ i : ι, quadForm (B i) (ΔxTilde i) :=
    Finset.sum_nonneg fun i _ ↦ quadForm_nonneg_of_posSemidef (hB i).posSemidef _
  have hpen_nn : 0 ≤ ∑ i : ι, (σ i - lInfNorm (lamPlus i)) * l1Norm (ΔxTilde i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hcond i).le) (l1Norm_nonneg _)
  linarith

/-- Theorem 2 (strict descent form, `\eqref{eq: consensus descent}`):
under $g_i = \nabla F_i^z(x_i^+)$, $B_i \succ 0$, $\sigma_i > \|\lambda_i^+\|_\infty$, and
non-consensus $\exists i,\, x_i^+ \neq y^+$ ($\Delta\tilde{x} \neq 0$),
$\mathrm{D}\Phi^{(z, y^+)}(x^+)[\Delta\tilde{x}] < 0$. -/
theorem theorem_decrease2_strict
    {f : ι → EuclideanSpace ℝ κ → ℝ} (z : EuclideanSpace ℝ κ) (γ : ℝ)
    {B : ι → Matrix κ κ ℝ} (hB : ∀ i : ι, (B i).PosDef)
    (g : ι → EuclideanSpace ℝ κ) (yPlus : EuclideanSpace ℝ κ)
    {xPlus : ι → EuclideanSpace ℝ κ}
    (hf : ∀ i : ι, DifferentiableAt ℝ (f i) (xPlus i))
    (hg : ∀ i : ι, g i = ∇ (proxObj (f i) z γ) (xPlus i))
    (lamPlus : ι → EuclideanSpace ℝ κ) (σ : ι → ℝ)
    (hstat : let ΔxTilde := consensusIncrement yPlus xPlus
      ∀ i : ι, mulVecLp (B i) (ΔxTilde i) + lamPlus i + g i = 0)
    (hcond : ∀ i : ι, lInfNorm (lamPlus i) < σ i)
    (hne : ∃ i : ι, xPlus i ≠ yPlus) :
    let ΔxTilde := consensusIncrement yPlus xPlus
    dirDeriv (meritFun f z γ σ yPlus) xPlus ΔxTilde < 0 := by
  dsimp only at hstat ⊢
  set ΔxTilde := consensusIncrement yPlus xPlus
  have hub := dirDeriv_meritFun_consensusIncrement_le_of_stationarity z γ B g yPlus hf lamPlus σ
    hstat
  have hzero : ∑ i : ι, ⟪∇ (proxObj (f i) z γ) (xPlus i) - g i, ΔxTilde i⟫_ℝ = 0 := by
    simp [hg]
  obtain ⟨i₀, hi₀⟩ := hne
  have hdx_ne : ΔxTilde i₀ ≠ 0 := sub_ne_zero.mpr hi₀.symm
  have hquad_pos : 0 < ∑ i : ι, quadForm (B i) (ΔxTilde i) :=
    Finset.sum_pos' (fun i _ ↦ quadForm_nonneg_of_posSemidef (hB i).posSemidef _)
      ⟨i₀, Finset.mem_univ i₀, quadForm_pos_of_posDef (hB i₀) hdx_ne⟩
  have hpen_nn : 0 ≤ ∑ i : ι, (σ i - lInfNorm (lamPlus i)) * l1Norm (ΔxTilde i) :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hcond i).le) (l1Norm_nonneg _)
  linarith

/-- One-step lower-level merit decrease characterization `\eqref{eq: lower}` (Remark
`\ref{remark: lower}`): $\Phi^{(z, y^+)}(y^+) < \Phi^{(z, z)}(z)$ holds if and only if the
lower-level consensus objective strictly decreases at $y^+$ relative to $z$. -/
theorem meritFun_const_lt_self_of_lowerLevelObj_lt
    (f : ι → EuclideanSpace ℝ κ → ℝ) (z : EuclideanSpace ℝ κ) (γ : ℝ)
    (σ : ι → ℝ) (yPlus : EuclideanSpace ℝ κ) :
    lowerLevelObj f z γ yPlus < lowerLevelObj f z γ z ↔
      meritFun f z γ σ yPlus (fun _ ↦ yPlus) < meritFun f z γ σ z (fun _ ↦ z) := by
  simp only [meritFun_const]

end Theorem2ConsensusStep

end Papers.arxiv_2309_02660
