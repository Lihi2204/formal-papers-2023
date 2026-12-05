module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Yifeng Xiong, Fan Liu, and Marco Lops, "Generalized Deterministic-Random Tradeoff in Integrated
Sensing and Communications: The Sensing-Optimal Operating Point", arXiv:2308.14336 (v1),
https://arxiv.org/abs/2308.14336. Original paper copyright (c) 2023 Yifeng Xiong, Fan Liu, and
Marco Lops, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.LocalExtr.Basic

/-!
# Supporting Tangent Lines and Lemma 1 (`arXiv:2308.14336v1`)

This module formalizes the supporting tangent line framework (Eqs. (11a)--(11d), lines 150--158
and Eqs. (44a)--(44d), lines 497--505) and Lemma 1 (Appendix A, lines 506--519) of Yifeng Xiong,
Fan Liu, and Marco Lops, *Generalized Deterministic-Random Tradeoff in Integrated Sensing and
Communications: The Sensing-Optimal Operating Point* (`arXiv:2308.14336v1`):

* `tangentContactSet`, `IsSupportingLine`, `IsTangentSupport`
* `supportingLine_eval_eq`, `unique_supportingLine_of_two_contacts`,
  `unique_supportingLine_of_not_mem`, `unique_supportingLine_of_hasDerivAt`
* `exists_isSupportingLine_of_antitone`, `exists_isTangentSupport_of_antitone`
* `lemma_uniqueness2_isSupportingLine`, `lemma_uniqueness2_dichotomy`
* `antitone_kink_nonunique_tangentContactSet`: concrete witness illustrating non-uniqueness of the
  contact set at a non-differentiable kink when `(lam, mu)` is not unique.

## Source correspondence

* Supporting tangent conditions (Eqs. (11a)--(11d), Eqs. (44a)--(44d)):
  `tangentContactSet`, `IsSupportingLine`, `IsTangentSupport`
* Supporting line existence and Lemma 1 (Appendix A, lines 506--519):
  `exists_isSupportingLine_of_antitone`, `exists_isTangentSupport_of_antitone`,
  `lemma_uniqueness2_isSupportingLine`, `lemma_uniqueness2_dichotomy`,
  `antitone_kink_nonunique_tangentContactSet`

## Formalization notes

Lemma 1 uniqueness holds unconditionally when `C ∉ D` (`unique_supportingLine_of_not_mem`, covering
Proposition 1 Case 3), and holds via exact `Xor` between `{C}`-contact non-differentiability without
unique `(lam, mu)` and unique `(lam, mu)` under `C ∈ D → D ∈ nhds C`. See Note 5 in
`Papers/arxiv-2308.14336/README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2308_14336

open scoped Topology

section SupportingTangentAndUniqueness

/-- The tangent contact set $\mathcal{S}[g, C] = \{\xi \in D \mid -g(\xi) = \lambda + \mu \xi\}$
of a supporting line $\xi \mapsto \lambda + \mu \xi$ to $-g$ on $D \subseteq \mathbb{R}$. -/
def tangentContactSet (g : ℝ → ℝ) (D : Set ℝ) (lam mu : ℝ) : Set ℝ :=
  {ξ ∈ D | -g ξ = lam + mu * ξ}

theorem tangentContactSet_def (g : ℝ → ℝ) (D : Set ℝ) (lam mu : ℝ) :
    tangentContactSet g D lam mu = {ξ ∈ D | -g ξ = lam + mu * ξ} := by
  rfl

@[simp, grind =]
theorem mem_tangentContactSet_iff (g : ℝ → ℝ) (D : Set ℝ) (lam mu ξ : ℝ) :
    ξ ∈ tangentContactSet g D lam mu ↔ ξ ∈ D ∧ -g ξ = lam + mu * ξ := by
  rfl

/-- A pair $(\lambda, \mu)$ defines a supporting line to $-g$ on $D$ straddling $C$ if $\mu \ge 0$,
$-g(\xi) \le \lambda + \mu \xi$ for all $\xi \in D$, and $\mathcal{S}[g, C]$ contains points
$\xi_1 \le C \le \xi_2$. -/
def IsSupportingLine (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) : Prop :=
  0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
    ∃ ξ₁ ∈ tangentContactSet g D lam mu, ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂

theorem isSupportingLine_def (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) :
    IsSupportingLine g D C lam mu =
      (0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
        ∃ ξ₁ ∈ tangentContactSet g D lam mu,
          ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂) := by
  rfl

@[simp, grind =]
theorem isSupportingLine_iff (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) :
    IsSupportingLine g D C lam mu ↔
      0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
        ∃ ξ₁ ∈ tangentContactSet g D lam mu,
          ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂ := by
  rfl

/-- The nonnegative-intercept supporting tangent conditions
(Eqs. (44a)--(44d), lines 499--502): $\lambda \ge 0$,
$\mu \ge 0$, $-g(\xi) \le \lambda + \mu \xi$ on $D$, and $\mathcal{S}[g, C]$ contains points
$\xi_1 \le C \le \xi_2$. -/
def IsTangentSupport (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) : Prop :=
  0 ≤ lam ∧ 0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
    ∃ ξ₁ ∈ tangentContactSet g D lam mu, ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂

theorem isTangentSupport_def (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) :
    IsTangentSupport g D C lam mu =
      (0 ≤ lam ∧ 0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
        ∃ ξ₁ ∈ tangentContactSet g D lam mu,
          ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂) := by
  rfl

@[simp, grind =]
theorem isTangentSupport_iff (g : ℝ → ℝ) (D : Set ℝ) (C lam mu : ℝ) :
    IsTangentSupport g D C lam mu ↔
      0 ≤ lam ∧ 0 ≤ mu ∧ (∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) ∧
        ∃ ξ₁ ∈ tangentContactSet g D lam mu,
          ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ ≤ C ∧ C ≤ ξ₂ := by
  rfl

theorem isTangentSupport_iff_nonneg_and_isSupportingLine (g : ℝ → ℝ) (D : Set ℝ)
    (C lam mu : ℝ) :
    IsTangentSupport g D C lam mu ↔ 0 ≤ lam ∧ IsSupportingLine g D C lam mu := by
  rfl

/-- Whenever some $\xi_0 \in D$ with $\xi_0 \le 0$ satisfies $g(\xi_0) \le 0$ (e.g. $0 \in D$
with nonpositive cost $g(0) \le 0$), every supporting line has $\lambda \ge 0$, so
`IsTangentSupport` and `IsSupportingLine` coincide. -/
theorem isTangentSupport_iff_isSupportingLine_of_nonpos {g : ℝ → ℝ} {D : Set ℝ}
    {C lam mu : ℝ} (hnonpos : ∃ ξ₀ ∈ D, ξ₀ ≤ 0 ∧ g ξ₀ ≤ 0) :
    IsTangentSupport g D C lam mu ↔ IsSupportingLine g D C lam mu := by
  constructor
  · exact fun h ↦ h.2
  · intro h
    rcases hnonpos with ⟨ξ₀, hξ₀D, hξ₀_le, hg₀⟩
    have hup := h.2.1 ξ₀ hξ₀D
    have hmul : mu * ξ₀ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h.1 hξ₀_le
    exact ⟨by linarith, h⟩

/-- Any supporting line $(\lambda, \mu)$ straddling $C$ has $\lambda + \mu C \le \lambda' + \mu' C$
for every line $\xi \mapsto \lambda' + \mu' \xi$ upper-bounding $-g$ on $D$. -/
theorem supportingLine_eval_le {g : ℝ → ℝ} {D : Set ℝ} {C lam mu lam' mu' : ℝ}
    (h : IsSupportingLine g D C lam mu) (hupper' : ∀ ξ ∈ D, -g ξ ≤ lam' + mu' * ξ) :
    lam + mu * C ≤ lam' + mu' * C := by
  rcases h.2.2 with ⟨ξ₁, ⟨hξ₁D, hξ₁eq⟩, ξ₂, ⟨hξ₂D, hξ₂eq⟩, h₁C, hC₂⟩
  have h1 : lam + mu * ξ₁ ≤ lam' + mu' * ξ₁ := by linarith [hupper' ξ₁ hξ₁D]
  have h2 : lam + mu * ξ₂ ≤ lam' + mu' * ξ₂ := by linarith [hupper' ξ₂ hξ₂D]
  rcases eq_or_lt_of_le (h₁C.trans hC₂) with h_eq | h_lt
  · have hξ₁C : ξ₁ = C := by linarith
    subst hξ₁C
    exact h1
  · have hsub : 0 < ξ₂ - ξ₁ := sub_pos.mpr h_lt
    have hw₁ : 0 ≤ ξ₂ - C := sub_nonneg.mpr hC₂
    have hw₂ : 0 ≤ C - ξ₁ := sub_nonneg.mpr h₁C
    have hcomb :
        (ξ₂ - C) * (lam + mu * ξ₁) + (C - ξ₁) * (lam + mu * ξ₂) ≤
          (ξ₂ - C) * (lam' + mu' * ξ₁) + (C - ξ₁) * (lam' + mu' * ξ₂) :=
      add_le_add (mul_le_mul_of_nonneg_left h1 hw₁) (mul_le_mul_of_nonneg_left h2 hw₂)
    have hid₁ : (ξ₂ - C) * (lam + mu * ξ₁) + (C - ξ₁) * (lam + mu * ξ₂) =
        (ξ₂ - ξ₁) * (lam + mu * C) := by ring
    have hid₂ : (ξ₂ - C) * (lam' + mu' * ξ₁) + (C - ξ₁) * (lam' + mu' * ξ₂) =
        (ξ₂ - ξ₁) * (lam' + mu' * C) := by ring
    rw [hid₁, hid₂] at hcomb
    exact le_of_mul_le_mul_left hcomb hsub

/-- Any two supporting lines straddling $C$ evaluate identically at $C$:
$\lambda + \mu C = \lambda' + \mu' C$. -/
theorem supportingLine_eval_eq {g : ℝ → ℝ} {D : Set ℝ} {C lam mu lam' mu' : ℝ}
    (h : IsSupportingLine g D C lam mu) (h' : IsSupportingLine g D C lam' mu') :
    lam + mu * C = lam' + mu' * C :=
  le_antisymm (supportingLine_eval_le h h'.2.1) (supportingLine_eval_le h' h.2.1)

/-- If two lines $(\lambda, \mu)$ and $(\lambda', \mu')$ touch $-g$ at two distinct points
$\xi_1 \ne \xi_2$, then $\lambda = \lambda'$ and $\mu = \mu'$. -/
theorem unique_line_of_two_mem_tangentContactSet {g : ℝ → ℝ} {D : Set ℝ}
    {lam mu lam' mu' ξ₁ ξ₂ : ℝ}
    (h₁ : ξ₁ ∈ tangentContactSet g D lam mu) (h₂ : ξ₂ ∈ tangentContactSet g D lam mu)
    (h₁' : ξ₁ ∈ tangentContactSet g D lam' mu') (h₂' : ξ₂ ∈ tangentContactSet g D lam' mu')
    (hne : ξ₁ ≠ ξ₂) :
    lam = lam' ∧ mu = mu' := by
  have heq₁ : lam + mu * ξ₁ = lam' + mu' * ξ₁ := h₁.2.symm.trans h₁'.2
  have heq₂ : lam + mu * ξ₂ = lam' + mu' * ξ₂ := h₂.2.symm.trans h₂'.2
  have hdiff : (mu - mu') * (ξ₁ - ξ₂) = 0 := by linarith
  have hsub_ne : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr hne
  have hmu_sub : mu - mu' = 0 := (mul_eq_zero.mp hdiff).resolve_right hsub_ne
  have hmu : mu = mu' := sub_eq_zero.mp hmu_sub
  subst hmu
  exact ⟨by linarith, rfl⟩

/-- Whenever $C \notin \mathcal{S}[g, C]$ (in particular whenever $C \notin D$), any supporting
line straddling $C$ has strictly separated contact points $\xi_1 < C < \xi_2$. -/
theorem exists_strict_contacts_of_not_mem_tangentContactSet {g : ℝ → ℝ} {D : Set ℝ}
    {C lam mu : ℝ} (h : IsSupportingLine g D C lam mu)
    (hC : C ∉ tangentContactSet g D lam mu) :
    ∃ ξ₁ ∈ tangentContactSet g D lam mu,
      ∃ ξ₂ ∈ tangentContactSet g D lam mu, ξ₁ < C ∧ C < ξ₂ := by
  rcases h.2.2 with ⟨ξ₁, hξ₁, ξ₂, hξ₂, h₁C, hC₂⟩
  have hne₁ : ξ₁ ≠ C := by
    rintro rfl
    exact hC hξ₁
  have hne₂ : C ≠ ξ₂ := by
    rintro rfl
    exact hC hξ₂
  exact ⟨ξ₁, hξ₁, ξ₂, hξ₂, lt_of_le_of_ne h₁C hne₁, lt_of_le_of_ne hC₂ hne₂⟩

/-- **Lemma 1 (Two-contact uniqueness of supporting line and contact set)**: if a supporting line
$(\lambda, \mu)$ has contact points $\xi_1 < C < \xi_2$ in $\mathcal{S}[g, C]$, then any
supporting line $(\lambda', \mu')$ straddling $C$ satisfies $\lambda = \lambda'$, $\mu = \mu'$, and
has the exact same contact set $\mathcal{S}[g, C]$. -/
theorem unique_supportingLine_of_two_contacts {g : ℝ → ℝ} {D : Set ℝ} {C lam mu lam' mu' : ℝ}
    (h : IsSupportingLine g D C lam mu) (h' : IsSupportingLine g D C lam' mu')
    {ξ₁ ξ₂ : ℝ} (hξ₁ : ξ₁ ∈ tangentContactSet g D lam mu)
    (hξ₂ : ξ₂ ∈ tangentContactSet g D lam mu) (h₁C : ξ₁ < C) (hC₂ : C < ξ₂) :
    lam = lam' ∧ mu = mu' ∧ tangentContactSet g D lam mu = tangentContactSet g D lam' mu' := by
  have heval : lam + mu * C = lam' + mu' * C := supportingLine_eval_eq h h'
  have h1 : lam + mu * ξ₁ ≤ lam' + mu' * ξ₁ := by linarith [h'.2.1 ξ₁ hξ₁.1, hξ₁.2]
  have h2 : lam + mu * ξ₂ ≤ lam' + mu' * ξ₂ := by linarith [h'.2.1 ξ₂ hξ₂.1, hξ₂.2]
  have hw₁ : 0 < ξ₂ - C := sub_pos.mpr hC₂
  have hw₂ : 0 < C - ξ₁ := sub_pos.mpr h₁C
  have hid₁ : (ξ₂ - C) * (lam + mu * ξ₁) + (C - ξ₁) * (lam + mu * ξ₂) =
      (ξ₂ - ξ₁) * (lam + mu * C) := by ring
  have hid₂ : (ξ₂ - C) * (lam' + mu' * ξ₁) + (C - ξ₁) * (lam' + mu' * ξ₂) =
      (ξ₂ - ξ₁) * (lam' + mu' * C) := by ring
  have hsum_eq :
      (ξ₂ - C) * (lam + mu * ξ₁) + (C - ξ₁) * (lam + mu * ξ₂) =
        (ξ₂ - C) * (lam' + mu' * ξ₁) + (C - ξ₁) * (lam' + mu' * ξ₂) := by
    rw [hid₁, hid₂, heval]
  have hmul₁ : (ξ₂ - C) * (lam + mu * ξ₁) ≤ (ξ₂ - C) * (lam' + mu' * ξ₁) :=
    mul_le_mul_of_nonneg_left h1 hw₁.le
  have hmul₂ : (C - ξ₁) * (lam + mu * ξ₂) ≤ (C - ξ₁) * (lam' + mu' * ξ₂) :=
    mul_le_mul_of_nonneg_left h2 hw₂.le
  have hmul₁_eq : (ξ₂ - C) * (lam + mu * ξ₁) = (ξ₂ - C) * (lam' + mu' * ξ₁) := by linarith
  have hmul₂_eq : (C - ξ₁) * (lam + mu * ξ₂) = (C - ξ₁) * (lam' + mu' * ξ₂) := by linarith
  have heq₁ : lam + mu * ξ₁ = lam' + mu' * ξ₁ := mul_left_cancel₀ hw₁.ne' hmul₁_eq
  have heq₂ : lam + mu * ξ₂ = lam' + mu' * ξ₂ := mul_left_cancel₀ hw₂.ne' hmul₂_eq
  have hξ₁' : ξ₁ ∈ tangentContactSet g D lam' mu' := ⟨hξ₁.1, hξ₁.2.trans heq₁⟩
  have hξ₂' : ξ₂ ∈ tangentContactSet g D lam' mu' := ⟨hξ₂.1, hξ₂.2.trans heq₂⟩
  obtain ⟨hlam, hmu⟩ :=
    unique_line_of_two_mem_tangentContactSet hξ₁ hξ₂ hξ₁' hξ₂' (h₁C.trans hC₂).ne
  subst hlam hmu
  exact ⟨rfl, rfl, rfl⟩

/-- Whenever $C \notin \mathcal{S}[g, C]$ (in particular whenever $C \notin D$), the
supporting line parameters $(\lambda, \mu)$ and contact set $\mathcal{S}[g, C]$ are
unconditionally unique. -/
theorem unique_supportingLine_of_not_mem {g : ℝ → ℝ} {D : Set ℝ} {C lam mu lam' mu' : ℝ}
    (h : IsSupportingLine g D C lam mu) (h' : IsSupportingLine g D C lam' mu')
    (hC : C ∉ tangentContactSet g D lam mu) :
    lam = lam' ∧ mu = mu' ∧ tangentContactSet g D lam mu = tangentContactSet g D lam' mu' := by
  rcases exists_strict_contacts_of_not_mem_tangentContactSet h hC with
    ⟨ξ₁, hξ₁, ξ₂, hξ₂, h₁C, hC₂⟩
  exact unique_supportingLine_of_two_contacts h h' hξ₁ hξ₂ h₁C hC₂

/-- **Lemma 1 (Differentiable contact point uniqueness)**: if $-g(\xi) \le \lambda + \mu \xi$ on
a neighborhood $D \in \mathcal{N}(C)$, $C \in \mathcal{S}[g, C]$, and $g$ has derivative $g'$ at
$C$, then $\mu = -g'$ and $\lambda = -g(C) + g' C$ are uniquely determined. -/
theorem unique_supportingLine_of_hasDerivAt {g : ℝ → ℝ} {D : Set ℝ} {C lam mu g' : ℝ}
    (hupper : ∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ) (hC : C ∈ tangentContactSet g D lam mu)
    (hD : D ∈ nhds C) (hg : HasDerivAt g g' C) :
    mu = -g' ∧ lam = -g C + g' * C := by
  have hloc : IsLocalMin (fun ξ ↦ lam + mu * ξ + g ξ) C := by
    refine Filter.eventually_of_mem hD fun ξ hξ ↦ ?_
    have hle := hupper ξ hξ
    have hCeq := hC.2
    dsimp only
    linarith
  have hderiv_lin : HasDerivAt (fun ξ ↦ lam + mu * ξ) mu C :=
    (hasDerivAt_const_mul mu).const_add lam
  have hderiv : HasDerivAt (fun ξ ↦ lam + mu * ξ + g ξ) (mu + g') C :=
    hderiv_lin.add hg
  have hzero : mu + g' = 0 := hloc.hasDerivAt_eq_zero hderiv
  have hmu : mu = -g' := by linarith
  have hCeq : -g C = lam + mu * C := hC.2
  rw [hmu] at hCeq
  have hlam : lam = -g C + g' * C := by linarith
  exact ⟨hmu, hlam⟩

/-- **Existence of a supporting line for antitone fronts**: for any closed, bounded-below set
$D \subseteq \mathbb{R}$, antitone lower-semicontinuous function $g \colon \mathbb{R} \to
\mathbb{R}$ bounded below on $D$, and threshold $C$ strictly above $\inf D$ (`∃ a ∈ D, a < C`)
with `∃ b ∈ D, C ≤ b`, there exists `(lam, mu)` satisfying `IsSupportingLine g D C lam mu`. -/
theorem exists_isSupportingLine_of_antitone {g : ℝ → ℝ} {D : Set ℝ} {C : ℝ}
    (hD_closed : IsClosed D) (hD_bdd : BddBelow D) (hg_lsc : LowerSemicontinuousOn g D)
    (hg_anti : AntitoneOn g D) (hg_bdd : BddBelow (g '' D))
    (ha : ∃ a ∈ D, a < C) (hb : ∃ b ∈ D, C ≤ b) :
    ∃ lam mu : ℝ, IsSupportingLine g D C lam mu := by
  classical
  rcases ha with ⟨a₀, ha₀D, ha₀C⟩
  rcases hb with ⟨b₀, hb₀D, hCb₀⟩
  rcases hD_bdd with ⟨m₀, hm₀⟩
  rcases hg_bdd with ⟨L, hL⟩
  by_cases hR : ¬∃ b ∈ D, C < b
  · push Not at hR
    have hCD : C ∈ D := (le_antisymm hCb₀ (hR b₀ hb₀D)).symm ▸ hb₀D
    refine ⟨-g C, 0, le_rfl, fun ξ hξD ↦ ?_, C, ⟨hCD, by ring⟩, C, ⟨hCD, by ring⟩, le_rfl, le_rfl⟩
    have hle : g C ≤ g ξ := hg_anti hξD hCD (hR ξ hξD)
    linarith
  · push Not at hR
    let evalSec : ℝ → ℝ → ℝ :=
      fun ξ₁ ξ₂ ↦ ((ξ₂ - C) * (-g ξ₁) + (C - ξ₁) * (-g ξ₂)) / (ξ₂ - ξ₁)
    let pairs : Set (ℝ × ℝ) := {p | p.1 ∈ D ∧ p.1 < C ∧ p.2 ∈ D ∧ C < p.2}
    rcases hR with ⟨b₁, hb₁D, hCb₁⟩
    have hpairs_ne : pairs.Nonempty := ⟨(a₀, b₁), ha₀D, ha₀C, hb₁D, hCb₁⟩
    have evalSec_le_negL : ∀ p ∈ pairs, evalSec p.1 p.2 ≤ -L := by
      rintro ⟨ξ₁, ξ₂⟩ ⟨h₁D, h₁C, h₂D, hC₂⟩
      have hL₁ : L ≤ g ξ₁ := hL ⟨ξ₁, h₁D, rfl⟩
      have hL₂ : L ≤ g ξ₂ := hL ⟨ξ₂, h₂D, rfl⟩
      dsimp only [evalSec]
      rw [div_le_iff₀ (by linarith)]
      have h1 : (ξ₂ - C) * (-g ξ₁) ≤ (ξ₂ - C) * (-L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      have h2 : (C - ξ₁) * (-g ξ₂) ≤ (C - ξ₁) * (-L) :=
        mul_le_mul_of_nonneg_left (by linarith) (by linarith)
      linarith
    let y_pairs : ℝ := sSup ((fun p : ℝ × ℝ ↦ evalSec p.1 p.2) '' pairs)
    have hbdd_eval : BddAbove ((fun p : ℝ × ℝ ↦ evalSec p.1 p.2) '' pairs) :=
      ⟨-L, by rintro _ ⟨p, hp, rfl⟩; exact evalSec_le_negL p hp⟩
    let y₀ : ℝ := if C ∈ D then max (-g C) y_pairs else y_pairs
    have hy_pairs_le : y_pairs ≤ y₀ := by
      dsimp only [y₀]
      split_ifs <;> [exact le_max_right _ _; exact le_rfl]
    have hy₀_at_C : C ∈ D → -g C ≤ y₀ := by
      intro hCD
      dsimp only [y₀]
      split_ifs
      exact le_max_left _ _
    have heval_le_y₀ : ∀ p ∈ pairs, evalSec p.1 p.2 ≤ y₀ := fun p hp ↦
      (le_csSup hbdd_eval ⟨p, hp, rfl⟩).trans hy_pairs_le
    have hy₀_ge_left : ∀ ξ₁ ∈ D, ξ₁ < C → -g ξ₁ ≤ y₀ := by
      intro ξ₁ hξ₁D hξ₁C
      have hanti : g b₁ ≤ g ξ₁ := hg_anti hξ₁D hb₁D (by linarith)
      have hle_eval : -g ξ₁ ≤ evalSec ξ₁ b₁ := by
        dsimp only [evalSec]
        rw [le_div_iff₀ (by linarith)]
        nlinarith
      exact hle_eval.trans (heval_le_y₀ (ξ₁, b₁) ⟨hξ₁D, hξ₁C, hb₁D, hCb₁⟩)
    have hslope_le : ∀ ξ₁ ∈ D, ξ₁ < C → ∀ ξ₂ ∈ D, C < ξ₂ →
        (-g ξ₂ - y₀) / (ξ₂ - C) ≤ (y₀ + g ξ₁) / (C - ξ₁) := by
      intro ξ₁ hξ₁D hξ₁C ξ₂ hξ₂D hCξ₂
      have hle := heval_le_y₀ (ξ₁, ξ₂) ⟨hξ₁D, hξ₁C, hξ₂D, hCξ₂⟩
      dsimp only [evalSec] at hle
      rw [div_le_iff₀ (by linarith)] at hle
      rw [div_le_div_iff₀ (sub_pos.mpr hCξ₂) (sub_pos.mpr hξ₁C)]
      linarith
    let rightSlopes : Set ℝ := (fun ξ₂ ↦ (-g ξ₂ - y₀) / (ξ₂ - C)) '' {ξ₂ ∈ D | C < ξ₂}
    have hright_ne : rightSlopes.Nonempty := ⟨(-g b₁ - y₀) / (b₁ - C), ⟨b₁, ⟨hb₁D, hCb₁⟩, rfl⟩⟩
    have hright_bdd : BddAbove rightSlopes := by
      refine ⟨(y₀ + g a₀) / (C - a₀), ?_⟩
      rintro _ ⟨ξ₂, ⟨hξ₂D, hCξ₂⟩, rfl⟩
      exact hslope_le a₀ ha₀D ha₀C ξ₂ hξ₂D hCξ₂
    let mu_min : ℝ := sSup rightSlopes
    let mu : ℝ := max 0 mu_min
    let lam : ℝ := y₀ - mu * C
    have hmu_nonneg : 0 ≤ mu := le_max_left 0 mu_min
    have hmu_ge_right : ∀ ξ₂ ∈ D, C < ξ₂ → (-g ξ₂ - y₀) / (ξ₂ - C) ≤ mu := fun ξ₂ hξ₂D hCξ₂ ↦
      (le_csSup hright_bdd ⟨ξ₂, ⟨hξ₂D, hCξ₂⟩, rfl⟩).trans (le_max_right 0 mu_min)
    have hmu_le_left : ∀ ξ₁ ∈ D, ξ₁ < C → mu ≤ (y₀ + g ξ₁) / (C - ξ₁) := by
      intro ξ₁ hξ₁D hξ₁C
      refine max_le ?_ (csSup_le hright_ne ?_)
      · exact div_nonneg (by linarith [hy₀_ge_left ξ₁ hξ₁D hξ₁C]) (sub_pos.mpr hξ₁C).le
      · rintro _ ⟨ξ₂, ⟨hξ₂D, hCξ₂⟩, rfl⟩
        exact hslope_le ξ₁ hξ₁D hξ₁C ξ₂ hξ₂D hCξ₂
    have hupper : ∀ ξ ∈ D, -g ξ ≤ lam + mu * ξ := by
      intro ξ hξD
      rcases lt_trichotomy ξ C with hlt | rfl | hgt
      · have hle := hmu_le_left ξ hξD hlt
        rw [le_div_iff₀ (sub_pos.mpr hlt)] at hle
        dsimp only [lam]
        linarith
      · have hle : -g ξ ≤ y₀ := hy₀_at_C hξD
        dsimp only [lam]
        linarith
      · have hle := hmu_ge_right ξ hξD hgt
        rw [div_le_iff₀ (sub_pos.mpr hgt)] at hle
        dsimp only [lam]
        linarith
    refine ⟨lam, mu, hmu_nonneg, hupper, ?_⟩
    by_cases h_at_C : C ∈ D ∧ y₀ = -g C
    · have hC_mem : C ∈ tangentContactSet g D lam mu :=
        ⟨h_at_C.1, by dsimp only [lam]; linarith [h_at_C.2]⟩
      exact ⟨C, hC_mem, C, hC_mem, le_rfl, le_rfl⟩
    · have hy₀_eq : y₀ = y_pairs := by
        dsimp only [y₀]
        split_ifs with hCD
        · rcases le_or_gt (-g C) y_pairs with hle | hlt
          · exact max_eq_right hle
          · exfalso
            refine h_at_C ⟨hCD, ?_⟩
            dsimp only [y₀]
            split_ifs
            exact max_eq_left hlt.le
        · rfl
      have hC_strict : C ∈ D → -g C < y₀ := fun hCD ↦
        lt_of_le_of_ne (hy₀_at_C hCD) fun h ↦ h_at_C ⟨hCD, h.symm⟩
      have hseq_ex : ∀ n : ℕ, ∃ p ∈ pairs, y₀ - 1 / ((n : ℝ) + 1) < evalSec p.1 p.2 := by
        intro n
        have hlt : y₀ - 1 / ((n : ℝ) + 1) < y_pairs := by
          rw [← hy₀_eq]
          exact sub_lt_self y₀ (by positivity)
        obtain ⟨_, ⟨p, hp, rfl⟩, hp_lt⟩ := exists_lt_of_lt_csSup (hpairs_ne.image _) hlt
        exact ⟨p, hp, hp_lt⟩
      choose p hp_pairs hp_lt using hseq_ex
      let u : ℕ → ℝ := fun n ↦ (p n).1
      let v : ℕ → ℝ := fun n ↦ (p n).2
      have heval_tendsto : Filter.Tendsto (fun n ↦ evalSec (u n) (v n)) Filter.atTop (𝓝 y₀) := by
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le ?_ tendsto_const_nhds
          (fun n ↦ (hp_lt n).le) (fun n ↦ heval_le_y₀ (p n) (hp_pairs n))
        have hden : Filter.Tendsto (fun n : ℕ ↦ (n : ℝ) + 1) Filter.atTop Filter.atTop :=
          tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
        simpa only [sub_zero] using
          (tendsto_const_nhds (x := y₀)).sub ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hden)
      have hu_mem : ∀ n, u n ∈ Set.Icc m₀ C := fun n ↦
        ⟨hm₀ (hp_pairs n).1, (hp_pairs n).2.1.le⟩
      obtain ⟨ξ₁, hξ₁_mem, φ, hφ, hφ_lim⟩ := isCompact_Icc.tendsto_subseq hu_mem
      have hξ₁D : ξ₁ ∈ D :=
        hD_closed.mem_of_tendsto hφ_lim (Filter.Eventually.of_forall fun n ↦ (hp_pairs (φ n)).1)
      have heval_φ : Filter.Tendsto (fun n ↦ evalSec (u (φ n)) (v (φ n))) Filter.atTop (𝓝 y₀) :=
        heval_tendsto.comp hφ.tendsto_atTop
      have hξ₁C : ξ₁ < C := by
        refine lt_of_le_of_ne hξ₁_mem.2 fun hEq ↦ ?_
        have hCD : C ∈ D := hEq ▸ hξ₁D
        set ε : ℝ := (y₀ - (-g C)) / 2
        have hε : 0 < ε := by dsimp only [ε]; linarith [hC_strict hCD]
        have hlsc_C := hg_lsc C hCD (g C - ε) (by linarith)
        rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hlsc_C
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := hlsc_C
        have hu_C : Filter.Tendsto (u ∘ φ) Filter.atTop (𝓝 C) := hEq ▸ hφ_lim
        have herr_tend : Filter.Tendsto
            (fun n ↦ ((C - u (φ n)) / δ) * (-L + g C)) Filter.atTop (𝓝 0) := by
          simpa [sub_self] using
            (((tendsto_const_nhds (x := C)).sub hu_C).div_const δ).mul_const (-L + g C)
        have hev₁ : ∀ᶠ n in Filter.atTop, ((C - u (φ n)) / δ) * (-L + g C) < ε :=
          herr_tend.eventually (gt_mem_nhds hε)
        have hev₂ : ∀ᶠ n in Filter.atTop, y₀ - ε / 2 < evalSec (u (φ n)) (v (φ n)) :=
          heval_φ.eventually (lt_mem_nhds (by linarith))
        obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
        have hpair := hp_pairs (φ n)
        have hanti_u : -g (u (φ n)) ≤ -g C := by
          linarith [hg_anti hpair.1 hCD hpair.2.1.le]
        have heval_bound : evalSec (u (φ n)) (v (φ n)) < -g C + ε := by
          by_cases hv_close : v (φ n) - C < δ
          · have hdist : dist (v (φ n)) C < δ := by
              rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hpair.2.2.2)]
              exact hv_close
            have hg_v : -g (v (φ n)) < -g C + ε := by
              linarith [show g C - ε < g (v (φ n)) from hδ_sub hdist hpair.2.2.1]
            have hsub : 0 < v (φ n) - u (φ n) := by linarith [hpair.2.1, hpair.2.2.2]
            dsimp only [evalSec]
            rw [div_lt_iff₀ hsub]
            nlinarith [hpair.2.1, hpair.2.2.2]
          · have hv_far : δ ≤ v (φ n) - C := not_lt.mp hv_close
            have hL_v : L ≤ g (v (φ n)) := hL ⟨v (φ n), hpair.2.2.1, rfl⟩
            have hL_C : L ≤ g C := hL ⟨C, hCD, rfl⟩
            have hsub : 0 < v (φ n) - u (φ n) := by linarith [hpair.2.1, hpair.2.2.2]
            have hle_eval : evalSec (u (φ n)) (v (φ n)) ≤
                -g C + ((C - u (φ n)) / (v (φ n) - u (φ n))) * (-L + g C) := by
              dsimp only [evalSec]
              rw [div_le_iff₀ hsub]
              have hdiv : ((C - u (φ n)) / (v (φ n) - u (φ n))) * (v (φ n) - u (φ n)) =
                  C - u (φ n) := div_mul_cancel₀ _ hsub.ne'
              nlinarith [hpair.2.1, hpair.2.2.2]
            have hle_delta : (C - u (φ n)) / (v (φ n) - u (φ n)) ≤ (C - u (φ n)) / δ :=
              div_le_div_of_nonneg_left (by linarith [hpair.2.1]) hδ_pos (by linarith [hpair.2.1])
            have hmul : ((C - u (φ n)) / (v (φ n) - u (φ n))) * (-L + g C) ≤
                ((C - u (φ n)) / δ) * (-L + g C) :=
              mul_le_mul_of_nonneg_right hle_delta (by linarith)
            linarith
        dsimp only [ε] at hε hn₂ heval_bound
        linarith
      by_cases hbdd_v : ∃ M : ℝ, ∀ N : ℕ, ∃ n ≥ N, v (φ n) ≤ M
      · rcases hbdd_v with ⟨M, hM⟩
        obtain ⟨ψ, hψ, hψ_le⟩ :=
          Filter.extraction_of_frequently_atTop (Filter.frequently_atTop.mpr hM)
        have hv_mem : ∀ n, v (φ (ψ n)) ∈ Set.Icc C M := fun n ↦
          ⟨(hp_pairs (φ (ψ n))).2.2.2.le, hψ_le n⟩
        obtain ⟨ξ₂, hξ₂_mem, χ, hχ, hχ_lim⟩ := isCompact_Icc.tendsto_subseq hv_mem
        let θ : ℕ → ℕ := fun n ↦ φ (ψ (χ n))
        have hθ : StrictMono θ := (hφ.comp hψ).comp hχ
        have hu'_lim : Filter.Tendsto (fun n ↦ u (θ n)) Filter.atTop (𝓝 ξ₁) :=
          hφ_lim.comp (hψ.comp hχ).tendsto_atTop
        have hv'_lim : Filter.Tendsto (fun n ↦ v (θ n)) Filter.atTop (𝓝 ξ₂) := hχ_lim
        have hξ₂D : ξ₂ ∈ D := hD_closed.mem_of_tendsto hv'_lim
          (Filter.Eventually.of_forall fun n ↦ (hp_pairs (θ n)).2.2.1)
        have heval_θ : Filter.Tendsto (fun n ↦ evalSec (u (θ n)) (v (θ n))) Filter.atTop (𝓝 y₀) :=
          heval_tendsto.comp hθ.tendsto_atTop
        have hCξ₂ : C < ξ₂ := by
          refine lt_of_le_of_ne hξ₂_mem.1 fun hEq ↦ ?_
          have hCD : C ∈ D := hEq.symm ▸ hξ₂D
          set ε : ℝ := (y₀ - (-g C)) / 2
          have hε : 0 < ε := by dsimp only [ε]; linarith [hC_strict hCD]
          have hv'_C : Filter.Tendsto (fun n ↦ v (θ n)) Filter.atTop (𝓝 C) := hEq.symm ▸ hv'_lim
          have hv'_within : Filter.Tendsto (fun n ↦ v (θ n)) Filter.atTop (𝓝[D] C) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv'_C
              (Filter.Eventually.of_forall fun n ↦ (hp_pairs (θ n)).2.2.1)
          have hev₁ : ∀ᶠ n in Filter.atTop, g C - ε < g (v (θ n)) :=
            hv'_within (hg_lsc C hCD (g C - ε) (by linarith))
          have hev₂ : ∀ᶠ n in Filter.atTop, y₀ - ε / 2 < evalSec (u (θ n)) (v (θ n)) :=
            heval_θ.eventually (lt_mem_nhds (by linarith))
          obtain ⟨n, hn₁, hn₂⟩ := (hev₁.and hev₂).exists
          have hpair := hp_pairs (θ n)
          have hanti_u : -g (u (θ n)) ≤ -g C := by linarith [hg_anti hpair.1 hCD hpair.2.1.le]
          have hsub : 0 < v (θ n) - u (θ n) := by linarith [hpair.2.1, hpair.2.2.2]
          have hlt_eval : evalSec (u (θ n)) (v (θ n)) < -g C + ε := by
            dsimp only [evalSec]
            rw [div_lt_iff₀ hsub]
            nlinarith [hpair.2.1, hpair.2.2.2]
          dsimp only [ε] at hε hn₁ hn₂ hlt_eval
          linarith
        have hy₀_le : y₀ ≤ evalSec ξ₁ ξ₂ := by
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          have hu_within : Filter.Tendsto (fun n ↦ u (θ n)) Filter.atTop (𝓝[D] ξ₁) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hu'_lim
              (Filter.Eventually.of_forall fun n ↦ (hp_pairs (θ n)).1)
          have hv_within : Filter.Tendsto (fun n ↦ v (θ n)) Filter.atTop (𝓝[D] ξ₂) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hv'_lim
              (Filter.Eventually.of_forall fun n ↦ (hp_pairs (θ n)).2.2.1)
          have hev₁ : ∀ᶠ n in Filter.atTop, -g (u (θ n)) < -g ξ₁ + ε / 2 := by
            filter_upwards [hu_within (hg_lsc ξ₁ hξ₁D (g ξ₁ - ε / 2) (by linarith))] with n hn
            change g ξ₁ - ε / 2 < g (u (θ n)) at hn
            linarith
          have hev₂ : ∀ᶠ n in Filter.atTop, -g (v (θ n)) < -g ξ₂ + ε / 2 := by
            filter_upwards [hv_within (hg_lsc ξ₂ hξ₂D (g ξ₂ - ε / 2) (by linarith))] with n hn
            change g ξ₂ - ε / 2 < g (v (θ n)) at hn
            linarith
          have hbound_tend : Filter.Tendsto (fun n ↦
              ((v (θ n) - C) * (-g ξ₁ + ε / 2) + (C - u (θ n)) * (-g ξ₂ + ε / 2)) /
                (v (θ n) - u (θ n))) Filter.atTop (𝓝 (evalSec ξ₁ ξ₂ + ε / 2)) := by
            have hne : ξ₂ - ξ₁ ≠ 0 := by linarith
            have hlim := (((hv'_lim.sub (tendsto_const_nhds (x := C))).mul_const
              (-g ξ₁ + ε / 2)).add (((tendsto_const_nhds (x := C)).sub hu'_lim).mul_const
              (-g ξ₂ + ε / 2))).div (hv'_lim.sub hu'_lim) hne
            have heq :
                ((ξ₂ - C) * (-g ξ₁ + ε / 2) + (C - ξ₁) * (-g ξ₂ + ε / 2)) / (ξ₂ - ξ₁) =
                  evalSec ξ₁ ξ₂ + ε / 2 := by
              dsimp only [evalSec]
              field_simp [hne]
              ring
            exact heq ▸ hlim
          have hev_le : ∀ᶠ n in Filter.atTop, evalSec (u (θ n)) (v (θ n)) ≤
              ((v (θ n) - C) * (-g ξ₁ + ε / 2) + (C - u (θ n)) * (-g ξ₂ + ε / 2)) /
                (v (θ n) - u (θ n)) := by
            filter_upwards [hev₁, hev₂] with n h₁ h₂
            have hpair := hp_pairs (θ n)
            have hsub : 0 < v (θ n) - u (θ n) := by linarith [hpair.2.1, hpair.2.2.2]
            dsimp only [evalSec]
            refine div_le_div_of_nonneg_right ?_ hsub.le
            nlinarith [hpair.2.1, hpair.2.2.2]
          exact (le_of_tendsto_of_tendsto heval_θ hbound_tend hev_le).trans_lt (by linarith)
        have heval_eq : evalSec ξ₁ ξ₂ = y₀ :=
          le_antisymm (heval_le_y₀ (ξ₁, ξ₂) ⟨hξ₁D, hξ₁C, hξ₂D, hCξ₂⟩) hy₀_le
        have h1 : -g ξ₁ ≤ lam + mu * ξ₁ := hupper ξ₁ hξ₁D
        have h2 : -g ξ₂ ≤ lam + mu * ξ₂ := hupper ξ₂ hξ₂D
        have hw₁ : 0 < ξ₂ - C := sub_pos.mpr hCξ₂
        have hw₂ : 0 < C - ξ₁ := sub_pos.mpr hξ₁C
        have hsub : 0 < ξ₂ - ξ₁ := by linarith
        have hsec : (ξ₂ - C) * (-g ξ₁) + (C - ξ₁) * (-g ξ₂) = (ξ₂ - ξ₁) * y₀ := by
          dsimp only [evalSec] at heval_eq
          exact ((div_eq_iff hsub.ne').mp heval_eq).trans (mul_comm _ _)
        have hline : (ξ₂ - C) * (lam + mu * ξ₁) + (C - ξ₁) * (lam + mu * ξ₂) =
            (ξ₂ - ξ₁) * y₀ := by
          dsimp only [lam]
          ring
        have hmul₁ : (ξ₂ - C) * (-g ξ₁) = (ξ₂ - C) * (lam + mu * ξ₁) := by nlinarith
        have hmul₂ : (C - ξ₁) * (-g ξ₂) = (C - ξ₁) * (lam + mu * ξ₂) := by nlinarith
        refine ⟨ξ₁, ⟨hξ₁D, mul_left_cancel₀ hw₁.ne' hmul₁⟩,
          ξ₂, ⟨hξ₂D, mul_left_cancel₀ hw₂.ne' hmul₂⟩, hξ₁C.le, hCξ₂.le⟩
      · push Not at hbdd_v
        have hv_top : Filter.Tendsto (fun n ↦ v (φ n)) Filter.atTop Filter.atTop :=
          Filter.tendsto_atTop_atTop.mpr fun M ↦
            let ⟨N, hN⟩ := hbdd_v M
            ⟨N, fun n hn ↦ (hN n hn).le⟩
        have hφ_lim' : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop (𝓝 ξ₁) := hφ_lim
        have hvu_top : Filter.Tendsto (fun n ↦ v (φ n) - u (φ n)) Filter.atTop Filter.atTop := by
          simpa only [sub_eq_add_neg] using hv_top.atTop_add hφ_lim'.neg
        have hinv_zero : Filter.Tendsto (fun n ↦ (v (φ n) - u (φ n))⁻¹) Filter.atTop (𝓝 0) :=
          tendsto_inv_atTop_zero.comp hvu_top
        have hw₂_zero :
            Filter.Tendsto (fun n ↦ (C - u (φ n)) / (v (φ n) - u (φ n))) Filter.atTop (𝓝 0) := by
          simpa only [div_eq_mul_inv, mul_zero] using
            (tendsto_const_nhds.sub hφ_lim').mul hinv_zero
        have hw₁_one :
            Filter.Tendsto (fun n ↦ (v (φ n) - C) / (v (φ n) - u (φ n))) Filter.atTop (𝓝 1) := by
          have heq : ∀ n, (v (φ n) - C) / (v (φ n) - u (φ n)) =
              1 - (C - u (φ n)) / (v (φ n) - u (φ n)) := by
            intro n
            have hne : v (φ n) - u (φ n) ≠ 0 := by
              have hpair := hp_pairs (φ n)
              linarith [hpair.2.1, hpair.2.2.2]
            field_simp [hne]
            ring
          simpa only [heq, sub_zero] using tendsto_const_nhds.sub hw₂_zero
        have hy₀_le_ξ₁ : y₀ ≤ -g ξ₁ := by
          refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
          have hu_within : Filter.Tendsto (fun n ↦ u (φ n)) Filter.atTop (𝓝[D] ξ₁) :=
            tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hφ_lim
              (Filter.Eventually.of_forall fun n ↦ (hp_pairs (φ n)).1)
          have hev₁ : ∀ᶠ n in Filter.atTop, -g (u (φ n)) < -g ξ₁ + ε / 2 := by
            filter_upwards [hu_within (hg_lsc ξ₁ hξ₁D (g ξ₁ - ε / 2) (by linarith))] with n hn
            change g ξ₁ - ε / 2 < g (u (φ n)) at hn
            linarith
          have hbound_tend : Filter.Tendsto (fun n ↦
              ((v (φ n) - C) / (v (φ n) - u (φ n))) * (-g ξ₁ + ε / 2) +
                ((C - u (φ n)) / (v (φ n) - u (φ n))) * (-L))
              Filter.atTop (𝓝 (-g ξ₁ + ε / 2)) := by
            simpa only [one_mul, zero_mul, add_zero] using
              (hw₁_one.mul_const (-g ξ₁ + ε / 2)).add (hw₂_zero.mul_const (-L))
          have hev_le : ∀ᶠ n in Filter.atTop, evalSec (u (φ n)) (v (φ n)) ≤
              ((v (φ n) - C) / (v (φ n) - u (φ n))) * (-g ξ₁ + ε / 2) +
                ((C - u (φ n)) / (v (φ n) - u (φ n))) * (-L) := by
            filter_upwards [hev₁] with n hn
            have hpair := hp_pairs (φ n)
            have hL_v : L ≤ g (v (φ n)) := hL ⟨v (φ n), hpair.2.2.1, rfl⟩
            have hsub : 0 < v (φ n) - u (φ n) := by linarith [hpair.2.1, hpair.2.2.2]
            dsimp only [evalSec]
            rw [div_le_iff₀ hsub]
            have hw₁ : 0 ≤ v (φ n) - C := (sub_pos.mpr hpair.2.2.2).le
            have hw₂ : 0 ≤ C - u (φ n) := (sub_pos.mpr hpair.2.1).le
            have h1 : (v (φ n) - C) * (-g (u (φ n))) ≤ (v (φ n) - C) * (-g ξ₁ + ε / 2) :=
              mul_le_mul_of_nonneg_left hn.le hw₁
            have h2 : (C - u (φ n)) * (-g (v (φ n))) ≤ (C - u (φ n)) * (-L) :=
              mul_le_mul_of_nonneg_left (by linarith) hw₂
            have hid : (((v (φ n) - C) / (v (φ n) - u (φ n))) * (-g ξ₁ + ε / 2) +
                ((C - u (φ n)) / (v (φ n) - u (φ n))) * (-L)) * (v (φ n) - u (φ n)) =
                (v (φ n) - C) * (-g ξ₁ + ε / 2) + (C - u (φ n)) * (-L) := by
              field_simp [hsub.ne']
            linarith
          exact (le_of_tendsto_of_tendsto heval_φ hbound_tend hev_le).trans_lt (by linarith)
        have hξ₁_eq : -g ξ₁ = y₀ := le_antisymm (hy₀_ge_left ξ₁ hξ₁D hξ₁C) hy₀_le_ξ₁
        have hright_eq_y₀ : ∀ ξ₂ ∈ D, C < ξ₂ → -g ξ₂ = y₀ := by
          intro ξ₂ hξ₂D hCξ₂
          have h1 : y₀ ≤ -g ξ₂ := by
            have := hg_anti hξ₁D hξ₂D (by linarith)
            linarith
          have hev := heval_le_y₀ (ξ₁, ξ₂) ⟨hξ₁D, hξ₁C, hξ₂D, hCξ₂⟩
          dsimp only [evalSec] at hev
          rw [div_le_iff₀ (by linarith)] at hev
          have hsub1 : 0 < C - ξ₁ := sub_pos.mpr hξ₁C
          nlinarith
        have hmu_min_eq : mu_min = 0 := by
          refine le_antisymm (csSup_le hright_ne ?_) ?_
          · rintro _ ⟨ξ₂, ⟨hξ₂D, hCξ₂⟩, rfl⟩
            simp [hright_eq_y₀ ξ₂ hξ₂D hCξ₂]
          · refine le_csSup hright_bdd ⟨b₁, ⟨hb₁D, hCb₁⟩, ?_⟩
            simp [hright_eq_y₀ b₁ hb₁D hCb₁]
        have hmu_zero : mu = 0 := by dsimp only [mu]; rw [hmu_min_eq, max_self]
        have hlam_eq : lam = y₀ := by dsimp only [lam]; rw [hmu_zero, zero_mul, sub_zero]
        refine ⟨ξ₁, ⟨hξ₁D, ?_⟩, b₁, ⟨hb₁D, ?_⟩, hξ₁C.le, hCb₁.le⟩
        · rw [hlam_eq, hmu_zero, zero_mul, add_zero, hξ₁_eq]
        · rw [hlam_eq, hmu_zero, zero_mul, add_zero, hright_eq_y₀ b₁ hb₁D hCb₁]

/-- **Existence of a nonnegative-intercept supporting tangent (Eqs. (44a)--(44d))**: under the
hypotheses of `exists_isSupportingLine_of_antitone` together with
`∃ ξ₀ ∈ D, ξ₀ ≤ 0 ∧ g ξ₀ ≤ 0`, there exists `(lam, mu)` satisfying
`IsTangentSupport g D C lam mu`. -/
theorem exists_isTangentSupport_of_antitone {g : ℝ → ℝ} {D : Set ℝ} {C : ℝ}
    (hD_closed : IsClosed D) (hD_bdd : BddBelow D) (hg_lsc : LowerSemicontinuousOn g D)
    (hg_anti : AntitoneOn g D) (hg_bdd : BddBelow (g '' D))
    (ha : ∃ a ∈ D, a < C) (hb : ∃ b ∈ D, C ≤ b)
    (hnonpos : ∃ ξ₀ ∈ D, ξ₀ ≤ 0 ∧ g ξ₀ ≤ 0) :
    ∃ lam mu : ℝ, IsTangentSupport g D C lam mu := by
  obtain ⟨lam, mu, hsup⟩ :=
    exists_isSupportingLine_of_antitone hD_closed hD_bdd hg_lsc hg_anti hg_bdd ha hb
  exact ⟨lam, mu, (isTangentSupport_iff_isSupportingLine_of_nonpos hnonpos).mpr hsup⟩

/-- **Lemma 1 (Appendix A, lines 506--519) for `IsSupportingLine`**: for any closed, bounded-below
set `D`, lower-semicontinuous antitone `g` bounded below on `D`, `C` straddling `D`, and interior
regularity `C ∈ D → D ∈ nhds C` (automatically vacuous in Case 3 when `C ∉ D`), **exclusively**
either `(1)` `(lam, mu)` is not unique, `C ∈ D`, `¬ DifferentiableAt ℝ g C`, and the midpoint
supporting line has exact contact set `{C}`, or `(2)` there exists a unique `(lam, mu)` satisfying
`IsSupportingLine g D C lam mu`. -/
theorem lemma_uniqueness2_isSupportingLine {g : ℝ → ℝ} {D : Set ℝ} {C : ℝ}
    (hD_closed : IsClosed D) (hD_bdd : BddBelow D) (hg_lsc : LowerSemicontinuousOn g D)
    (hg_anti : AntitoneOn g D) (hg_bdd : BddBelow (g '' D))
    (ha : ∃ a ∈ D, a < C) (hb : ∃ b ∈ D, C ≤ b) (hD_int : C ∈ D → D ∈ nhds C) :
    Xor
      ((¬ ∃! p : ℝ × ℝ, IsSupportingLine g D C p.1 p.2) ∧ C ∈ D ∧ ¬ DifferentiableAt ℝ g C ∧
        ∃ p : ℝ × ℝ, IsSupportingLine g D C p.1 p.2 ∧ tangentContactSet g D p.1 p.2 = {C})
      (∃! p : ℝ × ℝ, IsSupportingLine g D C p.1 p.2) := by
  by_cases huniq : ∃! p : ℝ × ℝ, IsSupportingLine g D C p.1 p.2
  · exact Or.inr ⟨huniq, fun h ↦ h.1 huniq⟩
  · refine Or.inl ⟨⟨huniq, ?_⟩, huniq⟩
    obtain ⟨lam₀, mu₀, h₀⟩ :=
      exists_isSupportingLine_of_antitone hD_closed hD_bdd hg_lsc hg_anti hg_bdd ha hb
    have htwo : ∃ p₁ p₂ : ℝ × ℝ,
        IsSupportingLine g D C p₁.1 p₁.2 ∧ IsSupportingLine g D C p₂.1 p₂.2 ∧ p₁ ≠ p₂ := by
      by_contra hnone
      push Not at hnone
      exact huniq ⟨(lam₀, mu₀), h₀, fun p hp ↦ hnone p (lam₀, mu₀) hp h₀⟩
    rcases htwo with ⟨p₁, p₂, hp₁, hp₂, hp_ne⟩
    have hC₁ : C ∈ tangentContactSet g D p₁.1 p₁.2 := by
      by_contra hnot
      obtain ⟨hlam, hmu, _⟩ := unique_supportingLine_of_not_mem hp₁ hp₂ hnot
      exact hp_ne (Prod.ext hlam hmu)
    have hC₂ : C ∈ tangentContactSet g D p₂.1 p₂.2 := by
      by_contra hnot
      obtain ⟨hlam, hmu, _⟩ := unique_supportingLine_of_not_mem hp₂ hp₁ hnot
      exact hp_ne (Prod.ext hlam.symm hmu.symm)
    have hCD : C ∈ D := hC₁.1
    have hD_nhds : D ∈ nhds C := hD_int hCD
    have hnot_diff : ¬ DifferentiableAt ℝ g C := by
      intro hdiff
      have hg' := hdiff.hasDerivAt
      obtain ⟨hmu₁, hlam₁⟩ := unique_supportingLine_of_hasDerivAt hp₁.2.1 hC₁ hD_nhds hg'
      obtain ⟨hmu₂, hlam₂⟩ := unique_supportingLine_of_hasDerivAt hp₂.2.1 hC₂ hD_nhds hg'
      exact hp_ne (Prod.ext (hlam₁.trans hlam₂.symm) (hmu₁.trans hmu₂.symm))
    let pm : ℝ × ℝ := ((p₁.1 + p₂.1) / 2, (p₁.2 + p₂.2) / 2)
    have hCm : C ∈ tangentContactSet g D pm.1 pm.2 :=
      ⟨hCD, by dsimp only [pm]; linarith [hC₁.2, hC₂.2]⟩
    have hpm : IsSupportingLine g D C pm.1 pm.2 := by
      refine ⟨by dsimp only [pm]; linarith [hp₁.1, hp₂.1], ?_, C, hCm, C, hCm, le_rfl, le_rfl⟩
      intro ξ hξ
      dsimp only [pm]
      linarith [hp₁.2.1 ξ hξ, hp₂.2.1 ξ hξ]
    have hSpm : tangentContactSet g D pm.1 pm.2 = {C} := by
      ext ξ
      constructor
      · intro hξ
        by_contra hne
        have heq₁ : -g ξ = p₁.1 + p₁.2 * ξ := by
          have h1 := hp₁.2.1 ξ hξ.1
          have h2 := hp₂.2.1 ξ hξ.1
          have hm := hξ.2
          dsimp only [pm] at hm
          linarith
        have heq₂ : -g ξ = p₂.1 + p₂.2 * ξ := by
          have h1 := hp₁.2.1 ξ hξ.1
          have h2 := hp₂.2.1 ξ hξ.1
          have hm := hξ.2
          dsimp only [pm] at hm
          linarith
        obtain ⟨hlam, hmu⟩ := unique_line_of_two_mem_tangentContactSet
          hC₁ ⟨hξ.1, heq₁⟩ hC₂ ⟨hξ.1, heq₂⟩ (Ne.symm hne)
        exact hp_ne (Prod.ext hlam hmu)
      · rintro rfl
        exact hCm
    exact ⟨hCD, hnot_diff, pm, hpm, hSpm⟩

/-- **Lemma 1 (Appendix A, lines 506--519) for `IsTangentSupport`**: exact `Xor` dichotomy for
Eqs. (44a)--(44d) (`IsTangentSupport`) when `∃ ξ₀ ∈ D, ξ₀ ≤ 0 ∧ g ξ₀ ≤ 0`. -/
theorem lemma_uniqueness2_dichotomy {g : ℝ → ℝ} {D : Set ℝ} {C : ℝ}
    (hD_closed : IsClosed D) (hD_bdd : BddBelow D) (hg_lsc : LowerSemicontinuousOn g D)
    (hg_anti : AntitoneOn g D) (hg_bdd : BddBelow (g '' D))
    (ha : ∃ a ∈ D, a < C) (hb : ∃ b ∈ D, C ≤ b) (hD_int : C ∈ D → D ∈ nhds C)
    (hnonpos : ∃ ξ₀ ∈ D, ξ₀ ≤ 0 ∧ g ξ₀ ≤ 0) :
    Xor
      ((¬ ∃! p : ℝ × ℝ, IsTangentSupport g D C p.1 p.2) ∧ C ∈ D ∧ ¬ DifferentiableAt ℝ g C ∧
        ∃ p : ℝ × ℝ, IsTangentSupport g D C p.1 p.2 ∧ tangentContactSet g D p.1 p.2 = {C})
      (∃! p : ℝ × ℝ, IsTangentSupport g D C p.1 p.2) := by
  have heq : ∀ p : ℝ × ℝ, IsTangentSupport g D C p.1 p.2 ↔ IsSupportingLine g D C p.1 p.2 :=
    fun p ↦ isTangentSupport_iff_isSupportingLine_of_nonpos hnonpos
  simpa only [heq] using
    lemma_uniqueness2_isSupportingLine hD_closed hD_bdd hg_lsc hg_anti hg_bdd ha hb hD_int

/-- Non-vacuity witness at a kink point (`g ξ := -min ξ 1` on `[0, 2]` at `C = 1`): `(0, 1)`,
`(1, 0)`, and `(1 / 2, 1 / 2)` all satisfy `IsTangentSupport`, with contact sets `[0, 1]`,
`[1, 2]`, and `{1}` respectively, demonstrating why non-uniqueness of `(lam, mu)` accompanies
`S = {C}` at a kink. -/
theorem antitone_kink_nonunique_tangentContactSet :
    let g : ℝ → ℝ := fun ξ ↦ -min ξ 1
    let D : Set ℝ := Set.Icc 0 2
    IsTangentSupport g D 1 0 1 ∧
      IsTangentSupport g D 1 1 0 ∧
      IsTangentSupport g D 1 (1 / 2) (1 / 2) ∧
      tangentContactSet g D 0 1 = Set.Icc 0 1 ∧
      tangentContactSet g D 1 0 = Set.Icc 1 2 ∧
      tangentContactSet g D (1 / 2) (1 / 2) = {1} ∧
      ¬ DifferentiableAt ℝ g 1 ∧
      ¬ ∃! p : ℝ × ℝ, IsTangentSupport g D 1 p.1 p.2 := by
  intro g D
  have hs01 : IsTangentSupport g D 1 0 1 := by
    refine ⟨le_rfl, zero_le_one, fun ξ hξ ↦ ?_, 1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩,
      1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩, le_rfl, le_rfl⟩
    · simp only [g, neg_neg, zero_add, one_mul, min_le_iff]; exact Or.inl le_rfl
    · simp [g]
    · simp [g]
  have hs10 : IsTangentSupport g D 1 1 0 := by
    refine ⟨zero_le_one, le_rfl, fun ξ hξ ↦ ?_, 1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩,
      1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩, le_rfl, le_rfl⟩
    · simp only [g, neg_neg, zero_mul, add_zero, min_le_iff]; exact Or.inr le_rfl
    · simp [g]
    · simp [g]
  have hs_mid : IsTangentSupport g D 1 (1 / 2) (1 / 2) := by
    refine ⟨by norm_num, by norm_num, fun ξ hξ ↦ ?_, 1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩,
      1, ⟨⟨zero_le_one, one_le_two⟩, ?_⟩, le_rfl, le_rfl⟩
    · dsimp only [g]
      rcases le_total ξ 1 with hle | hle
      · rw [min_eq_left hle]; linarith
      · rw [min_eq_right hle]; linarith
    · simp only [g, neg_neg, min_self]; norm_num
    · simp only [g, neg_neg, min_self]; norm_num
  have hS01 : tangentContactSet g D 0 1 = Set.Icc 0 1 := by
    ext ξ
    simp only [tangentContactSet, D, g, Set.mem_ofPred_eq, Set.mem_Icc, neg_neg, zero_add, one_mul]
    constructor
    · rintro ⟨⟨h0, _⟩, hmin⟩
      exact ⟨h0, hmin ▸ min_le_right ξ 1⟩
    · rintro ⟨h0, h1⟩
      exact ⟨⟨h0, by linarith⟩, min_eq_left h1⟩
  have hS10 : tangentContactSet g D 1 0 = Set.Icc 1 2 := by
    ext ξ
    simp only [tangentContactSet, D, g, Set.mem_ofPred_eq, Set.mem_Icc, neg_neg, zero_mul, add_zero]
    constructor
    · rintro ⟨⟨_, h2⟩, hmin⟩
      exact ⟨hmin ▸ min_le_left ξ 1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨by linarith, h2⟩, min_eq_right h1⟩
  have hSmid : tangentContactSet g D (1 / 2) (1 / 2) = {1} := by
    ext ξ
    simp only [tangentContactSet, D, g, Set.mem_ofPred_eq, Set.mem_Icc, Set.mem_singleton_iff,
      neg_neg]
    constructor
    · rintro ⟨_, hmin⟩
      rcases le_total ξ 1 with hle | hle
      · rw [min_eq_left hle] at hmin; linarith
      · rw [min_eq_right hle] at hmin; linarith
    · rintro rfl
      refine ⟨⟨zero_le_one, one_le_two⟩, ?_⟩
      simp [min_self]; norm_num
  have hnot_diff : ¬ DifferentiableAt ℝ g 1 := by
    intro hdiff
    have hg' := hdiff.hasDerivAt
    have hD_nhds : D ∈ nhds 1 := Icc_mem_nhds zero_lt_one one_lt_two
    obtain ⟨hmu₁, _⟩ := unique_supportingLine_of_hasDerivAt hs01.2.2.1
      ⟨⟨zero_le_one, one_le_two⟩, by simp [g]⟩ hD_nhds hg'
    obtain ⟨hmu₂, _⟩ := unique_supportingLine_of_hasDerivAt hs10.2.2.1
      ⟨⟨zero_le_one, one_le_two⟩, by simp [g]⟩ hD_nhds hg'
    linarith
  have hnot_uniq : ¬ ∃! p : ℝ × ℝ, IsTangentSupport g D 1 p.1 p.2 := by
    rintro ⟨p, _, hp⟩
    have h01 := hp (0, 1) hs01
    have h10 := hp (1, 0) hs10
    have heq : ((0 : ℝ), (1 : ℝ)) = (1, 0) := h01.trans h10.symm
    norm_num at heq
  exact ⟨hs01, hs10, hs_mid, hS01, hS10, hSmid, hnot_diff, hnot_uniq⟩

end SupportingTangentAndUniqueness

end Papers.arxiv_2308_14336
