module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Tom Meyerovitch and Omri Nisan Solan, "Automatic continuity of polynomial maps and cocycles",
arXiv:2306.15979, https://arxiv.org/abs/2306.15979 (DOI: https://doi.org/10.1090/proc/17069).
Original paper copyright (c) 2023 Tom Meyerovitch and Omri Nisan Solan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.MeasureTheory.Group.Measure

/-!
# Difference Operators, Leibman Polynomials, and Group Action Cocycles

This file formalizes the core algebraic, topological, and measure-theoretic definitions from
Section 1 of Meyerovitch and Solan's paper on automatic continuity of polynomial maps and cocycles:

1. The multiplicative (and additive) difference operator `Function.diffOp` (`Function.addDiffOp`),
   given by `Δ_g f x = f (g * x) / f x` (additively `f (g + x) - f x`, which equals
   `f (x + g) - f x` when the domain is commutative), together with its iterated form
   `Function.iterDiffOp` (`Function.iterAddDiffOp`).
2. Leibman polynomial maps `Function.IsLeibmanPolynomial d P` (and the additive counterpart
   `Function.IsAddLeibmanPolynomial d P`) of degree at most `d`, characterized as maps annihilated
   by all `(d + 1)`-fold iterated difference operators, together with their characterizations in
   degrees `0` (constants), `1` (affine homomorphisms), inductive step `d + 1`, degree
   monotonicity, and Cauchy's functional equation in the additive degree-`1` case.
3. Stability of `diffOp` / `addDiffOp` under continuity, measurability, and null-measurability
   with respect to a left-invariant measure.
4. Cocycles `MulAction.IsCocycle` and coboundaries `MulAction.coboundary` for a monoid or group
   action `G ↷ X`, including basic identities (`map_one`, `map_inv`, `map_mul_inv`), the
   singleton-action equivalence with monoid homomorphisms, and identification of the self-action
   coboundary with `Function.diffOp`.

## Main declarations

* `Function.diffOp` / `Function.addDiffOp`: difference operator `f (g * x) / f x` (additively
  `f (g + x) - f x`).
* `Function.iterDiffOp` / `Function.iterAddDiffOp`: iterated difference operator along a list of
  group elements.
* `Function.IsLeibmanPolynomial` / `Function.IsAddLeibmanPolynomial`: Leibman polynomial map of
  degree at most `d`.
* `Function.isLeibmanPolynomial_zero_iff`, `Function.isLeibmanPolynomial_succ_iff`,
  `Function.isLeibmanPolynomial_one_iff`, `Function.IsLeibmanPolynomial.mono` (and additive
  counterparts): structural characterizations of Leibman polynomials.
* `Function.isAddLeibmanPolynomial_one_and_zero_iff`: equivalence between Cauchy's functional
  equation and additive Leibman polynomials of degree at most `1` vanishing at `0`.
* `Continuous.diffOp`, `Measurable.diffOp`, `MeasureTheory.NullMeasurable.diffOp` (and additive
  counterparts): regularity preservation under difference operators.
* `MulAction.IsCocycle`: cocycle identity `c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x)`.
* `MulAction.coboundary`: coboundary map `(g, x) ↦ f (g • x) * (f x)⁻¹`.
* `MulAction.isCocycle_coboundary`, `MulAction.coboundary_self_eq_diffOp`,
  `MulAction.isCocycle_unique_iff`: cocycle properties of coboundaries and singleton actions.

## Source correspondence

* `poly_cocycle_auto_cont.tex` (Section 1):
  * `\label{def:diff_op}`: `Function.diffOp`, `Function.addDiffOp`, `Function.diffOp_eq_mul_inv`,
    `Function.addDiffOp_eq_add_right`.
  * `\label{def:Liebman_poly}`: `Function.iterDiffOp`, `Function.IsLeibmanPolynomial`,
    `Function.isLeibmanPolynomial_zero_iff`, `Function.isLeibmanPolynomial_one_iff`,
    `Function.isAddLeibmanPolynomial_one_and_zero_iff`.
  * `\label{eq:coycle_eq}`: `MulAction.IsCocycle`, `MulAction.IsCocycle.map_one`,
    `MulAction.IsCocycle.map_inv`, `MulAction.coboundary`, `MulAction.isCocycle_coboundary`,
    `MulAction.coboundary_self_eq_diffOp`, `MulAction.isCocycle_unique_iff`.
-/

public section

namespace Papers.arxiv_2306_15979

namespace Function

section DiffOp

/-- The multiplicative difference operator `Δ_g f x = f (g * x) / f x` on functions `G → H`. -/
@[to_additive addDiffOp
/-- The additive difference operator `Δ_g f x = f (g + x) - f x` on functions `G → H`. -/]
def diffOp {G H : Type*} [Mul G] [Div H] (g : G) (f : G → H) (x : G) : H :=
  f (g * x) / f x

/-- Unfolding lemma for `Function.diffOp`. -/
@[to_additive addDiffOp_def /-- Unfolding lemma for `Function.addDiffOp`. -/]
theorem diffOp_def {G H : Type*} [Mul G] [Div H] (g : G) (f : G → H) :
    diffOp g f = fun x ↦ f (g * x) / f x := by
  rfl

@[to_additive (attr := simp) addDiffOp_apply]
theorem diffOp_apply {G H : Type*} [Mul G] [Div H] (g : G) (f : G → H) (x : G) :
    diffOp g f x = f (g * x) / f x := by
  rfl

/-- In a group codomain, the difference operator equals `f (g * x) * (f x)⁻¹`. -/
@[to_additive addDiffOp_eq_add_neg /-- In an additive group codomain, the additive difference
operator equals `f (g + x) + (-f x)`. -/]
theorem diffOp_eq_mul_inv {G H : Type*} [Mul G] [Group H] (g : G) (f : G → H) (x : G) :
    diffOp g f x = f (g * x) * (f x)⁻¹ :=
  div_eq_mul_inv (f (g * x)) (f x)

/-- On a commutative additive magma, `addDiffOp g f x = f (x + g) - f x`. -/
theorem addDiffOp_eq_add_right {G H : Type*} [AddCommMagma G] [Sub H]
    (g : G) (f : G → H) (x : G) :
    addDiffOp g f x = f (x + g) - f x := by
  rw [addDiffOp_apply, add_comm]

/-- The iterated multiplicative difference operator `Δ_{g_n} ⋯ Δ_{g_1} f` indexed by a list
`[g_n, ..., g_1]` of elements of `G`. -/
@[to_additive iterAddDiffOp
/-- The iterated additive difference operator `Δ_{g_n} ⋯ Δ_{g_1} f` indexed by a list
`[g_n, ..., g_1]` of elements of `G`. -/]
def iterDiffOp {G H : Type*} [Mul G] [Div H] : List G → (G → H) → (G → H)
  | [], f => f
  | g :: gs, f => diffOp g (iterDiffOp gs f)

@[to_additive (attr := simp) iterAddDiffOp_nil]
theorem iterDiffOp_nil {G H : Type*} [Mul G] [Div H] (f : G → H) :
    iterDiffOp ([] : List G) f = f := by
  rfl

@[to_additive (attr := simp) iterAddDiffOp_cons]
theorem iterDiffOp_cons {G H : Type*} [Mul G] [Div H] (g : G) (gs : List G) (f : G → H) :
    iterDiffOp (g :: gs) f = diffOp g (iterDiffOp gs f) := by
  rfl

/-- Applying `iterDiffOp` to a singleton list `[g]` is `diffOp g`. -/
@[to_additive iterAddDiffOp_singleton
/-- Applying `iterAddDiffOp` to a singleton list `[g]` is `addDiffOp g`. -/]
theorem iterDiffOp_singleton {G H : Type*} [Mul G] [Div H] (g : G) (f : G → H) :
    iterDiffOp [g] f = diffOp g f := by
  rfl

/-- Iterating difference operators along `gs₁ ++ gs₂` composes `iterDiffOp gs₁` after
`iterDiffOp gs₂`. -/
@[to_additive iterAddDiffOp_append /-- Iterating additive difference operators along `gs₁ ++ gs₂`
composes `iterAddDiffOp gs₁` after `iterAddDiffOp gs₂`. -/]
theorem iterDiffOp_append {G H : Type*} [Mul G] [Div H] (gs₁ gs₂ : List G) (f : G → H) :
    iterDiffOp (gs₁ ++ gs₂) f = iterDiffOp gs₁ (iterDiffOp gs₂ f) := by
  induction gs₁ with
  | nil => rfl
  | cons g gs ih => simp only [List.cons_append, iterDiffOp_cons, ih]

/-- Appending an element `g` at the end of a list applies `diffOp g` first. -/
@[to_additive iterAddDiffOp_concat
/-- Appending an element `g` at the end of a list applies `addDiffOp g` first. -/]
theorem iterDiffOp_concat {G H : Type*} [Mul G] [Div H] (gs : List G) (g : G) (f : G → H) :
    iterDiffOp (gs ++ [g]) f = iterDiffOp gs (diffOp g f) := by
  rw [iterDiffOp_append, iterDiffOp_singleton]

end DiffOp

section LeibmanPolynomial

/-- A map `P : G → H` is a *Leibman polynomial of degree at most `d`* if applying any `d + 1`
difference operators annihilates `P`, i.e., `iterDiffOp (List.ofFn g) P x = 1` for all
`g : Fin (d + 1) → G` and `x : G`. -/
@[to_additive IsAddLeibmanPolynomial
/-- A map `P : G → H` is an *additive Leibman polynomial of degree at most `d`* if applying any
`d + 1` additive difference operators annihilates `P`, i.e.,
`iterAddDiffOp (List.ofFn g) P x = 0` for all `g : Fin (d + 1) → G` and `x : G`. -/]
def IsLeibmanPolynomial {G H : Type*} [Mul G] [Group H] (d : ℕ) (P : G → H) : Prop :=
  ∀ (g : Fin (d + 1) → G) (x : G), iterDiffOp (List.ofFn g) P x = 1

/-- Unfolding lemma for `Function.IsLeibmanPolynomial`. -/
@[to_additive isAddLeibmanPolynomial_def
/-- Unfolding lemma for `Function.IsAddLeibmanPolynomial`. -/]
theorem isLeibmanPolynomial_def {G H : Type*} [Mul G] [Group H] (d : ℕ) (P : G → H) :
    IsLeibmanPolynomial d P =
      ∀ (g : Fin (d + 1) → G) (x : G), iterDiffOp (List.ofFn g) P x = 1 := by
  rfl

/-- `P` is a Leibman polynomial of degree at most `d` if and only if `iterDiffOp gs P x = 1` for
every list `gs` of length `d + 1` and every `x : G`. -/
@[to_additive isAddLeibmanPolynomial_iff_list
/-- `P` is an additive Leibman polynomial of degree at most `d` if and only if
`iterAddDiffOp gs P x = 0` for every list `gs` of length `d + 1` and every `x : G`. -/]
theorem isLeibmanPolynomial_iff_list {G H : Type*} [Mul G] [Group H] {d : ℕ} {P : G → H} :
    IsLeibmanPolynomial d P ↔
      ∀ (gs : List G), gs.length = d + 1 → ∀ x : G, iterDiffOp gs P x = 1 := by
  constructor
  · intro hP gs hlen x
    let g : Fin (d + 1) → G := fun i ↦ gs[i.1]'(by omega)
    have hof : List.ofFn g = gs := by
      refine List.ext_getElem (by simp [hlen]) fun i hi₁ hi₂ ↦ ?_
      rw [List.getElem_ofFn]
    rw [← hof]
    exact hP g x
  · intro hP g x
    exact hP (List.ofFn g) (List.length_ofFn) x

/-- A map from a monoid to a group is a Leibman polynomial of degree at most `0` if and only if it
is constant. -/
@[to_additive isAddLeibmanPolynomial_zero_iff
/-- A map from an additive monoid to an additive group is an additive Leibman polynomial of degree
at most `0` if and only if it is constant. -/]
theorem isLeibmanPolynomial_zero_iff {G H : Type*} [Monoid G] [Group H] {P : G → H} :
    IsLeibmanPolynomial 0 P ↔ ∃ c : H, ∀ x : G, P x = c := by
  constructor
  · intro hP
    refine ⟨P 1, fun x ↦ ?_⟩
    have h := hP (fun _ ↦ x) 1
    simp only [List.ofFn_succ, List.ofFn_zero, iterDiffOp_cons, iterDiffOp_nil, diffOp_apply,
      mul_one, div_eq_one] at h
    exact h
  · rintro ⟨c, hc⟩ g x
    simp only [List.ofFn_succ, List.ofFn_zero, iterDiffOp_cons, iterDiffOp_nil, diffOp_apply,
      hc, div_self']

/-- Inductive characterization of Leibman polynomials: `P` has degree at most `d + 1` if and only
if `diffOp g P` has degree at most `d` for every `g : G`. -/
@[to_additive isAddLeibmanPolynomial_succ_iff
/-- Inductive characterization of additive Leibman polynomials: `P` has degree at most `d + 1` if
and only if `addDiffOp g P` has degree at most `d` for every `g : G`. -/]
theorem isLeibmanPolynomial_succ_iff {G H : Type*} [Mul G] [Group H] {d : ℕ} {P : G → H} :
    IsLeibmanPolynomial (d + 1) P ↔ ∀ g : G, IsLeibmanPolynomial d (diffOp g P) := by
  rw [isLeibmanPolynomial_iff_list]
  simp_rw [isLeibmanPolynomial_iff_list]
  constructor
  · intro hP g gs hlen x
    rw [← iterDiffOp_concat]
    exact hP (gs ++ [g]) (by simp [hlen]) x
  · intro hP gs hlen x
    have hne : gs ≠ [] := by
      intro hnil
      simp [hnil] at hlen
    have hdrop : gs.dropLast ++ [gs.getLast hne] = gs := List.dropLast_append_getLast hne
    rw [← hdrop, iterDiffOp_concat]
    refine hP (gs.getLast hne) gs.dropLast ?_ x
    have hlen' : gs.dropLast.length = gs.length - 1 := List.length_dropLast
    omega

/-- A map from a monoid to a group is a Leibman polynomial of degree at most `1` if and only if it
is an affine homomorphism `x ↦ h * φ x` for some `h : H` and `φ : G →* H`. -/
@[to_additive isAddLeibmanPolynomial_one_iff
/-- A map from an additive monoid to an additive group is an additive Leibman polynomial of degree
at most `1` if and only if it is an affine homomorphism `x ↦ h + φ x` for some `h : H` and
`φ : G →+ H`. -/]
theorem isLeibmanPolynomial_one_iff {G H : Type*} [Monoid G] [Group H] {P : G → H} :
    IsLeibmanPolynomial 1 P ↔ ∃ (h : H) (φ : G →* H), ∀ x : G, P x = h * φ x := by
  rw [isLeibmanPolynomial_succ_iff]
  simp_rw [isLeibmanPolynomial_zero_iff]
  constructor
  · intro hP
    have hmul : ∀ g x : G, P (g * x) * (P x)⁻¹ = P g * (P 1)⁻¹ := by
      intro g x
      obtain ⟨c, hc⟩ := hP g
      have h1 := hc 1
      have hx := hc x
      simp only [diffOp_apply, mul_one, div_eq_mul_inv] at h1 hx
      rw [hx, h1]
    let φ : G →* H :=
      { toFun := fun x ↦ (P 1)⁻¹ * P x
        map_one' := inv_mul_cancel (P 1)
        map_mul' := fun g x ↦ by
          have h := hmul g x
          have hgx : P (g * x) = P g * (P 1)⁻¹ * P x := eq_mul_of_mul_inv_eq h
          rw [hgx]
          group }
    refine ⟨P 1, φ, fun x ↦ ?_⟩
    change P x = P 1 * ((P 1)⁻¹ * P x)
    group
  · rintro ⟨h, φ, hP⟩ g
    refine ⟨h * φ g * h⁻¹, fun x ↦ ?_⟩
    simp only [diffOp_apply, hP, map_mul, div_eq_mul_inv]
    group

/-- Degree monotonicity of Leibman polynomials: every Leibman polynomial of degree at most `d₁`
is also a Leibman polynomial of degree at most `d₂` whenever `d₁ ≤ d₂`. -/
@[to_additive
/-- Degree monotonicity of additive Leibman polynomials: every additive Leibman polynomial of
degree at most `d₁` is also an additive Leibman polynomial of degree at most `d₂` whenever
`d₁ ≤ d₂`. -/]
theorem IsLeibmanPolynomial.mono {G H : Type*} [Mul G] [Group H] {d₁ d₂ : ℕ} {P : G → H}
    (hd : d₁ ≤ d₂) (hP : IsLeibmanPolynomial d₁ P) : IsLeibmanPolynomial d₂ P := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hd
  clear hd
  induction k with
  | zero => simpa using hP
  | succ k ih =>
    rw [← Nat.add_assoc, isLeibmanPolynomial_iff_list]
    intro gs hlen x
    cases gs with
    | nil => simp at hlen
    | cons g gs =>
      simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
      rw [iterDiffOp_cons, diffOp_apply]
      have hconst : ∀ y : G, iterDiffOp gs P y = 1 :=
        isLeibmanPolynomial_iff_list.mp ih gs hlen
      rw [hconst (g * x), hconst x, div_self']

/-- A function `φ : G → H` between additive groups satisfies Cauchy's functional equation
`φ (x + y) = φ x + φ y` for all `x, y` if and only if `φ` is an additive Leibman polynomial of
degree at most `1` with `φ 0 = 0`. -/
theorem isAddLeibmanPolynomial_one_and_zero_iff {G H : Type*} [AddGroup G] [AddGroup H]
    {φ : G → H} :
    (IsAddLeibmanPolynomial 1 φ ∧ φ 0 = 0) ↔ ∀ x y : G, φ (x + y) = φ x + φ y := by
  rw [isAddLeibmanPolynomial_one_iff]
  constructor
  · rintro ⟨⟨h, ψ, hψ⟩, h0⟩ x y
    have hh : h = 0 := by
      have hψ0 := hψ 0
      rw [h0, map_zero, add_zero] at hψ0
      exact hψ0.symm
    subst hh
    simp only [hψ, zero_add, map_add]
  · intro hadd
    let ψ : G →+ H := AddMonoidHom.mk' φ hadd
    refine ⟨⟨0, ψ, fun x ↦ by simp [ψ]⟩, ?_⟩
    simpa [ψ] using map_zero ψ

end LeibmanPolynomial

end Function

section Regularity

/-- The difference operator preserves continuity when left multiplication on `G` and division on
`H` are continuous. -/
@[to_additive Continuous.addDiffOp
/-- The additive difference operator preserves continuity when left addition on `G` and subtraction
on `H` are continuous. -/]
theorem Continuous.diffOp {G H : Type*} [Mul G] [Div H]
    [TopologicalSpace G] [TopologicalSpace H] [ContinuousMul G] [ContinuousDiv H]
    {f : G → H} (hf : Continuous f) (g : G) :
    Continuous (Function.diffOp g f) := by
  change Continuous fun x ↦ f (g * x) / f x
  exact (hf.comp (continuous_const.mul continuous_id)).div' hf

/-- The difference operator preserves measurability when left multiplication on `G` and binary
division on `H` are measurable. -/
@[to_additive Measurable.addDiffOp
/-- The additive difference operator preserves measurability when left addition on `G` and binary
subtraction on `H` are measurable. -/]
theorem Measurable.diffOp {G H : Type*} [Mul G] [Div H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableDiv₂ H]
    {f : G → H} (hf : Measurable f) (g : G) :
    Measurable (Function.diffOp g f) := by
  change Measurable fun x ↦ f (g * x) / f x
  exact (hf.comp (measurable_const_mul g)).div hf

/-- The difference operator preserves null-measurability with respect to a left-invariant measure
`μ` on `G` when left multiplication on `G` and binary division on `H` are measurable. -/
@[to_additive MeasureTheory.NullMeasurable.addDiffOp
/-- The additive difference operator preserves null-measurability with respect to a left-invariant
measure `μ` on `G` when left addition on `G` and binary subtraction on `H` are measurable. -/]
theorem MeasureTheory.NullMeasurable.diffOp {G H : Type*} [Mul G] [Div H]
    [MeasurableSpace G] [MeasurableSpace H] [MeasurableMul G] [MeasurableDiv₂ H]
    {μ : MeasureTheory.Measure G} [μ.IsMulLeftInvariant]
    {f : G → H} (hf : MeasureTheory.NullMeasurable f μ) (g : G) :
    MeasureTheory.NullMeasurable (Function.diffOp g f) μ := by
  have hf_shift : MeasureTheory.NullMeasurable (fun x ↦ f (g * x)) μ :=
    hf.comp_quasiMeasurePreserving
      (MeasureTheory.measurePreserving_mul_left μ g).quasiMeasurePreserving
  have hdiv : @Measurable (MeasureTheory.NullMeasurableSpace G μ) H _ _
      (fun x : G ↦ f (g * x) / f x) :=
    hf_shift.measurable'.div hf.measurable'
  exact hdiv

end Regularity

namespace MulAction

section Cocycle

/-- A map `c : G × X → H` is a *cocycle* for a monoid action `G ↷ X` if it satisfies the cocycle
equation `c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x)` for all `g₁, g₂ : G` and `x : X`. -/
def IsCocycle {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H] (c : G × X → H) : Prop :=
  ∀ g₁ g₂ x, c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x)

/-- Unfolding lemma for `MulAction.IsCocycle`. -/
theorem isCocycle_def {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H] (c : G × X → H) :
    IsCocycle c = ∀ g₁ g₂ x, c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x) := by
  rfl

theorem isCocycle_iff {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H] {c : G × X → H} :
    IsCocycle c ↔ ∀ g₁ g₂ x, c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x) := by
  rfl

/-- Applying the cocycle equation at `(g₁, g₂, x)`. -/
theorem IsCocycle.map_mul {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H] {c : G × X → H}
    (hc : IsCocycle c) (g₁ g₂ : G) (x : X) :
    c (g₁ * g₂, x) = c (g₁, g₂ • x) * c (g₂, x) :=
  hc g₁ g₂ x

/-- A cocycle valued in a group sends `(1, x)` to `1` for every `x : X`. -/
theorem IsCocycle.map_one {G X H : Type*} [Monoid G] [MulAction G X] [Group H] {c : G × X → H}
    (hc : IsCocycle c) (x : X) :
    c (1, x) = 1 := by
  have h := hc.map_mul 1 1 x
  rw [mul_one, one_smul] at h
  exact mul_right_cancel (h.symm.trans (one_mul _).symm)

/-- For a group action, a group-valued cocycle satisfies `c (g⁻¹, x) = (c (g, g⁻¹ • x))⁻¹`. -/
theorem IsCocycle.map_inv {G X H : Type*} [Group G] [MulAction G X] [Group H] {c : G × X → H}
    (hc : IsCocycle c) (g : G) (x : X) :
    c (g⁻¹, x) = (c (g, g⁻¹ • x))⁻¹ := by
  have h := hc.map_mul g g⁻¹ x
  rw [mul_inv_cancel, hc.map_one] at h
  exact eq_inv_of_mul_eq_one_right h.symm

/-- For a group action, a group-valued cocycle satisfies
`c (g₁ * g₂⁻¹, x) = c (g₁, g₂⁻¹ • x) * (c (g₂, g₂⁻¹ • x))⁻¹`. -/
theorem IsCocycle.map_mul_inv {G X H : Type*} [Group G] [MulAction G X] [Group H] {c : G × X → H}
    (hc : IsCocycle c) (g₁ g₂ : G) (x : X) :
    c (g₁ * g₂⁻¹, x) = c (g₁, g₂⁻¹ • x) * (c (g₂, g₂⁻¹ • x))⁻¹ := by
  rw [hc.map_mul, hc.map_inv]

/-- Any monoid homomorphism `φ : G →* H` induces a cocycle `(g, x) ↦ φ g` independent of `x`. -/
theorem IsCocycle.of_monoidHom {G X H : Type*} [Monoid G] [MulAction G X] [Monoid H]
    (φ : G →* H) :
    IsCocycle (fun p : G × X ↦ φ p.1) := fun g₁ g₂ _ ↦ _root_.map_mul φ g₁ g₂

/-- On a singleton space `X`, a map `c : G × X → H` is a cocycle if and only if it is given by
a monoid homomorphism `φ : G →* H` via `c (g, x) = φ g` (when `H` is a group, so `c (1, x) = 1`
holds automatically). -/
theorem isCocycle_unique_iff {G X H : Type*} [Monoid G] [Unique X] [MulAction G X] [Group H]
    {c : G × X → H} :
    IsCocycle c ↔ ∃ φ : G →* H, ∀ g x, c (g, x) = φ g := by
  constructor
  · intro hc
    let φ : G →* H :=
      { toFun := fun g ↦ c (g, default)
        map_one' := hc.map_one default
        map_mul' := fun g₁ g₂ ↦ by
          have h := hc.map_mul g₁ g₂ default
          rwa [Subsingleton.elim (g₂ • (default : X)) default] at h }
    refine ⟨φ, fun g x ↦ ?_⟩
    rw [Subsingleton.elim x default]
    rfl
  · rintro ⟨φ, hφ⟩ g₁ g₂ x
    simp only [hφ, _root_.map_mul]

/-- The *coboundary* of a function `f : X → H` for an action `G ↷ X` is the map
`(g, x) ↦ f (g • x) * (f x)⁻¹`. -/
def coboundary {G X H : Type*} [SMul G X] [Group H] (f : X → H) (p : G × X) : H :=
  f (p.1 • p.2) * (f p.2)⁻¹

/-- Unfolding lemma for `MulAction.coboundary`. -/
theorem coboundary_def {G X H : Type*} [SMul G X] [Group H] (f : X → H) :
    coboundary (G := G) f = fun p ↦ f (p.1 • p.2) * (f p.2)⁻¹ := by
  rfl

@[simp]
theorem coboundary_apply {G X H : Type*} [SMul G X] [Group H] (f : X → H) (g : G) (x : X) :
    coboundary f (g, x) = f (g • x) * (f x)⁻¹ := by
  rfl

/-- Every coboundary `MulAction.coboundary f` is a cocycle. -/
theorem isCocycle_coboundary {G X H : Type*} [Monoid G] [MulAction G X] [Group H] (f : X → H) :
    IsCocycle (coboundary (G := G) f) := by
  intro g₁ g₂ x
  simp only [coboundary_apply, mul_smul]
  group

/-- For the left multiplication action of `G` on itself, the coboundary of `f : G → H` evaluated
at `(g, x)` coincides with the difference operator `Function.diffOp g f x`. -/
theorem coboundary_self_eq_diffOp {G H : Type*} [Monoid G] [Group H] (f : G → H) (g x : G) :
    coboundary f (g, x) = Function.diffOp g f x := by
  rw [coboundary_apply, smul_eq_mul, Function.diffOp_eq_mul_inv]

end Cocycle

end MulAction

end Papers.arxiv_2306_15979
