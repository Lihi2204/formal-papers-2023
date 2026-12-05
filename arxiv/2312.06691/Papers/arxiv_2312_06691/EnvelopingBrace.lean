module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arpan Kanrar, Wolfgang Rump, "Involutive
   Yang-Baxter groups never act as Frobenius groups", arXiv:2312.06691,
   https://arxiv.org/abs/2312.06691. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.LeftBrace.Ideal
public import Papers.arxiv_2312_06691.RightBraceBridge

import Mathlib.Tactic.Abel

/-!
# Enveloping Brace $A_X$ and Structural Brace $A(X) = A_X / \mathrm{Soc}(A_X)$

This module formalizes in Lean with standard Lean axioms the construction of the enveloping
brace $A_X$ on the free abelian group $\mathbb{Z}^{(X)}$ of a non-degenerate cycle set $X$
(`[YBE]` Proposition 6), the canonical embedding $X \hookrightarrow A_X$ and its universal
properties, the structural brace $A(X) := A_X / \mathrm{Soc}(A_X)$, the canonical group
isomorphism $A(X)^\circ \cong G(X)$ between the adjoint group of $A(X)$ and the permutation
group of $X$, and the retraction cycle set morphism $\sigma : X \to A(X)$ (Eq. 11) from
Section 2 of Arpan Kanrar and Wolfgang Rump, *Involutive Yang-Baxter groups never act as
Frobenius groups* (`arXiv:2312.06691v1`, `main.tex` lines 250–320).

## Main declarations

- `Papers.«arxiv-2312.06691».EnvelopingBrace`, `Papers.«arxiv-2312.06691».EnvelopingBrace.ofX`,
  `Papers.«arxiv-2312.06691».EnvelopingBrace.ofX_injective`,
  `Papers.«arxiv-2312.06691».EnvelopingBrace.liftAddHom`,
  `Papers.«arxiv-2312.06691».EnvelopingBrace.extendAddHom_unique`: the free abelian group
  carrier $\mathbb{Z}^{(X)}$, canonical embedding of generators, and additive universal property.
- `Papers.«arxiv-2312.06691».negGenSigma`, `Papers.«arxiv-2312.06691».signedStep`,
  `Papers.«arxiv-2312.06691».signedAction`, `Papers.«arxiv-2312.06691».signedListSigma`,
  `Papers.«arxiv-2312.06691».envelopingSigma`, `Papers.«arxiv-2312.06691».envelopingSigma_add`,
  `Papers.«arxiv-2312.06691».envelopingLinearSigma`: extension of the cycle set permutations
  $\sigma_x \in \mathrm{Sym}(X)$ from $\mathbb{N}^{(X)}$ to $\mathbb{Z}^{(X)}$.
- `Papers.«arxiv-2312.06691».instLeftBraceEnvelopingBrace`,
  `Papers.«arxiv-2312.06691».sigma_envelopingBrace_apply`, `Papers.«arxiv-2312.06691».ofXHom`,
  `Papers.«arxiv-2312.06691».liftBraceHom`, `Papers.«arxiv-2312.06691».liftBraceHom_unique`:
  canonical `LeftBrace` structure on $A_X$, cycle set embedding $X \hookrightarrow A_X$, and
  universal brace extension property.
- `Papers.«arxiv-2312.06691».StructuralBrace`, `Papers.«arxiv-2312.06691».structuralQuotientHom`,
  `Papers.«arxiv-2312.06691».envelopingActionHom`,
  `Papers.«arxiv-2312.06691».envelopingSigma_eq_one_iff_mem_socle`,
  `Papers.«arxiv-2312.06691».structuralAdjointEquivPermGroup`,
  `Papers.«arxiv-2312.06691».retractionMap`, `Papers.«arxiv-2312.06691».retractionMap_eq_iff`,
  `Papers.«arxiv-2312.06691».addSubgroup_closure_range_retractionMap`: structural brace
  $A(X) = A_X / \mathrm{Soc}(A_X)$, isomorphism $A(X)^\circ \cong G(X)$, and Eq. (11).

## Source correspondence

- Section 2 (`main.tex` lines 250–256, `[YBE]` Proposition 6): `EnvelopingBrace`, `negGenSigma`,
  `signedStep`, `signedAction`, `signedListSigma`, `envelopingSigma`, `envelopingSigma_add`,
  `envelopingLinearSigma`, `instLeftBraceEnvelopingBrace`, `sigma_envelopingBrace_apply`, `ofX`,
  `ofX_injective`, `ofXHom`, `liftAddHom`, `extendAddHom_unique`, `liftBraceHom`,
  `liftBraceHom_unique`.
- Section 2 (`main.tex` lines 305–320, Eq. 11): `StructuralBrace`, `structuralQuotientHom`,
  `envelopingActionHom`, `envelopingSigma_eq_one_iff_mem_socle`,
  `structuralAdjointEquivPermGroup`, `retractionMap`, `retractionMap_eq_iff`,
  `addSubgroup_closure_range_retractionMap`.
-/

@[expose] public section

namespace Papers.arxiv_2312_06691

/-! ### 1. Enveloping Brace Carrier $\mathbb{Z}^{(X)}$ and Additive Universal Property -/

section EnvelopingCarrier

/-- The enveloping brace carrier $A_X = \mathbb{Z}^{(X)}$ (finitely supported functions
$X \to_0 \mathbb{Z}$) of a cycle set $X$. -/
def EnvelopingBrace (X : Type*) : Type _ := X →₀ ℤ

/-- Definitional equality for `EnvelopingBrace`. -/
lemma envelopingBrace_def (X : Type*) : EnvelopingBrace X = (X →₀ ℤ) := rfl

namespace EnvelopingBrace

/-- Reinterpret a finitely supported function $X \to_0 \mathbb{Z}$ as an element of
`EnvelopingBrace X`. -/
def ofFinsupp {X : Type*} (a : X →₀ ℤ) : EnvelopingBrace X := a

/-- Reinterpret an element of `EnvelopingBrace X` as a finitely supported function
$X \to_0 \mathbb{Z}$. -/
def toFinsupp {X : Type*} (a : EnvelopingBrace X) : X →₀ ℤ := a

@[simp, grind =] lemma toFinsupp_ofFinsupp {X : Type*} (a : X →₀ ℤ) :
    toFinsupp (ofFinsupp a) = a := rfl

@[simp, grind =] lemma ofFinsupp_toFinsupp {X : Type*} (a : EnvelopingBrace X) :
    ofFinsupp (toFinsupp a) = a := rfl

noncomputable instance instAddCommGroup (X : Type*) : AddCommGroup (EnvelopingBrace X) :=
  inferInstanceAs (AddCommGroup (X →₀ ℤ))

/-- Extensionality for `EnvelopingBrace X`. -/
@[ext] lemma ext {X : Type*} {a b : EnvelopingBrace X}
    (h : ∀ x : X, a.toFinsupp x = b.toFinsupp x) : a = b :=
  Finsupp.ext h

/-- Canonical additive isomorphism `EnvelopingBrace X ≃+ (X →₀ ℤ)`. -/
def toFinsuppAddEquiv (X : Type*) : EnvelopingBrace X ≃+ (X →₀ ℤ) where
  toFun := toFinsupp
  invFun := ofFinsupp
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl

@[simp, grind =] lemma toFinsupp_zero {X : Type*} :
    (0 : EnvelopingBrace X).toFinsupp = 0 := rfl

@[simp, grind =] lemma toFinsupp_add {X : Type*} (a b : EnvelopingBrace X) :
    (a + b).toFinsupp = a.toFinsupp + b.toFinsupp := rfl

@[simp, grind =] lemma toFinsupp_neg {X : Type*} (a : EnvelopingBrace X) :
    (-a).toFinsupp = -a.toFinsupp := rfl

@[simp, grind =] lemma toFinsupp_sub {X : Type*} (a b : EnvelopingBrace X) :
    (a - b).toFinsupp = a.toFinsupp - b.toFinsupp := rfl

@[simp, grind =] lemma toFinsupp_zsmul {X : Type*} (n : ℤ) (a : EnvelopingBrace X) :
    (n • a).toFinsupp = n • a.toFinsupp := rfl

/-- Canonical embedding $X \to A_X$ sending $x \in X$ to the basis generator $1 \cdot x$. -/
noncomputable def ofX {X : Type*} (x : X) : EnvelopingBrace X :=
  ofFinsupp (Finsupp.single x 1)

/-- Definitional equality for `EnvelopingBrace.ofX`. -/
lemma ofX_def {X : Type*} (x : X) : ofX x = ofFinsupp (Finsupp.single x 1) := rfl

@[simp, grind =] lemma toFinsupp_ofX {X : Type*} (x : X) :
    (ofX x).toFinsupp = Finsupp.single x 1 := rfl

/-- Integer multiples $n \cdot \mathrm{ofX}(x)$ coincide with `ofFinsupp (Finsupp.single x n)`. -/
lemma zsmul_ofX {X : Type*} (n : ℤ) (x : X) :
    n • ofX x = ofFinsupp (Finsupp.single x n) := by
  ext y
  rw [toFinsupp_zsmul, toFinsupp_ofX, toFinsupp_ofFinsupp, Finsupp.smul_single, smul_eq_mul,
    mul_one]

/-- The canonical generator map `ofX : X → EnvelopingBrace X` is injective. -/
theorem ofX_injective {X : Type*} : Function.Injective (ofX (X := X)) := by
  classical
  intro x y h
  have hx : (Finsupp.single x (1 : ℤ)) x = (Finsupp.single y (1 : ℤ)) x :=
    congr_arg (fun a : EnvelopingBrace X ↦ a.toFinsupp x) h
  rw [Finsupp.single_eq_same, Finsupp.single_apply] at hx
  split_ifs at hx with hyx
  · exact hyx.symm
  · exact absurd hx one_ne_zero

/-- Universal additive extension `EnvelopingBrace X →+ M` of a map $f : X \to M$ into an
additive commutative group $M$. -/
noncomputable def liftAddHom {X M : Type*} [AddCommGroup M] (f : X → M) :
    EnvelopingBrace X →+ M :=
  ((Finsupp.lift M ℤ X f).toAddMonoidHom).comp (toFinsuppAddEquiv X).toAddMonoidHom

/-- Evaluation of `liftAddHom f` on a generator `ofX x`. -/
@[simp, grind =] theorem liftAddHom_ofX {X M : Type*} [AddCommGroup M] (f : X → M) (x : X) :
    liftAddHom f (ofX x) = f x := by
  change (Finsupp.lift M ℤ X f) (Finsupp.single x 1) = f x
  rw [Finsupp.lift_apply, Finsupp.sum_single_index (zero_zsmul (f x)), one_zsmul]

/-- Uniqueness of additive homomorphisms out of `EnvelopingBrace X` determined on generators
`ofX x`. -/
theorem extendAddHom_unique {X M : Type*} [AddCommGroup M] {g₁ g₂ : EnvelopingBrace X →+ M}
    (h : ∀ x : X, g₁ (ofX x) = g₂ (ofX x)) : g₁ = g₂ := by
  ext a
  have ha : a = ofFinsupp a.toFinsupp := rfl
  rw [ha]
  refine a.toFinsupp.induction ?_ ?_
  · exact (map_zero g₁).trans (map_zero g₂).symm
  · intro x n c _ _ ih
    have hsplit : ofFinsupp (Finsupp.single x n + c) = n • ofX x + ofFinsupp c := by
      rw [zsmul_ofX]
      rfl
    rw [hsplit, map_add, map_add, map_zsmul, map_zsmul, h x, ih]

end EnvelopingBrace

end EnvelopingCarrier

/-! ### 2. Extension of $\sigma_x$ to $\mathbb{Z}^{(X)}$ (`[YBE]` Proposition 6) -/

section SignedExtension

/-- For a non-degenerate cycle set $X$, the negative generator permutation
$\sigma_{-x} := \sigma_{T^{-1}(x)}^{-1} \in \mathrm{Sym}(X)$, where $T(y) = \sigma_y(y)$. -/
noncomputable def negGenSigma {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) : Equiv.Perm X :=
  (YangBaxter.CycleSet.sigma ((YangBaxter.CycleSet.sqEquiv X).symm x))⁻¹

/-- Definitional equality for `negGenSigma`. -/
lemma negGenSigma_def {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    negGenSigma x = (YangBaxter.CycleSet.sigma ((YangBaxter.CycleSet.sqEquiv X).symm x))⁻¹ := rfl

private lemma negGenSigma_self {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    negGenSigma x x = (YangBaxter.CycleSet.sqEquiv X).symm x := by
  let u := (YangBaxter.CycleSet.sqEquiv X).symm x
  have hu : YangBaxter.CycleSet.sigma u u = x := YangBaxter.CycleSet.sigma_sqEquiv_symm x
  change (YangBaxter.CycleSet.sigma u).symm x = u
  rw [← hu, Equiv.symm_apply_apply]

private lemma negGenSigma_sigma_self {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    negGenSigma (YangBaxter.CycleSet.sigma x x) = (YangBaxter.CycleSet.sigma x)⁻¹ := by
  rw [negGenSigma_def, YangBaxter.CycleSet.sqEquiv_symm_sigma_self]

/-- Permutation associated to a signed generator $s \in X \oplus X$: $\sigma_x$ for `Sum.inl x`
and $\sigma_{-x}$ for `Sum.inr x`. -/
noncomputable def signedStep {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : X ⊕ X → Equiv.Perm X
  | Sum.inl x => YangBaxter.CycleSet.sigma x
  | Sum.inr x => negGenSigma x

/-- Left action of a signed generator $s \in X \oplus X$ on $X \oplus X$ via `signedStep s`. -/
noncomputable def signedAction {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s : X ⊕ X) : X ⊕ X → X ⊕ X :=
  Sum.map (signedStep s) (signedStep s)

private lemma signedStep_pos_neg {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x y : X) :
    negGenSigma (YangBaxter.CycleSet.sigma x y) * YangBaxter.CycleSet.sigma x =
      YangBaxter.CycleSet.sigma (negGenSigma y x) * negGenSigma y := by
  let v := (YangBaxter.CycleSet.sqEquiv X).symm y
  have hv : YangBaxter.CycleSet.sigma v v = y := YangBaxter.CycleSet.sigma_sqEquiv_symm y
  let w := (YangBaxter.CycleSet.sigma v).symm x
  have hw : YangBaxter.CycleSet.sigma v w = x := (YangBaxter.CycleSet.sigma v).apply_symm_apply x
  have hsq : YangBaxter.CycleSet.sqMap X (YangBaxter.CycleSet.sigma w v) =
      YangBaxter.CycleSet.sigma x y := by
    rw [YangBaxter.CycleSet.sqMap_sigma w v, hw, YangBaxter.CycleSet.sqMap_apply, hv]
  have hsq_symm : (YangBaxter.CycleSet.sqEquiv X).symm (YangBaxter.CycleSet.sigma x y) =
      YangBaxter.CycleSet.sigma w v :=
    (YangBaxter.CycleSet.sqEquiv X).injective
      ((Equiv.apply_symm_apply _ _).trans hsq.symm)
  have hneg_xy : negGenSigma (YangBaxter.CycleSet.sigma x y) =
      (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v))⁻¹ := by
    rw [negGenSigma_def, hsq_symm]
  have hneg_yx : negGenSigma y x = w := rfl
  rw [hneg_xy, hneg_yx, negGenSigma_def]
  change (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v))⁻¹ *
    YangBaxter.CycleSet.sigma x = YangBaxter.CycleSet.sigma w * (YangBaxter.CycleSet.sigma v)⁻¹
  rw [← hw]
  have hcyc := YangBaxter.CycleSet.sigma_mul_sigma v w
  calc
    (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v))⁻¹ *
        YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma v w) =
      (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v))⁻¹ *
        (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma v w) *
          YangBaxter.CycleSet.sigma v) * (YangBaxter.CycleSet.sigma v)⁻¹ := by
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    _ = (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v))⁻¹ *
        (YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w v) *
          YangBaxter.CycleSet.sigma w) * (YangBaxter.CycleSet.sigma v)⁻¹ := by
      rw [hcyc]
    _ = YangBaxter.CycleSet.sigma w * (YangBaxter.CycleSet.sigma v)⁻¹ := by
      simp only [← mul_assoc, inv_mul_cancel, one_mul]

private lemma signedStep_neg_neg {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x y : X) :
    negGenSigma (negGenSigma x y) * negGenSigma x =
      negGenSigma (negGenSigma y x) * negGenSigma y := by
  let u := (YangBaxter.CycleSet.sqEquiv X).symm x
  have hu : YangBaxter.CycleSet.sigma u u = x := YangBaxter.CycleSet.sigma_sqEquiv_symm x
  let v := (YangBaxter.CycleSet.sqEquiv X).symm y
  have hv : YangBaxter.CycleSet.sigma v v = y := YangBaxter.CycleSet.sigma_sqEquiv_symm y
  let a := (YangBaxter.CycleSet.sigma u).symm y
  have ha : YangBaxter.CycleSet.sigma u a = y := (YangBaxter.CycleSet.sigma u).apply_symm_apply y
  let b := (YangBaxter.CycleSet.sigma v).symm x
  have hb : YangBaxter.CycleSet.sigma v b = x := (YangBaxter.CycleSet.sigma v).apply_symm_apply x
  let a' := (YangBaxter.CycleSet.sqEquiv X).symm a
  have ha' : YangBaxter.CycleSet.sigma a' a' = a := YangBaxter.CycleSet.sigma_sqEquiv_symm a
  let b' := (YangBaxter.CycleSet.sqEquiv X).symm b
  have hb' : YangBaxter.CycleSet.sigma b' b' = b := YangBaxter.CycleSet.sigma_sqEquiv_symm b
  let w := (YangBaxter.CycleSet.sigma a').symm u
  have hw : YangBaxter.CycleSet.sigma a' w = u := (YangBaxter.CycleSet.sigma a').apply_symm_apply u
  have hinv := YangBaxter.CycleSet.inv_mul_inv a' w
  rw [hw] at hinv
  have hcomm : YangBaxter.CycleSet.sigma u * YangBaxter.CycleSet.sigma a' =
      YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma w a') * YangBaxter.CycleSet.sigma w := by
    have hinv' := congr_arg Inv.inv hinv
    simpa only [mul_inv_rev, inv_inv] using hinv'
  have heval_a' : YangBaxter.CycleSet.sqMap X (YangBaxter.CycleSet.sigma w a') =
      YangBaxter.CycleSet.sqMap X v := by
    have h1 := congr_arg (fun g : Equiv.Perm X ↦ g a') hcomm
    simp only [Equiv.Perm.mul_apply, ha', ha, ← hv] at h1
    exact h1.symm
  have hwa' : YangBaxter.CycleSet.sigma w a' = v :=
    YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap.1 heval_a'
  rw [hwa'] at hcomm
  have heval_w : YangBaxter.CycleSet.sqMap X w = YangBaxter.CycleSet.sqMap X b' := by
    have h1 := congr_arg (fun g : Equiv.Perm X ↦ g w) hcomm
    simp only [Equiv.Perm.mul_apply, hw, hu, ← hb] at h1
    rw [YangBaxter.CycleSet.sqMap_apply, YangBaxter.CycleSet.sqMap_apply, hb']
    exact (YangBaxter.CycleSet.sigma v).injective h1.symm
  have hwb' : w = b' := YangBaxter.CycleSet.IsNondegenerate.bijective_sqMap.1 heval_w
  rw [hwb'] at hcomm
  have hfinal := congr_arg Inv.inv hcomm
  exact hfinal

private lemma signedStep_braid {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s t : X ⊕ X) :
    signedStep (signedAction s t) * signedStep s =
      signedStep (signedAction t s) * signedStep t := by
  cases s with
  | inl x =>
    cases t with
    | inl y => exact YangBaxter.CycleSet.sigma_mul_sigma x y
    | inr y => exact signedStep_pos_neg x y
  | inr x =>
    cases t with
    | inl y => exact (signedStep_pos_neg y x).symm
    | inr y => exact signedStep_neg_neg x y

private lemma signedAction_braid {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s t u : X ⊕ X) :
    signedAction (signedAction s t) (signedAction s u) =
      signedAction (signedAction t s) (signedAction t u) := by
  cases u with
  | inl z =>
    simp only [signedAction, Sum.map_inl]
    exact congr_arg Sum.inl
      (congr_arg (fun g : Equiv.Perm X ↦ g z) (signedStep_braid s t))
  | inr z =>
    simp only [signedAction, Sum.map_inr]
    exact congr_arg Sum.inr
      (congr_arg (fun g : Equiv.Perm X ↦ g z) (signedStep_braid s t))

/-- Length-indexed recursion helper computing the iterated signed permutation of a list in
`X ⊕ X`. -/
noncomputable def signedListSigmaAux {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : ℕ → List (X ⊕ X) → Equiv.Perm X
  | 0, _ => 1
  | _ + 1, [] => 1
  | n + 1, s :: l => signedListSigmaAux n (l.map (signedAction s)) * signedStep s

/-- Iterated signed permutation of a list $l \in \mathrm{List}\,(X \oplus X)$. -/
noncomputable def signedListSigma {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (l : List (X ⊕ X)) : Equiv.Perm X :=
  signedListSigmaAux l.length l

private lemma signedListSigma_nil {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : signedListSigma ([] : List (X ⊕ X)) = 1 := rfl

private lemma signedListSigma_cons {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s : X ⊕ X) (l : List (X ⊕ X)) :
    signedListSigma (s :: l) = signedListSigma (l.map (signedAction s)) * signedStep s := by
  simp only [signedListSigma, List.length_cons, signedListSigmaAux, List.length_map]

private lemma signedListSigma_swap {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s t : X ⊕ X) (l : List (X ⊕ X)) :
    signedListSigma (s :: t :: l) = signedListSigma (t :: s :: l) := by
  rw [signedListSigma_cons, signedListSigma_cons, List.map_cons, signedListSigma_cons,
    List.map_cons, signedListSigma_cons, List.map_map, List.map_map]
  have hmap : l.map (signedAction (signedAction s t) ∘ signedAction s) =
      l.map (signedAction (signedAction t s) ∘ signedAction t) :=
    List.map_congr_left fun u _ ↦ signedAction_braid s t u
  rw [hmap, mul_assoc, mul_assoc, signedStep_braid]

private lemma signedListSigma_perm_len {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    ∀ n : ℕ, ∀ l₁ l₂ : List (X ⊕ X), l₁.length = n → l₁.Perm l₂ →
      signedListSigma l₁ = signedListSigma l₂ := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro l₁ l₂ hlen h
    induction h with
    | nil => rfl
    | @cons s a b hab _ =>
      rw [signedListSigma_cons, signedListSigma_cons]
      have ha_len : (a.map (signedAction s)).length < n := by
        rw [List.length_map, ← hlen, List.length_cons]
        exact Nat.lt_succ_self _
      have hmap : signedListSigma (a.map (signedAction s)) =
          signedListSigma (b.map (signedAction s)) :=
        ih _ ha_len _ _ rfl (hab.map _)
      rw [hmap]
    | swap s t l => exact signedListSigma_swap t s l
    | @trans a b c hab hbc ih₁ ih₂ =>
      have hlen_b : b.length = n := hab.length_eq.symm.trans hlen
      exact (ih₁ hlen).trans (ih₂ hlen_b)

/-- Permutation invariance of `signedListSigma`. -/
lemma signedListSigma_perm {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] {l₁ l₂ : List (X ⊕ X)} (h : l₁.Perm l₂) :
    signedListSigma l₁ = signedListSigma l₂ :=
  signedListSigma_perm_len l₁.length l₁ l₂ rfl h

private lemma signedStep_cancel_inl_inr {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    signedStep (signedAction (Sum.inl x) (Sum.inr x)) * signedStep (Sum.inl x) = 1 := by
  change negGenSigma (YangBaxter.CycleSet.sigma x x) * YangBaxter.CycleSet.sigma x = 1
  rw [negGenSigma_sigma_self, inv_mul_cancel]

private lemma signedListSigma_inl_inr {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) (l : List (X ⊕ X)) :
    signedListSigma (Sum.inl x :: Sum.inr x :: l) = signedListSigma l := by
  rw [signedListSigma_cons, List.map_cons, signedListSigma_cons, List.map_map, mul_assoc,
    signedStep_cancel_inl_inr, mul_one]
  have hmap : l.map (signedAction (signedAction (Sum.inl x) (Sum.inr x)) ∘
      signedAction (Sum.inl x)) = l := by
    refine List.map_id'' (fun u ↦ ?_) l
    cases u with
    | inl y =>
      simp only [Function.comp_apply, signedAction, Sum.map_inl]
      exact congr_arg Sum.inl
        (congr_arg (fun g : Equiv.Perm X ↦ g y) (signedStep_cancel_inl_inr x))
    | inr y =>
      simp only [Function.comp_apply, signedAction, Sum.map_inr]
      exact congr_arg Sum.inr
        (congr_arg (fun g : Equiv.Perm X ↦ g y) (signedStep_cancel_inl_inr x))
  rw [hmap]

private lemma signedListSigma_append_len {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    ∀ n : ℕ, ∀ l₁ l₂ : List (X ⊕ X), l₁.length = n →
      signedListSigma (l₁ ++ l₂) =
        signedListSigma (l₂.map (Sum.map (signedListSigma l₁) (signedListSigma l₁))) *
          signedListSigma l₁ := by
  intro n l₁ l₂ hlen
  induction n generalizing l₁ l₂ with
  | zero =>
    obtain rfl := List.eq_nil_of_length_eq_zero hlen
    have hmap : l₂.map (Sum.map (signedListSigma ([] : List (X ⊕ X)))
        (signedListSigma ([] : List (X ⊕ X)))) = l₂ :=
      List.map_id'' (fun u ↦ by cases u <;> rfl) l₂
    rw [List.nil_append, hmap, signedListSigma_nil, mul_one]
  | succ n ih =>
    rcases l₁ with _ | ⟨s, l₁⟩
    · simp only [List.length_nil] at hlen
      omega
    · have hl₁ : (l₁.map (signedAction s)).length = n := by
        rw [List.length_map]
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
      rw [List.cons_append, signedListSigma_cons, List.map_append,
        ih (l₁.map (signedAction s)) (l₂.map (signedAction s)) hl₁,
        signedListSigma_cons, mul_assoc]
      congr 2
      rw [List.map_map]
      refine List.map_congr_left fun u _ ↦ ?_
      cases u <;> rfl

private lemma signedListSigma_append {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (l₁ l₂ : List (X ⊕ X)) :
    signedListSigma (l₁ ++ l₂) =
      signedListSigma (l₂.map (Sum.map (signedListSigma l₁) (signedListSigma l₁))) *
        signedListSigma l₁ :=
  signedListSigma_append_len l₁.length l₁ l₂ rfl

/-- Iterated signed permutation of a multiset $m \in \mathrm{Multiset}\,(X \oplus X)$. -/
noncomputable def signedMultisetSigma {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (m : Multiset (X ⊕ X)) : Equiv.Perm X :=
  Quotient.liftOn m signedListSigma fun _ _ h ↦ signedListSigma_perm h

private lemma signedMultisetSigma_zero {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    signedMultisetSigma (0 : Multiset (X ⊕ X)) = 1 := rfl

private lemma signedMultisetSigma_singleton {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (s : X ⊕ X) :
    signedMultisetSigma ({s} : Multiset (X ⊕ X)) = signedStep s := by
  change signedListSigma [s] = signedStep s
  rw [signedListSigma_cons, List.map_nil, signedListSigma_nil, one_mul]

private lemma signedMultisetSigma_add {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (m₁ m₂ : Multiset (X ⊕ X)) :
    signedMultisetSigma (m₁ + m₂) =
      signedMultisetSigma (m₂.map (Sum.map (signedMultisetSigma m₁) (signedMultisetSigma m₁))) *
        signedMultisetSigma m₁ :=
  Quotient.inductionOn₂ m₁ m₂ fun l₁ l₂ ↦ signedListSigma_append l₁ l₂

private lemma signedMultisetSigma_cons_inl_inr {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) (m : Multiset (X ⊕ X)) :
    signedMultisetSigma (Sum.inl x ::ₘ Sum.inr x ::ₘ m) = signedMultisetSigma m :=
  Quotient.inductionOn m fun l ↦ signedListSigma_inl_inr x l

private lemma signedMultisetSigma_cancel_pairs {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (k : Multiset X) (m : Multiset (X ⊕ X)) :
    signedMultisetSigma (k.map Sum.inl + k.map Sum.inr + m) = signedMultisetSigma m := by
  induction k using Multiset.induction_on with
  | empty => simp only [Multiset.map_zero, add_zero, zero_add]
  | @cons x k ih =>
    have heq : (x ::ₘ k).map Sum.inl + (x ::ₘ k).map Sum.inr + m =
        Sum.inl x ::ₘ Sum.inr x ::ₘ (k.map Sum.inl + k.map Sum.inr + m) := by
      simp only [Multiset.map_cons, Multiset.cons_add, add_assoc, Multiset.add_cons,
        Multiset.cons_swap]
    rw [heq, signedMultisetSigma_cons_inl_inr, ih]

/-- Positive part `X →₀ ℕ` of an element of `X →₀ ℤ`. -/
noncomputable def posFinsupp {X : Type*} (a : X →₀ ℤ) : X →₀ ℕ :=
  a.mapRange Int.toNat rfl

/-- Negative part `X →₀ ℕ` of an element of `X →₀ ℤ`. -/
noncomputable def negFinsupp {X : Type*} (a : X →₀ ℤ) : X →₀ ℕ :=
  (-a).mapRange Int.toNat rfl

private lemma posFinsupp_zero {X : Type*} : posFinsupp (0 : X →₀ ℤ) = 0 := by
  ext x
  rfl

private lemma negFinsupp_zero {X : Type*} : negFinsupp (0 : X →₀ ℤ) = 0 := by
  ext x
  simp only [negFinsupp, neg_zero, Finsupp.mapRange_apply, Finsupp.coe_zero, Pi.zero_apply,
    Int.toNat_zero]

private lemma posFinsupp_single_one {X : Type*} (x : X) :
    posFinsupp (Finsupp.single x (1 : ℤ)) = Finsupp.single x 1 := by
  classical
  ext y
  simp only [posFinsupp, Finsupp.mapRange_apply, Finsupp.single_apply]
  split_ifs <;> rfl

private lemma negFinsupp_single_one {X : Type*} (x : X) :
    negFinsupp (Finsupp.single x (1 : ℤ)) = 0 := by
  classical
  ext y
  simp only [negFinsupp, Finsupp.mapRange_apply, Finsupp.neg_apply, Finsupp.single_apply,
    Finsupp.coe_zero, Pi.zero_apply]
  split_ifs <;> rfl

private lemma posFinsupp_single_neg_one {X : Type*} (x : X) :
    posFinsupp (Finsupp.single x (-1 : ℤ)) = 0 := by
  classical
  ext y
  simp only [posFinsupp, Finsupp.mapRange_apply, Finsupp.single_apply, Finsupp.coe_zero,
    Pi.zero_apply]
  split_ifs <;> rfl

private lemma negFinsupp_single_neg_one {X : Type*} (x : X) :
    negFinsupp (Finsupp.single x (-1 : ℤ)) = Finsupp.single x 1 := by
  classical
  ext y
  simp only [negFinsupp, Finsupp.mapRange_apply, Finsupp.neg_apply, Finsupp.single_apply]
  split_ifs <;> rfl

private lemma posFinsupp_domCongr {X : Type*} (σ : Equiv.Perm X) (b : X →₀ ℤ) :
    posFinsupp (Finsupp.domCongr σ b) = Finsupp.domCongr σ (posFinsupp b) := by
  ext x
  rfl

private lemma negFinsupp_domCongr {X : Type*} (σ : Equiv.Perm X) (b : X →₀ ℤ) :
    negFinsupp (Finsupp.domCongr σ b) = Finsupp.domCongr σ (negFinsupp b) := by
  ext x
  rfl

private lemma pos_neg_add_multiset {X : Type*} (a b : X →₀ ℤ) :
    (posFinsupp a).toMultiset + (posFinsupp b).toMultiset + (negFinsupp (a + b)).toMultiset =
      (posFinsupp (a + b)).toMultiset + (negFinsupp a).toMultiset + (negFinsupp b).toMultiset := by
  rw [← Finsupp.toMultiset_add, ← Finsupp.toMultiset_add, ← Finsupp.toMultiset_add,
    ← Finsupp.toMultiset_add]
  congr 1
  ext x
  simp only [posFinsupp, negFinsupp, Finsupp.add_apply, Finsupp.mapRange_apply, Finsupp.neg_apply]
  omega

/-- Extension of the cycle set permutations $\sigma_x \in \mathrm{Sym}(X)$ to the enveloping
brace $A_X = \mathbb{Z}^{(X)}$ (`[YBE]` Proposition 6). -/
noncomputable def envelopingSigma {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) : Equiv.Perm X :=
  signedMultisetSigma
    ((posFinsupp a.toFinsupp).toMultiset.map Sum.inl +
      (negFinsupp a.toFinsupp).toMultiset.map Sum.inr)

/-- Definitional equality for `envelopingSigma`. -/
lemma envelopingSigma_def {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    envelopingSigma a = signedMultisetSigma
      ((posFinsupp a.toFinsupp).toMultiset.map Sum.inl +
        (negFinsupp a.toFinsupp).toMultiset.map Sum.inr) := rfl

/-- On $0 \in A_X$, `envelopingSigma 0 = 1`. -/
@[simp, grind =] theorem envelopingSigma_zero {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    envelopingSigma (0 : EnvelopingBrace X) = 1 := by
  rw [envelopingSigma_def, EnvelopingBrace.toFinsupp_zero, posFinsupp_zero, negFinsupp_zero]
  exact signedMultisetSigma_zero

/-- On a positive generator `ofX x`, `envelopingSigma (ofX x) = YangBaxter.CycleSet.sigma x`. -/
@[simp, grind =] theorem envelopingSigma_ofX {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    envelopingSigma (EnvelopingBrace.ofX x) = YangBaxter.CycleSet.sigma x := by
  rw [envelopingSigma_def, EnvelopingBrace.toFinsupp_ofX, posFinsupp_single_one,
    negFinsupp_single_one, Finsupp.toMultiset_single, one_nsmul, Finsupp.toMultiset_zero,
    Multiset.map_zero, add_zero, Multiset.map_singleton, signedMultisetSigma_singleton]
  rfl

/-- On a negated generator `-ofX x`, `envelopingSigma (-ofX x) = negGenSigma x`. -/
@[simp, grind =] theorem envelopingSigma_neg_ofX {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    envelopingSigma (-EnvelopingBrace.ofX x) = negGenSigma x := by
  rw [envelopingSigma_def, EnvelopingBrace.toFinsupp_neg, EnvelopingBrace.toFinsupp_ofX,
    ← Finsupp.single_neg, posFinsupp_single_neg_one, negFinsupp_single_neg_one,
    Finsupp.toMultiset_zero, Multiset.map_zero, zero_add, Finsupp.toMultiset_single, one_nsmul,
    Multiset.map_singleton, signedMultisetSigma_singleton]
  rfl

/-- Multiplicative identity for `envelopingSigma` under addition in $A_X$. -/
theorem envelopingSigma_add {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b : EnvelopingBrace X) :
    envelopingSigma (a + b) =
      envelopingSigma (EnvelopingBrace.ofFinsupp
        (Finsupp.domCongr (envelopingSigma a) b.toFinsupp)) * envelopingSigma a := by
  let p₁ := (posFinsupp a.toFinsupp).toMultiset
  let n₁ := (negFinsupp a.toFinsupp).toMultiset
  let p₂ := (posFinsupp b.toFinsupp).toMultiset
  let n₂ := (negFinsupp b.toFinsupp).toMultiset
  let p₃ := (posFinsupp (a + b).toFinsupp).toMultiset
  let n₃ := (negFinsupp (a + b).toFinsupp).toMultiset
  let m₁ := p₁.map Sum.inl + n₁.map Sum.inr
  let m₂ := p₂.map Sum.inl + n₂.map Sum.inr
  let m₃ := p₃.map Sum.inl + n₃.map Sum.inr
  have h1 : signedMultisetSigma (n₃.map Sum.inl + n₃.map Sum.inr + (m₁ + m₂)) =
      signedMultisetSigma (m₁ + m₂) := signedMultisetSigma_cancel_pairs n₃ (m₁ + m₂)
  have hperm : p₁ + p₂ + n₃ = p₃ + n₁ + n₂ :=
    pos_neg_add_multiset a.toFinsupp b.toFinsupp
  have hm_eq : n₃.map Sum.inl + n₃.map Sum.inr + (m₁ + m₂) =
      (n₁ + n₂).map Sum.inl + (n₁ + n₂).map Sum.inr + m₃ := by
    have hp : (p₁ + p₂ + n₃).map (Sum.inl : X → X ⊕ X) =
        (p₃ + n₁ + n₂).map (Sum.inl : X → X ⊕ X) :=
      congr_arg (Multiset.map (Sum.inl : X → X ⊕ X)) hperm
    simp only [Multiset.map_add] at hp ⊢
    dsimp only [m₁, m₂, m₃]
    calc
      n₃.map Sum.inl + n₃.map Sum.inr +
          (p₁.map Sum.inl + n₁.map Sum.inr + (p₂.map Sum.inl + n₂.map Sum.inr)) =
        (p₁.map Sum.inl + p₂.map Sum.inl + n₃.map Sum.inl) +
          (n₃.map Sum.inr + n₁.map Sum.inr + n₂.map Sum.inr) := by abel
      _ = (p₃.map Sum.inl + n₁.map Sum.inl + n₂.map Sum.inl) +
          (n₃.map Sum.inr + n₁.map Sum.inr + n₂.map Sum.inr) := by rw [hp]
      _ = n₁.map Sum.inl + n₂.map Sum.inl + (n₁.map Sum.inr + n₂.map Sum.inr) +
          (p₃.map Sum.inl + n₃.map Sum.inr) := by abel
  have h2 : signedMultisetSigma (n₃.map Sum.inl + n₃.map Sum.inr + (m₁ + m₂)) =
      signedMultisetSigma m₃ := by
    rw [hm_eq]
    exact signedMultisetSigma_cancel_pairs (n₁ + n₂) m₃
  have h3 : signedMultisetSigma (m₁ + m₂) =
      envelopingSigma (EnvelopingBrace.ofFinsupp
        (Finsupp.domCongr (envelopingSigma a) b.toFinsupp)) * envelopingSigma a := by
    rw [signedMultisetSigma_add]
    congr 1
    rw [envelopingSigma_def, EnvelopingBrace.toFinsupp_ofFinsupp, posFinsupp_domCongr,
      negFinsupp_domCongr, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.toMultiset_map, Finsupp.domCongr_apply, Finsupp.equivMapDomain_eq_mapDomain,
      ← Finsupp.toMultiset_map]
    dsimp only [m₂, p₂, n₂]
    simp only [Multiset.map_add, Multiset.map_map]
    rfl
  exact h2.symm.trans (h1.trans h3)

/-- Every permutation `envelopingSigma a` lies in the permutation group $G(X)$. -/
theorem envelopingSigma_mem_permGroup {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    envelopingSigma a ∈ YangBaxter.CycleSet.permGroup X := by
  have hstep : ∀ s : X ⊕ X, signedStep s ∈ YangBaxter.CycleSet.permGroup X := by
    intro s
    cases s with
    | inl x => exact YangBaxter.CycleSet.sigma_mem_permGroup x
    | inr x =>
      exact Subgroup.inv_mem _ (YangBaxter.CycleSet.sigma_mem_permGroup _)
  have hlist : ∀ n : ℕ, ∀ l : List (X ⊕ X), l.length = n →
      signedListSigma l ∈ YangBaxter.CycleSet.permGroup X := by
    intro n
    induction n with
    | zero =>
      intro l hlen
      obtain rfl := List.eq_nil_of_length_eq_zero hlen
      exact one_mem _
    | succ n ih =>
      intro l hlen
      rcases l with _ | ⟨s, l⟩
      · simp only [List.length_nil] at hlen
        omega
      · rw [signedListSigma_cons]
        refine mul_mem (ih _ ?_) (hstep s)
        rw [List.length_map]
        simpa only [List.length_cons, Nat.add_right_cancel_iff] using hlen
  rw [envelopingSigma_def]
  refine Quotient.inductionOn
    ((posFinsupp a.toFinsupp).toMultiset.map Sum.inl +
      (negFinsupp a.toFinsupp).toMultiset.map Sum.inr) fun l ↦ ?_
  exact hlist l.length l rfl

end SignedExtension

/-! ### 3. Left Brace Structure on $A_X$ and Universal Property -/

section EnvelopingLeftBrace

/-- Linear permutation $\sigma_a \in \mathrm{Sym}(A_X)$ of the enveloping brace acting on
$b \in A_X$ by permuting coordinates via `envelopingSigma a`. -/
noncomputable def envelopingLinearSigma {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    Equiv.Perm (EnvelopingBrace X) :=
  (EnvelopingBrace.toFinsuppAddEquiv X).symm.toEquiv.trans
    ((Finsupp.domCongr (envelopingSigma a)).toEquiv.trans
      (EnvelopingBrace.toFinsuppAddEquiv X).toEquiv)

/-- Evaluation of `envelopingLinearSigma`. -/
@[simp, grind =] theorem envelopingLinearSigma_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b : EnvelopingBrace X) :
    envelopingLinearSigma a b =
      EnvelopingBrace.ofFinsupp (Finsupp.domCongr (envelopingSigma a) b.toFinsupp) := rfl

/-- Right additivity $\sigma_a(b + c) = \sigma_a(b) + \sigma_a(c)$ for
`envelopingLinearSigma`. -/
theorem envelopingLinearSigma_add_right {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b c : EnvelopingBrace X) :
    envelopingLinearSigma a (b + c) = envelopingLinearSigma a b + envelopingLinearSigma a c :=
  (Finsupp.domCongr (envelopingSigma a)).map_add b.toFinsupp c.toFinsupp

/-- Left distributivity $\sigma_{a + b}(c) = \sigma_{\sigma_a(b)}(\sigma_a(c))$ for
`envelopingLinearSigma`. -/
theorem envelopingLinearSigma_add_left {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b c : EnvelopingBrace X) :
    envelopingLinearSigma (a + b) c =
      envelopingLinearSigma (envelopingLinearSigma a b) (envelopingLinearSigma a c) := by
  rw [envelopingLinearSigma_apply, envelopingSigma_add, envelopingLinearSigma_apply,
    envelopingLinearSigma_apply, envelopingLinearSigma_apply]
  have hcomp : envelopingSigma
        (EnvelopingBrace.ofFinsupp (Finsupp.domCongr (envelopingSigma a) b.toFinsupp)) *
      envelopingSigma a =
      (envelopingSigma a).trans
        (envelopingSigma
          (EnvelopingBrace.ofFinsupp (Finsupp.domCongr (envelopingSigma a) b.toFinsupp))) := rfl
  rw [hcomp, ← Finsupp.domCongr_trans]
  rfl

/-- Canonical `LeftBrace` structure on the enveloping brace $A_X = \mathbb{Z}^{(X)}$ of a
non-degenerate cycle set $X$. -/
noncomputable instance instLeftBraceEnvelopingBrace {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : LeftBrace (EnvelopingBrace X) :=
  leftBraceOfLinearCycleSet envelopingLinearSigma
    envelopingLinearSigma_add_right envelopingLinearSigma_add_left

private lemma sigma_leftBraceOfLinearCycleSet_apply {A : Type*} [AddCommGroup A]
    (σ : A → Equiv.Perm A)
    (h_sigma_add : ∀ a b c : A, σ a (b + c) = σ a b + σ a c)
    (h_add_sigma : ∀ a b c : A, σ (a + b) c = σ (σ a b) (σ a c)) (a b : A) :
    @YangBaxter.CycleSet.sigma A
      (@LeftBrace.instCycleSet A (leftBraceOfLinearCycleSet σ h_sigma_add h_add_sigma)) a b =
      σ a b := by
  let _ : LeftBrace A := leftBraceOfLinearCycleSet σ h_sigma_add h_add_sigma
  have hσ0_right : ∀ x : A, σ x 0 = 0 := fun x ↦ by
    have h := h_sigma_add x 0 0
    rw [add_zero] at h
    exact (add_right_cancel (b := σ x 0) (by simpa only [zero_add] using h)).symm
  have hσ0_left : ∀ c : A, σ 0 c = c := fun c ↦ by
    have h := h_add_sigma 0 0 c
    rw [zero_add, hσ0_right 0] at h
    exact ((σ 0).injective h).symm
  have hsymm_neg : ∀ x y : A, (σ x).symm (-y) = -(σ x).symm y := fun x y ↦
    (σ x).injective (by
      have h1 : σ x ((σ x).symm (-y)) + σ x ((σ x).symm y) = 0 := by
        rw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, neg_add_cancel]
      have h2 : σ x (-(σ x).symm y) + σ x ((σ x).symm y) = 0 := by
        rw [← h_sigma_add, neg_add_cancel, hσ0_right]
      exact (eq_neg_of_add_eq_zero_left h1).trans (eq_neg_of_add_eq_zero_left h2).symm)
  have hcancel : (σ a).symm (-σ a a) + a = 0 := by
    rw [hsymm_neg, Equiv.symm_apply_apply, neg_add_cancel]
  have hstep : σ (-σ a a) (σ a b) = b := by
    calc
      σ (-σ a a) (σ a b) = σ (σ a ((σ a).symm (-σ a a))) (σ a b) := by
          rw [Equiv.apply_symm_apply]
      _ = σ (a + (σ a).symm (-σ a a)) b := (h_add_sigma a ((σ a).symm (-σ a a)) b).symm
      _ = σ ((σ a).symm (-σ a a) + a) b := by rw [add_comm]
      _ = σ 0 b := by rw [hcancel]
      _ = b := hσ0_left b
  change -(-σ a a) + ((σ (-σ a a)).symm b + (-σ a a)) = σ a b
  have hsymm_b : (σ (-σ a a)).symm b = σ a b :=
    (σ (-σ a a)).injective (by rw [Equiv.apply_symm_apply, hstep])
  rw [hsymm_b]
  abel

/-- Cycle set left multiplication in `EnvelopingBrace X` agrees with `envelopingLinearSigma`. -/
@[grind =] theorem sigma_envelopingBrace_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b : EnvelopingBrace X) :
    YangBaxter.CycleSet.sigma a b =
      EnvelopingBrace.ofFinsupp (Finsupp.domCongr (envelopingSigma a) b.toFinsupp) :=
  (sigma_leftBraceOfLinearCycleSet_apply envelopingLinearSigma
    envelopingLinearSigma_add_right envelopingLinearSigma_add_left a b).trans
    (envelopingLinearSigma_apply a b)

/-- Inverse cycle set left multiplication in `EnvelopingBrace X`. -/
@[grind =] theorem sigma_symm_envelopingBrace_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a b : EnvelopingBrace X) :
    (YangBaxter.CycleSet.sigma a).symm b =
      EnvelopingBrace.ofFinsupp (Finsupp.domCongr (envelopingSigma a).symm b.toFinsupp) := by
  apply (YangBaxter.CycleSet.sigma a).injective
  rw [Equiv.apply_symm_apply, sigma_envelopingBrace_apply]
  ext x
  simp only [EnvelopingBrace.toFinsupp_ofFinsupp, Finsupp.domCongr_apply,
    Finsupp.equivMapDomain_apply, Equiv.symm_symm, Equiv.apply_symm_apply]

/-- Canonical cycle set embedding $X \hookrightarrow A_X$ into the enveloping brace. -/
noncomputable def ofXHom {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    YangBaxter.CycleSetHom X (EnvelopingBrace X) where
  toFun := EnvelopingBrace.ofX
  map_sigma' x y := by
    rw [EnvelopingBrace.ofX_def, sigma_envelopingBrace_apply, EnvelopingBrace.toFinsupp_ofX,
      envelopingSigma_ofX, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]

/-- Evaluation of `ofXHom`. -/
@[simp, grind =] theorem ofXHom_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    ofXHom x = EnvelopingBrace.ofX x := rfl

/-- Universal left brace homomorphism `LeftBraceHom (EnvelopingBrace X) B` extending a cycle set
homomorphism $f : X \to B$ into any left brace $B$. -/
noncomputable def liftBraceHom {X B : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [LeftBrace B]
    (f : YangBaxter.CycleSetHom X B) :
    LeftBraceHom (EnvelopingBrace X) B := by
  classical
  let φ : EnvelopingBrace X →+ B := EnvelopingBrace.liftAddHom f
  let weight : EnvelopingBrace X → ℕ := fun a ↦
    a.toFinsupp.support.sum fun x ↦ (a.toFinsupp x).natAbs
  have hweight_lin : ∀ a b : EnvelopingBrace X,
      weight (envelopingLinearSigma a b) = weight b := by
    intro a b
    rw [envelopingLinearSigma_apply]
    change ((Finsupp.domCongr (envelopingSigma a)) b.toFinsupp).sum (fun _ n ↦ n.natAbs) =
      b.toFinsupp.sum (fun _ n ↦ n.natAbs)
    rw [Finsupp.domCongr_apply, Finsupp.sum_equivMapDomain]
  have hsingle : ∀ (x : X) (n : ℤ) (y : X),
      f (envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x n)) y) =
        YangBaxter.CycleSet.sigma (φ (EnvelopingBrace.ofFinsupp (Finsupp.single x n))) (f y) := by
    intro x n y
    induction n using Int.induction_on generalizing y with
    | zero =>
      have h0 : EnvelopingBrace.ofFinsupp (Finsupp.single x (0 : ℤ)) = 0 := by
        ext z
        simp only [EnvelopingBrace.toFinsupp_ofFinsupp, Finsupp.single_zero,
          EnvelopingBrace.toFinsupp_zero]
      rw [h0, envelopingSigma_zero, Equiv.Perm.coe_one, id_eq, map_zero, sigma_zero_left]
    | succ k ih =>
      have hs : EnvelopingBrace.ofFinsupp (Finsupp.single x ((k : ℤ) + 1)) =
          EnvelopingBrace.ofFinsupp (Finsupp.single x k) + EnvelopingBrace.ofX x := by
        ext z
        simp only [EnvelopingBrace.toFinsupp_ofFinsupp, EnvelopingBrace.toFinsupp_add,
          EnvelopingBrace.toFinsupp_ofX, Finsupp.add_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hs, envelopingSigma_add, Equiv.Perm.mul_apply, map_add, add_sigma]
      have hlin : EnvelopingBrace.ofFinsupp
          (Finsupp.domCongr (envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x k)))
            (EnvelopingBrace.ofX x).toFinsupp) =
          EnvelopingBrace.ofX
            (envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x k)) x) := by
        rw [EnvelopingBrace.toFinsupp_ofX, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
        rfl
      rw [hlin, envelopingSigma_ofX, f.map_sigma, ih y, EnvelopingBrace.liftAddHom_ofX, ih x]
    | pred k ih =>
      have hs : EnvelopingBrace.ofFinsupp (Finsupp.single x (-(k : ℤ) - 1)) =
          EnvelopingBrace.ofFinsupp (Finsupp.single x (-k)) + (-EnvelopingBrace.ofX x) := by
        ext z
        simp only [EnvelopingBrace.toFinsupp_ofFinsupp, EnvelopingBrace.toFinsupp_add,
          EnvelopingBrace.toFinsupp_neg, EnvelopingBrace.toFinsupp_ofX, Finsupp.add_apply,
          Finsupp.neg_apply, Finsupp.single_apply]
        split_ifs <;> omega
      rw [hs, envelopingSigma_add, Equiv.Perm.mul_apply, map_add, map_neg, add_sigma]
      have hlin : EnvelopingBrace.ofFinsupp
          (Finsupp.domCongr (envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x (-k))))
            (-EnvelopingBrace.ofX x).toFinsupp) =
          -EnvelopingBrace.ofX
            (envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x (-k))) x) := by
        rw [EnvelopingBrace.toFinsupp_neg, EnvelopingBrace.toFinsupp_ofX, ← Finsupp.single_neg,
          Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
        ext z
        simp only [EnvelopingBrace.toFinsupp_ofFinsupp, EnvelopingBrace.toFinsupp_neg,
          EnvelopingBrace.toFinsupp_ofX, Finsupp.neg_apply, Finsupp.single_apply]
        split_ifs <;> rfl
      rw [hlin, envelopingSigma_neg_ofX, EnvelopingBrace.liftAddHom_ofX]
      let z := envelopingSigma (EnvelopingBrace.ofFinsupp (Finsupp.single x (-k))) x
      let u := (YangBaxter.CycleSet.sqEquiv X).symm z
      have hu : YangBaxter.CycleSet.sigma u u = z := YangBaxter.CycleSet.sigma_sqEquiv_symm z
      have hfu : YangBaxter.CycleSet.sigma (f u) (f u) = f z := by
        rw [← f.map_sigma, hu]
      have hfu_inv : -(f z) = (f u)⁻¹ := by
        have hsq : -(f u)⁻¹ = f z := by
          rw [← LeftBrace.sqMap_eq_neg_inv, YangBaxter.CycleSet.sqMap_apply, hfu]
        rw [← hsq, neg_neg]
      have hneg_z : negGenSigma z = (YangBaxter.CycleSet.sigma u).symm := rfl
      have hneg_sig :
          YangBaxter.CycleSet.sigma
            (φ (EnvelopingBrace.ofFinsupp (Finsupp.single x (-k)))) (-f x) = -(f z) := by
        rw [LeftBrace.sigma_apply, map_neg, ← LeftBrace.sigma_apply, ← ih x]
      rw [hneg_z, f.map_sigma_symm, ih y, hneg_sig, hfu_inv]
      change (YangBaxter.CycleSet.sigma (f u)).symm _ = LeftBrace.lambda ((f u)⁻¹)⁻¹ _
      rw [inv_inv, LeftBrace.sigma_symm_apply]
  have hweight : ∀ n : ℕ, ∀ a : EnvelopingBrace X, weight a = n →
      ∀ y : X, f (envelopingSigma a y) = YangBaxter.CycleSet.sigma (φ a) (f y) := by
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a hwa y
      by_cases ha0 : a.toFinsupp = 0
      · have ha : a = 0 := EnvelopingBrace.ext fun z ↦ by
          rw [ha0]; rfl
        rw [ha, envelopingSigma_zero, Equiv.Perm.coe_one, id_eq, map_zero, sigma_zero_left]
      · obtain ⟨x, hx⟩ := Finsupp.support_nonempty_iff.mpr ha0
        let k := a.toFinsupp x
        let c : EnvelopingBrace X := EnvelopingBrace.ofFinsupp (a.toFinsupp.erase x)
        have hsplit : a = EnvelopingBrace.ofFinsupp (Finsupp.single x k) + c := by
          have herase := Finsupp.single_add_erase x (EnvelopingBrace.toFinsupp a)
          exact EnvelopingBrace.ext fun z ↦ (Finsupp.ext_iff.mp herase z).symm
        have hk_ne : k ≠ 0 := Finsupp.mem_support_iff.mp hx
        have hwc : weight c < n := by
          rw [← hwa]
          dsimp only [weight, c, EnvelopingBrace.toFinsupp_ofFinsupp]
          rw [Finsupp.support_erase, ← Finset.add_sum_erase _ _ hx]
          have hsum_eq : ∑ z ∈ a.toFinsupp.support.erase x,
              ((a.toFinsupp.erase x) z).natAbs =
              ∑ z ∈ a.toFinsupp.support.erase x, (a.toFinsupp z).natAbs := by
            refine Finset.sum_congr rfl fun z hz ↦ ?_
            rw [Finsupp.erase_ne (Finset.ne_of_mem_erase hz)]
          rw [hsum_eq]
          have hk_pos : 0 < (a.toFinsupp x).natAbs := Int.natAbs_pos.mpr hk_ne
          omega
        let s : EnvelopingBrace X := EnvelopingBrace.ofFinsupp (Finsupp.single x k)
        let c' : EnvelopingBrace X := envelopingLinearSigma s c
        have hwc' : weight c' < n := by
          rw [hweight_lin]
          exact hwc
        have hφc' : φ c' = YangBaxter.CycleSet.sigma (φ s) (φ c) := by
          let g₁ : EnvelopingBrace X →+ B := φ.comp (sigmaAddEquiv s).toAddMonoidHom
          let g₂ : EnvelopingBrace X →+ B := (sigmaAddEquiv (φ s)).toAddMonoidHom.comp φ
          have hg : g₁ = g₂ := EnvelopingBrace.extendAddHom_unique fun z ↦ by
            dsimp only [g₁, g₂, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
            rw [sigmaAddEquiv_apply, sigma_envelopingBrace_apply, EnvelopingBrace.toFinsupp_ofX,
              Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
            change φ (EnvelopingBrace.ofX (envelopingSigma s z)) =
              sigmaAddEquiv (φ s) (φ (EnvelopingBrace.ofX z))
            rw [EnvelopingBrace.liftAddHom_ofX, sigmaAddEquiv_apply,
              EnvelopingBrace.liftAddHom_ofX]
            exact hsingle x k z
          have hgc := DFunLike.congr_fun hg c
          dsimp only [g₁, g₂, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hgc
          rw [sigmaAddEquiv_apply, sigma_envelopingBrace_apply, sigmaAddEquiv_apply] at hgc
          exact hgc
        rw [hsplit, envelopingSigma_add, Equiv.Perm.mul_apply, map_add, add_sigma]
        change f (envelopingSigma c' (envelopingSigma s y)) =
          YangBaxter.CycleSet.sigma (YangBaxter.CycleSet.sigma (φ s) (φ c))
            (YangBaxter.CycleSet.sigma (φ s) (f y))
        rw [ih _ hwc' c' rfl, hφc', hsingle x k y]
  have hsigma : ∀ a b : EnvelopingBrace X,
      φ (YangBaxter.CycleSet.sigma a b) = YangBaxter.CycleSet.sigma (φ a) (φ b) := by
    intro a
    let g₁ : EnvelopingBrace X →+ B := φ.comp (sigmaAddEquiv a).toAddMonoidHom
    let g₂ : EnvelopingBrace X →+ B := (sigmaAddEquiv (φ a)).toAddMonoidHom.comp φ
    have hg : g₁ = g₂ := EnvelopingBrace.extendAddHom_unique fun y ↦ by
      dsimp only [g₁, g₂, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom]
      rw [sigmaAddEquiv_apply, sigma_envelopingBrace_apply, EnvelopingBrace.toFinsupp_ofX,
        Finsupp.domCongr_apply, Finsupp.equivMapDomain_single]
      change φ (EnvelopingBrace.ofX (envelopingSigma a y)) =
        sigmaAddEquiv (φ a) (φ (EnvelopingBrace.ofX y))
      rw [EnvelopingBrace.liftAddHom_ofX, sigmaAddEquiv_apply, EnvelopingBrace.liftAddHom_ofX]
      exact hweight (weight a) a rfl y
    intro b
    have hgb := DFunLike.congr_fun hg b
    dsimp only [g₁, g₂, AddMonoidHom.comp_apply, AddEquiv.coe_toAddMonoidHom] at hgb
    rw [sigmaAddEquiv_apply, sigmaAddEquiv_apply] at hgb
    exact hgb
  exact
    { toFun := φ
      map_zero' := map_zero φ
      map_add' := map_add φ
      map_one' := by
        rw [LeftBrace.one_eq_zero, LeftBrace.one_eq_zero, map_zero]
      map_mul' := fun a b ↦ by
        rw [← circ_eq_mul_swap, circ_def, map_add, ← circ_eq_mul_swap, circ_def]
        congr 1
        apply (YangBaxter.CycleSet.sigma (φ a)).injective
        rw [← hsigma a ((YangBaxter.CycleSet.sigma a).symm b), Equiv.apply_symm_apply,
          Equiv.apply_symm_apply] }

/-- Evaluation of `liftBraceHom f` on a generator `ofX x`. -/
@[simp, grind =] theorem liftBraceHom_ofX {X B : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [LeftBrace B]
    (f : YangBaxter.CycleSetHom X B) (x : X) :
    liftBraceHom f (EnvelopingBrace.ofX x) = f x :=
  EnvelopingBrace.liftAddHom_ofX f x

/-- Uniqueness of left brace homomorphisms out of `EnvelopingBrace X` extending a cycle set
homomorphism $f : X \to B$. -/
theorem liftBraceHom_unique {X B : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] [LeftBrace B]
    (f : YangBaxter.CycleSetHom X B) (g : LeftBraceHom (EnvelopingBrace X) B)
    (hg : ∀ x : X, g (EnvelopingBrace.ofX x) = f x) :
    g = liftBraceHom f := by
  have hadd : g.toAddMonoidHom = (liftBraceHom f).toAddMonoidHom :=
    EnvelopingBrace.extendAddHom_unique fun x ↦ by
      rw [LeftBraceHom.toAddMonoidHom_apply, LeftBraceHom.toAddMonoidHom_apply, hg x,
        liftBraceHom_ofX]
  exact DFunLike.ext g (liftBraceHom f) fun a ↦ DFunLike.congr_fun hadd a

end EnvelopingLeftBrace

/-! ### 4. Structural Brace $A(X) := A_X / \mathrm{Soc}(A_X)$ and $A(X)^\circ \cong G(X)$ -/

section StructuralBraceSection

/-- The structural brace $A(X) := A_X / \mathrm{Soc}(A_X)$ of a non-degenerate cycle set $X$,
whose adjoint group is canonically isomorphic to the permutation group $G(X)$ (`main.tex`
lines 305–309). -/
def StructuralBrace (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : Type _ :=
  EnvelopingBrace X ⧸ LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle (EnvelopingBrace X))

/-- Definitional equality for `StructuralBrace`. -/
lemma structuralBrace_def (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    StructuralBrace X =
      (EnvelopingBrace X ⧸
        LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle (EnvelopingBrace X))) := rfl

namespace StructuralBrace

/-- Reinterpret a quotient class modulo $\mathrm{Soc}(A_X)$ as an element of
`StructuralBrace X`. -/
def ofQuotient {X : Type*} [YangBaxter.CycleSet X] [YangBaxter.CycleSet.IsNondegenerate X]
    (q : EnvelopingBrace X ⧸
      LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle (EnvelopingBrace X))) :
    StructuralBrace X := q

/-- Reinterpret an element of `StructuralBrace X` as a quotient class modulo $\mathrm{Soc}(A_X)$.
-/
def toQuotient {X : Type*} [YangBaxter.CycleSet X] [YangBaxter.CycleSet.IsNondegenerate X]
    (q : StructuralBrace X) :
    EnvelopingBrace X ⧸
      LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle (EnvelopingBrace X)) := q

@[simp, grind =] lemma toQuotient_ofQuotient {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X]
    (q : EnvelopingBrace X ⧸
      LeftBrace.IsLeftIdeal.toAddSubgroup (LeftBrace.socle (EnvelopingBrace X))) :
    toQuotient (ofQuotient q) = q := rfl

@[simp, grind =] lemma ofQuotient_toQuotient {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (q : StructuralBrace X) :
    ofQuotient (toQuotient q) = q := rfl

end StructuralBrace

noncomputable instance instLeftBraceStructuralBrace (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] : LeftBrace (StructuralBrace X) :=
  LeftBrace.instLeftBraceQuotient (LeftBrace.socle (EnvelopingBrace X))

/-- Canonical surjective quotient left brace homomorphism $A_X \to A(X) = A_X / \mathrm{Soc}(A_X)$.
-/
noncomputable def structuralQuotientHom {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    LeftBraceHom (EnvelopingBrace X) (StructuralBrace X) where
  toFun a := StructuralBrace.ofQuotient
    (LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) a)
  map_zero' := rfl
  map_add' _ _ := rfl
  map_one' := rfl
  map_mul' _ _ := rfl

/-- Evaluation of `structuralQuotientHom`. -/
@[grind =] theorem structuralQuotientHom_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    structuralQuotientHom a =
      StructuralBrace.ofQuotient
        (LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) a) := rfl

/-- An element $a \in A_X$ maps to $0$ in $A(X)$ if and only if $a \in \mathrm{Soc}(A_X)$. -/
@[simp, grind =] theorem structuralQuotientHom_eq_zero_iff {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] {a : EnvelopingBrace X} :
    structuralQuotientHom a = 0 ↔ a ∈ LeftBrace.socle (EnvelopingBrace X) :=
  LeftBrace.Quotient.mk_eq_zero_iff (LeftBrace.socle (EnvelopingBrace X))

/-- An element $a \in A_X$ maps to $1$ in $A(X)$ if and only if $a \in \mathrm{Soc}(A_X)$. -/
@[grind =] theorem structuralQuotientHom_eq_one_iff {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] {a : EnvelopingBrace X} :
    structuralQuotientHom a = 1 ↔ a ∈ LeftBrace.socle (EnvelopingBrace X) :=
  LeftBrace.Quotient.mk_eq_one_iff (LeftBrace.socle (EnvelopingBrace X))

/-- The quotient homomorphism `structuralQuotientHom : A_X → A(X)` is surjective. -/
theorem structuralQuotientHom_surjective {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    Function.Surjective (structuralQuotientHom (X := X)) :=
  fun q ↦ LeftBrace.Quotient.mk_surjective (LeftBrace.socle (EnvelopingBrace X)) q.toQuotient

/-- Adjoint action homomorphism $A_X^\circ \to^* G(X)$ sending `MulOpposite.op a` to
`envelopingSigma a ∈ G(X)`. -/
noncomputable def envelopingActionHom (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    MulOpposite (EnvelopingBrace X) →* YangBaxter.CycleSet.permGroup X where
  toFun x := ⟨envelopingSigma x.unop, envelopingSigma_mem_permGroup x.unop⟩
  map_one' := by
    ext z
    change envelopingSigma (1 : EnvelopingBrace X) z = z
    rw [LeftBrace.one_eq_zero, envelopingSigma_zero, Equiv.Perm.coe_one, id_eq]
  map_mul' x y := by
    apply Subtype.ext
    ext z
    apply EnvelopingBrace.ofX_injective
    have hlambda_mul : ∀ a b c : EnvelopingBrace X,
        LeftBrace.lambda (a * b) c = LeftBrace.lambda a (LeftBrace.lambda b c) := by
      intro a b c
      change -(a * b) + (a * b) * c = -a + a * (-b + b * c)
      have h1 : a * (-b + b * c) + a = a * (-b) + a * (b * c) :=
        LeftBrace.mul_add_add_self a (-b) (b * c)
      have h2 : a * (-b + b) + a = a * (-b) + a * b :=
        LeftBrace.mul_add_add_self a (-b) b
      rw [neg_add_cancel, LeftBrace.mul_zero] at h2
      have h3 : a * (-b) = a + a - a * b := eq_sub_of_add_eq h2.symm
      have h4 : a * (-b + b * c) = a * (-b) + a * (b * c) - a := eq_sub_of_add_eq h1
      rw [h4, h3, mul_assoc]
      abel
    have hsig : YangBaxter.CycleSet.sigma (y.unop * x.unop) (EnvelopingBrace.ofX z) =
        YangBaxter.CycleSet.sigma x.unop
          (YangBaxter.CycleSet.sigma y.unop (EnvelopingBrace.ofX z)) := by
      change LeftBrace.lambda (y.unop * x.unop)⁻¹ (EnvelopingBrace.ofX z) =
        LeftBrace.lambda x.unop⁻¹ (LeftBrace.lambda y.unop⁻¹ (EnvelopingBrace.ofX z))
      rw [mul_inv_rev, hlambda_mul]
    have hsig_ofX : ∀ (a : EnvelopingBrace X) (w : X),
        YangBaxter.CycleSet.sigma a (EnvelopingBrace.ofX w) =
          EnvelopingBrace.ofX (envelopingSigma a w) := fun a w ↦ by
      rw [sigma_envelopingBrace_apply, EnvelopingBrace.toFinsupp_ofX, Finsupp.domCongr_apply,
        Finsupp.equivMapDomain_single, ← EnvelopingBrace.ofX_def]
    rw [hsig_ofX, hsig_ofX, hsig_ofX] at hsig
    exact hsig

/-- Evaluation of `envelopingActionHom`. -/
@[simp, grind =] theorem envelopingActionHom_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : MulOpposite (EnvelopingBrace X)) :
    (envelopingActionHom X x : Equiv.Perm X) = envelopingSigma x.unop := rfl

/-- The adjoint action homomorphism `envelopingActionHom : A_X^∘ →* G(X)` is surjective. -/
theorem envelopingActionHom_surjective (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    Function.Surjective (envelopingActionHom X) := by
  intro ⟨g, hg⟩
  have hmem : g ∈ YangBaxter.CycleSet.permGroup X := hg
  rw [YangBaxter.CycleSet.permGroup_def] at hmem
  suffices hsub : ∃ a : MulOpposite (EnvelopingBrace X),
      (envelopingActionHom X a : Equiv.Perm X) = g by
    obtain ⟨a, ha⟩ := hsub
    exact ⟨a, Subtype.ext ha⟩
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hmem
  · rintro _ ⟨x, rfl⟩
    refine ⟨MulOpposite.op (EnvelopingBrace.ofX x), ?_⟩
    rw [envelopingActionHom_apply, MulOpposite.unop_op, envelopingSigma_ofX]
  · exact ⟨1, by rw [map_one, OneMemClass.coe_one]⟩
  · rintro _ _ _ _ ⟨a, ha⟩ ⟨b, hb⟩
    exact ⟨a * b, by rw [map_mul, Subgroup.coe_mul, ha, hb]⟩
  · rintro _ _ ⟨a, ha⟩
    exact ⟨a⁻¹, by rw [map_inv, Subgroup.coe_inv, ha]⟩

/-- Kernel characterization of `envelopingActionHom` (`main.tex` lines 307–309): an element
$a \in A_X$ acts trivially on $X$ if and only if $a \in \mathrm{Soc}(A_X)$. -/
theorem envelopingSigma_eq_one_iff_mem_socle {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    envelopingSigma a = 1 ↔ a ∈ LeftBrace.socle (EnvelopingBrace X) := by
  classical
  rw [mem_socle_iff_forall_sigma]
  constructor
  · intro h b
    rw [sigma_envelopingBrace_apply, h]
    ext x
    rfl
  · intro h
    ext x
    have hbx := congr_arg (fun c : EnvelopingBrace X ↦ c.toFinsupp (envelopingSigma a x))
      (h (EnvelopingBrace.ofX x))
    rw [sigma_envelopingBrace_apply, EnvelopingBrace.toFinsupp_ofFinsupp,
      EnvelopingBrace.toFinsupp_ofX, Finsupp.domCongr_apply, Finsupp.equivMapDomain_single,
      Finsupp.single_eq_same, Finsupp.single_apply] at hbx
    split_ifs at hbx with hxx
    · exact hxx.symm
    · exact absurd hbx one_ne_zero

/-- Canonical group isomorphism $A(X)^\circ \cong G(X)$ between the adjoint group of the
structural brace $A(X) = A_X / \mathrm{Soc}(A_X)$ and the permutation group of $X$
(`main.tex` lines 305–309). -/
noncomputable def structuralAdjointEquivPermGroup (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    MulOpposite (StructuralBrace X) ≃* YangBaxter.CycleSet.permGroup X :=
  let toPermHom : MulOpposite (StructuralBrace X) →* YangBaxter.CycleSet.permGroup X :=
    { toFun := fun y ↦ Quotient.liftOn' y.unop.toQuotient
        (fun a ↦ envelopingActionHom X (MulOpposite.op a)) fun a b hab ↦ by
          rw [QuotientAddGroup.leftRel_apply, LeftBrace.mem_toAddSubgroup_iff,
            ← LeftBrace.inv_mul_mem_iff_neg_add_mem,
            ← envelopingSigma_eq_one_iff_mem_socle] at hab
          have hmul := envelopingActionHom_apply (MulOpposite.op (a⁻¹ * b))
          rw [MulOpposite.unop_op, hab, MulOpposite.op_mul, MulOpposite.op_inv, map_mul, map_inv,
            Subgroup.coe_mul, Subgroup.coe_inv, envelopingActionHom_apply,
            envelopingActionHom_apply, MulOpposite.unop_op, MulOpposite.unop_op,
            mul_inv_eq_one] at hmul
          exact Subtype.ext hmul.symm
      map_one' := by
        change envelopingActionHom X 1 = 1
        exact map_one _
      map_mul' := fun y₁ y₂ ↦ by
        rcases y₁ with ⟨q₁⟩
        rcases y₂ with ⟨q₂⟩
        refine Quotient.inductionOn₂' q₁ q₂ fun a b ↦ ?_
        change envelopingActionHom X (MulOpposite.op (b * a)) =
          envelopingActionHom X (MulOpposite.op a) * envelopingActionHom X (MulOpposite.op b)
        rw [MulOpposite.op_mul, map_mul] }
  MulEquiv.ofBijective toPermHom
    ⟨fun y₁ y₂ h ↦ by
      have h1 : toPermHom (y₁⁻¹ * y₂) = 1 := by
        rw [map_mul, map_inv, h, inv_mul_cancel]
      obtain ⟨a, ha⟩ := structuralQuotientHom_surjective (y₁⁻¹ * y₂).unop
      have h2 : toPermHom (MulOpposite.op (structuralQuotientHom a)) = 1 := by
        rwa [ha, MulOpposite.op_unop]
      have ha_soc : a ∈ LeftBrace.socle (EnvelopingBrace X) := by
        rw [← envelopingSigma_eq_one_iff_mem_socle]
        exact congr_arg Subtype.val h2
      have hq1 : structuralQuotientHom a = 1 :=
        structuralQuotientHom_eq_one_iff.mpr ha_soc
      have hy : y₁⁻¹ * y₂ = 1 := MulOpposite.unop_injective (ha.symm.trans hq1)
      exact eq_of_inv_mul_eq_one hy,
     fun g ↦ by
      obtain ⟨x, rfl⟩ := envelopingActionHom_surjective X g
      exact ⟨MulOpposite.op (structuralQuotientHom x.unop), rfl⟩⟩

/-- Evaluation of `structuralAdjointEquivPermGroup` on `MulOpposite.op (structuralQuotientHom a)`.
-/
@[simp, grind =] theorem structuralAdjointEquivPermGroup_op_mk {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (a : EnvelopingBrace X) :
    structuralAdjointEquivPermGroup X (MulOpposite.op (structuralQuotientHom a)) =
      ⟨envelopingSigma a, envelopingSigma_mem_permGroup a⟩ := rfl

/-- Eq. (11): the retraction cycle set homomorphism $\sigma : X \to A(X)$ obtained by composing
the canonical embedding $X \hookrightarrow A_X$ with the quotient morphism $A_X \to A(X)$. -/
noncomputable def retractionMap {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    YangBaxter.CycleSetHom X (StructuralBrace X) :=
  structuralQuotientHom.toCycleSetHom.comp ofXHom

/-- Evaluation of `retractionMap`. -/
@[simp, grind =] theorem retractionMap_apply {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x : X) :
    retractionMap x = structuralQuotientHom (EnvelopingBrace.ofX x) := rfl

/-- Two elements $x, y \in X$ have the same image under $\sigma : X \to A(X)$ if and only if
their left multiplication permutations $\sigma_x = \sigma_y$ coincide. -/
theorem retractionMap_eq_iff {X : Type*} [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] (x y : X) :
    retractionMap x = retractionMap y ↔
      YangBaxter.CycleSet.sigma x = YangBaxter.CycleSet.sigma y := by
  rw [retractionMap_apply, retractionMap_apply, structuralQuotientHom_apply,
    structuralQuotientHom_apply]
  have hiff : StructuralBrace.ofQuotient
      (LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) (EnvelopingBrace.ofX x)) =
      StructuralBrace.ofQuotient
        (LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) (EnvelopingBrace.ofX y)) ↔
      LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) (EnvelopingBrace.ofX x) =
        LeftBrace.Quotient.mk (LeftBrace.socle (EnvelopingBrace X)) (EnvelopingBrace.ofX y) :=
    Iff.rfl
  rw [hiff, LeftBrace.Quotient.mk_apply, LeftBrace.Quotient.mk_apply, QuotientAddGroup.eq,
    LeftBrace.mem_toAddSubgroup_iff, ← LeftBrace.inv_mul_mem_iff_neg_add_mem,
    ← envelopingSigma_eq_one_iff_mem_socle]
  have hmul := envelopingActionHom_apply
    (MulOpposite.op ((EnvelopingBrace.ofX x)⁻¹ * EnvelopingBrace.ofX y))
  rw [MulOpposite.unop_op, MulOpposite.op_mul, MulOpposite.op_inv, map_mul, map_inv,
    Subgroup.coe_mul, Subgroup.coe_inv, envelopingActionHom_apply, envelopingActionHom_apply,
    MulOpposite.unop_op, MulOpposite.unop_op, envelopingSigma_ofX, envelopingSigma_ofX] at hmul
  rw [← hmul, mul_inv_eq_one, eq_comm]

/-- The image of $\sigma : X \to A(X)$ generates the structural brace $A(X)$ as an additive
group (`main.tex` lines 311–315). -/
theorem addSubgroup_closure_range_retractionMap (X : Type*) [YangBaxter.CycleSet X]
    [YangBaxter.CycleSet.IsNondegenerate X] :
    AddSubgroup.closure (Set.range (retractionMap (X := X))) = ⊤ := by
  refine eq_top_iff.mpr fun z _ ↦ ?_
  obtain ⟨a, rfl⟩ := structuralQuotientHom_surjective z
  have ha : a = EnvelopingBrace.ofFinsupp a.toFinsupp := rfl
  rw [ha]
  refine a.toFinsupp.induction ?_ ?_
  · rw [show EnvelopingBrace.ofFinsupp (0 : X →₀ ℤ) = 0 from rfl, map_zero]
    exact zero_mem _
  · intro x n c _ _ ih
    have hsplit : EnvelopingBrace.ofFinsupp (Finsupp.single x n + c) =
        n • EnvelopingBrace.ofX x + EnvelopingBrace.ofFinsupp c := by
      rw [EnvelopingBrace.zsmul_ofX]
      rfl
    rw [hsplit, map_add, map_zsmul]
    exact add_mem
      (zsmul_mem (AddSubgroup.subset_closure (Set.mem_range.mpr ⟨x, rfl⟩)) n) ih

end StructuralBraceSection

end Papers.arxiv_2312_06691
