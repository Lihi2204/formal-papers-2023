module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta,
   "Set-theoretical solutions to the pentagon equation: a survey",
   arXiv:2312.16958 (cimart_16958.tex), https://arxiv.org/abs/2312.16958
   (Communications in Mathematics 33(3), 2025, DOI: https://doi.org/10.46298/cm.12763).
   Original paper copyright (c) 2023-2025 Marzia Mazzotta, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original author or
   copyright holders is implied. See README.md. -/

public import PaperLib.GroupTheory.Factorization.ZappaSzep
public import Mathlib.GroupTheory.SpecificGroups.Alternating
public import Papers.arxiv_2312_16958.Defs

/-!
# Group PE Solutions, Exact Factorizations, and Matched Products

This module formalizes the group-theoretic constructions, classifications, and matched products
of set-theoretical solutions to the pentagon equation from Section 1 of Marzia Mazzotta,
*Set-theoretical solutions to the pentagon equation: a survey* (`arXiv:2312.16958`,
`cimart_16958.tex`).

## Main declarations

- `zaBaskP1`, `zaBaskP2`, `zaBaskS`, `zaBaskR`, `zaBaskSEquiv`, `zaBaskREquiv`,
  `isPESolution_zaBaskS`, `isPESolution_zaBaskR`, `zaBaskREquiv_eq_oppositeEquiv_zaBaskSEquiv`,
  `ZaBaskRMul`, `zaBaskRMul_mulEquiv_leftZero_prod`,
  `ZaBaskSMul`, `zaBaskSMul_mulEquiv_leftZero_prod_op`, `zaBaskSMul_mulEquiv_leftZero_prod`,
  `zaBaskR_ne_swap_comp_zaBaskS_comp_swap`: Zakrzewski--Baaj--Skandalis bijective PE solutions on
  exact group factorizations $G = HK$, the left-group semigroup isomorphisms of their first
  components, the identity $r = s^{\mathrm{op}}$, and the $S_3$ counterexample to $r = \tau s \tau$.
- `kaseSol`: Kashaev--Sergeev subsemigroup construction of PE solutions.
- `IsCosetRepresentatives`, `isCosetRepresentatives_iff_rightCoset`, `groupNormalSol`,
  `groupSolKer`, `PESolution.isCosetRepresentatives_range_theta_one`,
  `PESolution.mem_groupSolKer_mul_theta_one`, `PESolution.theta_eq_inv_theta_one_mul`,
  `PESolution.group_classification`, `PESolution.bijective_toMap_iff_eq_kacTakesakiSol`,
  `existsUnique_bijective_group_peSolution`: complete classification of PE solutions on groups via
  normal subgroups and coset transversals, and uniqueness of the Kac--Takesaki solution among
  bijective solutions on groups.
- `isCosetRepresentatives_one_swap_alternatingGroup`, `symAltMu`, `symAltSol`: explicit PE
  solution on $\mathrm{Sym}(\mathrm{Fin}\,n)$ attached to the alternating group and a transposition.
- `IsMatchedSemigroupPair`, `MatchedProduct`, `MatchedQuadruple`,
  `MatchedQuadruple.matchedSol`: matched semigroups $S \bowtie T$ and the matched product
  $s \bowtie t$ of two PE solutions.
- `MatchThree`, `MatchTwo`, `matchExAlpha`, `matchExBeta`,
  `isMatchedQuadruple_matchThree_iff`, `matchExGamma0`, `matchExQuadruple0`,
  `matchExQuadruple0_matchedSol_cases`, `matchExGammaBad`,
  `not_associative_matchedProduct_matchExGammaBad`,
  `not_matchedQuadruple_matchExGammaBad`: sharp characterization, non-trivial witness, four-case
  formula, and counterexample on the three-element commutative idempotent monoid
  $\{1_S, x, y\}$.

## Source correspondence

References in `cimart_16958.tex`:
- Section 1, Example 1.3, `\label{exs_za_bask}` (lines 132--141):
  `zaBaskP1`, `zaBaskP2`, `zaBaskS`, `zaBaskR`, `zaBaskSEquiv`, `zaBaskREquiv`,
  `isPESolution_zaBaskS`, `isPESolution_zaBaskR`, `zaBaskREquiv_eq_oppositeEquiv_zaBaskSEquiv`,
  `ZaBaskRMul`, `zaBaskRMul_mulEquiv_leftZero_prod`, `ZaBaskSMul`,
  `zaBaskSMul_mulEquiv_leftZero_prod_op`, `zaBaskSMul_mulEquiv_leftZero_prod`,
  `zaBaskR_ne_swap_comp_zaBaskS_comp_swap`.
- Section 1, Proposition 1.4, `\label{prop_kase_costr}` (lines 148--155): `kaseSol`.
- Section 1, Theorem 1.5, `\label{teo_gruppi}` (lines 158--169) and Kac--Takesaki uniqueness
  (line 171): `IsCosetRepresentatives`, `isCosetRepresentatives_iff_rightCoset`, `groupNormalSol`,
  `groupSolKer`, `PESolution.isCosetRepresentatives_range_theta_one`,
  `PESolution.mem_groupSolKer_mul_theta_one`, `PESolution.theta_eq_inv_theta_one_mul`,
  `PESolution.group_classification`, `PESolution.bijective_toMap_iff_eq_kacTakesakiSol`,
  `existsUnique_bijective_group_peSolution`.
- Section 1, Example 1.6 (lines 176--184): `isCosetRepresentatives_one_swap_alternatingGroup`,
  `symAltMu`, `symAltSol`.
- Section 1, Definition 1.8 and Theorem 1.9, `\label{TeoMatch}` (lines 215--239):
  `IsMatchedSemigroupPair`, `MatchedProduct`, `MatchedQuadruple`, `MatchedQuadruple.matchedSol`.
- Section 1, Example 1.10, `\label{ex-match-quadr}` (lines 242--254):
  `MatchThree`, `MatchTwo`, `matchExAlpha`, `matchExBeta`, `isMatchedQuadruple_matchThree_iff`,
  `matchExGamma0`, `matchExQuadruple0`, `matchExQuadruple0_matchedSol_cases`, `matchExGammaBad`,
  `not_associative_matchedProduct_matchExGammaBad`, `not_matchedQuadruple_matchExGammaBad`.

## Formalization Notes

- Section 1, line 141 (following `\label{exs_za_bask}`): the paper writes $r = \tau \circ s \circ
  \tau$ in place of $r = s^{\mathrm{op}} = \tau \circ s^{-1} \circ \tau$. Indeed
  `zaBaskREquiv hHK = oppositeEquiv (zaBaskSEquiv hHK)` holds in full generality, while on
  $G = \mathrm{Sym}(\mathrm{Fin}\,3)$ with $H = A_3$ and $K = \langle (0\;1) \rangle$, one has
  $r \neq \tau \circ s \circ \tau$ (`zaBaskR_ne_swap_comp_zaBaskS_comp_swap`).
- Section 1, Example 1.10 (`\label{ex-match-quadr}`, lines 242--254): the paper claims that
  $(s, t, \alpha, \beta)$ is a matched quadruple for every idempotent endomorphism
  $\gamma \in \mathrm{End}(S)$ on $S = \{1_S, x, y\}$ with $xy = y$. In fact, it is a matched
  quadruple if and only if $\gamma = \mathrm{id}_S$ or
  $(\gamma(1_S) = 1_S \land \gamma(x) = y \land \gamma(y) = y)$
  (`isMatchedQuadruple_matchThree_iff`). For the idempotent monoid endomorphism
  $\gamma_{\mathrm{bad}}(1_S) = 1_S$, $\gamma_{\mathrm{bad}}(x) = x$,
  $\gamma_{\mathrm{bad}}(y) = x$ (`matchExGammaBad`), $S \bowtie T$ is not associative and the
  matched-quadruple axioms fail.
-/

@[expose] public section

namespace Papers.arxiv_2312_16958

/-! ### 1. Zakrzewski--Baaj--Skandalis Solutions on Exact Factorizations -/

section ZaBask
variable {G : Type*} [Group G] {H K : Subgroup G} (hHK : H.IsComplement' K)

/-- First projection $p_1 : G \to H$ of an exact factorization $G = HK$, coerced to $G$. -/
noncomputable def zaBaskP1 (x : G) : G := ((hHK.equiv x).1 : G)
lemma zaBaskP1_def (x : G) : zaBaskP1 hHK x = ((hHK.equiv x).1 : G) := rfl

/-- Membership of `zaBaskP1 hHK x` in `H`. -/
@[simp] lemma zaBaskP1_mem (x : G) : zaBaskP1 hHK x ∈ H := (hHK.equiv x).1.2

/-- Second projection $p_2 : G \to K$ of an exact factorization $G = HK$, coerced to $G$. -/
noncomputable def zaBaskP2 (x : G) : G := ((hHK.equiv x).2 : G)
lemma zaBaskP2_def (x : G) : zaBaskP2 hHK x = ((hHK.equiv x).2 : G) := rfl

/-- Membership of `zaBaskP2 hHK x` in `K`. -/
@[simp] lemma zaBaskP2_mem (x : G) : zaBaskP2 hHK x ∈ K := (hHK.equiv x).2.2

/-- Fundamental factorization identity $p_1(x) p_2(x) = x$. -/
@[simp, grind =] theorem zaBaskP1_mul_zaBaskP2 (x : G) :
    zaBaskP1 hHK x * zaBaskP2 hHK x = x :=
  hHK.equiv_fst_mul_equiv_snd x

private lemma zaBaskP1_eq_of_mul {h k x : G} (hh : h ∈ H) (hk : k ∈ K) (hmk : h * k = x) :
    zaBaskP1 hHK x = h := by
  have heq : hHK.equiv x = (⟨h, hh⟩, ⟨k, hk⟩) :=
    hHK.equiv.symm.injective <| by
      rw [hHK.equiv.symm_apply_apply, Subgroup.IsComplement.equiv_symm_apply]
      exact hmk.symm
  exact congrArg (fun p : H × K ↦ (p.1 : G)) heq

private lemma zaBaskP2_eq_of_mul {h k x : G} (hh : h ∈ H) (hk : k ∈ K) (hmk : h * k = x) :
    zaBaskP2 hHK x = k := by
  have heq : hHK.equiv x = (⟨h, hh⟩, ⟨k, hk⟩) :=
    hHK.equiv.symm.injective <| by
      rw [hHK.equiv.symm_apply_apply, Subgroup.IsComplement.equiv_symm_apply]
      exact hmk.symm
  exact congrArg (fun p : H × K ↦ (p.2 : G)) heq

@[simp, grind =] theorem zaBaskP1_of_mem_left {h : G} (hh : h ∈ H) : zaBaskP1 hHK h = h :=
  zaBaskP1_eq_of_mul hHK hh K.one_mem (mul_one h)

@[simp, grind =] theorem zaBaskP2_of_mem_left {h : G} (hh : h ∈ H) : zaBaskP2 hHK h = 1 :=
  zaBaskP2_eq_of_mul hHK hh K.one_mem (mul_one h)

@[simp, grind =] theorem zaBaskP1_of_mem_right {k : G} (hk : k ∈ K) : zaBaskP1 hHK k = 1 :=
  zaBaskP1_eq_of_mul hHK H.one_mem hk (one_mul k)

@[simp, grind =] theorem zaBaskP2_of_mem_right {k : G} (hk : k ∈ K) : zaBaskP2 hHK k = k :=
  zaBaskP2_eq_of_mul hHK H.one_mem hk (one_mul k)

@[simp, grind =] theorem zaBaskP1_mul_of_mem_left {h : G} (hh : h ∈ H) (x : G) :
    zaBaskP1 hHK (h * x) = h * zaBaskP1 hHK x :=
  zaBaskP1_eq_of_mul hHK (H.mul_mem hh (zaBaskP1_mem hHK x)) (zaBaskP2_mem hHK x) <| by
    rw [mul_assoc, zaBaskP1_mul_zaBaskP2]

@[simp, grind =] theorem zaBaskP2_mul_of_mem_left {h : G} (hh : h ∈ H) (x : G) :
    zaBaskP2 hHK (h * x) = zaBaskP2 hHK x :=
  zaBaskP2_eq_of_mul hHK (H.mul_mem hh (zaBaskP1_mem hHK x)) (zaBaskP2_mem hHK x) <| by
    rw [mul_assoc, zaBaskP1_mul_zaBaskP2]

@[simp, grind =] theorem zaBaskP1_mul_of_mem_right (x : G) {k : G} (hk : k ∈ K) :
    zaBaskP1 hHK (x * k) = zaBaskP1 hHK x :=
  zaBaskP1_eq_of_mul hHK (zaBaskP1_mem hHK x) (K.mul_mem (zaBaskP2_mem hHK x) hk) <| by
    rw [← mul_assoc, zaBaskP1_mul_zaBaskP2]

@[simp, grind =] theorem zaBaskP2_mul_of_mem_right (x : G) {k : G} (hk : k ∈ K) :
    zaBaskP2 hHK (x * k) = zaBaskP2 hHK x * k :=
  zaBaskP2_eq_of_mul hHK (zaBaskP1_mem hHK x) (K.mul_mem (zaBaskP2_mem hHK x) hk) <| by
    rw [← mul_assoc, zaBaskP1_mul_zaBaskP2]

/-- Zakrzewski--Baaj--Skandalis map $s(x, y) = (p_2(y p_1(x)^{-1}) x,\, y p_1(x)^{-1})$ on
$G \times G$. -/
noncomputable def zaBaskS (p : G × G) : G × G :=
  (zaBaskP2 hHK (p.2 * (zaBaskP1 hHK p.1)⁻¹) * p.1, p.2 * (zaBaskP1 hHK p.1)⁻¹)
lemma zaBaskS_def (p : G × G) :
    zaBaskS hHK p =
      (zaBaskP2 hHK (p.2 * (zaBaskP1 hHK p.1)⁻¹) * p.1, p.2 * (zaBaskP1 hHK p.1)⁻¹) := rfl
@[simp, grind =] lemma zaBaskS_apply (x y : G) :
    zaBaskS hHK (x, y) = (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x, y * (zaBaskP1 hHK x)⁻¹) :=
  rfl

/-- Zakrzewski--Baaj--Skandalis map $r(x, y) = (x p_1(p_2(x)^{-1} y),\, p_2(x)^{-1} y)$ on
$G \times G$. -/
noncomputable def zaBaskR (p : G × G) : G × G :=
  (p.1 * zaBaskP1 hHK ((zaBaskP2 hHK p.1)⁻¹ * p.2), (zaBaskP2 hHK p.1)⁻¹ * p.2)
lemma zaBaskR_def (p : G × G) :
    zaBaskR hHK p =
      (p.1 * zaBaskP1 hHK ((zaBaskP2 hHK p.1)⁻¹ * p.2), (zaBaskP2 hHK p.1)⁻¹ * p.2) := rfl
@[simp, grind =] lemma zaBaskR_apply (x y : G) :
    zaBaskR hHK (x, y) = (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y), (zaBaskP2 hHK x)⁻¹ * y) :=
  rfl

private lemma zaBaskR_zaBaskS_swap (x y : G) :
    Prod.swap (zaBaskR hHK (Prod.swap (zaBaskS hHK (x, y)))) = (x, y) := by
  simp only [zaBaskS_apply, zaBaskR_apply, Prod.swap_prod_mk]
  have h1 : (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ *
      (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x) = x := inv_mul_cancel_left _ _
  refine Prod.ext h1 ?_
  rw [h1, inv_mul_cancel_right]

private lemma zaBaskS_zaBaskR_swap (x y : G) :
    Prod.swap (zaBaskS hHK (Prod.swap (zaBaskR hHK (x, y)))) = (x, y) := by
  simp only [zaBaskR_apply, zaBaskS_apply, Prod.swap_prod_mk]
  have h2 : x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y) *
      (zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ = x := mul_inv_cancel_right _ _
  exact Prod.ext h2 (by rw [h2, mul_inv_cancel_left])

/-- Bijective Zakrzewski--Baaj--Skandalis equivalence
$s(x, y) = (p_2(y p_1(x)^{-1}) x,\, y p_1(x)^{-1})$ on $G \times G$. -/
noncomputable def zaBaskSEquiv : (G × G) ≃ (G × G) where
  toFun := zaBaskS hHK
  invFun p := Prod.swap (zaBaskR hHK (Prod.swap p))
  left_inv p := by exact zaBaskR_zaBaskS_swap hHK p.1 p.2
  right_inv p := by
    have h := zaBaskS_zaBaskR_swap hHK p.2 p.1
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

@[simp, grind =] lemma zaBaskSEquiv_apply (p : G × G) :
    zaBaskSEquiv hHK p = zaBaskS hHK p := rfl
@[simp, grind =] lemma zaBaskSEquiv_symm_apply (p : G × G) :
    (zaBaskSEquiv hHK).symm p = Prod.swap (zaBaskR hHK (Prod.swap p)) := rfl

/-- Bijective Zakrzewski--Baaj--Skandalis equivalence
$r(x, y) = (x p_1(p_2(x)^{-1} y),\, p_2(x)^{-1} y)$ on $G \times G$. -/
noncomputable def zaBaskREquiv : (G × G) ≃ (G × G) where
  toFun := zaBaskR hHK
  invFun p := Prod.swap (zaBaskS hHK (Prod.swap p))
  left_inv p := by exact zaBaskS_zaBaskR_swap hHK p.1 p.2
  right_inv p := by
    have h := zaBaskR_zaBaskS_swap hHK p.2 p.1
    exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

@[simp, grind =] lemma zaBaskREquiv_apply (p : G × G) :
    zaBaskREquiv hHK p = zaBaskR hHK p := rfl
@[simp, grind =] lemma zaBaskREquiv_symm_apply (p : G × G) :
    (zaBaskREquiv hHK).symm p = Prod.swap (zaBaskS hHK (Prod.swap p)) := rfl

/-- The Zakrzewski--Baaj--Skandalis equivalence `zaBaskREquiv hHK` is the opposite PE solution of
`zaBaskSEquiv hHK`: $r = s^{\mathrm{op}} = \tau \circ s^{-1} \circ \tau$. -/
theorem zaBaskREquiv_eq_oppositeEquiv_zaBaskSEquiv :
    zaBaskREquiv hHK = oppositeEquiv (zaBaskSEquiv hHK) := by
  ext ⟨x, y⟩ <;> rfl

/-- The Zakrzewski--Baaj--Skandalis equivalence `zaBaskSEquiv hHK` is the opposite PE solution of
`zaBaskREquiv hHK`: $s = r^{\mathrm{op}}$. -/
theorem zaBaskSEquiv_eq_oppositeEquiv_zaBaskREquiv :
    zaBaskSEquiv hHK = oppositeEquiv (zaBaskREquiv hHK) := by
  rw [zaBaskREquiv_eq_oppositeEquiv_zaBaskSEquiv, oppositeEquiv_oppositeEquiv]

private lemma zaBaskR_decomp (x y : G) :
    x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y) =
      (zaBaskP1 hHK x * zaBaskP1 hHK y) *
        (zaBaskP2 hHK y * (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹) := by
  have hp1_id : zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y) =
      (zaBaskP2 hHK x)⁻¹ * y * (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ :=
    eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK _)
  have hx : x * (zaBaskP2 hHK x)⁻¹ = zaBaskP1 hHK x :=
    (eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK x)).symm
  rw [hp1_id]
  calc
    x * ((zaBaskP2 hHK x)⁻¹ * y * (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹)
        = (x * (zaBaskP2 hHK x)⁻¹) * y * (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ := by
          simp only [mul_assoc]
    _ = zaBaskP1 hHK x * (zaBaskP1 hHK y * zaBaskP2 hHK y) *
          (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ := by
          rw [hx, zaBaskP1_mul_zaBaskP2]
    _ = _ := by simp only [mul_assoc]

private lemma zaBaskR_mul_p2 (x y : G) :
    zaBaskP2 hHK (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)) =
      zaBaskP2 hHK y * (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ :=
  zaBaskP2_eq_of_mul hHK (H.mul_mem (zaBaskP1_mem hHK x) (zaBaskP1_mem hHK y))
    (K.mul_mem (zaBaskP2_mem hHK y) (K.inv_mem (zaBaskP2_mem hHK _)))
    (zaBaskR_decomp hHK x y).symm

private lemma zaBaskR_assoc_p1 (x y z : G) :
    zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * (y * zaBaskP1 hHK ((zaBaskP2 hHK y)⁻¹ * z))) =
      zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y) *
        zaBaskP1 hHK (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y) * ((zaBaskP2 hHK y)⁻¹ * z)) := by
  set p := (zaBaskP2 hHK x)⁻¹ * (y * zaBaskP1 hHK ((zaBaskP2 hHK y)⁻¹ * z))
  set a := zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)
  set q := zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y) * ((zaBaskP2 hHK y)⁻¹ * z)
  have hprod : (a * zaBaskP1 hHK q) * (zaBaskP2 hHK q * (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹) =
      p := by
    have hz : zaBaskP2 hHK y * zaBaskP1 hHK ((zaBaskP2 hHK y)⁻¹ * z) =
        z * (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹ := by
      have h1 := eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))
      simp only [h1, mul_assoc, mul_inv_cancel_left]
    calc
      (a * zaBaskP1 hHK q) * (zaBaskP2 hHK q * (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹)
          = a * (zaBaskP1 hHK q * zaBaskP2 hHK q) *
              (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹ := by simp only [mul_assoc]
      _ = (a * zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y)) * ((zaBaskP2 hHK y)⁻¹ * z) *
            (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹ := by
            rw [zaBaskP1_mul_zaBaskP2]; simp only [q, mul_assoc]
      _ = (zaBaskP2 hHK x)⁻¹ * y * ((zaBaskP2 hHK y)⁻¹ * z) *
            (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹ := by rw [zaBaskP1_mul_zaBaskP2]
      _ = (zaBaskP2 hHK x)⁻¹ * ((y * (zaBaskP2 hHK y)⁻¹) *
            (z * (zaBaskP2 hHK ((zaBaskP2 hHK y)⁻¹ * z))⁻¹)) := by simp only [mul_assoc]
      _ = p := by rw [← hz]; simp only [p, mul_assoc, inv_mul_cancel_left]
  exact zaBaskP1_eq_of_mul hHK (H.mul_mem (zaBaskP1_mem hHK _) (zaBaskP1_mem hHK _))
    (K.mul_mem (zaBaskP2_mem hHK _) (K.inv_mem (zaBaskP2_mem hHK _))) hprod

/-- The Zakrzewski--Baaj--Skandalis map `zaBaskR hHK` is a set-theoretical PE solution on $G$. -/
theorem isPESolution_zaBaskR : IsPESolution (zaBaskR hHK) := by
  rw [isPESolution_iff_forall]
  intro x y z
  simp only [YangBaxter.map12_apply, YangBaxter.map13_apply, YangBaxter.map23_apply, zaBaskR_apply]
  have harg : (zaBaskP2 hHK (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)))⁻¹ * z =
      zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y) * ((zaBaskP2 hHK y)⁻¹ * z) := by
    rw [zaBaskR_mul_p2, mul_inv_rev, inv_inv, mul_assoc]
  have hcancel : (zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y))⁻¹ *
      ((zaBaskP2 hHK (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)))⁻¹ * z) =
      (zaBaskP2 hHK y)⁻¹ * z := by
    rw [harg, inv_mul_cancel_left]
  refine Prod.ext ?_ (Prod.ext ?_ hcancel)
  · rw [zaBaskR_assoc_p1, harg, mul_assoc]
  · dsimp only
    rw [harg, inv_mul_cancel_left, mul_assoc]

/-- The Zakrzewski--Baaj--Skandalis map `zaBaskS hHK` is a set-theoretical PE solution on $G$. -/
theorem isPESolution_zaBaskS : IsPESolution (zaBaskS hHK) := by
  have hR : IsPESolution (zaBaskREquiv hHK) := isPESolution_zaBaskR hHK
  rw [zaBaskREquiv_eq_oppositeEquiv_zaBaskSEquiv, ← isPESolution_oppositeEquiv_iff] at hR
  exact hR

end ZaBask

/-- Wrapper equipping $G$ with the associative left-group operation
$x \star_r y := x p_1(p_2(x)^{-1} y)$ from the first component of `zaBaskR hHK`. -/
structure ZaBaskRMul {G : Type*} [Group G] {H K : Subgroup G} (hHK : H.IsComplement' K) where
  /-- The underlying element of $G$. -/
  val : G

namespace ZaBaskRMul
section
variable {G : Type*} [Group G] {H K : Subgroup G} (hHK : H.IsComplement' K)

/-- Canonical bijection `ZaBaskRMul hHK ≃ G`. -/
def equiv : ZaBaskRMul hHK ≃ G := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equiv_apply (x : ZaBaskRMul hHK) : equiv hHK x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply (x : G) : (equiv hHK).symm x = ⟨x⟩ := rfl
@[ext] lemma ext {x y : ZaBaskRMul hHK} (h : x.val = y.val) : x = y :=
  (equiv hHK).injective h

/-- Multiplication $x \star_r y := x p_1(p_2(x)^{-1} y)$ on `ZaBaskRMul hHK`. -/
noncomputable instance instMul : Mul (ZaBaskRMul hHK) where
  mul x y := ⟨x.val * zaBaskP1 hHK ((zaBaskP2 hHK x.val)⁻¹ * y.val)⟩
@[simp, grind =] lemma val_mul (x y : ZaBaskRMul hHK) :
    (x * y).val = x.val * zaBaskP1 hHK ((zaBaskP2 hHK x.val)⁻¹ * y.val) := rfl

private lemma leftZero_prod_mul_formula (k₁ k₂ : K) (h₁ h₂ : H) :
    ((k₁ : G) * zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G))) *
        zaBaskP1 hHK ((zaBaskP2 hHK ((k₁ : G) * zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G))))⁻¹ *
          ((k₂ : G) * zaBaskP1 hHK ((k₂ : G)⁻¹ * (h₂ : G)))) =
      (k₁ : G) * zaBaskP1 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G))) := by
  have hp1_val : ∀ (k : K) (h : H),
      (k : G) * zaBaskP1 hHK ((k : G)⁻¹ * (h : G)) =
        (h : G) * (zaBaskP2 hHK ((k : G)⁻¹ * (h : G)))⁻¹ := fun k h ↦ by
    have hp1 : zaBaskP1 hHK ((k : G)⁻¹ * (h : G)) =
        (k : G)⁻¹ * (h : G) * (zaBaskP2 hHK ((k : G)⁻¹ * (h : G)))⁻¹ :=
      eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK _)
    rw [hp1, ← mul_assoc (k : G), ← mul_assoc (k : G), mul_inv_cancel, one_mul]
  rw [hp1_val k₁ h₁]
  have hp2_lhs : zaBaskP2 hHK ((h₁ : G) * (zaBaskP2 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹) =
      (zaBaskP2 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ :=
    zaBaskP2_eq_of_mul hHK h₁.2 (K.inv_mem (zaBaskP2_mem hHK _)) rfl
  rw [hp2_lhs, inv_inv]
  have hr : ((zaBaskP2 hHK ((k₁ : G)⁻¹ * (h₁ : G))) *
      ((k₂ : G) * zaBaskP1 hHK ((k₂ : G)⁻¹ * (h₂ : G)))) =
      ((zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ *
        zaBaskP1 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G)))) *
      (zaBaskP2 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G))) *
        (zaBaskP2 hHK ((k₂ : G)⁻¹ * (h₂ : G)))⁻¹) := by
    rw [hp1_val k₂ h₂]
    have hq : zaBaskP2 hHK ((k₁ : G)⁻¹ * (h₁ : G)) =
        (zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ * ((k₁ : G)⁻¹ * (h₁ : G)) :=
      eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK _)
    rw [hq]
    calc
      (zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ * ((k₁ : G)⁻¹ * (h₁ : G)) *
          ((h₂ : G) * (zaBaskP2 hHK ((k₂ : G)⁻¹ * (h₂ : G)))⁻¹)
          = (zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ *
              ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G))) *
              (zaBaskP2 hHK ((k₂ : G)⁻¹ * (h₂ : G)))⁻¹ := by simp only [mul_assoc]
      _ = (zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ *
            (zaBaskP1 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G))) *
              zaBaskP2 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G)))) *
            (zaBaskP2 hHK ((k₂ : G)⁻¹ * (h₂ : G)))⁻¹ := by rw [zaBaskP1_mul_zaBaskP2]
      _ = _ := by simp only [mul_assoc]
  have hp1_arg : zaBaskP1 hHK (zaBaskP2 hHK ((k₁ : G)⁻¹ * (h₁ : G)) *
      ((k₂ : G) * zaBaskP1 hHK ((k₂ : G)⁻¹ * (h₂ : G)))) =
      (zaBaskP1 hHK ((k₁ : G)⁻¹ * (h₁ : G)))⁻¹ *
        zaBaskP1 hHK ((k₁ : G)⁻¹ * ((h₁ : G) * (h₂ : G))) :=
    zaBaskP1_eq_of_mul hHK (H.mul_mem (H.inv_mem (zaBaskP1_mem hHK _)) (zaBaskP1_mem hHK _))
      (K.mul_mem (zaBaskP2_mem hHK _) (K.inv_mem (zaBaskP2_mem hHK _))) hr.symm
  rw [hp1_arg, ← hp1_val k₁ h₁, mul_assoc, mul_inv_cancel_left]

private lemma zaBaskRMul_assoc (x y z : G) :
    (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)) *
        zaBaskP1 hHK ((zaBaskP2 hHK (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)))⁻¹ * z) =
      x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * (y * zaBaskP1 hHK ((zaBaskP2 hHK y)⁻¹ * z))) := by
  have harg : (zaBaskP2 hHK (x * zaBaskP1 hHK ((zaBaskP2 hHK x)⁻¹ * y)))⁻¹ * z =
      zaBaskP2 hHK ((zaBaskP2 hHK x)⁻¹ * y) * ((zaBaskP2 hHK y)⁻¹ * z) := by
    rw [zaBaskR_mul_p2, mul_inv_rev, inv_inv, mul_assoc]
  rw [harg, mul_assoc, ← zaBaskR_assoc_p1 hHK x y z]

/-- Semigroup structure on `ZaBaskRMul hHK` with $x \star_r y = x p_1(p_2(x)^{-1} y)$. -/
noncomputable instance instSemigroup : Semigroup (ZaBaskRMul hHK) where
  mul := (· * ·)
  mul_assoc x y z := by exact ext hHK (zaBaskRMul_assoc hHK x.val y.val z.val)

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup K × H ≃* ZaBaskRMul hHK` given by
$(k, h) \mapsto k p_1(k^{-1} h)$. -/
noncomputable def mulEquivLeftZeroProd :
    Semigroup.LeftZeroSemigroup K × H ≃* ZaBaskRMul hHK where
  toFun p := ⟨(p.1.val : G) * zaBaskP1 hHK ((p.1.val : G)⁻¹ * (p.2 : G))⟩
  invFun x :=
    (⟨⟨(zaBaskP2 hHK x.val⁻¹)⁻¹, K.inv_mem (zaBaskP2_mem hHK x.val⁻¹)⟩⟩,
      ⟨zaBaskP1 hHK x.val, zaBaskP1_mem hHK x.val⟩)
  left_inv := by
    rintro ⟨⟨k⟩, h⟩
    have hp1_val : (k : G) * zaBaskP1 hHK ((k : G)⁻¹ * (h : G)) =
        (h : G) * (zaBaskP2 hHK ((k : G)⁻¹ * (h : G)))⁻¹ := by
      have hp1 := eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK ((k : G)⁻¹ * (h : G)))
      rw [hp1, ← mul_assoc (k : G), ← mul_assoc (k : G), mul_inv_cancel, one_mul]
    have hp2_inv : zaBaskP2 hHK (((k : G) * zaBaskP1 hHK ((k : G)⁻¹ * (h : G)))⁻¹) =
        (k : G)⁻¹ :=
      zaBaskP2_eq_of_mul hHK (H.inv_mem (zaBaskP1_mem hHK _)) (K.inv_mem k.2)
        (mul_inv_rev _ _).symm
    have hp1_res : zaBaskP1 hHK ((k : G) * zaBaskP1 hHK ((k : G)⁻¹ * (h : G))) = (h : G) := by
      rw [hp1_val]; exact zaBaskP1_eq_of_mul hHK h.2 (K.inv_mem (zaBaskP2_mem hHK _)) rfl
    refine Prod.ext (Semigroup.LeftZeroSemigroup.ext (Subtype.ext ?_)) (Subtype.ext hp1_res)
    change (zaBaskP2 hHK (((k : G) * zaBaskP1 hHK ((k : G)⁻¹ * (h : G)))⁻¹))⁻¹ = (k : G)
    rw [hp2_inv, inv_inv]
  right_inv := by
    rintro ⟨x⟩
    refine ext hHK ?_
    have hprod : zaBaskP2 hHK x⁻¹ * zaBaskP1 hHK x =
        (zaBaskP1 hHK x⁻¹)⁻¹ * (zaBaskP2 hHK x)⁻¹ := by
      have h1 : zaBaskP2 hHK x⁻¹ = (zaBaskP1 hHK x⁻¹)⁻¹ * x⁻¹ :=
        eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK x⁻¹)
      have h2 : x⁻¹ * zaBaskP1 hHK x = (zaBaskP2 hHK x)⁻¹ := by
        calc
          x⁻¹ * zaBaskP1 hHK x = (zaBaskP1 hHK x * zaBaskP2 hHK x)⁻¹ * zaBaskP1 hHK x := by
            rw [zaBaskP1_mul_zaBaskP2]
          _ = (zaBaskP2 hHK x)⁻¹ * ((zaBaskP1 hHK x)⁻¹ * zaBaskP1 hHK x) := by
            rw [mul_inv_rev, mul_assoc]
          _ = (zaBaskP2 hHK x)⁻¹ := by rw [inv_mul_cancel, mul_one]
      rw [h1, mul_assoc, h2]
    have hp1_eq : zaBaskP1 hHK (((zaBaskP2 hHK x⁻¹)⁻¹)⁻¹ * zaBaskP1 hHK x) =
        (zaBaskP1 hHK x⁻¹)⁻¹ := by
      rw [inv_inv]
      exact zaBaskP1_eq_of_mul hHK (H.inv_mem (zaBaskP1_mem hHK x⁻¹))
        (K.inv_mem (zaBaskP2_mem hHK x)) hprod.symm
    change (zaBaskP2 hHK x⁻¹)⁻¹ * zaBaskP1 hHK (((zaBaskP2 hHK x⁻¹)⁻¹)⁻¹ * zaBaskP1 hHK x) = x
    rw [hp1_eq, ← mul_inv_rev, zaBaskP1_mul_zaBaskP2, inv_inv]
  map_mul' p q := by
    refine ext hHK ?_
    change ((p.1 * q.1).val : G) *
        zaBaskP1 hHK (((p.1 * q.1).val : G)⁻¹ * ((p.2 * q.2 : H) : G)) =
      ((p.1.val : G) * zaBaskP1 hHK ((p.1.val : G)⁻¹ * (p.2 : G))) *
        zaBaskP1 hHK ((zaBaskP2 hHK ((p.1.val : G) *
          zaBaskP1 hHK ((p.1.val : G)⁻¹ * (p.2 : G))))⁻¹ *
          ((q.1.val : G) * zaBaskP1 hHK ((q.1.val : G)⁻¹ * (q.2 : G))))
    simp only [Semigroup.LeftZeroSemigroup.mul_eq, Subgroup.coe_mul]
    exact (leftZero_prod_mul_formula hHK p.1.val q.1.val p.2 q.2).symm

end
end ZaBaskRMul

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup K × H ≃* ZaBaskRMul hHK` given by
$(k, h) \mapsto k p_1(k^{-1} h)$. -/
noncomputable abbrev zaBaskRMul_mulEquiv_leftZero_prod {G : Type*} [Group G] {H K : Subgroup G}
    (hHK : H.IsComplement' K) : Semigroup.LeftZeroSemigroup K × H ≃* ZaBaskRMul hHK :=
  ZaBaskRMul.mulEquivLeftZeroProd hHK

/-- Wrapper equipping $G$ with the associative left-group operation
$x \star_s y := p_2(y p_1(x)^{-1}) x$ from the first component of `zaBaskS hHK`. -/
structure ZaBaskSMul {G : Type*} [Group G] {H K : Subgroup G} (hHK : H.IsComplement' K) where
  /-- The underlying element of $G$. -/
  val : G

namespace ZaBaskSMul
section
variable {G : Type*} [Group G] {H K : Subgroup G} (hHK : H.IsComplement' K)

/-- Canonical bijection `ZaBaskSMul hHK ≃ G`. -/
def equiv : ZaBaskSMul hHK ≃ G := ⟨val, mk, fun ⟨_⟩ ↦ rfl, fun _ ↦ rfl⟩
@[simp, grind =] lemma equiv_apply (x : ZaBaskSMul hHK) : equiv hHK x = x.val := rfl
@[simp, grind =] lemma equiv_symm_apply (x : G) : (equiv hHK).symm x = ⟨x⟩ := rfl
@[ext] lemma ext {x y : ZaBaskSMul hHK} (h : x.val = y.val) : x = y :=
  (equiv hHK).injective h

/-- Multiplication $x \star_s y := p_2(y p_1(x)^{-1}) x$ on `ZaBaskSMul hHK`. -/
noncomputable instance instMul : Mul (ZaBaskSMul hHK) where
  mul x y := ⟨zaBaskP2 hHK (y.val * (zaBaskP1 hHK x.val)⁻¹) * x.val⟩
@[simp, grind =] lemma val_mul (x y : ZaBaskSMul hHK) :
    (x * y).val = zaBaskP2 hHK (y.val * (zaBaskP1 hHK x.val)⁻¹) * x.val := rfl

private lemma left_inv_zaBaskS_decomp (x y : G) :
    zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x =
      ((zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ * zaBaskP1 hHK y) *
        (zaBaskP2 hHK y * zaBaskP2 hHK x) := by
  have hp2 : zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) =
      (zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ * (y * (zaBaskP1 hHK x)⁻¹) :=
    eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK _)
  have hx : (zaBaskP1 hHK x)⁻¹ * x = zaBaskP2 hHK x :=
    (eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK x)).symm
  rw [hp2]
  calc
    (zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ * (y * (zaBaskP1 hHK x)⁻¹) * x
        = (zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ * (y * ((zaBaskP1 hHK x)⁻¹ * x)) := by
          simp only [mul_assoc]
    _ = (zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ *
          (zaBaskP1 hHK y * zaBaskP2 hHK y * zaBaskP2 hHK x) := by rw [hx, zaBaskP1_mul_zaBaskP2]
    _ = _ := by simp only [mul_assoc]

private lemma zaBaskS_mul_p1 (x y : G) :
    zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x) =
      (zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹))⁻¹ * zaBaskP1 hHK y :=
  zaBaskP1_eq_of_mul hHK (H.mul_mem (H.inv_mem (zaBaskP1_mem hHK _)) (zaBaskP1_mem hHK y))
    (K.mul_mem (zaBaskP2_mem hHK y) (zaBaskP2_mem hHK x))
    (left_inv_zaBaskS_decomp hHK x y).symm

private lemma mul_op_formula (h₁ h₂ : H) (k₁ k₂ : Kᵐᵒᵖ) :
    zaBaskP2 hHK ((zaBaskP2 hHK ((k₂.unop : G) * (h₂ : G)⁻¹) * (h₂ : G)) *
        (zaBaskP1 hHK (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹) * (h₁ : G)))⁻¹) *
      (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹) * (h₁ : G)) =
      zaBaskP2 hHK (((k₁ * k₂).unop : G) * (h₁ : G)⁻¹) * (h₁ : G) := by
  have hp2_val : ∀ (h : H) (k : K),
      zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G) =
        (zaBaskP1 hHK ((k : G) * (h : G)⁻¹))⁻¹ * (k : G) := fun h k ↦ by
    have hp2 := eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK ((k : G) * (h : G)⁻¹))
    rw [hp2, mul_assoc, mul_assoc (k : G), inv_mul_cancel, mul_one]
  have hp1_p2 : ∀ (h : H) (k : K),
      zaBaskP1 hHK (zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G)) =
        (zaBaskP1 hHK ((k : G) * (h : G)⁻¹))⁻¹ := fun h k ↦ by
    rw [hp2_val]; exact zaBaskP1_eq_of_mul hHK (H.inv_mem (zaBaskP1_mem hHK _)) k.2 rfl
  rw [hp1_p2, inv_inv, hp2_val h₂ k₂.unop]
  have hr : ((zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ * (k₂.unop : G)) *
      zaBaskP1 hHK ((k₁.unop : G) * (h₁ : G)⁻¹) =
      ((zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ *
        zaBaskP1 hHK ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹)) *
      (zaBaskP2 hHK ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹) *
        (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))⁻¹) := by
    have h1 : (k₂.unop : G) * zaBaskP1 hHK ((k₁.unop : G) * (h₁ : G)⁻¹) =
        (k₂.unop : G) * ((k₁.unop : G) * (h₁ : G)⁻¹) *
          (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))⁻¹ := by
      have hp1 := eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))
      rw [hp1, ← mul_assoc]
    calc
      ((zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ * (k₂.unop : G)) *
          zaBaskP1 hHK ((k₁.unop : G) * (h₁ : G)⁻¹)
          = (zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ *
              ((k₂.unop : G) * zaBaskP1 hHK ((k₁.unop : G) * (h₁ : G)⁻¹)) := by
            simp only [mul_assoc]
      _ = (zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ *
            ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹) *
            (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))⁻¹ := by
            rw [h1]; simp only [mul_assoc]
      _ = (zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ *
            (zaBaskP1 hHK ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹) *
              zaBaskP2 hHK ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹)) *
            (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))⁻¹ := by rw [zaBaskP1_mul_zaBaskP2]
      _ = _ := by simp only [mul_assoc]
  have hp2_arg : zaBaskP2 hHK (((zaBaskP1 hHK ((k₂.unop : G) * (h₂ : G)⁻¹))⁻¹ * (k₂.unop : G)) *
      zaBaskP1 hHK ((k₁.unop : G) * (h₁ : G)⁻¹)) =
      zaBaskP2 hHK ((k₂.unop : G) * (k₁.unop : G) * (h₁ : G)⁻¹) *
        (zaBaskP2 hHK ((k₁.unop : G) * (h₁ : G)⁻¹))⁻¹ :=
    zaBaskP2_eq_of_mul hHK (H.mul_mem (H.inv_mem (zaBaskP1_mem hHK _)) (zaBaskP1_mem hHK _))
      (K.mul_mem (zaBaskP2_mem hHK _) (K.inv_mem (zaBaskP2_mem hHK _))) hr.symm
  rw [hp2_arg, mul_assoc, inv_mul_cancel_left]
  rfl

private lemma zaBaskSMul_assoc (x y z : G) :
    zaBaskP2 hHK (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹) *
        (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x) =
      zaBaskP2 hHK ((zaBaskP2 hHK (z * (zaBaskP1 hHK y)⁻¹) * y) * (zaBaskP1 hHK x)⁻¹) * x := by
  have hp1_xy : (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹ =
      (zaBaskP1 hHK y)⁻¹ * zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹) := by
    rw [zaBaskS_mul_p1, mul_inv_rev, inv_inv]
  have harg : z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹ =
      (z * (zaBaskP1 hHK y)⁻¹) * zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹) := by
    rw [hp1_xy, mul_assoc]
  set p := (zaBaskP2 hHK (z * (zaBaskP1 hHK y)⁻¹) * y) * (zaBaskP1 hHK x)⁻¹
  have hp_eq : p =
      ((zaBaskP1 hHK (z * (zaBaskP1 hHK y)⁻¹))⁻¹ *
        zaBaskP1 hHK (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹)) *
      (zaBaskP2 hHK (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹) *
        zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹)) := by
    have h1 : zaBaskP2 hHK (z * (zaBaskP1 hHK y)⁻¹) =
        (zaBaskP1 hHK (z * (zaBaskP1 hHK y)⁻¹))⁻¹ * (z * (zaBaskP1 hHK y)⁻¹) :=
      eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK _)
    calc
      p = (zaBaskP1 hHK (z * (zaBaskP1 hHK y)⁻¹))⁻¹ *
            ((z * (zaBaskP1 hHK y)⁻¹) * (y * (zaBaskP1 hHK x)⁻¹)) := by
            simp only [p, h1, mul_assoc]
      _ = (zaBaskP1 hHK (z * (zaBaskP1 hHK y)⁻¹))⁻¹ *
            (((z * (zaBaskP1 hHK y)⁻¹) * zaBaskP1 hHK (y * (zaBaskP1 hHK x)⁻¹)) *
              zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹)) := by
            conv_lhs => rw [← zaBaskP1_mul_zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹)]
            simp only [mul_assoc]
      _ = (zaBaskP1 hHK (z * (zaBaskP1 hHK y)⁻¹))⁻¹ *
            (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹ *
              zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹)) := by rw [← harg]
      _ = _ := by
            conv_lhs => rw [← zaBaskP1_mul_zaBaskP2 hHK
              (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹)]
            simp only [mul_assoc]
  have hp2_p : zaBaskP2 hHK p =
      zaBaskP2 hHK (z * (zaBaskP1 hHK (zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) * x))⁻¹) *
        zaBaskP2 hHK (y * (zaBaskP1 hHK x)⁻¹) :=
    zaBaskP2_eq_of_mul hHK (H.mul_mem (H.inv_mem (zaBaskP1_mem hHK _)) (zaBaskP1_mem hHK _))
      (K.mul_mem (zaBaskP2_mem hHK _) (zaBaskP2_mem hHK _)) hp_eq.symm
  rw [← mul_assoc, ← hp2_p]

/-- Semigroup structure on `ZaBaskSMul hHK` with $x \star_s y = p_2(y p_1(x)^{-1}) x$. -/
noncomputable instance instSemigroup : Semigroup (ZaBaskSMul hHK) where
  mul := (· * ·)
  mul_assoc x y z := by exact ext hHK (zaBaskSMul_assoc hHK x.val y.val z.val)

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup H × Kᵐᵒᵖ ≃* ZaBaskSMul hHK` given by
$(h, k) \mapsto p_2(k_{\mathrm{unop}} h^{-1}) h$. -/
noncomputable def mulEquivLeftZeroProdOp :
    Semigroup.LeftZeroSemigroup H × Kᵐᵒᵖ ≃* ZaBaskSMul hHK where
  toFun p := ⟨zaBaskP2 hHK ((p.2.unop : G) * (p.1.val : G)⁻¹) * (p.1.val : G)⟩
  invFun x :=
    (⟨⟨(zaBaskP1 hHK x.val⁻¹)⁻¹, H.inv_mem (zaBaskP1_mem hHK x.val⁻¹)⟩⟩,
      MulOpposite.op ⟨zaBaskP2 hHK x.val, zaBaskP2_mem hHK x.val⟩)
  left_inv := by
    rintro ⟨⟨h⟩, ⟨k⟩⟩
    have hp2_val : zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G) =
        (zaBaskP1 hHK ((k : G) * (h : G)⁻¹))⁻¹ * (k : G) := by
      have hp2 := eq_inv_mul_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK ((k : G) * (h : G)⁻¹))
      rw [hp2, mul_assoc, mul_assoc (k : G), inv_mul_cancel, mul_one]
    have hp1_inv : zaBaskP1 hHK ((zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G))⁻¹) =
        (h : G)⁻¹ :=
      zaBaskP1_eq_of_mul hHK (H.inv_mem h.2) (K.inv_mem (zaBaskP2_mem hHK _))
        (mul_inv_rev _ _).symm
    have hp2_res : zaBaskP2 hHK (zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G)) = (k : G) := by
      rw [hp2_val]; exact zaBaskP2_eq_of_mul hHK (H.inv_mem (zaBaskP1_mem hHK _)) k.2 rfl
    refine Prod.ext (Semigroup.LeftZeroSemigroup.ext (Subtype.ext ?_))
      (congrArg MulOpposite.op (Subtype.ext hp2_res))
    change (zaBaskP1 hHK ((zaBaskP2 hHK ((k : G) * (h : G)⁻¹) * (h : G))⁻¹))⁻¹ = (h : G)
    rw [hp1_inv, inv_inv]
  right_inv := by
    rintro ⟨x⟩
    refine ext hHK ?_
    have hprod : zaBaskP2 hHK x * zaBaskP1 hHK x⁻¹ =
        (zaBaskP1 hHK x)⁻¹ * (zaBaskP2 hHK x⁻¹)⁻¹ := by
      have h1 : zaBaskP2 hHK x * x⁻¹ = (zaBaskP1 hHK x)⁻¹ := by
        calc
          zaBaskP2 hHK x * x⁻¹ = zaBaskP2 hHK x * (zaBaskP1 hHK x * zaBaskP2 hHK x)⁻¹ := by
            rw [zaBaskP1_mul_zaBaskP2]
          _ = (zaBaskP2 hHK x * (zaBaskP2 hHK x)⁻¹) * (zaBaskP1 hHK x)⁻¹ := by
            rw [mul_inv_rev, mul_assoc]
          _ = (zaBaskP1 hHK x)⁻¹ := by rw [mul_inv_cancel, one_mul]
      have h2 : zaBaskP1 hHK x⁻¹ = x⁻¹ * (zaBaskP2 hHK x⁻¹)⁻¹ :=
        eq_mul_inv_of_mul_eq (zaBaskP1_mul_zaBaskP2 hHK x⁻¹)
      rw [h2, ← mul_assoc, h1]
    have hp2_eq : zaBaskP2 hHK ((zaBaskP2 hHK x) * ((zaBaskP1 hHK x⁻¹)⁻¹)⁻¹) =
        (zaBaskP2 hHK x⁻¹)⁻¹ := by
      rw [inv_inv]
      exact zaBaskP2_eq_of_mul hHK (H.inv_mem (zaBaskP1_mem hHK x))
        (K.inv_mem (zaBaskP2_mem hHK x⁻¹)) hprod.symm
    change zaBaskP2 hHK ((zaBaskP2 hHK x) * ((zaBaskP1 hHK x⁻¹)⁻¹)⁻¹) * (zaBaskP1 hHK x⁻¹)⁻¹ = x
    rw [hp2_eq, ← mul_inv_rev, zaBaskP1_mul_zaBaskP2, inv_inv]
  map_mul' p q := by
    refine ext hHK ?_
    change zaBaskP2 hHK (((p.2 * q.2).unop : G) * ((p.1 * q.1).val : G)⁻¹) *
        ((p.1 * q.1).val : G) =
      zaBaskP2 hHK ((zaBaskP2 hHK ((q.2.unop : G) * (q.1.val : G)⁻¹) * (q.1.val : G)) *
        (zaBaskP1 hHK (zaBaskP2 hHK ((p.2.unop : G) * (p.1.val : G)⁻¹) * (p.1.val : G)))⁻¹) *
        (zaBaskP2 hHK ((p.2.unop : G) * (p.1.val : G)⁻¹) * (p.1.val : G))
    simp only [Semigroup.LeftZeroSemigroup.mul_eq]
    exact (mul_op_formula hHK p.1.val q.1.val p.2 q.2).symm

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup H × K ≃* ZaBaskSMul hHK` given by
$(h, k) \mapsto p_2(k^{-1} h^{-1}) h$. -/
noncomputable def mulEquivLeftZeroProd :
    Semigroup.LeftZeroSemigroup H × K ≃* ZaBaskSMul hHK :=
  { toEquiv := (Equiv.refl (Semigroup.LeftZeroSemigroup H)).prodCongr
      ((MulEquiv.inv' K).toEquiv) |>.trans (mulEquivLeftZeroProdOp hHK).toEquiv
    map_mul' p q := by
      change (mulEquivLeftZeroProdOp hHK) ((p.1 * q.1, (MulEquiv.inv' K) (p.2 * q.2))) =
        (mulEquivLeftZeroProdOp hHK) (p.1, (MulEquiv.inv' K) p.2) *
          (mulEquivLeftZeroProdOp hHK) (q.1, (MulEquiv.inv' K) q.2)
      rw [map_mul (MulEquiv.inv' K), ← Prod.mk_mul_mk, map_mul] }

end
end ZaBaskSMul

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup H × Kᵐᵒᵖ ≃* ZaBaskSMul hHK` given by
$(h, k) \mapsto p_2(k_{\mathrm{unop}} h^{-1}) h$. -/
noncomputable abbrev zaBaskSMul_mulEquiv_leftZero_prod_op {G : Type*} [Group G]
    {H K : Subgroup G} (hHK : H.IsComplement' K) :
    Semigroup.LeftZeroSemigroup H × Kᵐᵒᵖ ≃* ZaBaskSMul hHK :=
  ZaBaskSMul.mulEquivLeftZeroProdOp hHK

/-- Semigroup isomorphism `Semigroup.LeftZeroSemigroup H × K ≃* ZaBaskSMul hHK` given by
$(h, k) \mapsto p_2(k^{-1} h^{-1}) h$. -/
noncomputable abbrev zaBaskSMul_mulEquiv_leftZero_prod {G : Type*} [Group G]
    {H K : Subgroup G} (hHK : H.IsComplement' K) :
    Semigroup.LeftZeroSemigroup H × K ≃* ZaBaskSMul hHK :=
  ZaBaskSMul.mulEquivLeftZeroProd hHK

section ZaBaskCounterexample

private lemma isComplement'_alternatingGroup_zpowers_swap :
    (alternatingGroup (Fin 3)).IsComplement' (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) := by
  refine Subgroup.isComplement'_of_card_mul_and_disjoint ?_ ?_
  · have hA : Nat.card (alternatingGroup (Fin 3)) = 3 := by
      rw [nat_card_alternatingGroup, Nat.card_fin]; decide
    have hswap : orderOf (Equiv.swap (0 : Fin 3) 1) = 2 :=
      Equiv.Perm.IsSwap.orderOf (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
    have hK : Nat.card (Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)) = 2 := by
      rw [Nat.card_zpowers, hswap]
    have hG : Nat.card (Equiv.Perm (Fin 3)) = 6 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]; decide
    rw [hA, hK, hG]
  · rw [Subgroup.disjoint_def]
    intro σ hσA hσK
    obtain ⟨m, rfl⟩ := Subgroup.mem_zpowers_iff.mp hσK
    have hsgn : Equiv.Perm.sign (Equiv.swap (0 : Fin 3) 1 ^ m) = 1 :=
      Equiv.Perm.mem_alternatingGroup.mp hσA
    have hsq : Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ) = 1 := by ext i; fin_cases i <;> rfl
    have hmod : Equiv.swap (0 : Fin 3) 1 ^ m = Equiv.swap (0 : Fin 3) 1 ^ (m % 2) := by
      have hdiv : m = 2 * (m / 2) + m % 2 := by omega
      calc
        Equiv.swap (0 : Fin 3) 1 ^ m = Equiv.swap (0 : Fin 3) 1 ^ (2 * (m / 2) + m % 2) := by
          rw [← hdiv]
        _ = (Equiv.swap (0 : Fin 3) 1 ^ (2 : ℤ)) ^ (m / 2) *
            Equiv.swap (0 : Fin 3) 1 ^ (m % 2) := by rw [zpow_add, zpow_mul]
        _ = Equiv.swap (0 : Fin 3) 1 ^ (m % 2) := by rw [hsq, one_zpow, one_mul]
    rw [hmod]
    rcases Int.emod_two_eq_zero_or_one m with hm | hm
    · rw [hm, zpow_zero]
    · rw [hmod, hm, zpow_one, Equiv.Perm.sign_swap (by decide)] at hsgn
      exact absurd hsgn (by decide)

/-- Counterexample on $G = \mathrm{Sym}(\mathrm{Fin}\,3) = A_3 \cdot \langle (0\;1) \rangle$ showing
that the Zakrzewski--Baaj--Skandalis map $r$ does not equal $\tau \circ s \circ \tau$ in general
(whereas $r = s^{\mathrm{op}} = \tau \circ s^{-1} \circ \tau$ holds universally). -/
theorem zaBaskR_ne_swap_comp_zaBaskS_comp_swap :
    ∃ (H K : Subgroup (Equiv.Perm (Fin 3))) (hHK : H.IsComplement' K),
      zaBaskR hHK ≠ Prod.swap ∘ zaBaskS hHK ∘ Prod.swap := by
  let H := alternatingGroup (Fin 3)
  let K := Subgroup.zpowers (Equiv.swap (0 : Fin 3) 1)
  let hHK := isComplement'_alternatingGroup_zpowers_swap
  refine ⟨H, K, hHK, fun heq ↦ ?_⟩
  let x : Equiv.Perm (Fin 3) := Equiv.swap 0 1 * Equiv.swap 1 2
  have hxH : x ∈ H :=
    Equiv.Perm.mul_mem_alternatingGroup_of_isSwap
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
      (Equiv.Perm.swap_isSwap_iff.mpr (by decide))
  have hx_p1 : zaBaskP1 hHK x = x := zaBaskP1_of_mem_left hHK hxH
  have hx_p2 : zaBaskP2 hHK x = 1 := zaBaskP2_of_mem_left hHK hxH
  have hval := congrArg Prod.fst (congrFun heq (x, x))
  have hL : (zaBaskR hHK (x, x)).1 = x * x := by
    rw [zaBaskR_apply, hx_p2, inv_one, one_mul, hx_p1]
  have hR : ((Prod.swap ∘ zaBaskS hHK ∘ Prod.swap) (x, x)).1 = 1 := by
    simp only [Function.comp_apply, Prod.swap_prod_mk, zaBaskS_apply, hx_p1, mul_inv_cancel]
  rw [hL, hR] at hval
  exact absurd (congrArg (fun σ ↦ σ 0) hval) (by decide)

end ZaBaskCounterexample

/-! ### 2. Kashaev--Sergeev Subsemigroup Construction (Proposition 1.4) -/

section KashaevSergeev

/-- Kashaev--Sergeev PE solution on a subsemigroup $X \le G$ associated with maps
$\lambda, \mu : X \to G$ satisfying $\mu(x)^{-1}\mu(xy) \in X$ and
$\mu(\mu(x)^{-1}\mu(xy)) = \lambda(x)\mu(y)$ for all $x, y \in X$. -/
def kaseSol {G : Type*} [Group G] (X : Subsemigroup G) (lam μ : X → G)
    (hclosed : ∀ x y : X, (μ x)⁻¹ * μ (x * y) ∈ X)
    (hlam : ∀ x y : X, μ ⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩ = lam x * μ y) :
    PESolution X where
  theta x y := ⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩
  mul_theta x y z := Subtype.ext <| by
    change ((μ x)⁻¹ * μ (x * y)) * ((μ (x * y))⁻¹ * μ ((x * y) * z)) =
      (μ x)⁻¹ * μ (x * (y * z))
    rw [mul_assoc (μ x)⁻¹ (μ (x * y)), mul_inv_cancel_left, mul_assoc]
  theta_theta x y z := Subtype.ext <| by
    have hprod : (⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩ : X) *
        ⟨(μ (x * y))⁻¹ * μ ((x * y) * z), hclosed (x * y) z⟩ =
        ⟨(μ x)⁻¹ * μ (x * (y * z)), hclosed x (y * z)⟩ := Subtype.ext <| by
      change ((μ x)⁻¹ * μ (x * y)) * ((μ (x * y))⁻¹ * μ ((x * y) * z)) =
        (μ x)⁻¹ * μ (x * (y * z))
      rw [mul_assoc (μ x)⁻¹ (μ (x * y)), mul_inv_cancel_left, mul_assoc]
    change (μ ⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩)⁻¹ *
        μ (⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩ *
          ⟨(μ (x * y))⁻¹ * μ ((x * y) * z), hclosed (x * y) z⟩) =
      (μ y)⁻¹ * μ (y * z)
    rw [hprod, hlam x y, hlam x (y * z), mul_inv_rev, mul_assoc, inv_mul_cancel_left]

@[simp, grind =] lemma kaseSol_theta_coe {G : Type*} [Group G] (X : Subsemigroup G)
    (lam μ : X → G) (hclosed : ∀ x y : X, (μ x)⁻¹ * μ (x * y) ∈ X)
    (hlam : ∀ x y : X, μ ⟨(μ x)⁻¹ * μ (x * y), hclosed x y⟩ = lam x * μ y) (x y : X) :
    ((kaseSol X lam μ hclosed hlam).theta x y : G) = (μ x)⁻¹ * μ (x * y) := rfl

end KashaevSergeev

/-! ### 3. Classification of PE Solutions on Groups (Theorem 1.5) & Example 1.6 -/

section GroupClassification
variable {G : Type*} [Group G]

/-- Predicate asserting that $R \subseteq G$ is a complete system of coset representatives
of $G / K$ (each left coset in $G \⧸ K$ meets $R$ in a unique element). -/
def IsCosetRepresentatives (K : Subgroup G) (R : Set G) : Prop :=
  ∀ q : G ⧸ K, ∃! r : G, r ∈ R ∧ (r : G ⧸ K) = q
lemma isCosetRepresentatives_def (K : Subgroup G) (R : Set G) :
    IsCosetRepresentatives K R = ∀ q : G ⧸ K, ∃! r : G, r ∈ R ∧ (r : G ⧸ K) = q := rfl
@[simp, grind =] lemma isCosetRepresentatives_iff (K : Subgroup G) (R : Set G) :
    IsCosetRepresentatives K R ↔ ∀ q : G ⧸ K, ∃! r : G, r ∈ R ∧ (r : G ⧸ K) = q := Iff.rfl

/-- For a normal subgroup $K \trianglelefteq G$, `IsCosetRepresentatives K R` is equivalent to
the right-coset representative condition $\forall x \in G,\, \exists! r \in R,\, r x^{-1} \in K$. -/
theorem isCosetRepresentatives_iff_rightCoset (K : Subgroup G) [K.Normal] (R : Set G) :
    IsCosetRepresentatives K R ↔ ∀ x : G, ∃! r : G, r ∈ R ∧ r * x⁻¹ ∈ K := by
  rw [isCosetRepresentatives_iff, QuotientGroup.forall_mk]
  refine forall_congr' fun x ↦ existsUnique_congr fun r ↦ and_congr_right fun _ ↦ ?_
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv]

private lemma quotient_mk_eq_of_mem_mul {K : Subgroup G} [K.Normal] {u v : G}
    (h : ∃ k ∈ K, u = k * v) : (u : G ⧸ K) = (v : G ⧸ K) := by
  obtain ⟨k, hk, rfl⟩ := h
  rw [QuotientGroup.eq_iff_div_mem, div_eq_mul_inv, mul_assoc, mul_inv_cancel, mul_one]
  exact hk

/-- Forward construction of Theorem 1.5: given a normal subgroup $K \trianglelefteq G$, a system
of coset representatives $R$ of $G / K$, and a choice map $\mu : G \to G$ with $\mu(x) \in R$ and
$\mu(x) \in K x$ for all $x \in G$, $s(x, y) = (x y, \mu(x)^{-1} \mu(x y))$ is a PE solution on
$G$. -/
def groupNormalSol (K : Subgroup G) [K.Normal] (R : Set G) (hR : IsCosetRepresentatives K R)
    (μ : G → G) (hμ_mem : ∀ x : G, μ x ∈ R) (hμ_coset : ∀ x : G, ∃ k ∈ K, μ x = k * x) :
    PESolution G where
  theta x y := (μ x)⁻¹ * μ (x * y)
  mul_theta x y z := by rw [mul_assoc (μ x)⁻¹ (μ (x * y)), mul_inv_cancel_left, mul_assoc]
  theta_theta x y z := by
    have hq : ∀ u : G, (μ u : G ⧸ K) = (u : G ⧸ K) := fun u ↦
      quotient_mk_eq_of_mem_mul (hμ_coset u)
    have hcoset : ∀ u v : G, (((μ u)⁻¹ * μ (u * v) : G) : G ⧸ K) = (v : G ⧸ K) := fun u v ↦ by
      rw [QuotientGroup.mk_mul, QuotientGroup.mk_inv, hq u, hq (u * v), QuotientGroup.mk_mul,
        inv_mul_cancel_left]
    have hμ_theta : ∀ u v : G, μ ((μ u)⁻¹ * μ (u * v)) = μ v := fun u v ↦ by
      obtain ⟨r, _, huniq⟩ := hR (v : G ⧸ K)
      exact (huniq _ ⟨hμ_mem _, (hq _).trans (hcoset u v)⟩).trans (huniq _ ⟨hμ_mem v, hq v⟩).symm
    have hμ_prod : μ (((μ x)⁻¹ * μ (x * y)) * ((μ (x * y))⁻¹ * μ (x * y * z))) = μ (y * z) := by
      rw [mul_assoc (μ x)⁻¹ (μ (x * y)), mul_inv_cancel_left, mul_assoc x y z]
      exact hμ_theta x (y * z)
    rw [hμ_theta x y, hμ_prod]

@[simp, grind =] lemma groupNormalSol_theta (K : Subgroup G) [K.Normal] (R : Set G)
    (hR : IsCosetRepresentatives K R) (μ : G → G) (hμ_mem : ∀ x : G, μ x ∈ R)
    (hμ_coset : ∀ x : G, ∃ k ∈ K, μ x = k * x) (x y : G) :
    (groupNormalSol K R hR μ hμ_mem hμ_coset).theta x y = (μ x)⁻¹ * μ (x * y) := rfl

private lemma theta_apply_one (S : PESolution G) (x : G) : S.theta x 1 = 1 := by
  have h := S.mul_theta x 1 1; simp only [mul_one] at h; exact (left_eq_mul.mp h.symm)

private lemma theta_one_theta_apply (S : PESolution G) (x y : G) :
    S.theta 1 (S.theta x y) = S.theta 1 y := by
  have h := S.theta_theta x 1 y; rwa [theta_apply_one, mul_one] at h

private lemma theta_one_theta_one (S : PESolution G) (y : G) :
    S.theta 1 (S.theta 1 y) = S.theta 1 y :=
  theta_one_theta_apply S 1 y

/-- On any group $G$, every PE solution satisfies $\theta_x(y) = \theta_1(x)^{-1} \theta_1(xy)$. -/
theorem PESolution.theta_eq_inv_theta_one_mul (S : PESolution G) (x y : G) :
    S.theta x y = (S.theta 1 x)⁻¹ * S.theta 1 (x * y) := by
  have h := S.mul_theta 1 x y; rw [one_mul] at h
  exact (inv_mul_eq_iff_eq_mul.mpr h.symm).symm

private lemma theta_eq_one_of_theta_one_eq_one (S : PESolution G) {z : G} (hz : S.theta 1 z = 1)
    (y : G) : S.theta y z = 1 := by
  have h := S.theta_theta y⁻¹ y z; rw [inv_mul_cancel, hz, theta_apply_one] at h; exact h.symm

private lemma theta_one_mul_left_eq_of_mem_ker (S : PESolution G) {k : G}
    (hk : S.theta 1 k = 1) (b : G) : S.theta 1 (k * b) = S.theta 1 b := by
  have h1 : S.theta k b = S.theta 1 (k * b) := by
    rw [S.theta_eq_inv_theta_one_mul, hk, inv_one, one_mul]
  calc
    S.theta 1 (k * b) = S.theta 1 (S.theta 1 (k * b)) := (theta_one_theta_one S (k * b)).symm
    _ = S.theta 1 (S.theta k b) := by rw [h1]
    _ = S.theta 1 b := theta_one_theta_apply S k b

/-- Kernel subgroup $K = \{x \in G \mid \theta_1(x) = 1\}$ attached to a PE solution $S$ on a
group $G$. -/
def groupSolKer (S : PESolution G) : Subgroup G where
  carrier := {x : G | S.theta 1 x = 1}
  one_mem' := by exact theta_apply_one S 1
  mul_mem' {x y} hx hy := by
    change S.theta 1 (x * y) = 1
    have h := S.mul_theta 1 x y
    rw [one_mul, hx, one_mul, theta_eq_one_of_theta_one_eq_one S hy x] at h
    exact h.symm
  inv_mem' {x} hx := by
    change S.theta 1 x⁻¹ = 1
    have h1 : S.theta x x⁻¹ = 1 := by
      rw [S.theta_eq_inv_theta_one_mul, hx, inv_one, one_mul, mul_inv_cancel, theta_apply_one]
    rw [← theta_one_theta_apply S x x⁻¹, h1, theta_apply_one]

@[simp, grind =] lemma mem_groupSolKer_iff (S : PESolution G) {x : G} :
    x ∈ groupSolKer S ↔ S.theta 1 x = 1 := Iff.rfl

/-- For every PE solution $S$ on a group $G$, `groupSolKer S` is a normal subgroup of $G$. -/
instance instNormalGroupSolKer (S : PESolution G) : (groupSolKer S).Normal where
  conj_mem k hk g := by
    rw [mem_groupSolKer_iff] at hk ⊢
    have h1 : S.theta g⁻¹ (g * k * g⁻¹) = 1 := by
      rw [S.theta_eq_inv_theta_one_mul]
      have hmul : g⁻¹ * (g * k * g⁻¹) = k * g⁻¹ := by
        rw [← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul]
      rw [hmul, theta_one_mul_left_eq_of_mem_ker S hk g⁻¹, inv_mul_cancel]
    rw [← theta_one_theta_apply S g⁻¹ (g * k * g⁻¹), h1, theta_apply_one]

/-- For every PE solution $S$ on a group $G$, $\theta_1(x) \in K x$ where
$K = \mathrm{groupSolKer}\,S$. -/
theorem PESolution.mem_groupSolKer_mul_theta_one (S : PESolution G) (x : G) :
    ∃ k ∈ groupSolKer S, S.theta 1 x = k * x := by
  have hmem_inv : (S.theta 1 x)⁻¹ * x ∈ groupSolKer S := by
    rw [mem_groupSolKer_iff]
    have h1 : S.theta (S.theta 1 x) ((S.theta 1 x)⁻¹ * x) = 1 := by
      rw [S.theta_eq_inv_theta_one_mul, theta_one_theta_one, mul_inv_cancel_left, inv_mul_cancel]
    rw [← theta_one_theta_apply S (S.theta 1 x) ((S.theta 1 x)⁻¹ * x), h1, theta_apply_one]
  have hmem_rev : x⁻¹ * S.theta 1 x ∈ groupSolKer S := by
    simpa only [mul_inv_rev, inv_inv] using (groupSolKer S).inv_mem hmem_inv
  have hconj : S.theta 1 x * x⁻¹ ∈ groupSolKer S := by
    have hc := (instNormalGroupSolKer S).conj_mem _ hmem_rev x
    simpa only [mul_assoc, mul_inv_cancel_left] using hc
  exact ⟨S.theta 1 x * x⁻¹, hconj, (inv_mul_cancel_right (S.theta 1 x) x).symm⟩

/-- For every PE solution $S$ on a group $G$, `Set.range (S.theta 1)` is a system of coset
representatives of $G / \mathrm{groupSolKer}\,S$. -/
theorem PESolution.isCosetRepresentatives_range_theta_one (S : PESolution G) :
    IsCosetRepresentatives (groupSolKer S) (Set.range (S.theta 1)) := by
  intro q
  obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective q
  refine ⟨S.theta 1 x, ⟨⟨x, rfl⟩, quotient_mk_eq_of_mem_mul (S.mem_groupSolKer_mul_theta_one x)⟩,
    ?_⟩
  rintro r ⟨⟨y, rfl⟩, hyq⟩
  have hker : S.theta 1 y * x⁻¹ ∈ groupSolKer S := by
    rw [← div_eq_mul_inv, ← QuotientGroup.eq_iff_div_mem, hyq]
  have hker_y : y * (S.theta 1 y)⁻¹ ∈ groupSolKer S := by
    obtain ⟨k, hk, hky⟩ := S.mem_groupSolKer_mul_theta_one y
    rw [hky, mul_inv_rev, mul_inv_cancel_left]; exact (groupSolKer S).inv_mem hk
  have hprod : y * x⁻¹ ∈ groupSolKer S := by
    simpa only [mul_assoc, inv_mul_cancel_left] using (groupSolKer S).mul_mem hker_y hker
  rw [mem_groupSolKer_iff] at hprod
  have h1 : S.theta 1 y = S.theta 1 ((y * x⁻¹) * x) := by rw [inv_mul_cancel_right]
  rw [h1, theta_one_mul_left_eq_of_mem_ker S hprod x]

/-- Complete classification of PE solutions on a group $G$ (Theorem 1.5): $S$ equals
`groupNormalSol` applied to `groupSolKer S`, `Set.range (S.theta 1)`, and `S.theta 1`. -/
theorem PESolution.group_classification (S : PESolution G) :
    ∃ (K : Subgroup G) (_ : K.Normal) (R : Set G) (hR : IsCosetRepresentatives K R)
      (μ : G → G) (hμ_mem : ∀ x : G, μ x ∈ R) (hμ_coset : ∀ x : G, ∃ k ∈ K, μ x = k * x),
      S = groupNormalSol K R hR μ hμ_mem hμ_coset := by
  refine ⟨groupSolKer S, instNormalGroupSolKer S, Set.range (S.theta 1),
    S.isCosetRepresentatives_range_theta_one, S.theta 1, fun x ↦ ⟨x, rfl⟩,
    S.mem_groupSolKer_mul_theta_one, ?_⟩
  ext x y; exact S.theta_eq_inv_theta_one_mul x y

/-- A PE solution $S$ on a group $G$ is bijective if and only if $S$ is the Kac--Takesaki solution
`kacTakesakiSol G`. -/
theorem PESolution.bijective_toMap_iff_eq_kacTakesakiSol (S : PESolution G) :
    Function.Bijective S.toMap ↔ S = kacTakesakiSol G := by
  refine ⟨fun hbij ↦ ?_, fun h ↦ ?_⟩
  · have hker : ∀ k ∈ groupSolKer S, k = 1 := fun k hk ↦ by
      rw [mem_groupSolKer_iff] at hk
      have heq : S.toMap (k, k⁻¹) = S.toMap (1, 1) := by
        simp only [PESolution.toMap_apply, mul_inv_cancel, one_mul, theta_apply_one, Prod.mk.injEq,
          true_and]
        rw [S.theta_eq_inv_theta_one_mul, hk, inv_one, one_mul, mul_inv_cancel, theta_apply_one]
      exact congrArg Prod.fst (hbij.injective heq)
    have hθ₁ : ∀ x : G, S.theta 1 x = x := fun x ↦ by
      obtain ⟨k, hk, hkx⟩ := S.mem_groupSolKer_mul_theta_one x
      rw [hkx, hker k hk, one_mul]
    ext x y
    rw [S.theta_eq_inv_theta_one_mul, hθ₁ x, hθ₁ (x * y), inv_mul_cancel_left,
      kacTakesakiSol_theta]
  · subst h
    refine Function.bijective_iff_has_inverse.mpr ⟨fun p ↦ (p.1 * p.2⁻¹, p.2), fun ⟨x, y⟩ ↦ ?_,
      fun ⟨x, y⟩ ↦ ?_⟩
    · simp only [PESolution.toMap_apply, kacTakesakiSol_theta, mul_inv_cancel_right]
    · simp only [PESolution.toMap_apply, kacTakesakiSol_theta, inv_mul_cancel_right]

end GroupClassification

/-- On every group $G$, `kacTakesakiSol G` is the unique bijective PE solution. -/
theorem existsUnique_bijective_group_peSolution (G : Type*) [Group G] :
    ∃! S : PESolution G, Function.Bijective S.toMap :=
  ⟨kacTakesakiSol G, (kacTakesakiSol G).bijective_toMap_iff_eq_kacTakesakiSol.mpr rfl,
    fun S hbij ↦ S.bijective_toMap_iff_eq_kacTakesakiSol.mp hbij⟩

section SymAltExample

/-- In $\mathrm{Sym}(\mathrm{Fin}\,n)$, $\{1, \pi\}$ is a system of coset representatives modulo
`alternatingGroup (Fin n)` for any transposition $\pi$. -/
theorem isCosetRepresentatives_one_swap_alternatingGroup {n : ℕ}
    {π : Equiv.Perm (Fin n)} (hπ : π.IsSwap) :
    IsCosetRepresentatives (alternatingGroup (Fin n)) ({1, π} : Set (Equiv.Perm (Fin n))) := by
  rw [isCosetRepresentatives_iff_rightCoset]
  have hπ_sgn : Equiv.Perm.sign π = -1 := hπ.sign_eq
  intro α
  rcases Int.units_eq_one_or (Equiv.Perm.sign α) with h | h
  · refine ⟨1, ⟨Or.inl rfl, ?_⟩, ?_⟩
    · rw [one_mul, Subgroup.inv_mem_iff, Equiv.Perm.mem_alternatingGroup]; exact h
    · rintro r ⟨rfl | rfl, hr⟩
      · rfl
      · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hπ_sgn, h] at hr
        exact absurd hr (by decide)
  · refine ⟨π, ⟨Or.inr rfl, ?_⟩, ?_⟩
    · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hπ_sgn, h]; decide
    · rintro r ⟨rfl | rfl, hr⟩
      · rw [one_mul, Subgroup.inv_mem_iff, Equiv.Perm.mem_alternatingGroup, h] at hr
        exact absurd hr (by decide)
      · rfl

/-- Coset-representative map $\mu : \mathrm{Sym}(\mathrm{Fin}\,n) \to \{1, \pi\}$ sending odd
permutations to $\pi$ and even permutations to $1$. -/
def symAltMu {n : ℕ} (π : Equiv.Perm (Fin n)) (α : Equiv.Perm (Fin n)) : Equiv.Perm (Fin n) :=
  if Equiv.Perm.sign α = -1 then π else 1
lemma symAltMu_def {n : ℕ} (π α : Equiv.Perm (Fin n)) :
    symAltMu π α = if Equiv.Perm.sign α = -1 then π else 1 := rfl
@[simp, grind =] lemma symAltMu_of_sign_eq_neg_one {n : ℕ} (π : Equiv.Perm (Fin n))
    {α : Equiv.Perm (Fin n)} (h : Equiv.Perm.sign α = -1) : symAltMu π α = π := by
  simp [symAltMu, h]
@[simp, grind =] lemma symAltMu_of_sign_eq_one {n : ℕ} (π : Equiv.Perm (Fin n))
    {α : Equiv.Perm (Fin n)} (h : Equiv.Perm.sign α = 1) : symAltMu π α = 1 := by
  simp [symAltMu, h]

/-- PE solution on $\mathrm{Sym}(\mathrm{Fin}\,n)$ associated with `alternatingGroup (Fin n)` and a
transposition $\pi$, given by
$s(\alpha, \beta) = (\alpha\beta, \mu(\alpha)^{-1}\mu(\alpha\beta))$. -/
def symAltSol {n : ℕ} (π : Equiv.Perm (Fin n)) (hπ : π.IsSwap) :
    PESolution (Equiv.Perm (Fin n)) :=
  groupNormalSol (alternatingGroup (Fin n)) {1, π}
    (isCosetRepresentatives_one_swap_alternatingGroup hπ) (symAltMu π)
    (fun α ↦ by by_cases h : Equiv.Perm.sign α = -1 <;> simp [symAltMu, h])
    (fun α ↦ by
      rcases Int.units_eq_one_or (Equiv.Perm.sign α) with h | h
      · refine ⟨α⁻¹, Subgroup.inv_mem _ (Equiv.Perm.mem_alternatingGroup.mpr h), ?_⟩
        rw [symAltMu_of_sign_eq_one π h, inv_mul_cancel]
      · refine ⟨π * α⁻¹, ?_, ?_⟩
        · rw [Equiv.Perm.mem_alternatingGroup, map_mul, map_inv, hπ.sign_eq, h]; decide
        · rw [symAltMu_of_sign_eq_neg_one π h, inv_mul_cancel_right])

@[simp, grind =] lemma symAltSol_theta {n : ℕ} (π : Equiv.Perm (Fin n))
    (hπ : π.IsSwap) (α β : Equiv.Perm (Fin n)) :
    (symAltSol π hπ).theta α β = (symAltMu π α)⁻¹ * symAltMu π (α * β) := rfl

end SymAltExample

/-! ### 4. Matched Semigroup Pairs and Matched Products (Definition 1.8 & Theorem 1.9) -/

section MatchedProducts

/-- Compatibility axioms making $(S \times T, (a, u) * (b, v) = (a \alpha_u(b), \beta_b(u) v))$
into an associative semigroup `MatchedProduct α β`. -/
def IsMatchedSemigroupPair {S T : Type*} [Semigroup S] [Semigroup T]
    (α : T → S → S) (β : S → T → T) : Prop :=
  (∀ a b : S, ∀ u v : T, α u (a * α v b) = α u a * α (β a u * v) b) ∧
    (∀ a b : S, ∀ u v : T, β a (β b u * v) = β (b * α v a) u * β a v)
lemma isMatchedSemigroupPair_def {S T : Type*} [Semigroup S] [Semigroup T]
    (α : T → S → S) (β : S → T → T) :
    IsMatchedSemigroupPair α β =
      ((∀ a b : S, ∀ u v : T, α u (a * α v b) = α u a * α (β a u * v) b) ∧
        (∀ a b : S, ∀ u v : T, β a (β b u * v) = β (b * α v a) u * β a v)) := rfl
@[simp, grind =] lemma isMatchedSemigroupPair_iff {S T : Type*} [Semigroup S] [Semigroup T]
    (α : T → S → S) (β : S → T → T) :
    IsMatchedSemigroupPair α β ↔
      (∀ a b : S, ∀ u v : T, α u (a * α v b) = α u a * α (β a u * v) b) ∧
        (∀ a b : S, ∀ u v : T, β a (β b u * v) = β (b * α v a) u * β a v) := Iff.rfl

/-- Matched product $S \bowtie T$ of two semigroups $S$ and $T$ with mutual maps
$\alpha : T \to S^S$ and $\beta : S \to T^T$. -/
@[ext]
structure MatchedProduct {S T : Type*} (α : T → S → S) (β : S → T → T) where
  /-- First coordinate in $S$. -/
  fst : S
  /-- Second coordinate in $T$. -/
  snd : T
  deriving DecidableEq

namespace MatchedProduct

/-- Multiplication $(a, u) * (b, v) = (a \alpha_u(b), \beta_b(u) v)$ on `MatchedProduct α β`. -/
instance instMul {S T : Type*} [Semigroup S] [Semigroup T] (α : T → S → S) (β : S → T → T) :
    Mul (MatchedProduct α β) where
  mul p q := ⟨p.fst * α p.snd q.fst, β q.fst p.snd * q.snd⟩

@[simp, grind =] lemma mul_fst {S T : Type*} [Semigroup S] [Semigroup T]
    {α : T → S → S} {β : S → T → T} (p q : MatchedProduct α β) :
    (p * q).fst = p.fst * α p.snd q.fst := rfl
@[simp, grind =] lemma mul_snd {S T : Type*} [Semigroup S] [Semigroup T]
    {α : T → S → S} {β : S → T → T} (p q : MatchedProduct α β) :
    (p * q).snd = β q.fst p.snd * q.snd := rfl

/-- When `IsMatchedSemigroupPair α β` holds, `MatchedProduct α β` is a semigroup. -/
@[instance_reducible]
def instSemigroupOfIsMatched {S T : Type*} [Semigroup S] [Semigroup T]
    {α : T → S → S} {β : S → T → T} (h : IsMatchedSemigroupPair α β) :
    Semigroup (MatchedProduct α β) where
  mul := (· * ·)
  mul_assoc := fun ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩ ↦ by
    ext
    · simp only [mul_fst, mul_snd, h.1 b c u v, mul_assoc]
    · simp only [mul_fst, mul_snd, h.2 c b u v, mul_assoc]

end MatchedProduct

/-- A matched quadruple $(s, t, \alpha, \beta)$ on semigroups $S$ and $T$ (Definition 1.8),
consisting of $\alpha : T \to S \to S$ and $\beta : S \to T \to T$ satisfying the five
compatibility equations making $S \bowtie T$ a semigroup and $s \bowtie t$ a PE solution. -/
structure MatchedQuadruple {S T : Type*} [Semigroup S] [Semigroup T]
    (s : PESolution S) (t : PESolution T) where
  /-- Action-like map $\alpha : T \to S \to S$. -/
  alpha : T → S → S
  /-- Action-like map $\beta : S \to T \to T$. -/
  beta : S → T → T
  /-- First matched semigroup condition:
  $\alpha_u(a \alpha_v(b)) = \alpha_u(a)\alpha_{\beta_a(u)v}(b)$. -/
  alpha_mul : ∀ a b : S, ∀ u v : T, alpha u (a * alpha v b) = alpha u a * alpha (beta a u * v) b
  /-- Second matched semigroup condition:
  $\beta_a(\beta_b(u)v) = \beta_{b\alpha_v(a)}(u)\beta_a(v)$. -/
  beta_mul : ∀ a b : S, ∀ u v : T, beta a (beta b u * v) = beta (b * alpha v a) u * beta a v
  /-- Third matched-quadruple condition:
  $\theta_a(\alpha_u(b)) = \theta_{\alpha_v(a)}(\alpha_{\beta_a(v)u}(b))$. -/
  theta_alpha : ∀ a b : S, ∀ u v : T,
    s.theta a (alpha u b) = s.theta (alpha v a) (alpha (beta a v * u) b)
  /-- Fourth matched-quadruple condition:
  $\theta_{a\alpha_u(b)}(c) = \alpha_{\eta_{\beta_b(u)}(v)}(\theta_{a\alpha_u(b)}(c))$. -/
  alpha_theta : ∀ a b c : S, ∀ u v : T,
    s.theta (a * alpha u b) c = alpha (t.theta (beta b u) v) (s.theta (a * alpha u b) c)
  /-- Fifth matched-quadruple condition:
  $\eta_{\beta_{b\alpha_v(c)}(u)}(\beta_c(v)) =
  \beta_{\theta_{a\alpha_u(b)}(\alpha_{\beta_b(u)v}(c))}(\eta_{\beta_b(u)}(v))$. -/
  eta_beta : ∀ a b c : S, ∀ u v : T,
    t.theta (beta (b * alpha v c) u) (beta c v) =
      beta (s.theta (a * alpha u b) (alpha (beta b u * v) c)) (t.theta (beta b u) v)

namespace MatchedQuadruple

variable {S T : Type*} [Semigroup S] [Semigroup T] {s : PESolution S} {t : PESolution T}

/-- The pair `(Q.alpha, Q.beta)` of a `MatchedQuadruple` satisfies `IsMatchedSemigroupPair`. -/
theorem isMatchedSemigroupPair (Q : MatchedQuadruple s t) :
    IsMatchedSemigroupPair Q.alpha Q.beta :=
  ⟨Q.alpha_mul, Q.beta_mul⟩

/-- Semigroup instance on `MatchedProduct Q.alpha Q.beta` for any `MatchedQuadruple`. -/
instance instSemigroup (Q : MatchedQuadruple s t) :
    Semigroup (MatchedProduct Q.alpha Q.beta) :=
  MatchedProduct.instSemigroupOfIsMatched Q.isMatchedSemigroupPair

/-- Theorem 1.9 (`TeoMatch`): the matched product $s \bowtie t$ of a matched quadruple
$(s, t, \alpha, \beta)$ is a PE solution on $S \bowtie T$. -/
def matchedSol (Q : MatchedQuadruple s t) : PESolution (MatchedProduct Q.alpha Q.beta) where
  theta p q := ⟨s.theta p.fst (Q.alpha p.snd q.fst), t.theta (Q.beta q.fst p.snd) q.snd⟩
  mul_theta := fun ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩ ↦ by
    ext
    · change s.theta a (Q.alpha u b) *
          Q.alpha (t.theta (Q.beta b u) v)
            (s.theta (a * Q.alpha u b) (Q.alpha (Q.beta b u * v) c)) =
        s.theta a (Q.alpha u (b * Q.alpha v c))
      rw [← Q.alpha_theta a b (Q.alpha (Q.beta b u * v) c) u v, Q.alpha_mul,
        s.mul_theta a (Q.alpha u b) (Q.alpha (Q.beta b u * v) c)]
    · simp only [MatchedProduct.mul_fst, MatchedProduct.mul_snd]
      rw [← Q.eta_beta a b c u v, Q.beta_mul c b u v, t.mul_theta]
  theta_theta := fun ⟨a, u⟩ ⟨b, v⟩ ⟨c, w⟩ ↦ by
    ext
    · change s.theta (s.theta a (Q.alpha u b))
          (Q.alpha (t.theta (Q.beta b u) v)
            (s.theta (a * Q.alpha u b) (Q.alpha (Q.beta b u * v) c))) =
        s.theta b (Q.alpha v c)
      rw [← Q.alpha_theta a b (Q.alpha (Q.beta b u * v) c) u v, s.theta_theta,
        ← Q.theta_alpha b c v u]
    · simp only [MatchedProduct.mul_fst, MatchedProduct.mul_snd]
      rw [← Q.eta_beta a b c u v, Q.beta_mul c b u v, t.theta_theta]

@[simp, grind =] lemma matchedSol_theta (Q : MatchedQuadruple s t)
    (p q : MatchedProduct Q.alpha Q.beta) :
    Q.matchedSol.theta p q =
      ⟨s.theta p.fst (Q.alpha p.snd q.fst), t.theta (Q.beta q.fst p.snd) q.snd⟩ := rfl

end MatchedQuadruple

end MatchedProducts

/-! ### 5. Matched Product Example 1.10 and Sharp Characterization -/

section MatchExample

/-- Three-element commutative idempotent monoid $S = \{1_S, x, y\}$ with $xy = y$. -/
inductive MatchThree
  /-- Identity element $1_S$. -/
  | one
  /-- Middle element $x$. -/
  | x
  /-- Absorbing bottom element $y$. -/
  | y
  deriving DecidableEq

namespace MatchThree

instance instFintype : Fintype MatchThree where
  elems := {.one, .x, .y}
  complete a := by cases a <;> simp

instance instOne : One MatchThree where one := .one
@[simp, grind =] lemma one_def : (1 : MatchThree) = .one := rfl

/-- Multiplication on `MatchThree` with identity `.one`, idempotents, and `.x * .y = .y`. -/
def mul : MatchThree → MatchThree → MatchThree
  | .one, a => a
  | a, .one => a
  | .x, .x => .x
  | .y, _ => .y
  | _, .y => .y

instance instCommMonoid : CommMonoid MatchThree where
  mul := mul
  one := .one
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma mul_self (a : MatchThree) : a * a = a := by cases a <;> rfl
@[simp, grind =] lemma x_mul_y : MatchThree.x * MatchThree.y = MatchThree.y := rfl
@[simp, grind =] lemma y_mul_x : MatchThree.y * MatchThree.x = MatchThree.y := rfl

end MatchThree

/-- Unique two-element idempotent monoid $T = \{1_T, z\}$. -/
inductive MatchTwo
  /-- Identity element $1_T$. -/
  | one
  /-- Idempotent element $z$. -/
  | z
  deriving DecidableEq

namespace MatchTwo

instance instFintype : Fintype MatchTwo where
  elems := {.one, .z}
  complete u := by cases u <;> simp

instance instOne : One MatchTwo where one := .one
@[simp, grind =] lemma one_def : (1 : MatchTwo) = .one := rfl

/-- Multiplication on `MatchTwo` with identity `.one` and `.z * .z = .z`. -/
def mul : MatchTwo → MatchTwo → MatchTwo
  | .one, u => u
  | u, .one => u
  | .z, .z => .z

instance instCommMonoid : CommMonoid MatchTwo where
  mul := mul
  one := .one
  mul_assoc u v w := by cases u <;> cases v <;> cases w <;> rfl
  one_mul u := by cases u <;> rfl
  mul_one u := by cases u <;> rfl
  mul_comm u v := by cases u <;> cases v <;> rfl

@[simp, grind =] lemma mul_self (u : MatchTwo) : u * u = u := by cases u <;> rfl
@[simp, grind =] lemma one_mul' (u : MatchTwo) : MatchTwo.one * u = u := by cases u <;> rfl
@[simp, grind =] lemma mul_one' (u : MatchTwo) : u * MatchTwo.one = u := by cases u <;> rfl
@[simp, grind =] lemma z_mul_z : MatchTwo.z * MatchTwo.z = MatchTwo.z := rfl

end MatchTwo

/-- Action map $\alpha : T \to S \to S$ for Example 1.10: $\alpha_{1_T} = \mathrm{id}_S$ and
$\alpha_z = \gamma$. -/
def matchExAlpha (γ : MatchThree →ₙ* MatchThree) : MatchTwo → MatchThree → MatchThree
  | .one, a => a
  | .z, a => γ a
lemma matchExAlpha_def (γ : MatchThree →ₙ* MatchThree) (u : MatchTwo) (a : MatchThree) :
    matchExAlpha γ u a = match u with | .one => a | .z => γ a := by cases u <;> rfl
@[simp, grind =] lemma matchExAlpha_one (γ : MatchThree →ₙ* MatchThree) (a : MatchThree) :
    matchExAlpha γ .one a = a := rfl
@[simp, grind =] lemma matchExAlpha_z (γ : MatchThree →ₙ* MatchThree) (a : MatchThree) :
    matchExAlpha γ .z a = γ a := rfl

/-- Action map $\beta : S \to T \to T$ for Example 1.10: $\beta_{1_S} = \mathrm{id}_T$ and
$\beta_x = \beta_y = \mathrm{const}\,1_T$. -/
def matchExBeta : MatchThree → MatchTwo → MatchTwo
  | .one, u => u
  | .x, _ => .one
  | .y, _ => .one
lemma matchExBeta_def (a : MatchThree) (u : MatchTwo) :
    matchExBeta a u = match a with | .one => u | .x => .one | .y => .one := by cases a <;> rfl
@[simp, grind =] lemma matchExBeta_one (u : MatchTwo) : matchExBeta .one u = u := rfl
@[simp, grind =] lemma matchExBeta_x (u : MatchTwo) : matchExBeta .x u = .one := rfl
@[simp, grind =] lemma matchExBeta_y (u : MatchTwo) : matchExBeta .y u = .one := rfl

/-- Predicate expressing the five matched-quadruple conditions for `(endomorphismSol γ hγ,
kacTakesakiSol MatchTwo, matchExAlpha γ, matchExBeta)`. -/
def IsMatchThreeQuadruple (γ : MatchThree →ₙ* MatchThree) : Prop :=
  (∀ a b : MatchThree, ∀ u v : MatchTwo,
      matchExAlpha γ u (a * matchExAlpha γ v b) =
        matchExAlpha γ u a * matchExAlpha γ (matchExBeta a u * v) b) ∧
    (∀ a b : MatchThree, ∀ u v : MatchTwo,
      matchExBeta a (matchExBeta b u * v) =
        matchExBeta (b * matchExAlpha γ v a) u * matchExBeta a v) ∧
    (∀ a b : MatchThree, ∀ u v : MatchTwo,
      γ (matchExAlpha γ u b) = γ (matchExAlpha γ (matchExBeta a v * u) b)) ∧
    (∀ _ _ c : MatchThree, ∀ _ v : MatchTwo,
      γ c = matchExAlpha γ v (γ c)) ∧
    (∀ _ b c : MatchThree, ∀ u v : MatchTwo,
      matchExBeta c v = matchExBeta (γ (matchExAlpha γ (matchExBeta b u * v) c)) v)

/-- Sharp characterization of Example 1.10: for an idempotent endomorphism $\gamma$ of
`MatchThree`, `(endomorphismSol γ hγ, kacTakesakiSol MatchTwo, matchExAlpha γ, matchExBeta)`
forms a matched quadruple if and only if $\gamma = \mathrm{id}$ or
$\gamma(1_S) = 1_S, \gamma(x) = y, \gamma(y) = y$. -/
theorem isMatchedQuadruple_matchThree_iff (γ : MatchThree →ₙ* MatchThree)
    (hγ : ∀ a : MatchThree, γ (γ a) = γ a) :
    IsMatchThreeQuadruple γ ↔
      γ = MulHom.id MatchThree ∨ (γ .one = .one ∧ γ .x = .y ∧ γ .y = .y) := by
  constructor
  · rintro ⟨h1, _, _, _, h5⟩
    have hone : γ .one = .one := by
      have h5' := h5 .one .one .one .one .z
      simp only [matchExBeta_one, MatchTwo.one_mul', matchExAlpha_z, hγ .one] at h5'
      cases hg1 : γ .one
      · rfl
      · rw [hg1, matchExBeta_x] at h5'; exact absurd h5' (by decide)
      · rw [hg1, matchExBeta_y] at h5'; exact absurd h5' (by decide)
    have hx_ne_one : γ .x ≠ .one := fun hx1 ↦ by
      have h5' := h5 .one .one .x .one .z
      simp only [matchExBeta_one, MatchTwo.one_mul', matchExAlpha_z, matchExBeta_x,
        hx1, hone] at h5'
      exact absurd h5' (by decide)
    have hy_ne_one : γ .y ≠ .one := fun hy1 ↦ by
      have h5' := h5 .one .one .y .one .z
      simp only [matchExBeta_one, MatchTwo.one_mul', matchExAlpha_z, matchExBeta_y,
        hy1, hone] at h5'
      exact absurd h5' (by decide)
    cases hgx : γ .x <;> cases hgy : γ .y
    · exact absurd hgx hx_ne_one
    · exact absurd hgx hx_ne_one
    · exact absurd hgx hx_ne_one
    · exact absurd hgy hy_ne_one
    · have h1' := h1 .x .y .z .one
      simp only [matchExAlpha_z, matchExAlpha_one, MatchThree.x_mul_y, hgy, hgx,
        matchExBeta_x, MatchTwo.one_mul'] at h1'
      exact absurd h1' (by decide)
    · left; ext a; cases a with | one => exact hone | x => exact hgx | y => exact hgy
    · exact absurd hgy hy_ne_one
    · have hm := map_mul γ .x .y
      rw [MatchThree.x_mul_y, hgx, hgy, MatchThree.y_mul_x] at hm
      exact absurd hm (by decide)
    · right; exact ⟨hone, rfl, rfl⟩
  · rintro (rfl | ⟨h1, hx, hy⟩)
    · refine ⟨fun a b u v ↦ ?_, fun a b u v ↦ ?_, fun a b u v ↦ ?_, fun a b c u v ↦ ?_,
        fun a b c u v ↦ ?_⟩
      · cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl
      · cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl
    · have hγ_eq : ∀ a : MatchThree, γ a = match a with | .one => .one | .x => .y | .y => .y :=
        fun a ↦ by cases a <;> assumption
      refine ⟨fun a b u v ↦ ?_, fun a b u v ↦ ?_, fun a b u v ↦ ?_, fun a b c u v ↦ ?_,
        fun a b c u v ↦ ?_⟩
      · simp only [matchExAlpha_def, matchExBeta_def, hγ_eq]
        cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · simp only [matchExAlpha_def, matchExBeta_def, hγ_eq]
        cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · simp only [matchExAlpha_def, matchExBeta_def, hγ_eq]
        cases a <;> cases b <;> cases u <;> cases v <;> rfl
      · simp only [matchExAlpha_def, hγ_eq]
        cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl
      · simp only [matchExAlpha_def, matchExBeta_def, hγ_eq]
        cases a <;> cases b <;> cases c <;> cases u <;> cases v <;> rfl

/-- The explicit non-trivial idempotent endomorphism $\gamma_0$ of `MatchThree` with
$\gamma_0(1_S) = 1_S$, $\gamma_0(x) = y$, $\gamma_0(y) = y$. -/
def matchExGamma0 : MatchThree →ₙ* MatchThree where
  toFun
    | .one => .one
    | .x => .y
    | .y => .y
  map_mul' a b := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma matchExGamma0_one : matchExGamma0 .one = .one := rfl
@[simp, grind =] lemma matchExGamma0_x : matchExGamma0 .x = .y := rfl
@[simp, grind =] lemma matchExGamma0_y : matchExGamma0 .y = .y := rfl

/-- Bundled `MatchedQuadruple` witness on `MatchThree` and `MatchTwo` using `matchExGamma0`. -/
def matchExQuadruple0 :
    MatchedQuadruple (endomorphismSol matchExGamma0 (fun a ↦ by cases a <;> rfl))
      (kacTakesakiSol MatchTwo) := by
  have hQ := (isMatchedQuadruple_matchThree_iff matchExGamma0 (fun a ↦ by cases a <;> rfl)).mpr
    (Or.inr ⟨rfl, rfl, rfl⟩)
  exact ⟨matchExAlpha matchExGamma0, matchExBeta, hQ.1, hQ.2.1, hQ.2.2.1,
    fun a b c u v ↦ hQ.2.2.2.1 a b c u v, fun a b c u v ↦ hQ.2.2.2.2 a b c u v⟩

/-- Exact four-branch piecewise formula for the matched product PE solution
`matchExQuadruple0.matchedSol` (Example 1.10). -/
theorem matchExQuadruple0_matchedSol_cases (a b : MatchThree) (u v : MatchTwo) :
    matchExQuadruple0.matchedSol.toMap (⟨a, u⟩, ⟨b, v⟩) =
      if b = .one then
        if u = .one then (⟨a, v⟩, ⟨.one, v⟩) else (⟨a, u * v⟩, ⟨.one, v⟩)
      else
        if u = .one then (⟨a * b, v⟩, ⟨matchExGamma0 b, v⟩)
        else (⟨a * matchExGamma0 b, v⟩, ⟨matchExGamma0 b, v⟩) := by
  cases a <;> cases b <;> cases u <;> cases v <;> rfl

/-- Counterexample idempotent endomorphism $\gamma_{\mathrm{bad}}$ of `MatchThree` sending
$1_S \mapsto 1_S$ and $x, y \mapsto x$. -/
def matchExGammaBad : MatchThree →ₙ* MatchThree where
  toFun
    | .one => .one
    | .x => .x
    | .y => .x
  map_mul' a b := by cases a <;> cases b <;> rfl

@[simp, grind =] lemma matchExGammaBad_one : matchExGammaBad .one = .one := rfl
@[simp, grind =] lemma matchExGammaBad_x : matchExGammaBad .x = .x := rfl
@[simp, grind =] lemma matchExGammaBad_y : matchExGammaBad .y = .x := rfl

/-- `matchExGammaBad` is an idempotent endomorphism of `MatchThree`. -/
theorem matchExGammaBad_idem (a : MatchThree) :
    matchExGammaBad (matchExGammaBad a) = matchExGammaBad a := by
  cases a <;> rfl

/-- Disproof of the unrestricted Example 1.10 claim: for `matchExGammaBad`, the product operation
on `MatchedProduct (matchExAlpha matchExGammaBad) matchExBeta` fails associativity. -/
theorem not_associative_matchedProduct_matchExGammaBad :
    ∃ p q r : MatchedProduct (matchExAlpha matchExGammaBad) matchExBeta,
      (p * q) * r ≠ p * (q * r) := by
  refine ⟨⟨.one, .z⟩, ⟨.x, .one⟩, ⟨.y, .one⟩, ?_⟩
  decide

/-- Disproof of the unrestricted Example 1.10 claim: `(endomorphismSol matchExGammaBad _,
kacTakesakiSol MatchTwo, matchExAlpha matchExGammaBad, matchExBeta)` is not a matched
quadruple. -/
theorem not_matchedQuadruple_matchExGammaBad :
    ¬ IsMatchThreeQuadruple matchExGammaBad := by
  intro h
  rcases (isMatchedQuadruple_matchThree_iff matchExGammaBad matchExGammaBad_idem).mp h with
    heq | ⟨_, hx, _⟩
  · exact absurd (DFunLike.congr_fun heq .y) (by decide)
  · exact absurd hx (by decide)

end MatchExample

end Papers.arxiv_2312_16958
