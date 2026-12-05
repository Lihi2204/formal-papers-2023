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

public import Papers.arxiv_2312_16958.Defs
public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.GroupTheory.Semigroup.Stability
public import PaperLib.GroupTheory.Semigroup.InverseStructure
public import PaperLib.GroupTheory.Semigroup.InverseQuotient
public import PaperLib.GroupTheory.Semigroup.CliffordNormal
public import PaperLib.GroupTheory.Semigroup.Brandt

/-!
# Pentagon Equation Solutions on Clifford Semigroups and Howie's Congruence Pairs

This module formalizes Section 2 (pentagon equation solutions on Clifford semigroups) and the
Clifford semigroup case of Section 5 (commutative and cocommutative solutions) from Marzia
Mazzotta, *Set-theoretical solutions to the pentagon equation: a survey* (`arXiv:2312.16958`,
`cimart_16958.tex`).

## Main declarations

- `PESolution.IsEInvariant`, `PESolution.IsEFixed`, `cliffordIdSol`, `cliffordIdemSol`,
  `cliffordConstIdemSol`: $\mathcal{E}(X)$-invariant and $\mathcal{E}(X)$-fixed PE solutions and
  the canonical Clifford semigroup families $\mathcal{I}, \mathcal{F}, \mathcal{E}$.
- `CliffordThree`, `cliffordThreeGamma`, `cliffordThreeSol`, `isEInvariant_cliffordThreeSol`:
  three-element commutative Clifford monoid $M = \{1, x, y\}$ and its $\mathcal{E}(M)$-invariant
  PE solution.
- `IsNormalIdempotentCon`, `IsNormalInverseSubsemigroup`, `IsCongruencePair`, `conKernel`,
  `conTrace`, `conOfCongruencePair`, `isCongruencePair_conKernel_conTrace`,
  `conKernel_conOfCongruencePair`, `conTrace_conOfCongruencePair`,
  `conOfCongruencePair_conKernel_conTrace`: Howie's congruence-pair correspondence on inverse
  semigroups (Howie Theorem 5.3.3), together with counterexamples documenting the two definitional
  omissions in the survey text.
- `cliffordEInvariantSol`, `isEInvariant_cliffordEInvariantSol`,
  `PESolution.IsEInvariant.isCongruencePair`, `PESolution.IsEInvariant.isGroupCongruence`,
  `PESolution.IsEInvariant.range_theta_isSystemOfReps`,
  `PESolution.IsEInvariant.theta_eq_star_theta_mul`, `isomorphic_iff_of_isEInvariant`:
  complete characterization and isomorphism criterion for $\mathcal{E}(X)$-invariant PE solutions
  on Clifford semigroups.
- `idemPosetOf`, `toMaximalSubgroup`, `cliffordEFixedSol`, `isEFixed_cliffordEFixedSol`,
  `cliffordEFixedEndoSol`, `cliffordEFixedSol_kernel_eq_iUnion`: construction of
  $\mathcal{E}(X)$-fixed PE solutions on a Clifford semigroup from maximal subgroups $H_e$ and its
  kernel union formula.
- `PESolution.isCommutative_clifford_iff`, `PESolution.isCocommutative_clifford_iff`,
  `existsUnique_isCocommutative_clifford`: characterizations of commutative and cocommutative PE
  solutions on Clifford semigroups.

## Source correspondence

References in `cimart_16958.tex`:
- Section 2, canonical examples $\mathcal{I}, \mathcal{F}, \mathcal{E}$ and Definition 2.1
  (lines 281--296): `PESolution.IsEInvariant`, `PESolution.IsEFixed`, `cliffordIdSol`,
  `cliffordIdemSol`, `cliffordConstIdemSol`.
- Section 2, Example 2.2 (lines 298--300): `CliffordThree`, `cliffordThreeGamma`,
  `cliffordThreeSol`, `isEInvariant_cliffordThreeSol`.
- Section 2, Theorem 2.3, `\label{theo_rho}` (Howie Theorem 5.3.3, lines 303--325):
  `IsNormalIdempotentCon`, `IsNormalInverseSubsemigroup`, `IsCongruencePair`, `conKernel`,
  `conTrace`, `conOfCongruencePair`, `isCongruencePair_conKernel_conTrace`,
  `conKernel_conOfCongruencePair`, `conTrace_conOfCongruencePair`,
  `conOfCongruencePair_conKernel_conTrace`.
- Section 2, Theorem 2.4, `\label{propmu}` (lines 330--349): `cliffordEInvariantSol`,
  `isEInvariant_cliffordEInvariantSol`, `PESolution.IsEInvariant.theta_eq_of_isIdempotentElem`,
  `PESolution.IsEInvariant.isCongruencePair`, `PESolution.IsEInvariant.isGroupCongruence`,
  `PESolution.IsEInvariant.range_theta_isSystemOfReps`,
  `PESolution.IsEInvariant.con_theta_rel_self`,
  `PESolution.IsEInvariant.theta_mul_eq_theta_mul_star_theta`,
  `PESolution.IsEInvariant.theta_eq_star_theta_mul`.
- Section 2, Proposition 2.5 (lines 351--354): `isomorphic_iff_of_isEInvariant`.
- Section 2, Proposition 2.6, `\label{theo_costru}` (lines 360--367): `cliffordEFixedSol`,
  `isEFixed_cliffordEFixedSol`.
- Section 2, Example 2.7 (lines 369--372): `cliffordEFixedEndoSol`,
  `cliffordEFixedEndoSol_theta`.
- Section 2, Proposition 2.8 (lines 378--380): `cliffordEFixedSol_kernel_eq_iUnion`.
- Section 5, Proposition 5.2, Clifford semigroup case (lines 587--594):
  `PESolution.isCommutative_clifford_iff`,
  `PESolution.isCommutative_clifford_iff_exists_endomorphismSol`,
  `PESolution.isCocommutative_clifford_iff`,
  `PESolution.isCocommutative_clifford_iff_eq_kacTakesakiSol`,
  `existsUnique_isCocommutative_clifford`.

## Formalization Notes

- Section 2, lines 307--310 (`\label{theo_rho}`, Howie Theorem 5.3.3): two hypotheses are omitted
  in the stated definitions of a normal inverse subsemigroup and a congruence pair:
  1. Line 307 requires $a^{-1} K a \subseteq K$ only for $a \in K$ rather than for all $a \in X$.
     On `GroupAsInverseSemigroup (Equiv.Perm (Fin 3))` with $K = \{1, (0\;1)\}$ and $\tau = \perp$,
     the weaker condition holds yet $\{(a, b) \mid ab^{-1} \in K\}$ fails to be a congruence
     (`not_con_of_conj_mem_self_perm_fin3`).
  2. Lines 307--310 omit the second congruence-pair condition $\forall k \in K,\;
     (kk^{-1}, k^{-1}k) \in \tau$. On the five-element Brandt semigroup
     `Semigroup.BrandtSemigroup Unit (Fin 2)` with $K = \mathrm{Set.univ}$ and $\tau = \perp$,
     all stated conditions hold yet
     $\{(a, b) \mid (a^{-1}a, b^{-1}b) \in \tau \land ab^{-1} \in K\}$
     fails left compatibility (`not_con_of_missing_cp2_brandt_two`).
-/

@[expose] public section

namespace Papers.arxiv_2312_16958

/-! ### 1. Idempotent-Invariant and Idempotent-Fixed PE Solutions -/

section IdempotentClasses

variable {X Y : Type*} [Semigroup X] [Semigroup Y]

/-- A PE solution $S$ on a semigroup $X$ is $\mathcal{E}(X)$-invariant if $\theta_x(e) =
\theta_x(f)$ for all $x \in X$ and all idempotents $e, f \in \mathcal{E}(X)$. -/
def PESolution.IsEInvariant (S : PESolution X) : Prop :=
  ∀ x : X, ∀ e f : X, IsIdempotentElem e → IsIdempotentElem f → S.theta x e = S.theta x f
lemma PESolution.isEInvariant_def (S : PESolution X) :
    S.IsEInvariant =
      (∀ x : X, ∀ e f : X, IsIdempotentElem e → IsIdempotentElem f → S.theta x e = S.theta x f) :=
  rfl
@[simp, grind =] lemma PESolution.isEInvariant_iff (S : PESolution X) :
    S.IsEInvariant ↔
      ∀ x : X, ∀ e f : X, IsIdempotentElem e → IsIdempotentElem f → S.theta x e = S.theta x f :=
  Iff.rfl

/-- An $\mathcal{E}(X)$-invariant PE solution satisfies $\theta_x(e) = \theta_x(f)$ for any
idempotents $e$ and $f$. -/
theorem PESolution.IsEInvariant.theta_eq {S : PESolution X} (hS : S.IsEInvariant) (x : X)
    {e f : X} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) : S.theta x e = S.theta x f :=
  hS x e f he hf

private theorem isEInvariant_mp {S : PESolution X} {T : PESolution Y} (e : S.Equiv T)
    (hS : S.IsEInvariant) : T.IsEInvariant := fun u f₁ f₂ hf₁ hf₂ ↦ by
  have hf₁' : IsIdempotentElem (e.symm f₁) := by rw [IsIdempotentElem, ← map_mul e.symm, hf₁.eq]
  have hf₂' : IsIdempotentElem (e.symm f₂) := by rw [IsIdempotentElem, ← map_mul e.symm, hf₂.eq]
  have h := congr_arg e (hS (e.symm u) (e.symm f₁) (e.symm f₂) hf₁' hf₂')
  simpa only [PESolution.Equiv.apply_theta, PESolution.Equiv.apply_symm_apply] using h

/-- Invariance of `PESolution.IsEInvariant` under PE solution isomorphism. -/
theorem PESolution.Equiv.isEInvariant_iff {S : PESolution X} {T : PESolution Y} (e : S.Equiv T) :
    S.IsEInvariant ↔ T.IsEInvariant := ⟨isEInvariant_mp e, isEInvariant_mp e.symm⟩

/-- Invariance of `PESolution.IsEInvariant` across isomorphic PE solutions. -/
theorem PESolution.Isomorphic.isEInvariant_iff {S : PESolution X} {T : PESolution Y}
    (h : S.Isomorphic T) : S.IsEInvariant ↔ T.IsEInvariant := let ⟨e⟩ := h; e.isEInvariant_iff

/-- A PE solution $S$ on a semigroup $X$ is $\mathcal{E}(X)$-fixed if $\theta_x(e) = e$ for all
$x \in X$ and all idempotents $e \in \mathcal{E}(X)$. -/
def PESolution.IsEFixed (S : PESolution X) : Prop :=
  ∀ x : X, ∀ e : X, IsIdempotentElem e → S.theta x e = e
lemma PESolution.isEFixed_def (S : PESolution X) :
    S.IsEFixed = (∀ x : X, ∀ e : X, IsIdempotentElem e → S.theta x e = e) := rfl
@[simp, grind =] lemma PESolution.isEFixed_iff (S : PESolution X) :
    S.IsEFixed ↔ ∀ x : X, ∀ e : X, IsIdempotentElem e → S.theta x e = e := Iff.rfl

/-- An $\mathcal{E}(X)$-fixed PE solution fixes every idempotent $e \in \mathcal{E}(X)$. -/
theorem PESolution.IsEFixed.theta_eq {S : PESolution X} (hS : S.IsEFixed) (x : X) {e : X}
    (he : IsIdempotentElem e) : S.theta x e = e := hS x e he

private theorem isEFixed_mp {S : PESolution X} {T : PESolution Y} (e : S.Equiv T)
    (hS : S.IsEFixed) : T.IsEFixed := fun u f hf ↦ by
  have hf' : IsIdempotentElem (e.symm f) := by rw [IsIdempotentElem, ← map_mul e.symm, hf.eq]
  have h := congr_arg e (hS (e.symm u) (e.symm f) hf')
  simpa only [PESolution.Equiv.apply_theta, PESolution.Equiv.apply_symm_apply] using h

/-- Invariance of `PESolution.IsEFixed` under PE solution isomorphism. -/
theorem PESolution.Equiv.isEFixed_iff {S : PESolution X} {T : PESolution Y} (e : S.Equiv T) :
    S.IsEFixed ↔ T.IsEFixed := ⟨isEFixed_mp e, isEFixed_mp e.symm⟩

/-- Invariance of `PESolution.IsEFixed` across isomorphic PE solutions. -/
theorem PESolution.Isomorphic.isEFixed_iff {S : PESolution X} {T : PESolution Y}
    (h : S.Isomorphic T) : S.IsEFixed ↔ T.IsEFixed := let ⟨e⟩ := h; e.isEFixed_iff

end IdempotentClasses

section CanonicalCliffordSolutions
open InverseSemigroup
variable {X : Type*} [InverseSemigroup X]

/-- The Kac--Takesaki PE solution $\mathcal{I}(x, y) = (xy, y)$ on an inverse semigroup $X$. -/
def cliffordIdSol (X : Type*) [Semigroup X] : PESolution X := kacTakesakiSol X
lemma cliffordIdSol_def (X : Type*) [Semigroup X] : cliffordIdSol X = kacTakesakiSol X := rfl
@[simp, grind =] lemma cliffordIdSol_theta (X : Type*) [Semigroup X] (x y : X) :
    (cliffordIdSol X).theta x y = y := rfl

/-- The identity PE solution $\mathcal{I}(x, y) = (xy, y)$ is $\mathcal{E}(X)$-fixed on any
semigroup $X$. -/
theorem isEFixed_cliffordIdSol (X : Type*) [Semigroup X] : (cliffordIdSol X).IsEFixed :=
  fun _ _ _ ↦ rfl

/-- The idempotent-projection PE solution $\mathcal{F}(x, y) = (xy, yy^*)$ on a Clifford
semigroup $X$. -/
def cliffordIdemSol (hC : Semigroup.IsCliffordSemigroup X) : PESolution X where
  theta _ y := y * star y
  mul_theta _ y z := (hC.mul_star_mul y z).symm
  theta_theta _ _ z := by
    have hz : IsIdempotentElem (z * star z) := mul_star_self_mem_idempotents z
    rw [star_eq_self_of_mem_idempotents hz, hz.eq]
lemma cliffordIdemSol_def (hC : Semigroup.IsCliffordSemigroup X) :
    (cliffordIdemSol hC).theta = fun _ y ↦ y * star y := rfl
@[simp, grind =] lemma cliffordIdemSol_theta (hC : Semigroup.IsCliffordSemigroup X) (x y : X) :
    (cliffordIdemSol hC).theta x y = y * star y := rfl

/-- The PE solution $\mathcal{F}(x, y) = (xy, yy^*)$ on a Clifford semigroup $X$ is
$\mathcal{E}(X)$-fixed. -/
theorem isEFixed_cliffordIdemSol (hC : Semigroup.IsCliffordSemigroup X) :
    (cliffordIdemSol hC).IsEFixed := fun _ e he ↦ by
  rw [cliffordIdemSol_theta, star_eq_self_of_mem_idempotents he, he.eq]

/-- The constant-idempotent PE solution $\mathcal{E}(x, y) = (xy, e)$ associated with an
idempotent $e \in \mathcal{E}(X)$. -/
def cliffordConstIdemSol {e : X} (he : IsIdempotentElem e) : PESolution X where
  theta _ _ := e
  mul_theta _ _ _ := he.eq
  theta_theta _ _ _ := rfl
lemma cliffordConstIdemSol_def {e : X} (he : IsIdempotentElem e) :
    (cliffordConstIdemSol he).theta = fun _ _ ↦ e := rfl
@[simp, grind =] lemma cliffordConstIdemSol_theta {e : X} (he : IsIdempotentElem e) (x y : X) :
    (cliffordConstIdemSol he).theta x y = e := rfl

/-- Every constant-idempotent PE solution $\mathcal{E}(x, y) = (xy, e)$ is
$\mathcal{E}(X)$-invariant. -/
theorem isEInvariant_cliffordConstIdemSol {e : X} (he : IsIdempotentElem e) :
    (cliffordConstIdemSol he).IsEInvariant := fun _ _ _ _ _ ↦ rfl

end CanonicalCliffordSolutions

/-! ### 2. Three-Element Commutative Clifford Monoid (Example 2.2) -/

section CliffordThreeExample

/-- Three-element commutative Clifford monoid $M = \{1, x, y\}$ with $x^2 = x$, $y^2 = x$, and
$xy = yx = y$. -/
inductive CliffordThree
  /-- The identity element $1$. -/ | one
  /-- The non-identity idempotent $x$. -/ | x
  /-- The involution generator $y$ with $y^2 = x$. -/ | y
  deriving DecidableEq

namespace CliffordThree
/-- Finite enumeration of `CliffordThree`. -/
instance instFintype : Fintype CliffordThree := ⟨{.one, .x, .y}, fun a ↦ by cases a <;> simp⟩
/-- Identity element `1` of `CliffordThree`. -/
instance instOne : One CliffordThree := ⟨.one⟩
/-- Multiplication on `CliffordThree`: $1$ is the identity, $x^2 = y^2 = x$, and
$xy = yx = y$. -/
instance instMul : Mul CliffordThree where
  mul
    | .one, b => b | a, .one => a
    | .x, .x => .x | .x, .y => .y | .y, .x => .y | .y, .y => .x
/-- Trivial involution `star = id` on `CliffordThree`. -/
instance instStar : Star CliffordThree := ⟨id⟩
/-- Commutative monoid structure on `CliffordThree`. -/
instance instCommMonoid : CommMonoid CliffordThree where
  mul_assoc a b c := by cases a <;> cases b <;> cases c <;> rfl
  one_mul a := by cases a <;> rfl
  mul_one a := by cases a <;> rfl
  mul_comm a b := by cases a <;> cases b <;> rfl
/-- Involutive star-monoid structure on `CliffordThree`. -/
instance instStarMul : StarMul CliffordThree where
  star_involutive _ := rfl
  star_mul a b := by cases a <;> cases b <;> rfl
/-- Inverse semigroup structure on `CliffordThree`. -/
instance instInverseSemigroup : InverseSemigroup CliffordThree where
  mul_star_mul_self a := by cases a <;> rfl
  comm_of_idempotent {e f} _ _ := mul_comm e f
@[simp, grind =] lemma one_eq : (1 : CliffordThree) = .one := rfl
@[simp, grind =] lemma star_eq (a : CliffordThree) : star a = a := rfl
/-- `CliffordThree` is a Clifford semigroup. -/
theorem isCliffordSemigroup : Semigroup.IsCliffordSemigroup CliffordThree :=
  fun e _ a ↦ mul_comm e a
/-- The idempotents of `CliffordThree` are precisely `1` and `x`. -/
theorem isIdempotentElem_iff {a : CliffordThree} : IsIdempotentElem a ↔ a = .one ∨ a = .x := by
  cases a with
  | one => exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ rfl⟩
  | x => exact ⟨fun _ ↦ Or.inr rfl, fun _ ↦ rfl⟩
  | y =>
    constructor
    · intro h; cases h
    · rintro (h | h) <;> cases h
end CliffordThree

/-- The idempotent endomorphism $\gamma : M \to_{\mathrm{n}*} M$ on `CliffordThree` given by
$\gamma(1) = \gamma(x) = x$ and $\gamma(y) = y$. -/
def cliffordThreeGamma : CliffordThree →ₙ* CliffordThree where
  toFun | .one => .x | .x => .x | .y => .y
  map_mul' a b := by cases a <;> cases b <;> rfl
@[simp, grind =] lemma cliffordThreeGamma_one : cliffordThreeGamma .one = .x := rfl
@[simp, grind =] lemma cliffordThreeGamma_x : cliffordThreeGamma .x = .x := rfl
@[simp, grind =] lemma cliffordThreeGamma_y : cliffordThreeGamma .y = .y := rfl

/-- Idempotence of `cliffordThreeGamma`: $\gamma(\gamma(a)) = \gamma(a)$. -/
theorem cliffordThreeGamma_comp_self (a : CliffordThree) :
    cliffordThreeGamma (cliffordThreeGamma a) = cliffordThreeGamma a := by cases a <;> rfl

/-- The $\mathcal{E}(M)$-invariant PE solution $s(a, b) = (ab, \gamma(b))$ on
`CliffordThree`. -/
def cliffordThreeSol : PESolution CliffordThree :=
  endomorphismSol cliffordThreeGamma cliffordThreeGamma_comp_self
lemma cliffordThreeSol_def :
    cliffordThreeSol = endomorphismSol cliffordThreeGamma cliffordThreeGamma_comp_self := rfl
@[simp, grind =] lemma cliffordThreeSol_theta (a b : CliffordThree) :
    cliffordThreeSol.theta a b = cliffordThreeGamma b := rfl

/-- `cliffordThreeSol` is an $\mathcal{E}(M)$-invariant PE solution on `CliffordThree`. -/
theorem isEInvariant_cliffordThreeSol : cliffordThreeSol.IsEInvariant := by
  intro _ e f he hf
  rcases CliffordThree.isIdempotentElem_iff.mp he with rfl | rfl <;>
    rcases CliffordThree.isIdempotentElem_iff.mp hf with rfl | rfl <;> rfl

end CliffordThreeExample

/-! ### 3. Howie's Congruence-Pair Correspondence (Theorem 2.3) -/

section HowieCongruencePairs
open InverseSemigroup

/-- Meet multiplication on `Semigroup.IdempotentPoset X` ($e \cdot f = e \sqcap f$), matching
`Semigroup.InfSemigroup` with underlying product `e.val * f.val`. -/
scoped instance instSemigroupIdempotentPoset {X : Type*} [InverseSemigroup X] :
    Semigroup (Semigroup.IdempotentPoset X) where
  mul e f := e ⊓ f
  mul_assoc e f g := Semigroup.IdempotentPoset.ext (mul_assoc e.val f.val g.val)

section Definitions
variable {X : Type*} [InverseSemigroup X]

/-- A congruence $\tau$ on the semilattice of idempotents `Semigroup.IdempotentPoset X` is
*normal* (self-conjugate) if $e \mathrel{\tau} f \implies a^* e a \mathrel{\tau} a^* f a$ for
all $e, f \in E(X)$ and all $a \in X$. -/
def IsNormalIdempotentCon (τ : Con (Semigroup.IdempotentPoset X)) : Prop :=
  ∀ (e f : Semigroup.IdempotentPoset X), τ e f → ∀ a : X,
    τ ⟨star a * e.val * a, conj_mem_idempotents a e.isIdempotent⟩
      ⟨star a * f.val * a, conj_mem_idempotents a f.isIdempotent⟩
lemma isNormalIdempotentCon_def (τ : Con (Semigroup.IdempotentPoset X)) :
    IsNormalIdempotentCon τ = (∀ (e f : Semigroup.IdempotentPoset X), τ e f → ∀ a : X,
      τ ⟨star a * e.val * a, conj_mem_idempotents a e.isIdempotent⟩
        ⟨star a * f.val * a, conj_mem_idempotents a f.isIdempotent⟩) := rfl
@[simp, grind =] lemma isNormalIdempotentCon_iff (τ : Con (Semigroup.IdempotentPoset X)) :
    IsNormalIdempotentCon τ ↔ ∀ (e f : Semigroup.IdempotentPoset X), τ e f → ∀ a : X,
      τ ⟨star a * e.val * a, conj_mem_idempotents a e.isIdempotent⟩
        ⟨star a * f.val * a, conj_mem_idempotents a f.isIdempotent⟩ := Iff.rfl

/-- A subset $K \subseteq X$ of an inverse semigroup is a *normal inverse subsemigroup*
(also called normal and full) if $E(X) \subseteq K$, $K$ is closed under multiplication and `star`,
and $a^* k a \in K$ for all $a \in X$ and $k \in K$. -/
def IsNormalInverseSubsemigroup (K : Set X) : Prop :=
  idempotents X ⊆ K ∧ (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧
    (∀ a ∈ K, star a ∈ K) ∧ (∀ a : X, ∀ k ∈ K, star a * k * a ∈ K)
lemma isNormalInverseSubsemigroup_def (K : Set X) :
    IsNormalInverseSubsemigroup K = (idempotents X ⊆ K ∧ (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧
      (∀ a ∈ K, star a ∈ K) ∧ (∀ a : X, ∀ k ∈ K, star a * k * a ∈ K)) := rfl
@[simp, grind =] lemma isNormalInverseSubsemigroup_iff (K : Set X) :
    IsNormalInverseSubsemigroup K ↔ idempotents X ⊆ K ∧ (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧
      (∀ a ∈ K, star a ∈ K) ∧ (∀ a : X, ∀ k ∈ K, star a * k * a ∈ K) := Iff.rfl
lemma IsNormalInverseSubsemigroup.idempotents_subset {K : Set X}
    (hK : IsNormalInverseSubsemigroup K) : idempotents X ⊆ K := hK.1
lemma IsNormalInverseSubsemigroup.mul_mem {K : Set X} (hK : IsNormalInverseSubsemigroup K)
    {a b : X} (ha : a ∈ K) (hb : b ∈ K) : a * b ∈ K := hK.2.1 a ha b hb
lemma IsNormalInverseSubsemigroup.star_mem {K : Set X} (hK : IsNormalInverseSubsemigroup K)
    {a : X} (ha : a ∈ K) : star a ∈ K := hK.2.2.1 a ha
lemma IsNormalInverseSubsemigroup.conj_mem {K : Set X} (hK : IsNormalInverseSubsemigroup K)
    (a : X) {k : X} (hk : k ∈ K) : star a * k * a ∈ K := hK.2.2.2 a k hk
lemma IsNormalInverseSubsemigroup.isInverseSubsemigroup {K : Set X}
    (hK : IsNormalInverseSubsemigroup K) : IsInverseSubsemigroup K :=
  ⟨fun _ _ ha hb ↦ hK.mul_mem ha hb, fun _ ha ↦ hK.star_mem ha⟩

/-- A pair $(K, \tau)$ consisting of a subset $K \subseteq X$ and a congruence $\tau$ on
`Semigroup.IdempotentPoset X` is a *congruence pair* of $X$ if $K$ is a normal inverse
subsemigroup, $\tau$ is a normal idempotent congruence, $a e \in K \land (e, a^* a) \in \tau
\implies a \in K$ for all $a \in X, e \in E(X)$, and $(k k^*, k^* k) \in \tau$ for all $k \in K$.
-/
def IsCongruencePair (K : Set X) (τ : Con (Semigroup.IdempotentPoset X)) : Prop :=
  IsNormalInverseSubsemigroup K ∧ IsNormalIdempotentCon τ ∧
    (∀ (a : X) (e : Semigroup.IdempotentPoset X),
      a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
    (∀ k ∈ K, τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
      ⟨star k * k, star_mul_self_mem_idempotents k⟩)
lemma isCongruencePair_def (K : Set X) (τ : Con (Semigroup.IdempotentPoset X)) :
    IsCongruencePair K τ = (IsNormalInverseSubsemigroup K ∧ IsNormalIdempotentCon τ ∧
      (∀ (a : X) (e : Semigroup.IdempotentPoset X),
        a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
      (∀ k ∈ K, τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩)) := rfl
@[simp, grind =] lemma isCongruencePair_iff (K : Set X) (τ : Con (Semigroup.IdempotentPoset X)) :
    IsCongruencePair K τ ↔ IsNormalInverseSubsemigroup K ∧ IsNormalIdempotentCon τ ∧
      (∀ (a : X) (e : Semigroup.IdempotentPoset X),
        a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
      (∀ k ∈ K, τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩) := Iff.rfl

/-- The *kernel* $\mathrm{Ker}\,\rho = \{x \in X \mid \exists e \in E(X),\; (x, e) \in \rho\}$
of a congruence $\rho$ on an inverse semigroup $X$. -/
def conKernel (ρ : Con X) : Set X := {x : X | ∃ e : X, IsIdempotentElem e ∧ ρ x e}
lemma conKernel_def (ρ : Con X) : conKernel ρ = {x : X | ∃ e : X, IsIdempotentElem e ∧ ρ x e} := rfl
@[simp, grind =] lemma mem_conKernel_iff {ρ : Con X} {x : X} :
    x ∈ conKernel ρ ↔ ∃ e : X, IsIdempotentElem e ∧ ρ x e := Iff.rfl

/-- The *trace* $\mathrm{tr}\,\rho$ of a congruence $\rho$ on an inverse semigroup $X$, obtained by
restricting $\rho$ to `Semigroup.IdempotentPoset X`. -/
def conTrace (ρ : Con X) : Con (Semigroup.IdempotentPoset X) where
  r e f := ρ e.val f.val
  iseqv := ⟨fun e ↦ ρ.refl e.val, fun h ↦ ρ.symm h, fun h₁ h₂ ↦ ρ.trans h₁ h₂⟩
  mul' h₁ h₂ := ρ.mul h₁ h₂
lemma conTrace_def (ρ : Con X) (e f : Semigroup.IdempotentPoset X) :
    conTrace ρ e f ↔ ρ e.val f.val := Iff.rfl
@[simp, grind =] lemma conTrace_rel_iff (ρ : Con X) (e f : Semigroup.IdempotentPoset X) :
    conTrace ρ e f ↔ ρ e.val f.val := Iff.rfl

end Definitions

section HowieCorrespondence
variable {X : Type*} [InverseSemigroup X]

private lemma IsNormalIdempotentCon.conj_eq {τ : Con (Semigroup.IdempotentPoset X)}
    (hτ : IsNormalIdempotentCon τ) {e f e' f' : Semigroup.IdempotentPoset X}
    (ht : τ e f) (c : X) (he : star c * e.val * c = e'.val) (hf : star c * f.val * c = f'.val) :
    τ e' f' := by
  have h1 : (⟨star c * e.val * c, conj_mem_idempotents c e.isIdempotent⟩ :
      Semigroup.IdempotentPoset X) = e' := Semigroup.IdempotentPoset.ext he
  have h2 : (⟨star c * f.val * c, conj_mem_idempotents c f.isIdempotent⟩ :
      Semigroup.IdempotentPoset X) = f' := Semigroup.IdempotentPoset.ext hf
  exact h1 ▸ h2 ▸ hτ e f ht c

/-- First component compatibility for a congruence pair $(K, \tau)$: $(a^* a, b^* b) \in \tau$
and $a b^* \in K$ imply $(a a^*, b b^*) \in \tau$. -/
theorem IsCongruencePair.tau_mul_star_self {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) {a b : X}
    (ht : τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hk : a * star b ∈ K) :
    τ ⟨a * star a, mul_star_self_mem_idempotents a⟩
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ := by
  let k : X := a * star b
  have hk1 : τ ⟨a * star a, mul_star_self_mem_idempotents a⟩
      ⟨k * star k, mul_star_self_mem_idempotents k⟩ :=
    h.2.1.conj_eq ht (star a)
      (by dsimp only; rw [star_star, mul_assoc, star_mul_self_mul_star])
      (by dsimp only; simp only [k, star_mul, star_star, mul_assoc])
  have hk3 : τ ⟨star k * k, star_mul_self_mem_idempotents k⟩
      ⟨b * star b, mul_star_self_mem_idempotents b⟩ :=
    h.2.1.conj_eq ht (star b)
      (by dsimp only; simp only [k, star_mul, star_star, mul_assoc])
      (by dsimp only; rw [star_star, mul_assoc, star_mul_self_mul_star])
  exact τ.trans hk1 (τ.trans (h.2.2.2 k hk) hk3)

/-- Symmetry of kernel membership for a congruence pair $(K, \tau)$: $(a^* a, b^* b) \in \tau$ and
$a b^* \in K$ imply $a^* b \in K$. -/
theorem IsCongruencePair.star_mul_mem {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) {a b : X}
    (ht : τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩) (hk : a * star b ∈ K) : star a * b ∈ K := by
  let u : X := star a * b
  let e : Semigroup.IdempotentPoset X := ⟨star a * a, star_mul_self_mem_idempotents a⟩
  have hue : u * e.val ∈ K := by
    simpa only [u, e, star_mul, star_star, mul_assoc] using h.1.conj_mem a (h.1.star_mem hk)
  have hτb : τ ⟨star u * u, star_mul_self_mem_idempotents u⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ :=
    h.2.1.conj_eq (h.tau_mul_star_self ht hk) b
      (by dsimp only; simp only [u, star_mul, star_star, mul_assoc])
      (by dsimp only; rw [← mul_assoc (star b) b (star b), star_mul_self_mul_star])
  exact h.2.2.1 u e hue (τ.trans ht (τ.symm hτb))

/-- Transitivity helper for the relation induced by a congruence pair $(K, \tau)$. -/
theorem IsCongruencePair.trans_mul_star {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) {a b c : X}
    (htab : τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩)
    (hkab : a * star b ∈ K) (hkbc : b * star c ∈ K) : a * star c ∈ K := by
  let x : X := a * star c
  have hf_idem : IsIdempotentElem (c * (star b * b) * star c) := by
    have hc := conj_mem_idempotents (star c) (star_mul_self_mem_idempotents b)
    rwa [star_star] at hc
  let f : Semigroup.IdempotentPoset X := ⟨c * (star b * b) * star c, hf_idem⟩
  have hxf : x * f.val ∈ K := by
    have hid := idempotent_mul_eq_mul_conj (star c) (star_mul_self_mem_idempotents b)
    rw [star_star] at hid
    have heq : x * f.val = (a * star b) * (b * star c) :=
      calc x * f.val = a * (star c * (c * (star b * b) * star c)) := by simp only [x, f, mul_assoc]
        _ = a * ((star b * b) * star c) := by rw [← hid]
        _ = (a * star b) * (b * star c) := by simp only [mul_assoc]
    rw [heq]; exact h.1.mul_mem hkab hkbc
  have hτf : τ f ⟨star x * x, star_mul_self_mem_idempotents x⟩ :=
    h.2.1.conj_eq (τ.symm htab) (star c)
      (by dsimp only; simp only [f, star_star])
      (by dsimp only; simp only [x, star_mul, star_star, mul_assoc])
  exact h.2.2.1 x f hxf hτf

/-- Right multiplicative compatibility for the relation induced by a congruence pair $(K, \tau)$. -/
theorem IsCongruencePair.mul_right {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) {a b : X}
    (ht : τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩) (hk : a * star b ∈ K) (c : X) :
    τ ⟨star (a * c) * (a * c), star_mul_self_mem_idempotents (a * c)⟩
        ⟨star (b * c) * (b * c), star_mul_self_mem_idempotents (b * c)⟩ ∧
      (a * c) * star (b * c) ∈ K := by
  refine ⟨h.2.1.conj_eq ht c (by dsimp only; simp only [star_mul, mul_assoc])
      (by dsimp only; simp only [star_mul, mul_assoc]), ?_⟩
  have hcomm := comm_of_idempotent (star_mul_self_mem_idempotents b)
    (mul_star_self_mem_idempotents c)
  have heq : (a * c) * star (b * c) = (a * star b) * (b * (c * star c) * star b) :=
    calc (a * c) * star (b * c) = a * (c * star c) * star b := by simp only [star_mul, mul_assoc]
      _ = a * (c * star c) * (star b * b * star b) := by rw [star_mul_self_mul_star b]
      _ = a * ((c * star c) * (star b * b)) * star b := by simp only [mul_assoc]
      _ = a * ((star b * b) * (c * star c)) * star b := by rw [← hcomm]
      _ = (a * star b) * (b * (c * star c) * star b) := by simp only [mul_assoc]
  have hconj : b * (c * star c) * star b ∈ idempotents X := by
    simpa only [star_star] using conj_mem_idempotents (star b) (mul_star_self_mem_idempotents c)
  rw [heq]; exact h.1.mul_mem hk (h.1.idempotents_subset hconj)

/-- Left multiplicative compatibility for the relation induced by a congruence pair $(K, \tau)$. -/
theorem IsCongruencePair.mul_left {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) {a b : X}
    (ht : τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩) (hk : a * star b ∈ K) (c : X) :
    τ ⟨star (c * a) * (c * a), star_mul_self_mem_idempotents (c * a)⟩
        ⟨star (c * b) * (c * b), star_mul_self_mem_idempotents (c * b)⟩ ∧
      (c * a) * star (c * b) ∈ K := by
  have hτ_ms : τ ⟨(c * a) * star (c * a), mul_star_self_mem_idempotents (c * a)⟩
      ⟨(c * b) * star (c * b), mul_star_self_mem_idempotents (c * b)⟩ :=
    h.2.1.conj_eq (h.tau_mul_star_self ht hk) (star c)
      (by dsimp only; simp only [star_mul, star_star, mul_assoc])
      (by dsimp only; simp only [star_mul, star_star, mul_assoc])
  have hstar_prod : star (c * a) * (c * b) ∈ K := by
    have hcomm := comm_of_idempotent (mul_star_self_mem_idempotents b)
      (star_mul_self_mem_idempotents c)
    have heq : star (c * a) * (c * b) = (star a * b) * (star b * (star c * c) * b) :=
      calc star (c * a) * (c * b) = star a * (star c * c) * b := by simp only [star_mul, mul_assoc]
        _ = star a * (star c * c) * (b * star b * b) := by rw [mul_star_mul_self b]
        _ = star a * ((star c * c) * (b * star b)) * b := by simp only [mul_assoc]
        _ = star a * ((b * star b) * (star c * c)) * b := by rw [← hcomm]
        _ = (star a * b) * (star b * (star c * c) * b) := by simp only [mul_assoc]
    rw [heq]; exact h.1.mul_mem (h.star_mul_mem ht hk) (h.1.idempotents_subset
      (conj_mem_idempotents b (star_mul_self_mem_idempotents c)))
  refine ⟨?_, by simpa only [star_mul, star_star, mul_assoc] using h.1.conj_mem (star c) hk⟩
  have hτ' : τ ⟨star (star (c * a)) * star (c * a), star_mul_self_mem_idempotents (star (c * a))⟩
      ⟨star (star (c * b)) * star (c * b), star_mul_self_mem_idempotents (star (c * b))⟩ := by
    simpa only [star_star] using hτ_ms
  have hk' : star (c * a) * star (star (c * b)) ∈ K := by simpa only [star_star] using hstar_prod
  simpa only [star_star] using h.tau_mul_star_self hτ' hk'

/-- The congruence $\rho_{(K, \tau)}$ on an inverse semigroup $X$ determined by a congruence pair
$(K, \tau)$, relating $a$ and $b$ iff $(a^* a, b^* b) \in \tau$ and $a b^* \in K$. -/
def conOfCongruencePair {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) : Con X where
  r a b := τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ K
  iseqv :=
    { refl := fun a ↦ ⟨τ.refl _, h.1.idempotents_subset (mul_star_self_mem_idempotents a)⟩
      symm := fun ⟨ht, hk⟩ ↦ ⟨τ.symm ht, by simpa only [star_mul, star_star] using h.1.star_mem hk⟩
      trans := fun ⟨htab, hkab⟩ ⟨htbc, hkbc⟩ ↦
        ⟨τ.trans htab htbc, h.trans_mul_star htab hkab hkbc⟩ }
  mul' := by
    rintro a₁ b₁ a₂ b₂ ⟨ht₁, hk₁⟩ ⟨ht₂, hk₂⟩
    have hr := h.mul_right ht₁ hk₁ a₂; have hl := h.mul_left ht₂ hk₂ b₁
    exact ⟨τ.trans hr.1 hl.1, h.trans_mul_star hr.1 hr.2 hl.2⟩
lemma conOfCongruencePair_def {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) (a b : X) :
    conOfCongruencePair h a b ↔ τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ K := Iff.rfl
@[simp, grind =] lemma conOfCongruencePair_rel_iff {K : Set X}
    {τ : Con (Semigroup.IdempotentPoset X)} (h : IsCongruencePair K τ) (a b : X) :
    conOfCongruencePair h a b ↔ τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
      ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ K := Iff.rfl

/-- **Theorem 2.3 (Howie Theorem 5.3.3, part 1)**: for every congruence $\rho$ on an inverse
semigroup $X$, the pair $(\mathrm{Ker}\,\rho, \mathrm{tr}\,\rho)$ is a congruence pair. -/
theorem isCongruencePair_conKernel_conTrace (ρ : Con X) :
    IsCongruencePair (conKernel ρ) (conTrace ρ) := by
  refine ⟨⟨fun e he ↦ ⟨e, he, ρ.refl e⟩, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · rintro a ⟨e, he, hae⟩ b ⟨f, hf, hbf⟩; exact ⟨e * f, mul_mem_idempotents he hf, ρ.mul hae hbf⟩
  · rintro a ⟨e, he, hae⟩
    have hstar := star_rel_of_rel ρ hae; rw [star_eq_self_of_mem_idempotents he] at hstar
    exact ⟨e, he, hstar⟩
  · rintro a k ⟨e, he, hke⟩
    exact ⟨star a * e * a, conj_mem_idempotents a he,
      ρ.mul (ρ.mul (ρ.refl (star a)) hke) (ρ.refl a)⟩
  · intro e f hef a; rw [conTrace_rel_iff] at hef ⊢
    exact ρ.mul (ρ.mul (ρ.refl (star a)) hef) (ρ.refl a)
  · intro a e ⟨f, hf, haf⟩ hte; rw [conTrace_rel_iff] at hte
    have hmul := ρ.mul (ρ.refl a) (ρ.symm hte)
    rw [← mul_assoc, mul_star_mul_self] at hmul
    exact ⟨f, hf, ρ.trans hmul haf⟩
  · intro k ⟨e, he, hke⟩; rw [conTrace_rel_iff]
    have hstar : ρ (star k) e := by
      have h1 := star_rel_of_rel ρ hke; rwa [star_eq_self_of_mem_idempotents he] at h1
    have h1 : ρ (k * star k) e := by simpa only [he.eq] using ρ.mul hke hstar
    have h2 : ρ (star k * k) e := by simpa only [he.eq] using ρ.mul hstar hke
    exact ρ.trans h1 (ρ.symm h2)

/-- **Theorem 2.3 (Howie Theorem 5.3.3, part 2)**: recovering the kernel of $\rho_{(K, \tau)}$
yields $K$. -/
theorem conKernel_conOfCongruencePair {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) : conKernel (conOfCongruencePair h) = K := by
  ext a; rw [mem_conKernel_iff]
  constructor
  · rintro ⟨e, he, hrel⟩
    rcases (conOfCongruencePair_rel_iff h a e).mp hrel with ⟨ht, hk⟩
    have hes : star e * e = e := by rw [star_eq_self_of_mem_idempotents he, he.eq]
    have hae : a * e ∈ K := by simpa only [star_eq_self_of_mem_idempotents he] using hk
    have h1 : (⟨star e * e, star_mul_self_mem_idempotents e⟩ : Semigroup.IdempotentPoset X) =
        ⟨e, he⟩ := Semigroup.IdempotentPoset.ext hes
    exact h.2.2.1 a ⟨e, he⟩ hae (τ.symm (h1 ▸ ht))
  · intro ha
    refine ⟨star a * a, star_mul_self_mem_idempotents a, (conOfCongruencePair_rel_iff _ _ _).mpr ?_⟩
    refine ⟨?_, ?_⟩
    · have hst : IsIdempotentElem (star a * a) := star_mul_self_mem_idempotents a
      have heq : (⟨star (star a * a) * (star a * a),
          star_mul_self_mem_idempotents (star a * a)⟩ : Semigroup.IdempotentPoset X) =
          ⟨star a * a, hst⟩ := Semigroup.IdempotentPoset.ext <| by
        dsimp only; rw [star_eq_self_of_mem_idempotents hst, hst.eq]
      exact heq ▸ τ.refl _
    · rw [star_eq_self_of_mem_idempotents (star_mul_self_mem_idempotents a), ← mul_assoc,
        mul_star_mul_self]; exact ha

/-- **Theorem 2.3 (Howie Theorem 5.3.3, part 3)**: recovering the trace of $\rho_{(K, \tau)}$
yields $\tau$. -/
theorem conTrace_conOfCongruencePair {K : Set X} {τ : Con (Semigroup.IdempotentPoset X)}
    (h : IsCongruencePair K τ) : conTrace (conOfCongruencePair h) = τ := by
  ext e f; rw [conTrace_rel_iff, conOfCongruencePair_rel_iff]
  have he : (⟨star e.val * e.val, star_mul_self_mem_idempotents e.val⟩ :
      Semigroup.IdempotentPoset X) = e := Semigroup.IdempotentPoset.ext <| by
    dsimp only; rw [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]
  have hf : (⟨star f.val * f.val, star_mul_self_mem_idempotents f.val⟩ :
      Semigroup.IdempotentPoset X) = f := Semigroup.IdempotentPoset.ext <| by
    dsimp only; rw [star_eq_self_of_mem_idempotents f.isIdempotent, f.isIdempotent.eq]
  have hmem : e.val * star f.val ∈ K := by
    rw [star_eq_self_of_mem_idempotents f.isIdempotent]
    exact h.1.idempotents_subset (mul_mem_idempotents e.isIdempotent f.isIdempotent)
  exact ⟨fun ⟨ht, _⟩ ↦ he ▸ hf ▸ ht, fun ht ↦ ⟨he.symm ▸ hf.symm ▸ ht, hmem⟩⟩

/-- **Theorem 2.3 (Howie Theorem 5.3.3, part 4)**: reconstructing $\rho_{(\mathrm{Ker}\,\rho,
\mathrm{tr}\,\rho)}$ recovers $\rho$. -/
theorem conOfCongruencePair_conKernel_conTrace (ρ : Con X) :
    conOfCongruencePair (isCongruencePair_conKernel_conTrace ρ) = ρ := by
  ext a b; rw [conOfCongruencePair_rel_iff, conTrace_rel_iff, mem_conKernel_iff]
  constructor
  · rintro ⟨ht, e, he, hk⟩
    have h1 : ρ (a * star b * b) (e * b) := ρ.mul hk (ρ.refl b)
    have h2 : ρ (a * (star a * a)) (a * (star b * b)) := ρ.mul (ρ.refl a) ht
    have ha1 : a * (star a * a) = a := (mul_assoc a (star a) a).symm.trans (mul_star_mul_self a)
    rw [ha1] at h2
    have h3 : ρ a (e * b) := by rw [← mul_assoc] at h2; exact ρ.trans h2 h1
    have h4 : ρ (a * star b * b) b := by
      have hstar : ρ (b * star a) e := by
        have h0 := star_rel_of_rel ρ hk
        rwa [star_mul, star_star, star_eq_self_of_mem_idempotents he] at h0
      have h5 : ρ (b * star a * (a * star b * b)) (e * (e * b)) := ρ.mul hstar h1
      have h6 : ρ (b * (star a * a) * (star b * b)) (b * (star b * b) * (star b * b)) :=
        ρ.mul (ρ.mul (ρ.refl b) ht) (ρ.refl (star b * b))
      have hb : b * (star b * b) * (star b * b) = b := by
        have hstb : IsIdempotentElem (star b * b) := star_mul_self_mem_idempotents b
        rw [mul_assoc b (star b * b), hstb.eq, ← mul_assoc, mul_star_mul_self b]
      rw [hb] at h6
      have hmul : b * star a * (a * star b * b) = b * (star a * a) * (star b * b) := by
        simp only [mul_assoc]
      have he2 : e * (e * b) = e * b := by rw [← mul_assoc, he.eq]
      rw [he2, hmul] at h5
      exact ρ.trans h1 (ρ.trans (ρ.symm h5) h6)
    exact ρ.trans h3 (ρ.trans (ρ.symm h1) h4)
  · intro hab
    exact ⟨ρ.mul (star_rel_of_rel ρ hab) hab, b * star b, mul_star_self_mem_idempotents b,
      ρ.mul hab (ρ.refl (star b))⟩

end HowieCorrespondence

section ErrataCounterexamples
open Semigroup

/-- Erratum (a) counterexample on `G = GroupAsInverseSemigroup (Equiv.Perm (Fin 3))` with
$K = \{1, (0\;1)\}$ and $\tau = \perp$: $K$ satisfies $E(G) \subseteq K$, closure under
multiplication and `star`, self-conjugation $\forall a \in K,\; a^* K a \subseteq K$, and
both congruence-pair axioms with $\tau = \perp$, yet the relation $\{(a, b) \mid a b^* \in K\}$
is not a congruence on $G$. -/
theorem not_con_of_conj_mem_self_perm_fin3 :
    let G := GroupAsInverseSemigroup (Equiv.Perm (Fin 3))
    let K : Set G := {⟨1⟩, ⟨Equiv.swap 0 1⟩}
    let τ : Con (Semigroup.IdempotentPoset G) := ⊥
    (idempotents G ⊆ K ∧ (∀ a ∈ K, ∀ b ∈ K, a * b ∈ K) ∧ (∀ a ∈ K, star a ∈ K) ∧
      (∀ a ∈ K, ∀ k ∈ K, star a * k * a ∈ K) ∧ IsNormalIdempotentCon τ ∧
      (∀ (a : G) (e : Semigroup.IdempotentPoset G),
        a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K) ∧
      (∀ k ∈ K, τ ⟨k * star k, mul_star_self_mem_idempotents k⟩
        ⟨star k * k, star_mul_self_mem_idempotents k⟩)) ∧
      ¬ ∃ ρ : Con G, ∀ a b : G, ρ a b ↔ a * star b ∈ K := by
  intro G K τ
  let s01 : Equiv.Perm (Fin 3) := Equiv.swap 0 1; let s12 : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs01_sq : s01 * s01 = 1 := by ext i; fin_cases i <;> decide
  have hs01_inv : s01⁻¹ = s01 := inv_eq_of_mul_eq_one_right hs01_sq
  have hG_idem : ∀ e : G, IsIdempotentElem e → e = ⟨1⟩ := fun e he ↦
    GroupAsInverseSemigroup.ext <| mul_left_cancel <|
      (congrArg GroupAsInverseSemigroup.val he).trans (mul_one e.val).symm
  refine ⟨⟨fun e he ↦ Or.inl (hG_idem e he), ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · rintro a (rfl | rfl) b (rfl | rfl)
    · exact Or.inl (mul_one _)
    · exact Or.inr (one_mul _)
    · exact Or.inr (mul_one _)
    · exact Or.inl (GroupAsInverseSemigroup.ext hs01_sq)
  · rintro a (rfl | rfl)
    · exact Or.inl (GroupAsInverseSemigroup.ext (inv_one (G := Equiv.Perm (Fin 3))))
    · exact Or.inr (GroupAsInverseSemigroup.ext hs01_inv)
  · rintro a (rfl | rfl) k (rfl | rfl)
    · exact Or.inl (GroupAsInverseSemigroup.ext (by
        change (1 : Equiv.Perm (Fin 3))⁻¹ * 1 * 1 = 1; simp only [inv_one, mul_one]))
    · exact Or.inr (GroupAsInverseSemigroup.ext (by
        change (1 : Equiv.Perm (Fin 3))⁻¹ * s01 * 1 = s01; simp only [inv_one, one_mul, mul_one]))
    · exact Or.inl (GroupAsInverseSemigroup.ext (by
        change s01⁻¹ * 1 * s01 = 1; rw [mul_one, hs01_inv, hs01_sq]))
    · exact Or.inr (GroupAsInverseSemigroup.ext (by
        change s01⁻¹ * s01 * s01 = s01; rw [inv_mul_cancel, one_mul]))
  · intro e f hef _; subst hef; rfl
  · intro a e hae _; have he1 : e.val = (1 : G) := hG_idem e.val e.isIdempotent
    rwa [he1, mul_one] at hae
  · intro k _
    exact Semigroup.IdempotentPoset.ext
      ((GroupAsInverseSemigroup.isCliffordSemigroup _).mul_star_eq_star_mul k)
  · rintro ⟨ρ, hρ⟩
    have hrel : ρ (1 : G) ⟨s01⟩ := (hρ (1 : G) ⟨s01⟩).mpr <| by
      rw [one_mul]; exact Or.inr (GroupAsInverseSemigroup.ext hs01_inv)
    have hconj := ρ.mul (ρ.mul (ρ.refl ⟨s12⟩) hrel) (ρ.refl ⟨s12⁻¹⟩)
    have hk : (⟨s12⟩ * (1 : G) * ⟨s12⁻¹⟩) * star (⟨s12⟩ * ⟨s01⟩ * ⟨s12⁻¹⟩ : G) ∈ K :=
      (hρ _ _).mp hconj
    have hv : (⟨s12⟩ * (1 : G) * ⟨s12⁻¹⟩) * star (⟨s12⟩ * ⟨s01⟩ * ⟨s12⁻¹⟩ : G) =
        (⟨s12 * s01⁻¹ * s12⁻¹⟩ : G) := GroupAsInverseSemigroup.ext <| by
      change s12 * 1 * s12⁻¹ * (s12 * s01 * s12⁻¹)⁻¹ = s12 * s01⁻¹ * s12⁻¹; simp [mul_assoc]
    rw [hv] at hk
    rcases hk with h1 | h2
    · have h0 : (s12 * s01⁻¹ * s12⁻¹) 0 = (1 : Equiv.Perm (Fin 3)) 0 :=
        congrArg (fun x : G ↦ x.val 0) h1
      revert h0; decide
    · have h0 : (s12 * s01⁻¹ * s12⁻¹) 0 = s01 0 := congrArg (fun x : G ↦ x.val 0) h2
      revert h0; decide

/-- Erratum (b) counterexample on the five-element Brandt semigroup
`B₂ = Semigroup.BrandtSemigroup Unit (Fin 2)` with $K = \mathrm{Set.univ}$ and $\tau = \perp$:
$K$ is a full normal inverse subsemigroup ($\forall a \in B_2,\; a^* K a \subseteq K$), $\tau$
is a normal congruence on $E(B_2)$, and $(a e \in K \land (e, a^* a) \in \tau \implies a \in K)$
holds, yet the relation $\{(a, b) \mid (a^* a, b^* b) \in \tau \land a b^* \in K\}$ fails left
compatibility and is not a congruence on $B_2$. -/
theorem not_con_of_missing_cp2_brandt_two :
    let B := BrandtSemigroup Unit (Fin 2)
    let K : Set B := Set.univ
    let τ : Con (Semigroup.IdempotentPoset B) := ⊥
    (IsNormalInverseSubsemigroup K ∧ IsNormalIdempotentCon τ ∧
      (∀ (a : B) (e : Semigroup.IdempotentPoset B),
        a * e.val ∈ K → τ e ⟨star a * a, star_mul_self_mem_idempotents a⟩ → a ∈ K)) ∧
      ¬ ∃ ρ : Con B, ∀ a b : B, ρ a b ↔
        τ ⟨star a * a, star_mul_self_mem_idempotents a⟩
          ⟨star b * b, star_mul_self_mem_idempotents b⟩ ∧ a * star b ∈ K := by
  intro B K τ
  refine ⟨⟨⟨Set.subset_univ _, fun _ _ _ _ ↦ trivial, fun _ _ ↦ trivial, fun _ _ _ ↦ trivial⟩,
      fun e f hef _ ↦ hef ▸ rfl, fun _ _ _ _ ↦ trivial⟩, ?_⟩
  rintro ⟨ρ, hρ⟩
  let e12 : B := BrandtSemigroup.mk 0 () 1
  let e22 : B := BrandtSemigroup.mk 1 () 1
  let e21 : B := BrandtSemigroup.mk 1 () 0
  have hrel : ρ e12 e22 := (hρ e12 e22).mpr ⟨Semigroup.IdempotentPoset.ext <| by
    change star e12 * e12 = star e22 * e22
    rw [BrandtSemigroup.star_mul_self, BrandtSemigroup.star_mul_self], trivial⟩
  have hτ := ((hρ (e21 * e12) (e21 * e22)).mp (ρ.mul (ρ.refl e21) hrel)).1
  have hL : (e21 * e12 : B) = BrandtSemigroup.idem 1 := by
    simpa only [e21, e12, BrandtSemigroup.idem_def] using
      BrandtSemigroup.mk_mul_mk_same (G := Unit) (I := Fin 2) 1 0 1 () ()
  have hR : (e21 * e22 : B) = 0 := BrandtSemigroup.mk_mul_mk_of_ne
    (G := Unit) (I := Fin 2) (i := 1) (j := 0) (k := 1) (l := 1) (g := ()) (h := ()) (by decide)
  have heq : (BrandtSemigroup.idem (G := Unit) (1 : Fin 2) : B) = (0 : B) := by
    have hval := congrArg Semigroup.IdempotentPoset.val hτ
    change star (e21 * e12) * (e21 * e12) = star (e21 * e22) * (e21 * e22) at hval
    rw [hL, hR, BrandtSemigroup.star_idem, BrandtSemigroup.idem_mul_idem_same,
      BrandtSemigroup.star_zero] at hval
    exact hval.trans (BrandtSemigroup.zero_mul 0)
  exact BrandtSemigroup.idem_ne_zero (G := Unit) (1 : Fin 2) heq

end ErrataCounterexamples

end HowieCongruencePairs

/-! ### 4. Complete Characterization of $\mathcal{E}(X)$-Invariant Solutions (Theorem 2.4) -/

section EInvariantCharacterization
open InverseSemigroup
variable {X : Type*} [InverseSemigroup X]

section Forward
variable (ρ : Con X) (hgrp : ρ.IsGroupCongruence) (R : Set X)
  (hR : ∀ q : ρ.Quotient, ∃! r ∈ R, (r : ρ.Quotient) = q)
  (μ : X → X) (hμR : ∀ x : X, μ x ∈ R) (hμρ : ∀ x : X, ρ (μ x) x)
  (hμ_mul : ∀ x y : X, μ (x * y) = μ x * star (μ x) * μ (x * y))

/-- **Theorem 2.4 (Forward direction)**: given an inverse semigroup $X$ (in
particular any Clifford semigroup), a group congruence $\rho$ on $X$, a system of representatives
$\mathcal{R}$ of $X / \rho$, and a map $\mu : X \to X$ landing in $\mathcal{R}$ satisfying
$(\mu(x), x) \in \rho$ and $\mu(xy) = \mu(x)\mu(x)^*\mu(xy)$, the map
$s(x, y) = (xy, \mu(x)^* \mu(xy))$ is an $\mathcal{E}(X)$-invariant PE solution on $X$. -/
def cliffordEInvariantSol : PESolution X where
  theta x y := star (μ x) * μ (x * y)
  mul_theta x y z := by
    calc (star (μ x) * μ (x * y)) * (star (μ (x * y)) * μ (x * y * z))
        = star (μ x) * (μ (x * y) * star (μ (x * y)) * μ (x * y * z)) := by simp only [mul_assoc]
      _ = star (μ x) * μ (x * y * z) := by rw [← hμ_mul (x * y) z]
      _ = star (μ x) * μ (x * (y * z)) := by rw [mul_assoc]
  theta_theta x y z := by
    let _ : Group ρ.Quotient := Con.groupOfIsGroupCongruence hgrp
    have hstar_quot : ∀ a : X, star (a : ρ.Quotient) = (a : ρ.Quotient)⁻¹ := fun a ↦ by
      apply mul_left_cancel (a := (a : ρ.Quotient)); rw [mul_inv_cancel]
      apply mul_left_cancel (a := (a : ρ.Quotient) * star (a : ρ.Quotient))
      rw [Con.coe_star, ← Con.coe_mul, ← Con.coe_mul, mul_star_self_mem_idempotents a, mul_one]
    have hμ_inv : ∀ a b : X, μ a = μ b ↔ ((a : ρ.Quotient) = (b : ρ.Quotient)) := fun a b ↦
      ⟨fun h ↦ (ρ.eq.mpr (hμρ a)).symm.trans ((congrArg (fun u : X ↦ (u : ρ.Quotient)) h).trans
          (ρ.eq.mpr (hμρ b))),
        fun h ↦ (hR (b : ρ.Quotient)).unique ⟨hμR a, (ρ.eq.mpr (hμρ a)).trans h⟩
          ⟨hμR b, ρ.eq.mpr (hμρ b)⟩⟩
    have hμ_theta : ∀ a b : X, μ (star (μ a) * μ (a * b)) = μ b := fun a b ↦ by
      rw [hμ_inv, Con.coe_mul, ← Con.coe_star, ρ.eq.mpr (hμρ a), ρ.eq.mpr (hμρ (a * b)),
        hstar_quot a, Con.coe_mul, inv_mul_cancel_left]
    have hμ_prod : μ (star (μ x) * μ (x * y) * (star (μ (x * y)) * μ (x * y * z))) = μ (y * z) := by
      rw [hμ_inv, Con.coe_mul, Con.coe_mul, Con.coe_mul, ← Con.coe_star, ← Con.coe_star,
        ρ.eq.mpr (hμρ x), ρ.eq.mpr (hμρ (x * y)), ρ.eq.mpr (hμρ (x * y * z)), hstar_quot,
        hstar_quot, Con.coe_mul, Con.coe_mul, Con.coe_mul]
      let qx : ρ.Quotient := x; let qy : ρ.Quotient := y; let qz : ρ.Quotient := z
      calc qx⁻¹ * (qx * qy) * ((qx * qy)⁻¹ * (qx * qy * qz))
          = (qx⁻¹ * qx) * qy * ((qx * qy)⁻¹ * ((qx * qy) * qz)) := by simp only [mul_assoc]
        _ = qy * qz := by rw [inv_mul_cancel, one_mul, inv_mul_cancel_left]
    rw [hμ_theta x y, hμ_prod]

lemma cliffordEInvariantSol_def :
    (cliffordEInvariantSol ρ hgrp R hR μ hμR hμρ hμ_mul).theta =
      fun x y ↦ star (μ x) * μ (x * y) := rfl

@[simp, grind =] lemma cliffordEInvariantSol_theta (x y : X) :
    (cliffordEInvariantSol ρ hgrp R hR μ hμR hμρ hμ_mul).theta x y =
      star (μ x) * μ (x * y) := rfl

/-- The PE solution `cliffordEInvariantSol` constructed in Theorem 2.4 is
$\mathcal{E}(X)$-invariant. -/
theorem isEInvariant_cliffordEInvariantSol :
    (cliffordEInvariantSol ρ hgrp R hR μ hμR hμρ hμ_mul).IsEInvariant := by
  intro x e f he hf
  let _ : Group ρ.Quotient := Con.groupOfIsGroupCongruence hgrp
  have hidem_one : ∀ {u : X}, IsIdempotentElem u → (u : ρ.Quotient) = 1 := fun {u} hu ↦
    mul_left_cancel (a := (u : ρ.Quotient)) (by rw [← Con.coe_mul, hu.eq, mul_one])
  have hμ_idem : ∀ {u : X}, IsIdempotentElem u → μ (x * u) = μ x := fun {u} hu ↦
    (hR (x : ρ.Quotient)).unique ⟨hμR (x * u), (ρ.eq.mpr (hμρ (x * u))).trans
      (by rw [Con.coe_mul, hidem_one hu, mul_one])⟩ ⟨hμR x, ρ.eq.mpr (hμρ x)⟩
  simp only [cliffordEInvariantSol_theta, hμ_idem he, hμ_idem hf]

end Forward

section Converse

/-- **Theorem 2.4 (Converse, constant on idempotents)**: if $S$ is an $\mathcal{E}(X)$-invariant
PE solution on an inverse semigroup $X$ (in particular a Clifford semigroup), then
$\theta_e = \theta_f$ for all idempotents $e, f \in \mathcal{E}(X)$. -/
theorem PESolution.IsEInvariant.theta_eq_of_isIdempotentElem {S : PESolution X}
    (hS : S.IsEInvariant) {e f : X} (he : IsIdempotentElem e) (hf : IsIdempotentElem f) :
    S.theta e = S.theta f := by
  have hidem_theta : ∀ u : X, IsIdempotentElem u → IsIdempotentElem (S.theta u u) := fun u hu ↦ by
    have hm := S.mul_theta u u u; rwa [hu.eq] at hm
  have hb_idem := hidem_theta f hf
  have hfe_idem := mul_mem_idempotents hf he
  have hb_self : S.theta (S.theta f f) (S.theta f f) = S.theta f f := by
    have ht := S.theta_theta f f f; rwa [hf.eq] at ht
  have h_eq : S.theta e e = S.theta f f :=
    calc S.theta e e = S.theta (S.theta f e) (S.theta (f * e) e) := (S.theta_theta f e e).symm
      _ = S.theta (S.theta f f) (S.theta (f * e) (f * e)) := by
          rw [hS f e f he hf, hS (f * e) e (f * e) he hfe_idem]
      _ = S.theta (S.theta f f) (S.theta f f) :=
          hS (S.theta f f) _ _ (hidem_theta (f * e) hfe_idem) hb_idem
      _ = S.theta f f := hb_self
  funext z
  have h_ef := S.theta_theta e f z; have h_fe := S.theta_theta f e z
  have h_theta_eq : S.theta e f = S.theta f e := by rw [hS e f e hf he, hS f e f he hf, h_eq]
  rw [h_theta_eq, comm_of_idempotent he hf, h_fe] at h_ef; exact h_ef

private lemma isIdempotentElem_theta_self {S : PESolution X} {e : X} (he : IsIdempotentElem e) :
    IsIdempotentElem (S.theta e e) := by have hm := S.mul_theta e e e; rwa [he.eq] at hm
private lemma theta_idem_of_isIdempotentElem {S : PESolution X} (hS : S.IsEInvariant)
    {e₁ e₂ f : X} (he₁ : IsIdempotentElem e₁) (he₂ : IsIdempotentElem e₂)
    (hf : IsIdempotentElem f) : S.theta e₁ f = S.theta e₂ e₂ := by
  rw [hS.theta_eq_of_isIdempotentElem he₁ he₂, hS e₂ f e₂ hf he₂]
private lemma theta_self_mul_theta_idem {S : PESolution X} (hS : S.IsEInvariant)
    {e : X} (he : IsIdempotentElem e) (z : X) : S.theta e e * S.theta e z = S.theta e z := by
  let f : X := z * star z; have hf : IsIdempotentElem f := mul_star_self_mem_idempotents z
  have hm := S.mul_theta f f z
  rw [hf.eq, mul_star_mul_self z, hS.theta_eq_of_isIdempotentElem hf he, hS e f e hf he] at hm
  exact hm
private lemma theta_idem_mul_self (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (z : X) :
    S.theta e z * S.theta e e = S.theta e z := by
  rw [← hC (S.theta e e) (isIdempotentElem_theta_self he) (S.theta e z),
    theta_self_mul_theta_idem hS he z]
private lemma theta_theta_idem_self {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x : X) :
    S.theta e (S.theta e x) = S.theta e x := by
  have ht := S.theta_theta e e x
  rwa [he.eq, hS.theta_eq_of_isIdempotentElem (isIdempotentElem_theta_self he) he] at ht
private lemma theta_idem_mul_eq {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x y : X) :
    S.theta e (x * y) = S.theta e x * S.theta x y := by
  let f : X := x * star x; have hf : IsIdempotentElem f := mul_star_self_mem_idempotents x
  have hm := S.mul_theta f x y
  rw [mul_star_mul_self x, hS.theta_eq_of_isIdempotentElem hf he] at hm; exact hm.symm
private lemma theta_star_eq_star_theta (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x : X) :
    S.theta x (star x) = star (S.theta e x) := by
  let f : X := x * star x; let g : X := star x * x
  have hf : IsIdempotentElem f := mul_star_self_mem_idempotents x
  have hxg : x * g = x := by
    rw [show g = star x * x from rfl, ← hC.mul_star_eq_star_mul x]; exact hC.mul_idem_self x
  have huv : S.theta e x * S.theta x (star x) = S.theta e e := by
    rw [← theta_idem_mul_eq hS he x (star x)]
    exact theta_idem_of_isIdempotentElem hS he he hf
  have hgv : S.theta x g * S.theta x (star x) = S.theta x (star x) := by
    have hm := S.mul_theta x g (star x); rwa [hxg, star_mul_self_mul_star x] at hm
  have hvu : S.theta x (star x) * S.theta e x = S.theta x g := by
    have hm := S.mul_theta x (star x) x; rwa [hS.theta_eq_of_isIdempotentElem hf he] at hm
  refine (isSemigroupInverse_iff_eq_star (S.theta e x) (S.theta x (star x))).mp ?_
  rw [isSemigroupInverse_iff]
  exact ⟨by rw [huv]; exact theta_self_mul_theta_idem hS he x, by rw [hvu]; exact hgv⟩
private lemma theta_isIdempotentElem_eq (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e h : X} (he : IsIdempotentElem e) (hh : IsIdempotentElem h) (x : X) :
    S.theta x h = S.theta e e := by
  let f : X := x * star x; have hf : IsIdempotentElem f := mul_star_self_mem_idempotents x
  have h1 : S.theta x (star x * x) = S.theta e e := by
    rw [← S.mul_theta x (star x) x, hS.theta_eq_of_isIdempotentElem hf he,
      theta_star_eq_star_theta hC hS he x, ← hC.mul_star_eq_star_mul,
      ← theta_star_eq_star_theta hC hS he x, ← theta_idem_mul_eq hS he x (star x)]
    exact theta_idem_of_isIdempotentElem hS he he hf
  exact (hS x h (star x * x) hh (star_mul_self_mem_idempotents x)).trans h1
private lemma theta_mul_star_theta_eq (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x : X) :
    S.theta e x * star (S.theta e x) = S.theta e e := by
  rw [← theta_star_eq_star_theta hC hS he x, ← theta_idem_mul_eq hS he x (star x)]
  exact theta_idem_of_isIdempotentElem hS he he (mul_star_self_mem_idempotents x)
private lemma star_theta_mul_theta_eq (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x : X) :
    star (S.theta e x) * S.theta e x = S.theta e e := by
  rw [← hC.mul_star_eq_star_mul, theta_mul_star_theta_eq hC hS he x]
private lemma theta_theta_apply_eq (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (a b : X) :
    S.theta e (S.theta a b) = S.theta e b := by
  let h : X := star a * a; have hh : IsIdempotentElem h := star_mul_self_mem_idempotents a
  have hah : a * h = a := by rw [← mul_assoc, mul_star_mul_self a]
  have ht := S.theta_theta a h b
  rw [hah, theta_isIdempotentElem_eq hC hS he hh a,
    hS.theta_eq_of_isIdempotentElem (isIdempotentElem_theta_self he) he,
    hS.theta_eq_of_isIdempotentElem hh he] at ht; exact ht
private lemma theta_idem_mul_isIdempotentElem (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e h : X} (he : IsIdempotentElem e)
    (hh : IsIdempotentElem h) (x : X) : S.theta e (x * h) = S.theta e x := by
  rw [theta_idem_mul_eq hS he x h, theta_isIdempotentElem_eq hC hS he hh x,
    theta_idem_mul_self hC hS he x]
private lemma idem_theta_mul_theta (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X}
    (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x y : X) :
    S.theta e e * S.theta x y = S.theta x y := by
  rw [hC (S.theta e e) (isIdempotentElem_theta_self he) (S.theta x y)]
  let h : X := star y * y; have hh : IsIdempotentElem h := star_mul_self_mem_idempotents y
  have hyh : y * h = y := by rw [← mul_assoc, mul_star_mul_self y]
  have hm := S.mul_theta x y h
  rw [hyh, theta_isIdempotentElem_eq hC hS he hh (x * y)] at hm; exact hm

/-- **Theorem 2.4 (Converse, $\theta_x(y)$ formula)**: for an $\mathcal{E}(X)$-invariant PE
solution $S$ on a Clifford semigroup $X$ and any idempotent $e \in \mathcal{E}(X)$,
$\theta_x(y) = \theta_e(x)^* \theta_e(xy)$ for all $x, y \in X$. -/
theorem PESolution.IsEInvariant.theta_eq_star_theta_mul (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x y : X) :
    S.theta x y = star (S.theta e x) * S.theta e (x * y) := by
  rw [theta_idem_mul_eq hS he x y, ← mul_assoc, star_theta_mul_theta_eq hC hS he x,
    idem_theta_mul_theta hC hS he x y]

/-- **Theorem 2.4 (Converse, $\theta_e(xy)$ absorption)**: for an $\mathcal{E}(X)$-invariant PE
solution $S$ on a Clifford semigroup $X$ and any idempotent $e \in \mathcal{E}(X)$,
$\theta_e(xy) = \theta_e(x)\theta_e(x)^*\theta_e(xy)$ for all $x, y \in X$. -/
theorem PESolution.IsEInvariant.theta_mul_eq_theta_mul_star_theta
    (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X} (hS : S.IsEInvariant)
    {e : X} (he : IsIdempotentElem e) (x y : X) :
    S.theta e (x * y) = S.theta e x * star (S.theta e x) * S.theta e (x * y) := by
  rw [theta_mul_star_theta_eq hC hS he x, theta_self_mul_theta_idem hS he (x * y)]

private lemma mem_eInvariantKernel_iff (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) {x : X} :
    x ∈ {z : X | ∀ f : X, IsIdempotentElem f → IsIdempotentElem (S.theta f z)} ↔
      S.theta e x = S.theta e e := by
  refine ⟨fun hx ↦ ?_, fun hx f hf ↦ by
    rw [hS.theta_eq_of_isIdempotentElem hf he, hx]; exact isIdempotentElem_theta_self he⟩
  have h := hx e he; have hstar := star_eq_self_of_mem_idempotents h
  have hid : S.theta e x * S.theta e x = S.theta e x := h.eq
  rw [← hid, ← hstar]; conv_rhs => rw [← theta_mul_star_theta_eq hC hS he x]
  rw [hstar]

private lemma theta_of_mem_eInvariantKernel (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e)
    {x : X} (hx : S.theta e x = S.theta e e) (y : X) : S.theta x y = S.theta e y := by
  let f : X := x * star x; have hf : IsIdempotentElem f := mul_star_self_mem_idempotents x
  have ht := S.theta_theta f x y
  rw [mul_star_mul_self x, hS.theta_eq_of_isIdempotentElem hf he, hx,
    hS.theta_eq_of_isIdempotentElem (isIdempotentElem_theta_self he) he,
    theta_theta_apply_eq hC hS he x y] at ht; exact ht.symm

private lemma theta_mul_star_eq_idem_iff (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x y : X) :
    S.theta e (x * star y) = S.theta e e ↔ S.theta e x = S.theta e y := by
  refine ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩
  · have h1 : S.theta e ((x * star y) * y) = S.theta e x := by
      rw [mul_assoc]
      exact theta_idem_mul_isIdempotentElem hC hS he (star_mul_self_mem_idempotents y) x
    rw [theta_idem_mul_eq hS he (x * star y) y, hxy,
      theta_of_mem_eInvariantKernel hC hS he hxy y, theta_self_mul_theta_idem hS he y] at h1
    exact h1.symm
  · have hstar : S.theta e (star x) = S.theta e (star y) := by
      rw [← theta_theta_apply_eq hC hS he x (star x), theta_star_eq_star_theta hC hS he x,
        ← theta_theta_apply_eq hC hS he y (star y), theta_star_eq_star_theta hC hS he y, hxy]
    have hm := S.mul_theta (star x) x (star y)
    have hid : IsIdempotentElem (star x * x) := star_mul_self_mem_idempotents x
    have hsx : S.theta (star x) x = star (S.theta e (star x)) := by
      simpa only [star_star] using theta_star_eq_star_theta hC hS he (star x)
    rw [hsx, hS.theta_eq_of_isIdempotentElem hid he, ← hstar,
      star_theta_mul_theta_eq hC hS he (star x)] at hm
    rw [← theta_theta_apply_eq hC hS he (star x) (x * star y), ← hm]
    exact theta_idem_of_isIdempotentElem hS he he (isIdempotentElem_theta_self he)

/-- **Theorem 2.4 (Converse, congruence pair)**: for an $\mathcal{E}(X)$-invariant PE solution
$S$ on a Clifford semigroup $X$, the pair $(K, \top)$ with
$K = \{x \in X \mid \forall e \in \mathcal{E}(X),\; \theta_e(x) \in \mathcal{E}(X)\}$
is a congruence pair on $X$. -/
theorem PESolution.IsEInvariant.isCongruencePair (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) :
    IsCongruencePair
      {x : X | ∀ e : X, IsIdempotentElem e → IsIdempotentElem (S.theta e x)}
      (⊤ : Con (Semigroup.IdempotentPoset X)) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun _ _ _ _ ↦ trivial, ?_, fun _ _ ↦ trivial⟩
  · intro u hu e he
    rw [theta_idem_of_isIdempotentElem hS he he hu]; exact isIdempotentElem_theta_self he
  · intro a ha b hb e he
    have hae := (mem_eInvariantKernel_iff hC hS he).mp ha
    have hbe := (mem_eInvariantKernel_iff hC hS he).mp hb
    rw [theta_idem_mul_eq hS he a b, hae, theta_of_mem_eInvariantKernel hC hS he hae b,
      hbe, (isIdempotentElem_theta_self he).eq]; exact isIdempotentElem_theta_self he
  · intro a ha e he
    have hae := (mem_eInvariantKernel_iff hC hS he).mp ha
    rw [← theta_theta_apply_eq hC hS he a (star a), theta_star_eq_star_theta hC hS he a, hae,
      star_eq_self_of_mem_idempotents (isIdempotentElem_theta_self he),
      theta_idem_of_isIdempotentElem hS he he (isIdempotentElem_theta_self he)]
    exact isIdempotentElem_theta_self he
  · intro a k hk e he
    have hke := (mem_eInvariantKernel_iff hC hS he).mp hk
    have hprod : a * (star a * k * a) = k * a :=
      calc a * (star a * k * a) = (a * star a) * (k * a) := by simp only [mul_assoc]
        _ = k * ((a * star a) * a) := by
            rw [← mul_assoc (a * star a) k a, hC (a * star a) (mul_star_self_mem_idempotents a) k,
              mul_assoc]
        _ = k * a := by rw [mul_star_mul_self a]
    have h1 : S.theta e a * S.theta a (star a * k * a) = S.theta e a := by
      rw [← theta_idem_mul_eq hS he a (star a * k * a), hprod,
        theta_idem_mul_eq hS he k a, hke, theta_of_mem_eInvariantKernel hC hS he hke a,
        theta_self_mul_theta_idem hS he a]
    have h2 : S.theta a (star a * k * a) = S.theta e e := by
      have hmul := congrArg (star (S.theta e a) * ·) h1
      rwa [← mul_assoc, star_theta_mul_theta_eq hC hS he a,
        idem_theta_mul_theta hC hS he a (star a * k * a)] at hmul
    rw [← theta_theta_apply_eq hC hS he a (star a * k * a), h2,
      theta_idem_of_isIdempotentElem hS he he (isIdempotentElem_theta_self he)]
    exact isIdempotentElem_theta_self he
  · intro a f haf _ e he
    have hafe := (mem_eInvariantKernel_iff hC hS he).mp haf
    rw [theta_idem_mul_isIdempotentElem hC hS he f.isIdempotent a] at hafe
    rw [hafe]; exact isIdempotentElem_theta_self he

/-- **Theorem 2.4 (Converse, group congruence)**: the congruence $\rho_{(K, \top)}$ associated
with an $\mathcal{E}(X)$-invariant PE solution on a nonempty Clifford semigroup is a group
congruence. -/
theorem PESolution.IsEInvariant.isGroupCongruence [Nonempty X]
    (hC : Semigroup.IsCliffordSemigroup X) {S : PESolution X} (hS : S.IsEInvariant) :
    (conOfCongruencePair (hS.isCongruencePair hC)).IsGroupCongruence := by
  rw [isGroupCongruence_iff_forall_idempotent_rel]
  intro e he f hf; refine ⟨trivial, ?_⟩
  rw [star_eq_self_of_mem_idempotents hf]
  exact (hS.isCongruencePair hC).1.idempotents_subset (mul_mem_idempotents he hf)

/-- **Theorem 2.4 (Converse, congruence witness)**: for any idempotent $e \in \mathcal{E}(X)$ and
any $x \in X$, $\theta_e(x)$ is congruent to $x$ modulo $\rho_{(K, \top)}$. -/
theorem PESolution.IsEInvariant.con_theta_rel_self (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e) (x : X) :
    conOfCongruencePair (hS.isCongruencePair hC) (S.theta e x) x := by
  refine ⟨trivial, ?_⟩
  rw [mem_eInvariantKernel_iff hC hS he, theta_mul_star_eq_idem_iff hC hS he]
  exact theta_theta_idem_self hS he x

/-- **Theorem 2.4 (Converse, system of representatives)**: for every idempotent
$e \in \mathcal{E}(X)$, the image $\theta_e(X)$ is a complete system of representatives for
$X / \rho_{(K, \top)}$. -/
theorem PESolution.IsEInvariant.range_theta_isSystemOfReps (hC : Semigroup.IsCliffordSemigroup X)
    {S : PESolution X} (hS : S.IsEInvariant) {e : X} (he : IsIdempotentElem e)
    (q : (conOfCongruencePair (hS.isCongruencePair hC)).Quotient) :
    ∃! r ∈ Set.range (S.theta e),
      (r : (conOfCongruencePair (hS.isCongruencePair hC)).Quotient) = q := by
  let ρ := conOfCongruencePair (hS.isCongruencePair hC)
  refine Con.induction_on q fun x ↦ ⟨S.theta e x, ⟨⟨x, rfl⟩,
    ρ.eq.mpr (hS.con_theta_rel_self hC he x)⟩, ?_⟩
  rintro r ⟨⟨y, rfl⟩, hry⟩
  have hrel : ρ (S.theta e y) (S.theta e x) :=
    ρ.trans (ρ.eq.mp hry) (ρ.symm (hS.con_theta_rel_self hC he x))
  have hk := ((conOfCongruencePair_rel_iff _ _ _).mp hrel).2
  have heq := (theta_mul_star_eq_idem_iff hC hS he (S.theta e y) (S.theta e x)).mp
    ((mem_eInvariantKernel_iff hC hS he).mp hk)
  rwa [theta_theta_idem_self hS he y, theta_theta_idem_self hS he x] at heq

end Converse

/-! ### 5. Isomorphism Criterion for $\mathcal{E}(X)$-Invariant Solutions (Proposition 2.5) -/

/-- **Proposition 2.5**: two $\mathcal{E}(X)$-invariant PE solutions $S$ and $T$ on a Clifford
semigroup $X$ are isomorphic if and only if there exists a semigroup automorphism $\psi : X \simeq^*
X$ intertwining $\theta_e$ with $\eta_e$ for every idempotent $e \in \mathcal{E}(X)$. -/
theorem isomorphic_iff_of_isEInvariant (hC : Semigroup.IsCliffordSemigroup X)
    {S T : PESolution X} (hS : S.IsEInvariant) (hT : T.IsEInvariant) :
    S.Isomorphic T ↔
      ∃ ψ : X ≃* X, ∀ e : X, IsIdempotentElem e → ∀ x : X, ψ (S.theta e x) = T.theta e (ψ x) := by
  constructor
  · rintro ⟨φ⟩
    refine ⟨φ.toMulEquiv, fun e he x ↦ ?_⟩
    have hψe : IsIdempotentElem (φ e) := by rw [IsIdempotentElem, ← map_mul φ, he.eq]
    rw [φ.coe_toMulEquiv, φ.coe_toMulEquiv, φ.apply_theta,
      congr_fun (hT.theta_eq_of_isIdempotentElem hψe he) (φ x)]
  · rintro ⟨ψ, hψ⟩
    refine ⟨⟨ψ, fun x y ↦ ?_⟩⟩
    let e : X := x * star x; have he : IsIdempotentElem e := mul_star_self_mem_idempotents x
    rw [hS.theta_eq_star_theta_mul hC he x y, hT.theta_eq_star_theta_mul hC he (ψ x) (ψ y),
      map_mul ψ, show ψ (star (S.theta e x)) = star (ψ (S.theta e x)) from
        InverseSemigroup.map_star ψ.toMulHom (S.theta e x),
      hψ e he x, ← map_mul ψ, hψ e he (x * y)]

end EInvariantCharacterization

/-! ### 6. $\mathcal{E}(X)$-Fixed Solutions on Clifford Semigroups (Props. 2.6--2.8) -/

section EFixedConstructions
open InverseSemigroup Semigroup
variable {X : Type*} [InverseSemigroup X]

/-- Canonical idempotent $\langle x x^*, \cdot \rangle \in E(X)$ of an element $x$ in an inverse
semigroup $X$. -/
def idemPosetOf (x : X) : IdempotentPoset X := ⟨x * star x, mul_star_self_mem_idempotents x⟩

@[simp, grind =] lemma idemPosetOf_val (x : X) : (idemPosetOf x).val = x * star x := rfl

/-- Canonical lift of an element $x$ of a Clifford semigroup $X$ into its maximal subgroup
$H_{x x^*}$. -/
def toMaximalSubgroup (hC : IsCliffordSemigroup X) (x : X) :
    IdempotentPoset.MaximalSubgroup (idemPosetOf x) :=
  ⟨x, (hC.mem_greenHClass_iff (idemPosetOf x).isIdempotent).mpr rfl⟩

@[simp, grind =] lemma toMaximalSubgroup_val (hC : IsCliffordSemigroup X) (x : X) :
    (toMaximalSubgroup hC x).val = x := rfl

private lemma idemPosetOf_mul (hC : IsCliffordSemigroup X) (x y : X) :
    idemPosetOf (x * y) = idemPosetOf x ⊓ idemPosetOf y :=
  IdempotentPoset.ext (hC.mul_star_mul x y)

private lemma connectingMap_mul_connectingMap_val (hC : IsCliffordSemigroup X) (x y : X) :
    (hC.connectingMap (inf_le_left : idemPosetOf x ⊓ idemPosetOf y ≤ idemPosetOf x)
        (toMaximalSubgroup hC x) *
      hC.connectingMap (inf_le_right : idemPosetOf x ⊓ idemPosetOf y ≤ idemPosetOf y)
        (toMaximalSubgroup hC y)).val = x * y := by
  change (x * ((x * star x) * (y * star y))) * (y * ((x * star x) * (y * star y))) = x * y
  have hm : IsIdempotentElem ((x * star x) * (y * star y)) :=
    mul_mem_idempotents (mul_star_self_mem_idempotents x) (mul_star_self_mem_idempotents y)
  rw [← hC.mul_mul_idem hm x y, ← hC _ hm (x * y), ← hC.mul_star_mul x y, mul_star_mul_self]

private lemma idemPosetOf_eq_of_mem_maximalSubgroup (hC : IsCliffordSemigroup X)
    {e : IdempotentPoset X} (a : IdempotentPoset.MaximalSubgroup e) : idemPosetOf a.val = e :=
  IdempotentPoset.ext ((hC.mem_greenHClass_iff e.isIdempotent).mp a.mem)

private lemma maximalSubgroup_heq_of_val_eq {e f : IdempotentPoset X}
    {a : IdempotentPoset.MaximalSubgroup e} {b : IdempotentPoset.MaximalSubgroup f}
    (hef : e = f) (hv : a.val = b.val) : HEq a b := by
  subst hef; exact heq_of_eq (IdempotentPoset.MaximalSubgroup.ext hv)

private lemma heq_map_eq {α : Type*} {F : α → Type*} {β : Type*} (g : ∀ i, F i → β)
    {i j : α} (hij : i = j) {a : F i} {b : F j} (hab : HEq a b) : g i a = g j b := by
  subst hij; cases hab; rfl

private lemma toMaximalSubgroup_mul_heq (hC : IsCliffordSemigroup X) (x y : X) :
    HEq (toMaximalSubgroup hC (x * y))
      (hC.connectingMap (inf_le_left : idemPosetOf x ⊓ idemPosetOf y ≤ idemPosetOf x)
          (toMaximalSubgroup hC x) *
        hC.connectingMap (inf_le_right : idemPosetOf x ⊓ idemPosetOf y ≤ idemPosetOf y)
          (toMaximalSubgroup hC y)) :=
  maximalSubgroup_heq_of_val_eq (idemPosetOf_mul hC x y)
    (connectingMap_mul_connectingMap_val hC x y).symm

section GeneralConstruction
variable (hC : IsCliffordSemigroup X)
  (sFam : ∀ e : IdempotentPoset X, PESolution (IdempotentPoset.MaximalSubgroup e))
  (ε : ∀ e f : IdempotentPoset X,
    IdempotentPoset.MaximalSubgroup e → IdempotentPoset.MaximalSubgroup f)
  (hε_ge : ∀ {e f : IdempotentPoset X} (hfe : f ≤ e) (x : IdempotentPoset.MaximalSubgroup e),
    ε e f x = hC.connectingMap hfe x)
  (hC1 : ∀ (e f h : IdempotentPoset X) (x : IdempotentPoset.MaximalSubgroup e)
    (y : IdempotentPoset.MaximalSubgroup f),
    (sFam h).theta (ε (e ⊓ f) h
      (hC.connectingMap inf_le_left x * hC.connectingMap inf_le_right y)) =
      (sFam h).theta (ε e h x * ε f h y))
  (hC2 : ∀ (e f h : IdempotentPoset X) (x : IdempotentPoset.MaximalSubgroup e)
    (y : IdempotentPoset.MaximalSubgroup f),
    ε f h ((sFam f).theta (ε e f x) y) = (sFam h).theta (ε e h x) (ε f h y))

/-- **Proposition 2.6**: construction of an $\mathcal{E}(X)$-fixed PE
solution on a Clifford semigroup $X$ from a family of PE solutions $s^{[e]}$ on its maximal
subgroups $H_e$ ($e \in E(X)$) and compatible maps $\epsilon_{e, f} : H_e \to H_f$ extending the
connecting homomorphisms $\varphi_{e, f}$ ($f \le e$). -/
def cliffordEFixedSol : PESolution X where
  theta x y := ((sFam (idemPosetOf y)).theta (ε (idemPosetOf x) (idemPosetOf y)
    (toMaximalSubgroup hC x)) (toMaximalSubgroup hC y)).val
  mul_theta x y z := by
    let e := idemPosetOf x; let f := idemPosetOf y; let h := idemPosetOf z
    let gx := toMaximalSubgroup hC x; let gy := toMaximalSubgroup hC y
    let gz := toMaximalSubgroup hC z
    have hε_xy : ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y)) =
        ε (e ⊓ f) h (hC.connectingMap inf_le_left gx * hC.connectingMap inf_le_right gy) :=
      heq_map_eq (fun i a ↦ ε i h a) (idemPosetOf_mul hC x y) (toMaximalSubgroup_mul_heq hC x y)
    have hA_val : ((sFam f).theta (ε e f gx) gy).val * ((sFam h).theta (ε (idemPosetOf (x * y)) h
        (toMaximalSubgroup hC (x * y))) gz).val =
        (hC.connectingMap (inf_le_left : f ⊓ h ≤ f) ((sFam f).theta (ε e f gx) gy) *
          hC.connectingMap (inf_le_right : f ⊓ h ≤ h) ((sFam h).theta
            (ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y))) gz)).val := by
      have hm : IsIdempotentElem (f.val * h.val) :=
        mul_mem_idempotents f.isIdempotent h.isIdempotent
      set u := (sFam f).theta (ε e f gx) gy
      set v := (sFam h).theta (ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y))) gz
      change u.val * v.val = (u.val * (f.val * h.val)) * (v.val * (f.val * h.val))
      rw [← hC.mul_mul_idem hm u.val v.val, ← hC _ hm (u.val * v.val),
        ← (hC.mem_greenHClass_iff f.isIdempotent).mp u.mem,
        ← (hC.mem_greenHClass_iff h.isIdempotent).mp v.mem, ← hC.mul_star_mul u.val v.val,
        mul_star_mul_self]
    have hR : ((sFam (idemPosetOf (y * z))).theta (ε e (idemPosetOf (y * z)) gx)
        (toMaximalSubgroup hC (y * z))).val =
        ((sFam (f ⊓ h)).theta (ε e (f ⊓ h) gx)
          (hC.connectingMap inf_le_left gy * hC.connectingMap inf_le_right gz)).val :=
      heq_map_eq (fun i a ↦ ((sFam i).theta (ε e i gx) a).val)
        (idemPosetOf_mul hC y z) (toMaximalSubgroup_mul_heq hC y z)
    rw [hA_val, hR]; apply congrArg IdempotentPoset.MaximalSubgroup.val
    rw [← hε_ge (inf_le_left : f ⊓ h ≤ f), ← hε_ge (inf_le_right : f ⊓ h ≤ h),
      hC2 e f (f ⊓ h) gx gy, hε_ge (inf_le_left : f ⊓ h ≤ f), hε_xy,
      hC2 (e ⊓ f) h (f ⊓ h), hε_ge (inf_le_right : f ⊓ h ≤ h),
      congr_fun (hC1 e f (f ⊓ h) gx gy) _,
      ← hε_ge (inf_le_left : f ⊓ h ≤ f) gy, ← (sFam (f ⊓ h)).mul_theta,
      hε_ge (inf_le_left : f ⊓ h ≤ f) gy]
  theta_theta x y z := by
    let e := idemPosetOf x; let f := idemPosetOf y; let h := idemPosetOf z
    let gx := toMaximalSubgroup hC x; let gy := toMaximalSubgroup hC y
    let gz := toMaximalSubgroup hC z
    set u := (sFam f).theta (ε e f gx) gy
    set v := (sFam h).theta (ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y))) gz
    have hε_u : ε (idemPosetOf u.val) h (toMaximalSubgroup hC u.val) = ε f h u :=
      heq_map_eq (fun i a ↦ ε i h a) (idemPosetOf_eq_of_mem_maximalSubgroup hC u)
        (maximalSubgroup_heq_of_val_eq (idemPosetOf_eq_of_mem_maximalSubgroup hC u) rfl)
    have hε_xy : ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y)) =
        ε (e ⊓ f) h (hC.connectingMap inf_le_left gx * hC.connectingMap inf_le_right gy) :=
      heq_map_eq (fun i a ↦ ε i h a) (idemPosetOf_mul hC x y) (toMaximalSubgroup_mul_heq hC x y)
    have hL : ((sFam (idemPosetOf v.val)).theta (ε (idemPosetOf u.val) (idemPosetOf v.val)
        (toMaximalSubgroup hC u.val)) (toMaximalSubgroup hC v.val)).val =
        ((sFam h).theta (ε (idemPosetOf u.val) h (toMaximalSubgroup hC u.val)) v).val :=
      heq_map_eq (fun i a ↦ ((sFam i).theta (ε (idemPosetOf u.val) i
        (toMaximalSubgroup hC u.val)) a).val) (idemPosetOf_eq_of_mem_maximalSubgroup hC v)
        (maximalSubgroup_heq_of_val_eq (idemPosetOf_eq_of_mem_maximalSubgroup hC v) rfl)
    change ((sFam (idemPosetOf v.val)).theta (ε (idemPosetOf u.val) (idemPosetOf v.val)
        (toMaximalSubgroup hC u.val)) (toMaximalSubgroup hC v.val)).val =
      ((sFam h).theta (ε f h gy) gz).val
    rw [hL, hε_u]; apply congrArg IdempotentPoset.MaximalSubgroup.val
    change (sFam h).theta (ε f h ((sFam f).theta (ε e f gx) gy))
        ((sFam h).theta (ε (idemPosetOf (x * y)) h (toMaximalSubgroup hC (x * y))) gz) =
      (sFam h).theta (ε f h gy) gz
    rw [hC2 e f h gx gy, hε_xy, congr_fun (hC1 e f h gx gy) _, (sFam h).theta_theta]

@[simp, grind =] lemma cliffordEFixedSol_theta (x y : X) :
    (cliffordEFixedSol hC sFam ε hε_ge hC1 hC2).theta x y =
      ((sFam (idemPosetOf y)).theta
        (ε (idemPosetOf x) (idemPosetOf y) (toMaximalSubgroup hC x))
        (toMaximalSubgroup hC y)).val := rfl

private lemma PESolution.theta_one_eq_one_of_group {G : Type*} [Group G] (S : PESolution G)
    (x : G) : S.theta x 1 = 1 :=
  mul_left_cancel ((S.isIdempotentElem_theta_one x).eq.trans (mul_one _).symm)

/-- **Proposition 2.6 ($\mathcal{E}(X)$-fixedness)**: the PE solution `cliffordEFixedSol` on a
Clifford semigroup $X$ fixes every idempotent $e \in \mathcal{E}(X)$. -/
theorem isEFixed_cliffordEFixedSol :
    (cliffordEFixedSol hC sFam ε hε_ge hC1 hC2).IsEFixed := by
  intro x e he
  rw [cliffordEFixedSol_theta]
  have he_eq : e * star e = e := by rw [star_eq_self_of_mem_idempotents he, he.eq]
  have h1 : toMaximalSubgroup hC e = 1 := IdempotentPoset.MaximalSubgroup.ext he_eq.symm
  rw [h1, PESolution.theta_one_eq_one_of_group]; exact he_eq

/-- **Proposition 2.8**: if $\epsilon_{e, f}(1_e) = 1_f$ for all $e \le f$, then the kernel set
$K = \{a \in X \mid \forall e \in E(X),\; e \le a a^* \implies \theta_e(a) = a a^*\}$ of
`cliffordEFixedSol` equals the union $\bigcup_{e \in E(X)} K_e$ of the subgroup kernels
$K_e = \{a \in H_e \mid \theta^{[e]}_{1_e}(a) = 1_e\}$. -/
theorem cliffordEFixedSol_kernel_eq_iUnion
    (hε_one : ∀ {e f : IdempotentPoset X}, e ≤ f → ε e f 1 = 1) :
    {a : X | ∀ e : IdempotentPoset X, e ≤ idemPosetOf a →
        (cliffordEFixedSol hC sFam ε hε_ge hC1 hC2).theta e.val a = a * star a} =
      ⋃ e : IdempotentPoset X,
        {a : X | ∃ x : IdempotentPoset.MaximalSubgroup e, x.val = a ∧ (sFam e).theta 1 x = 1} := by
  ext a
  simp only [Set.mem_ofPred_eq, Set.mem_iUnion]
  have hθ_idem : ∀ (e : IdempotentPoset X), e ≤ idemPosetOf a →
      (cliffordEFixedSol hC sFam ε hε_ge hC1 hC2).theta e.val a =
        ((sFam (idemPosetOf a)).theta 1 (toMaximalSubgroup hC a)).val := fun e hea ↦ by
    rw [cliffordEFixedSol_theta]
    have hidx : idemPosetOf e.val = e := IdempotentPoset.ext <| by
      change e.val * star e.val = e.val
      rw [star_eq_self_of_mem_idempotents e.isIdempotent, e.isIdempotent.eq]
    have hε : ε (idemPosetOf e.val) (idemPosetOf a) (toMaximalSubgroup hC e.val) =
        ε e (idemPosetOf a) 1 :=
      heq_map_eq (fun i u ↦ ε i (idemPosetOf a) u) hidx
        (maximalSubgroup_heq_of_val_eq hidx rfl)
    rw [hε, hε_one hea]
  constructor
  · intro ha
    refine ⟨idemPosetOf a, toMaximalSubgroup hC a, rfl, IdempotentPoset.MaximalSubgroup.ext ?_⟩
    exact (hθ_idem (idemPosetOf a) le_rfl).symm.trans (ha (idemPosetOf a) le_rfl)
  · rintro ⟨e, x, rfl, hx⟩ f hf
    have he : idemPosetOf x.val = e := idemPosetOf_eq_of_mem_maximalSubgroup hC x
    rw [hθ_idem f hf]
    have hval : ((sFam (idemPosetOf x.val)).theta 1 (toMaximalSubgroup hC x.val)).val =
        ((sFam e).theta 1 x).val :=
      heq_map_eq (fun i u ↦ ((sFam i).theta 1 u).val) he
        (maximalSubgroup_heq_of_val_eq he rfl)
    rw [hval, hx, IdempotentPoset.MaximalSubgroup.val_one]
    exact ((hC.mem_greenHClass_iff e.isIdempotent).mp x.mem).symm

end GeneralConstruction

section EndomorphismExample
variable (hC : IsCliffordSemigroup X)
  (γ : ∀ e : IdempotentPoset X,
    IdempotentPoset.MaximalSubgroup e →ₙ* IdempotentPoset.MaximalSubgroup e)
  (hγ_idem : ∀ (e : IdempotentPoset X) (x : IdempotentPoset.MaximalSubgroup e),
    γ e (γ e x) = γ e x)
  (hγ_comm : ∀ {e f : IdempotentPoset X} (hfe : f ≤ e) (x : IdempotentPoset.MaximalSubgroup e),
    hC.connectingMap hfe (γ e x) = γ f (hC.connectingMap hfe x))

/-- **Example 2.7**: specializing `cliffordEFixedSol` to idempotent endomorphisms $\gamma^{[e]}$ on
each maximal subgroup $H_e$ commuting with connecting maps $\varphi_{e, f}$ ($f \le e$), with
$\epsilon_{e, f}(x) = \varphi_{e, f}(x)$ if $f \le e$ and $1 \in H_f$ otherwise. -/
noncomputable def cliffordEFixedEndoSol : PESolution X := by
  classical
  refine cliffordEFixedSol hC (fun e ↦ endomorphismSol (γ e) (hγ_idem e))
    (fun e f x ↦ if h : f ≤ e then hC.connectingMap h x else 1) ?_ ?_ ?_
  · intro e f hfe x; split_ifs; rfl
  · intro _ _ _ _ _; rfl
  · intro e f h x y
    change (if hle : h ≤ f then hC.connectingMap hle (γ f y) else 1) =
      γ h (if hle : h ≤ f then hC.connectingMap hle y else 1)
    split_ifs with hle
    · exact hγ_comm hle y
    · exact (mul_left_cancel ((map_mul (γ h) 1 1).symm.trans (by rw [mul_one, mul_one]))).symm

@[simp, grind =] lemma cliffordEFixedEndoSol_theta (x y : X) :
    (cliffordEFixedEndoSol hC γ hγ_idem hγ_comm).theta x y =
      (γ (idemPosetOf y) (toMaximalSubgroup hC y)).val := rfl

end EndomorphismExample

end EFixedConstructions

/-! ### 7. Commutative and Cocommutative PE Solutions on Clifford Semigroups (Prop. 5.2) -/

section CliffordCommutativeAndCocommutative
open InverseSemigroup
variable {X : Type*} [InverseSemigroup X]

/-- **Proposition 5.2 (Clifford case, commutativity)**: on a Clifford semigroup $X$, a PE solution
$S$ is commutative if and only if $X$ is commutative and there exists an idempotent endomorphism
$\gamma : X \to_{\mathrm{n}*} X$ ($\gamma^2 = \gamma$) such that $\theta_x = \gamma$ for every
$x \in X$. -/
theorem PESolution.isCommutative_clifford_iff (hC : Semigroup.IsCliffordSemigroup X)
    (S : PESolution X) :
    S.IsCommutative ↔
      IsMulCommutative X ∧
        ∃ γ : X →ₙ* X, (∀ x : X, γ (γ x) = γ x) ∧ ∀ x : X, S.theta x = γ := by
  rw [PESolution.isCommutative_iff_eqns]
  constructor
  · rintro ⟨hmul, hθ⟩
    have hcomm_eq : ∀ y z : X, y * z = z * y := fun y z ↦ by
      let e : X := (y * star y) * (z * star z)
      have heyz : e * y * z = y * z := by
        change (y * star y) * (z * star z) * y * z = y * z
        rw [← hC.mul_star_mul y z, mul_assoc, mul_star_mul_self (y * z)]
      have hezy : e * z * y = z * y := by
        have hcomm_e : e = (z * star z) * (y * star y) :=
          comm_of_idempotent (mul_star_self_mem_idempotents y) (mul_star_self_mem_idempotents z)
        rw [hcomm_e, ← hC.mul_star_mul z y, mul_assoc, mul_star_mul_self (z * y)]
      exact heyz.symm.trans ((hmul e z y).trans hezy)
    have hcomm : IsMulCommutative X := ⟨⟨hcomm_eq⟩⟩
    have hconst_all : ∀ x y : X, S.theta x = S.theta y := fun x y ↦
      (hθ x y).trans ((congrArg S.theta (hcomm_eq x y)).trans (hθ y x).symm)
    rcases isEmpty_or_nonempty X with hE | ⟨⟨x₀⟩⟩
    · exact ⟨hcomm, ⟨id, fun _ _ ↦ rfl⟩, fun x ↦ hE.elim x, fun x ↦ hE.elim x⟩
    · let γ : X →ₙ* X :=
        { toFun := S.theta x₀
          map_mul' := fun y z ↦ by
            have hm := S.mul_theta x₀ y z; rw [← hθ x₀ y] at hm; exact hm.symm }
      have hγ_idem : ∀ z : X, γ (γ z) = γ z := fun z ↦ by
        change S.theta x₀ (S.theta x₀ z) = S.theta x₀ z
        have ht := S.theta_theta x₀ x₀ z
        rwa [hconst_all (S.theta x₀ x₀) x₀, ← hθ x₀ x₀] at ht
      exact ⟨hcomm, γ, hγ_idem, fun x ↦ hconst_all x x₀⟩
  · rintro ⟨hcomm, γ, _, hconst⟩
    refine ⟨fun x y z ↦ ?_, fun x y ↦ (hconst x).trans (hconst (x * y)).symm⟩
    rw [mul_assoc, hcomm.is_comm.comm z y, ← mul_assoc]

/-- Endomorphism-solution formulation of `PESolution.isCommutative_clifford_iff`. -/
theorem PESolution.isCommutative_clifford_iff_exists_endomorphismSol
    (hC : Semigroup.IsCliffordSemigroup X) (S : PESolution X) :
    S.IsCommutative ↔
      IsMulCommutative X ∧
        ∃ (γ : X →ₙ* X) (hγ : ∀ x : X, γ (γ x) = γ x), S = endomorphismSol γ hγ := by
  rw [S.isCommutative_clifford_iff hC]
  refine and_congr_right' ⟨fun ⟨γ, hγ, hconst⟩ ↦ ⟨γ, hγ, ?_⟩, ?_⟩
  · ext x y; rw [congr_fun (hconst x) y, endomorphismSol_theta]
  · rintro ⟨γ, hγ, rfl⟩; exact ⟨γ, hγ, fun x ↦ funext fun y ↦ endomorphismSol_theta γ hγ x y⟩

/-- **Proposition 5.2 (Clifford case, cocommutativity)**: on a Clifford semigroup $X$, a PE
solution $S$ is cocommutative if and only if $\theta_x = \mathrm{id}_X$ for every $x \in X$. -/
theorem PESolution.isCocommutative_clifford_iff (hC : Semigroup.IsCliffordSemigroup X)
    (S : PESolution X) : S.IsCocommutative ↔ ∀ x : X, S.theta x = id := by
  rw [PESolution.isCocommutative_iff_eqns]
  refine ⟨fun ⟨hmul, _⟩ x ↦ funext fun z ↦ ?_,
    fun h ↦ ⟨fun x y z ↦ by rw [congr_fun (h y) z, id_eq], fun x y ↦ by rw [h x, h y]⟩⟩
  have h1 : idem z * S.theta x z = z := by
    rw [hmul (idem z) x z, idem_mul_self z]
  have h3 : idem (S.theta x z) * z = S.theta x z := by
    rw [← hmul (idem (S.theta x z)) x z, idem_mul_self (S.theta x z)]
  have hidem_L : idem z * idem (S.theta x z) = idem z := by
    have hi := congrArg idem h1; rwa [hC.idem_mul, idem_idem] at hi
  have hidem_R : idem (S.theta x z) * idem z = idem (S.theta x z) := by
    have hi := congrArg idem h3; rwa [hC.idem_mul, idem_idem] at hi
  have hidem_eq : idem z = idem (S.theta x z) :=
    hidem_L.symm.trans ((hC.idem_comm z (idem (S.theta x z))).trans hidem_R)
  calc S.theta x z = idem (S.theta x z) * S.theta x z := (idem_mul_self (S.theta x z)).symm
    _ = idem z * S.theta x z := by rw [← hidem_eq]
    _ = z := h1

/-- On a Clifford semigroup $X$, a PE solution $S$ is cocommutative if and only if
$S = \mathrm{kacTakesakiSol}\, X$. -/
theorem PESolution.isCocommutative_clifford_iff_eq_kacTakesakiSol
    (hC : Semigroup.IsCliffordSemigroup X) (S : PESolution X) :
    S.IsCocommutative ↔ S = kacTakesakiSol X := by
  rw [S.isCocommutative_clifford_iff hC]
  refine ⟨fun h ↦ ?_, fun h x ↦ funext fun y ↦ by rw [h, kacTakesakiSol_theta, id_eq]⟩
  ext x y; exact (congr_fun (h x) y).trans (kacTakesakiSol_theta X x y).symm

/-- On every Clifford semigroup $X$, `kacTakesakiSol X` is the unique cocommutative PE solution. -/
theorem existsUnique_isCocommutative_clifford (hC : Semigroup.IsCliffordSemigroup X) :
    ∃! S : PESolution X, S.IsCocommutative :=
  ⟨kacTakesakiSol X, isCocommutative_kacTakesakiSol X,
    fun S hS ↦ (S.isCocommutative_clifford_iff_eq_kacTakesakiSol hC).mp hS⟩

end CliffordCommutativeAndCocommutative

end Papers.arxiv_2312_16958
