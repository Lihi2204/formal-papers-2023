module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: S. Rajagopal, P. Vanchinathan, "Higher
   Level Completeness for Permutation Polynomials", arXiv:2310.12466,
   https://arxiv.org/abs/2310.12466. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_12466.Defs

/-!
# Group Structure of the Additive and Multiplicative Permutation Polynomial Families

This module formalizes the composition-group structure of the additive and multiplicative
permutation polynomial families `addPoly` and `mulPoly` over a finite field extension $L / K$,
together with the circle group on $K \setminus \{1\}$ and the evaluation form of the structural
identity linking the two families (`arXiv:2310.12466`), under standard Lean axioms.

1. **Circle group on $K \setminus \{1\}$ (`CircleUnit`, `circleUnitMulEquiv`)**: for any field $K$,
   $K \setminus \{1\}$ forms an abelian group under $a * b = a + b - a b$ with identity $0$, inverse
   $a^{-1} = a / (a - 1)$, and division $a / b = (a - b) / (1 - b)$, isomorphic to $K^\times$ via
   $a \mapsto 1 - a$.
2. **Additive family composition group (`addPermHom`, `addPermSubgroup`,
   `multiplicativeEquivAddPermSubgroup`, `addPermSubgroupEquivAdditive`)**: for any finite field
   extension $L / K$, $(f_{c+} \circ f_{d+})(x) = f_{(c + d)+}(x)$ for all $x \in L$, yielding a
   monoid homomorphism `Multiplicative K →* Equiv.Perm L` whose range `addPermSubgroup K L` is an
   abelian subgroup of `Equiv.Perm L`. Whenever $[L : K] \ge 2$, this homomorphism is injective, so
   `Multiplicative K ≃* addPermSubgroup K L` and `Additive (addPermSubgroup K L) ≃+ K`.
3. **Multiplicative family composition group (`mulPermHom`, `mulPermSubgroup`,
   `circleUnitEquivMulPermSubgroup`, `unitsEquivMulPermSubgroup`)**: for any finite field extension
   $L / K$, $(f_{c*} \circ f_{d*})(x) = f_{(c + d - c d)*}(x)$ for all $x \in L$, yielding a
   monoid homomorphism `CircleUnit K →* Equiv.Perm L` whose range `mulPermSubgroup K L` is an
   abelian subgroup of `Equiv.Perm L`. Whenever $[L : K] \ge 2$, this homomorphism is injective, so
   `CircleUnit K ≃* mulPermSubgroup K L` and `Kˣ ≃* mulPermSubgroup K L`. We also establish the
   exact compositional inverse formula `eval_mulPoly_toEquiv_symm` and record an explicit
   counterexample (`groupstructure_inv_counterexample`) to the inverse formula printed in the
   source paper.
4. **Evaluation form of the linking identity (`eval_X_mul_addPoly_sub_X_add_one`)**: for every
   $x \in L$, $x (f_{c+}(x) - x + 1) = f_{c*}(x)$.

## Main declarations

- `Papers.arxiv_2310_12466.CircleUnit`, `Papers.arxiv_2310_12466.CircleUnit.instCommGroup`,
  `Papers.arxiv_2310_12466.CircleUnit.val_one`,
  `Papers.arxiv_2310_12466.CircleUnit.val_mul`,
  `Papers.arxiv_2310_12466.CircleUnit.val_inv`,
  `Papers.arxiv_2310_12466.CircleUnit.val_div`,
  `Papers.arxiv_2310_12466.circleUnitMulEquiv`: circle group on $K \setminus \{1\}$ and
  isomorphism with $K^\times$.
- `Papers.arxiv_2310_12466.eval_addPoly_comp`,
  `Papers.arxiv_2310_12466.addPoly_comp_modByMonic`,
  `Papers.arxiv_2310_12466.addPoly_toEquiv_mul`,
  `Papers.arxiv_2310_12466.addPoly_toEquiv_one`,
  `Papers.arxiv_2310_12466.addPoly_toEquiv_inv`,
  `Papers.arxiv_2310_12466.eval_addPoly_toEquiv_symm`,
  `Papers.arxiv_2310_12466.addPermHom`, `Papers.arxiv_2310_12466.addPermSubgroup`,
  `Papers.arxiv_2310_12466.addPermHom_injective`,
  `Papers.arxiv_2310_12466.multiplicativeEquivAddPermSubgroup`,
  `Papers.arxiv_2310_12466.addPermSubgroupEquivAdditive`: additive permutation group and
  isomorphism with $(K, +)$.
- `Papers.arxiv_2310_12466.eval_mulPoly_comp`,
  `Papers.arxiv_2310_12466.mulPoly_comp_modByMonic`,
  `Papers.arxiv_2310_12466.mulPoly_toEquiv_mul`,
  `Papers.arxiv_2310_12466.mulPoly_toEquiv_one`,
  `Papers.arxiv_2310_12466.mulPoly_toEquiv_inv`,
  `Papers.arxiv_2310_12466.eval_mulPoly_toEquiv_symm`,
  `Papers.arxiv_2310_12466.groupstructure_inv_counterexample`,
  `Papers.arxiv_2310_12466.mulPermHom`, `Papers.arxiv_2310_12466.mulPermSubgroup`,
  `Papers.arxiv_2310_12466.mulPermHom_injective`,
  `Papers.arxiv_2310_12466.circleUnitEquivMulPermSubgroup`,
  `Papers.arxiv_2310_12466.unitsEquivMulPermSubgroup`: multiplicative permutation group and
  isomorphisms with `CircleUnit K` and $K^\times$.
- `Papers.arxiv_2310_12466.eval_X_mul_addPoly_sub_X_add_one`: pointwise evaluation identity
  $x (f_{c+}(x) - x + 1) = f_{c*}(x)$.

## Source correspondence

- `main.tex` (`arXiv:2310.12466`, Section 2):
  - Unnumbered lemma (`main.tex` lines 338--343): `CircleUnit`, `CircleUnit.instCommGroup`,
    `circleUnitMulEquiv`.
  - Theorem `\ref{groupstructure}`, part (i) (`main.tex` lines 304--305, 314):
    `eval_addPoly_comp`, `addPoly_comp_modByMonic`, `addPoly_toEquiv_mul`, `addPoly_toEquiv_one`,
    `addPoly_toEquiv_inv`, `eval_addPoly_toEquiv_symm`, `addPermHom`, `addPermSubgroup`,
    `addPermHom_injective`, `multiplicativeEquivAddPermSubgroup`, `addPermSubgroupEquivAdditive`.
  - Theorem `\ref{groupstructure}`, part (ii) (`main.tex` lines 306--307, 319--337):
    `eval_mulPoly_comp`, `mulPoly_comp_modByMonic`, `mulPoly_toEquiv_mul`, `mulPoly_toEquiv_one`,
    `mulPoly_toEquiv_inv`, `eval_mulPoly_toEquiv_symm`, `mulPermHom`, `mulPermSubgroup`,
    `mulPermHom_injective`, `circleUnitEquivMulPermSubgroup`, `unitsEquivMulPermSubgroup`.
  - Theorem `\ref{groupstructure}`, part (iii) (`main.tex` lines 308--310, 316--317):
    `eval_X_mul_addPoly_sub_X_add_one`.

## Formalization Notes

- `main.tex` (`arXiv:2310.12466`, Section 2, proof of Theorem
  `\ref{groupstructure}` part (ii), lines 328--334): the paper writes the inverse of $f_{c*}$ on
  $x \in \mathbf{F}_{q^n} \setminus \mathbf{F}_q$ as $c x / (c - 1)$ instead of $x / (1 - c)$.
  (Here $d = c / (c - 1)$ is the inverse parameter of $c$ in the circle group so that
  $f_{c*}^{-1} = f_{d*}$, whose multiplier on $\mathbf{F}_{q^n} \setminus \mathbf{F}_q$ is
  $1 - d = 1 / (1 - c)$ rather than $d = c / (c - 1)$.) See `eval_mulPoly_toEquiv_symm` for the
  corrected inverse formula and `groupstructure_inv_counterexample` for a concrete counterexample
  over $\mathbf{F}_{25} / \mathbf{F}_5$ at $c = 2$.
-/

@[expose] public section

open Polynomial

namespace Papers.arxiv_2310_12466

/-! ### 1. The Circle Group on `K \ {1}` -/

section CircleGroup

/-- An element of a field $K$ distinct from $1$, equipped with the circle-group multiplication
$a * b = a + b - a b$. -/
@[ext]
structure CircleUnit (K : Type*) [One K] where
  /-- The underlying field element. -/
  val : K
  /-- Proof that `val` is distinct from `1`. -/
  ne_one : val ≠ 1

namespace CircleUnit

/-- The underlying-value coercion `CircleUnit.val` is injective. -/
theorem val_injective {K : Type*} [One K] :
    Function.Injective (val : CircleUnit K → K) :=
  fun _ _ h ↦ CircleUnit.ext h

/-- Commutative group structure on `CircleUnit K` for any field $K$, with identity `0`,
multiplication $a * b = a + b - a b$, and inverse $a^{-1} = a / (a - 1)$. -/
instance instCommGroup (K : Type*) [Field K] : CommGroup (CircleUnit K) where
  one := ⟨0, zero_ne_one⟩
  mul a b := ⟨a.val + b.val - a.val * b.val, by
    intro h
    have h0 : (1 - a.val) * (1 - b.val) = 0 := by
      calc (1 - a.val) * (1 - b.val)
          = 1 - (a.val + b.val - a.val * b.val) := by ring
        _ = 1 - 1 := by rw [h]
        _ = 0 := sub_self 1
    rcases mul_eq_zero.mp h0 with ha | hb
    · exact a.ne_one (sub_eq_zero.mp ha).symm
    · exact b.ne_one (sub_eq_zero.mp hb).symm⟩
  inv a := ⟨a.val / (a.val - 1), by
    have ha : a.val - 1 ≠ 0 := sub_ne_zero.mpr a.ne_one
    intro h
    have h1 : a.val = a.val - 1 := (div_eq_one_iff_eq ha).mp h
    exact one_ne_zero (sub_eq_self.mp h1.symm)⟩
  mul_assoc a b c := by
    apply CircleUnit.ext
    change (a.val + b.val - a.val * b.val) + c.val - (a.val + b.val - a.val * b.val) * c.val =
      a.val + (b.val + c.val - b.val * c.val) - a.val * (b.val + c.val - b.val * c.val)
    ring
  one_mul a := by
    apply CircleUnit.ext
    change 0 + a.val - 0 * a.val = a.val
    ring
  mul_one a := by
    apply CircleUnit.ext
    change a.val + 0 - a.val * 0 = a.val
    ring
  inv_mul_cancel a := by
    have ha : a.val - 1 ≠ 0 := sub_ne_zero.mpr a.ne_one
    apply CircleUnit.ext
    change a.val / (a.val - 1) + a.val - a.val / (a.val - 1) * a.val = 0
    field_simp [ha]
    ring
  mul_comm a b := by
    apply CircleUnit.ext
    change a.val + b.val - a.val * b.val = b.val + a.val - b.val * a.val
    ring

/-- The underlying field element of the circle-group identity `1 : CircleUnit K` is `0`. -/
@[simp]
theorem val_one (K : Type*) [Field K] : (1 : CircleUnit K).val = 0 :=
  rfl

/-- Multiplication in `CircleUnit K` acts by $a * b = a + b - a b$. -/
@[simp]
theorem val_mul {K : Type*} [Field K] (a b : CircleUnit K) :
    (a * b).val = a.val + b.val - a.val * b.val :=
  rfl

/-- Inversion in `CircleUnit K` acts by $a^{-1} = a / (a - 1)$. -/
@[simp]
theorem val_inv {K : Type*} [Field K] (a : CircleUnit K) :
    (a⁻¹).val = a.val / (a.val - 1) :=
  rfl

/-- Division in `CircleUnit K` acts by $a / b = (a - b) / (1 - b)$. -/
@[simp]
theorem val_div {K : Type*} [Field K] (a b : CircleUnit K) :
    (a / b).val = (a.val - b.val) / (1 - b.val) := by
  rw [div_eq_mul_inv, val_mul, val_inv]
  have hb1 : b.val - 1 ≠ 0 := sub_ne_zero.mpr b.ne_one
  have hb2 : 1 - b.val ≠ 0 := sub_ne_zero.mpr b.ne_one.symm
  field_simp [hb1, hb2]
  ring

end CircleUnit

/-- The canonical group isomorphism $K \setminus \{1\} \xrightarrow{\sim} K^\times$ sending
$a \mapsto 1 - a$. -/
def circleUnitMulEquiv (K : Type*) [Field K] : CircleUnit K ≃* Kˣ where
  toFun a := Units.mk0 (1 - a.val) (sub_ne_zero.mpr a.ne_one.symm)
  invFun u := ⟨1 - (u : K), fun h ↦ u.ne_zero (sub_eq_self.mp h)⟩
  left_inv a := by
    apply CircleUnit.ext
    dsimp
    ring
  right_inv u := by
    ext
    dsimp
    ring
  map_mul' a b := by
    ext
    simp only [Units.val_mul, Units.val_mk0, CircleUnit.val_mul]
    ring

/-- Definitional characterization of `circleUnitMulEquiv`. -/
theorem circleUnitMulEquiv_def (K : Type*) [Field K] :
    (circleUnitMulEquiv K : CircleUnit K → Kˣ) =
      fun a ↦ Units.mk0 (1 - a.val) (sub_ne_zero.mpr a.ne_one.symm) :=
  rfl

/-- Applying `circleUnitMulEquiv` sends $a$ to the unit $1 - a \in K^\times$. -/
@[simp, grind =]
theorem circleUnitMulEquiv_apply (K : Type*) [Field K] (a : CircleUnit K) :
    circleUnitMulEquiv K a = Units.mk0 (1 - a.val) (sub_ne_zero.mpr a.ne_one.symm) :=
  rfl

/-- Applying the inverse of `circleUnitMulEquiv` to $u \in K^\times$ gives the element $1 - u$. -/
@[simp, grind =]
theorem circleUnitMulEquiv_symm_apply (K : Type*) [Field K] (u : Kˣ) :
    ((circleUnitMulEquiv K).symm u).val = 1 - (u : K) :=
  rfl

end CircleGroup

/-! ### 2. Additive Family Composition Group -/

section AdditiveGroup

private lemma exists_notMem_range_of_two_le_finrank {K L : Type*} [Field K] [Field L]
    [Algebra K L] (hdeg : 2 ≤ Module.finrank K L) :
    ∃ a : L, a ∉ Set.range (algebraMap K L) := by
  by_contra h
  push Not at h
  have hbot : (⊥ : IntermediateField K L) = ⊤ := by
    ext x
    simp [IntermediateField.mem_bot, h x]
  have hfin : Module.finrank K ↥(⊥ : IntermediateField K L) =
      Module.finrank K ↥(⊤ : IntermediateField K L) := by
    rw [hbot]
  rw [IntermediateField.finrank_bot, IntermediateField.finrank_top'] at hfin
  omega

section AdditiveLemmas

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- Composition evaluation formula for the additive permutation polynomial family:
$f_{c+}(f_{d+}(x)) = f_{(c + d)+}(x)$ for all $x \in L$. -/
theorem eval_addPoly_comp (c d : K) (x : L) :
    (addPoly K L c).eval ((addPoly K L d).eval x) = (addPoly K L (c + d)).eval x := by
  by_cases hx : x ∈ Set.range (algebraMap K L)
  · rw [eval_addPoly_mem d hx, eval_addPoly_mem c hx, eval_addPoly_mem (c + d) hx]
  · have hnot : x - algebraMap K L d ∉ Set.range (algebraMap K L) := by
      rintro ⟨k, hk⟩
      apply hx
      refine ⟨k + d, ?_⟩
      rw [map_add, hk, sub_add_cancel]
    rw [eval_addPoly_notMem d hx, eval_addPoly_notMem c hnot, eval_addPoly_notMem (c + d) hx,
      map_add]
    ring

/-- Composition of permutations induced by `addPoly K L c` and `addPoly K L d` corresponds to
addition `c + d` in `K`. -/
theorem addPoly_toEquiv_mul (c d : K) :
    (addPoly_isPermutation K L c).toEquiv * (addPoly_isPermutation K L d).toEquiv =
      (addPoly_isPermutation K L (c + d)).toEquiv := by
  ext x
  rw [Equiv.Perm.mul_apply, Polynomial.IsPermutation.toEquiv_apply,
    Polynomial.IsPermutation.toEquiv_apply, Polynomial.IsPermutation.toEquiv_apply,
    eval_addPoly_comp]

/-- At `c = 0`, `addPoly K L 0` induces the identity permutation of $L$. -/
theorem addPoly_toEquiv_one :
    (addPoly_isPermutation K L (0 : K)).toEquiv = 1 := by
  ext x
  rw [Equiv.Perm.one_apply, Polynomial.IsPermutation.toEquiv_apply, addPoly_zero,
    Polynomial.eval_X]

/-- The inverse of the permutation induced by `addPoly K L c` is induced by `addPoly K L (-c)`.
-/
theorem addPoly_toEquiv_inv (c : K) :
    (addPoly_isPermutation K L c).toEquiv⁻¹ = (addPoly_isPermutation K L (-c)).toEquiv := by
  apply inv_eq_of_mul_eq_one_right
  rw [addPoly_toEquiv_mul, add_neg_cancel, addPoly_toEquiv_one]

/-- Explicit piecewise formula for the inverse permutation of `addPoly K L c`: it fixes $K$
pointwise and translates $L \setminus K$ by $+c$. -/
theorem eval_addPoly_toEquiv_symm (c : K) (x : L)
    [Decidable (x ∈ Set.range (algebraMap K L))] :
    (addPoly_isPermutation K L c).toEquiv.symm x =
      if x ∈ Set.range (algebraMap K L) then x else x + algebraMap K L c := by
  have h : ((addPoly_isPermutation K L c).toEquiv⁻¹) x =
      if x ∈ Set.range (algebraMap K L) then x else x + algebraMap K L c := by
    rw [addPoly_toEquiv_inv, Polynomial.IsPermutation.toEquiv_apply, eval_addPoly_ite,
      map_neg, sub_neg_eq_add]
  simpa [Equiv.Perm.inv_def] using h

end AdditiveLemmas

/-- Polynomial congruence modulo $X^{|L|} - X$ for composition of additive family polynomials:
$f_{c+} \circ f_{d+} \equiv f_{(c + d)+} \pmod{X^{|L|} - X}$. -/
theorem addPoly_comp_modByMonic {K L : Type*} [Field K] [Field L] [Fintype L] [Algebra K L]
    (c d : K) :
    (addPoly K L c).comp (addPoly K L d) %ₘ (X ^ Fintype.card L - X) =
      addPoly K L (c + d) %ₘ (X ^ Fintype.card L - X) := by
  rw [← FiniteField.eval_eq_iff_modByMonic_eq]
  intro x
  rw [Polynomial.eval_comp, eval_addPoly_comp]

section AdditiveGroupHom

variable (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]

/-- Group homomorphism from `Multiplicative K` to `Equiv.Perm L` sending `ofAdd c` to the
permutation induced by `addPoly K L c`. -/
noncomputable def addPermHom : Multiplicative K →* Equiv.Perm L where
  toFun c := (addPoly_isPermutation K L c.toAdd).toEquiv
  map_one' := addPoly_toEquiv_one
  map_mul' c d := (addPoly_toEquiv_mul c.toAdd d.toAdd).symm

/-- Definitional characterization of `addPermHom`. -/
theorem addPermHom_def :
    (addPermHom K L : Multiplicative K → Equiv.Perm L) =
      fun c ↦ (addPoly_isPermutation K L c.toAdd).toEquiv :=
  rfl

/-- Applying `addPermHom` yields the permutation induced by `addPoly K L c.toAdd`. -/
@[simp, grind =]
theorem addPermHom_apply (c : Multiplicative K) :
    addPermHom K L c = (addPoly_isPermutation K L c.toAdd).toEquiv :=
  rfl

/-- The subgroup of `Equiv.Perm L` consisting of permutations induced by the additive family
`addPoly K L c` for $c \in K$. -/
noncomputable def addPermSubgroup : Subgroup (Equiv.Perm L) :=
  (addPermHom K L).range

/-- Definitional unfolding of `addPermSubgroup`. -/
theorem addPermSubgroup_def :
    addPermSubgroup K L = (addPermHom K L).range :=
  rfl

/-- Membership characterization of `addPermSubgroup K L`. -/
@[simp, grind =]
theorem mem_addPermSubgroup_iff {σ : Equiv.Perm L} :
    σ ∈ addPermSubgroup K L ↔ ∃ c : K, (addPoly_isPermutation K L c).toEquiv = σ := by
  rw [addPermSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.toAdd, rfl⟩
  · rintro ⟨c, hc⟩
    exact ⟨Multiplicative.ofAdd c, hc⟩

/-- Commutativity of multiplication on `addPermSubgroup K L`. -/
instance isMulCommutative_addPermSubgroup : IsMulCommutative (addPermSubgroup K L) :=
  Subgroup.range_isMulCommutative (addPermHom K L)

/-- Commutative group instance on `addPermSubgroup K L`. -/
noncomputable instance commGroup_addPermSubgroup : CommGroup (addPermSubgroup K L) where
  mul_comm := mul_comm'

section ImplicitAdditive

variable {K L}

/-- When $[L : K] \ge 2$, the additive-family homomorphism `addPermHom K L` is injective. -/
theorem addPermHom_injective (hdeg : 2 ≤ Module.finrank K L) :
    Function.Injective (addPermHom K L) := by
  intro c d hcd
  obtain ⟨a, ha⟩ := exists_notMem_range_of_two_le_finrank hdeg
  have h := DFunLike.congr_fun hcd a
  rw [addPermHom_apply, addPermHom_apply, Polynomial.IsPermutation.toEquiv_apply,
    Polynomial.IsPermutation.toEquiv_apply, eval_addPoly_notMem _ ha,
    eval_addPoly_notMem _ ha] at h
  exact Multiplicative.ext ((algebraMap K L).injective (sub_right_inj.mp h))

end ImplicitAdditive

/-- When $[L : K] \ge 2$, `Multiplicative K` is isomorphic as a group to `addPermSubgroup K L`.
-/
noncomputable def multiplicativeEquivAddPermSubgroup (hdeg : 2 ≤ Module.finrank K L) :
    Multiplicative K ≃* addPermSubgroup K L :=
  MonoidHom.ofInjective (addPermHom_injective hdeg)

/-- Definitional characterization of `multiplicativeEquivAddPermSubgroup`. -/
theorem multiplicativeEquivAddPermSubgroup_def (hdeg : 2 ≤ Module.finrank K L) :
    (multiplicativeEquivAddPermSubgroup K L hdeg :
        Multiplicative K → addPermSubgroup K L) =
      (addPermHom K L).rangeRestrict :=
  rfl

/-- When $[L : K] \ge 2$, `Additive (addPermSubgroup K L)` is additively isomorphic to $(K, +)$.
-/
noncomputable def addPermSubgroupEquivAdditive (hdeg : 2 ≤ Module.finrank K L) :
    Additive (addPermSubgroup K L) ≃+ K where
  toEquiv := Additive.toMul.trans
    ((multiplicativeEquivAddPermSubgroup K L hdeg).symm.toEquiv.trans Multiplicative.toAdd)
  map_add' x y :=
    congrArg Multiplicative.toAdd
      ((multiplicativeEquivAddPermSubgroup K L hdeg).symm.map_mul x.toMul y.toMul)

/-- Definitional characterization of `addPermSubgroupEquivAdditive`. -/
theorem addPermSubgroupEquivAdditive_def (hdeg : 2 ≤ Module.finrank K L)
    (x : Additive (addPermSubgroup K L)) :
    addPermSubgroupEquivAdditive K L hdeg x =
      ((multiplicativeEquivAddPermSubgroup K L hdeg).symm x.toMul).toAdd :=
  rfl

section ImplicitAdditiveEquivs

variable {K L}

/-- Coercing `multiplicativeEquivAddPermSubgroup K L hdeg c` to `Equiv.Perm L` yields the
permutation induced by `addPoly K L c.toAdd`. -/
@[simp, grind =]
theorem coe_multiplicativeEquivAddPermSubgroup_apply (hdeg : 2 ≤ Module.finrank K L)
    (c : Multiplicative K) :
    (multiplicativeEquivAddPermSubgroup K L hdeg c : Equiv.Perm L) =
      (addPoly_isPermutation K L c.toAdd).toEquiv :=
  rfl

/-- Evaluating `addPermHom K L` on the inverse image under `multiplicativeEquivAddPermSubgroup`
recovers the underlying permutation. -/
theorem addPermHom_multiplicativeEquivAddPermSubgroup_symm (hdeg : 2 ≤ Module.finrank K L)
    (σ : addPermSubgroup K L) :
    addPermHom K L ((multiplicativeEquivAddPermSubgroup K L hdeg).symm σ) = (σ : Equiv.Perm L) :=
  Subtype.ext_iff.mp ((multiplicativeEquivAddPermSubgroup K L hdeg).apply_symm_apply σ)

/-- Applying the inverse of `addPermSubgroupEquivAdditive` to $c \in K$ gives the additive tag
of the permutation induced by `addPoly K L c`. -/
@[simp, grind =]
theorem coe_addPermSubgroupEquivAdditive_symm_apply (hdeg : 2 ≤ Module.finrank K L) (c : K) :
    (((addPermSubgroupEquivAdditive K L hdeg).symm c).toMul : Equiv.Perm L) =
      (addPoly_isPermutation K L c).toEquiv :=
  rfl

end ImplicitAdditiveEquivs

end AdditiveGroupHom

end AdditiveGroup

/-! ### 3. Multiplicative Family Composition Group and Inverse Counterexample -/

section MultiplicativeGroup

section MultiplicativeLemmas

variable {K L : Type*} [Field K] [Field L] [Finite L] [Algebra K L]

/-- Composition evaluation formula for the multiplicative permutation polynomial family:
$f_{c*}(f_{d*}(x)) = f_{(c + d - c d)*}(x)$ for all $c, d \in K$ and $x \in L$. -/
theorem eval_mulPoly_comp (c d : K) (x : L) :
    (mulPoly K L c).eval ((mulPoly K L d).eval x) =
      (mulPoly K L (c + d - c * d)).eval x := by
  by_cases hx : x ∈ Set.range (algebraMap K L)
  · rw [eval_mulPoly_mem d hx, eval_mulPoly_mem c hx, eval_mulPoly_mem (c + d - c * d) hx]
  · by_cases hd : d = 1
    · subst hd
      have h1 : (mulPoly K L (1 : K)).eval x = 0 := by
        rw [eval_mulPoly_notMem 1 hx, map_one, sub_self, mul_zero]
      have h0 : (0 : L) ∈ Set.range (algebraMap K L) := ⟨0, map_zero _⟩
      rw [h1, eval_mulPoly_mem c h0]
      have hc1 : c + 1 - c * 1 = 1 := by ring
      rw [hc1, h1]
    · have hnot : (mulPoly K L d).eval x ∉ Set.range (algebraMap K L) := by
        rw [eval_mulPoly_notMem d hx]
        rintro ⟨k, hk⟩
        apply hx
        have hd1 : 1 - algebraMap K L d ≠ 0 :=
          sub_ne_zero.mpr fun h ↦ hd ((algebraMap K L).injective (by simpa using h.symm))
        refine ⟨k * (1 - d)⁻¹, ?_⟩
        rw [map_mul, hk, map_inv₀, map_sub, map_one, mul_assoc, mul_inv_cancel₀ hd1, mul_one]
      rw [eval_mulPoly_notMem c hnot, eval_mulPoly_notMem d hx,
        eval_mulPoly_notMem (c + d - c * d) hx, map_sub, map_add, map_mul]
      ring

/-- Composition of permutations induced by `mulPoly K L c.val` and `mulPoly K L d.val`
corresponds to circle-group multiplication `c * d` in `CircleUnit K`. -/
theorem mulPoly_toEquiv_mul (c d : CircleUnit K) :
    (mulPoly_isPermutation K L c.val c.ne_one).toEquiv *
        (mulPoly_isPermutation K L d.val d.ne_one).toEquiv =
      (mulPoly_isPermutation K L (c * d).val (c * d).ne_one).toEquiv := by
  ext x
  rw [Equiv.Perm.mul_apply, Polynomial.IsPermutation.toEquiv_apply,
    Polynomial.IsPermutation.toEquiv_apply, Polynomial.IsPermutation.toEquiv_apply,
    eval_mulPoly_comp, CircleUnit.val_mul]

/-- At the circle-group identity `1 : CircleUnit K`, `mulPoly K L 0` induces the identity
permutation of $L$. -/
theorem mulPoly_toEquiv_one :
    (mulPoly_isPermutation K L (1 : CircleUnit K).val (1 : CircleUnit K).ne_one).toEquiv =
      (1 : Equiv.Perm L) := by
  ext x
  rw [Equiv.Perm.one_apply, Polynomial.IsPermutation.toEquiv_apply, CircleUnit.val_one,
    mulPoly_zero, Polynomial.eval_X]

/-- The inverse of the permutation induced by `mulPoly K L c.val` is induced by
`mulPoly K L (c⁻¹).val`. -/
theorem mulPoly_toEquiv_inv (c : CircleUnit K) :
    (mulPoly_isPermutation K L c.val c.ne_one).toEquiv⁻¹ =
      (mulPoly_isPermutation K L (c⁻¹).val (c⁻¹).ne_one).toEquiv := by
  apply inv_eq_of_mul_eq_one_right
  rw [mulPoly_toEquiv_mul, mul_inv_cancel, mulPoly_toEquiv_one]

/-- Explicit piecewise formula for the inverse permutation of `mulPoly K L c`: it fixes $K$
pointwise and divides elements of $L \setminus K$ by $1 - c$. -/
theorem eval_mulPoly_toEquiv_symm {c : K} (hc : c ≠ 1) (x : L)
    [Decidable (x ∈ Set.range (algebraMap K L))] :
    (mulPoly_isPermutation K L c hc).toEquiv.symm x =
      if x ∈ Set.range (algebraMap K L) then x else x / (1 - algebraMap K L c) := by
  rw [Equiv.symm_apply_eq, Polynomial.IsPermutation.toEquiv_apply]
  split_ifs with hx
  · exact (eval_mulPoly_mem c hx).symm
  · have hc1 : 1 - algebraMap K L c ≠ 0 :=
      sub_ne_zero.mpr fun h ↦ hc ((algebraMap K L).injective (by simpa using h.symm))
    have hnot : x / (1 - algebraMap K L c) ∉ Set.range (algebraMap K L) := by
      rintro ⟨d, hd⟩
      apply hx
      refine ⟨d * (1 - c), ?_⟩
      rw [map_mul, map_sub, map_one, hd, div_mul_cancel₀ _ hc1]
    rw [eval_mulPoly_notMem c hnot, div_mul_cancel₀ _ hc1]

end MultiplicativeLemmas

/-- Polynomial congruence modulo $X^{|L|} - X$ for composition of multiplicative family
polynomials: $f_{c*} \circ f_{d*} \equiv f_{(c + d - c d)*} \pmod{X^{|L|} - X}$. -/
theorem mulPoly_comp_modByMonic {K L : Type*} [Field K] [Field L] [Fintype L] [Algebra K L]
    (c d : K) :
    (mulPoly K L c).comp (mulPoly K L d) %ₘ (X ^ Fintype.card L - X) =
      mulPoly K L (c + d - c * d) %ₘ (X ^ Fintype.card L - X) := by
  rw [← FiniteField.eval_eq_iff_modByMonic_eq]
  intro x
  rw [Polynomial.eval_comp, eval_mulPoly_comp]

section Counterexample

local instance instFactPrimeFiveGroup : Fact (Nat.Prime 5) := ⟨by decide⟩

/-- Counterexample over $\mathbb{F}_{25} / \mathbb{F}_5$ at $c = 2$ disproving the inverse formula
$c x / (c - 1)$ on $x \notin \mathbf{F}_q$ printed in the source paper. -/
theorem groupstructure_inv_counterexample :
    ∃ x : GaloisField 5 2,
      x ∉ Set.range (algebraMap (ZMod 5) (GaloisField 5 2)) ∧
        (mulPoly (ZMod 5) (GaloisField 5 2) (2 : ZMod 5)).eval
            (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x /
              (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) - 1)) ≠ x ∧
          (mulPoly_isPermutation (ZMod 5) (GaloisField 5 2) (2 : ZMod 5)
            (by decide)).toEquiv.symm x ≠
            algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x /
              (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) - 1) := by
  have hdeg : 2 ≤ Module.finrank (ZMod 5) (GaloisField 5 2) := by
    rw [GaloisField.finrank 5 (by decide)]
  obtain ⟨x, hx⟩ := exists_notMem_range_of_two_le_finrank hdeg
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact hx ⟨0, map_zero _⟩
  have hsub1 : algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) - 1 = 1 := by
    rw [← map_one (algebraMap (ZMod 5) (GaloisField 5 2)), ← map_sub]
    have h21 : (2 : ZMod 5) - 1 = 1 := by decide
    rw [h21, map_one]
  have hy_eq : algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x /
      (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) - 1) =
      algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x := by
    rw [hsub1, div_one]
  have hynot : algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x ∉
      Set.range (algebraMap (ZMod 5) (GaloisField 5 2)) := by
    rintro ⟨d, hd⟩
    apply hx
    have h20 : (2 : ZMod 5) ≠ 0 := by decide
    have h20L : algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) ≠ 0 :=
      (map_ne_zero_iff _ (algebraMap (ZMod 5) (GaloisField 5 2)).injective).mpr h20
    refine ⟨(2 : ZMod 5)⁻¹ * d, ?_⟩
    rw [map_mul, map_inv₀, hd, ← mul_assoc, inv_mul_cancel₀ h20L, one_mul]
  have heval_ne : (mulPoly (ZMod 5) (GaloisField 5 2) (2 : ZMod 5)).eval
      (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) * x /
        (algebraMap (ZMod 5) (GaloisField 5 2) (2 : ZMod 5) - 1)) ≠ x := by
    rw [hy_eq, eval_mulPoly_notMem (2 : ZMod 5) hynot]
    intro heq
    have hmul : algebraMap (ZMod 5) (GaloisField 5 2) ((2 : ZMod 5) * (1 - 2)) * x =
        algebraMap (ZMod 5) (GaloisField 5 2) (1 : ZMod 5) * x := by
      rw [map_mul, map_sub, map_one, one_mul, mul_right_comm]
      exact heq
    have hcoeff : (2 : ZMod 5) * (1 - 2) = (1 : ZMod 5) :=
      (algebraMap (ZMod 5) (GaloisField 5 2)).injective (mul_right_cancel₀ hx0 hmul)
    exact absurd hcoeff (by decide)
  refine ⟨x, hx, heval_ne, ?_⟩
  intro hsymm
  apply heval_ne
  have h := congrArg (mulPoly_isPermutation (ZMod 5) (GaloisField 5 2) (2 : ZMod 5)
    (by decide)).toEquiv hsymm
  rw [Equiv.apply_symm_apply, Polynomial.IsPermutation.toEquiv_apply] at h
  exact h.symm

end Counterexample

section MultiplicativeGroupHom

variable (K L : Type*) [Field K] [Field L] [Finite L] [Algebra K L]

/-- Group homomorphism from `CircleUnit K` to `Equiv.Perm L` sending `c` to the permutation
induced by `mulPoly K L c.val`. -/
noncomputable def mulPermHom : CircleUnit K →* Equiv.Perm L where
  toFun c := (mulPoly_isPermutation K L c.val c.ne_one).toEquiv
  map_one' := mulPoly_toEquiv_one
  map_mul' c d := (mulPoly_toEquiv_mul c d).symm

/-- Definitional characterization of `mulPermHom`. -/
theorem mulPermHom_def :
    (mulPermHom K L : CircleUnit K → Equiv.Perm L) =
      fun c ↦ (mulPoly_isPermutation K L c.val c.ne_one).toEquiv :=
  rfl

/-- Applying `mulPermHom` yields the permutation induced by `mulPoly K L c.val`. -/
@[simp, grind =]
theorem mulPermHom_apply (c : CircleUnit K) :
    mulPermHom K L c = (mulPoly_isPermutation K L c.val c.ne_one).toEquiv :=
  rfl

/-- The subgroup of `Equiv.Perm L` consisting of permutations induced by the multiplicative
family `mulPoly K L c` for $c \in K \setminus \{1\}$. -/
noncomputable def mulPermSubgroup : Subgroup (Equiv.Perm L) :=
  (mulPermHom K L).range

/-- Definitional unfolding of `mulPermSubgroup`. -/
theorem mulPermSubgroup_def :
    mulPermSubgroup K L = (mulPermHom K L).range :=
  rfl

/-- Membership characterization of `mulPermSubgroup K L`. -/
@[simp, grind =]
theorem mem_mulPermSubgroup_iff {σ : Equiv.Perm L} :
    σ ∈ mulPermSubgroup K L ↔
      ∃ (c : K) (hc : c ≠ 1), (mulPoly_isPermutation K L c hc).toEquiv = σ := by
  rw [mulPermSubgroup_def, MonoidHom.mem_range]
  constructor
  · rintro ⟨c, rfl⟩
    exact ⟨c.val, c.ne_one, rfl⟩
  · rintro ⟨c, hc, hσ⟩
    exact ⟨⟨c, hc⟩, hσ⟩

/-- Commutativity of multiplication on `mulPermSubgroup K L`. -/
instance isMulCommutative_mulPermSubgroup : IsMulCommutative (mulPermSubgroup K L) :=
  Subgroup.range_isMulCommutative (mulPermHom K L)

/-- Commutative group instance on `mulPermSubgroup K L`. -/
noncomputable instance commGroup_mulPermSubgroup : CommGroup (mulPermSubgroup K L) where
  mul_comm := mul_comm'

section ImplicitMultiplicative

variable {K L}

/-- When $[L : K] \ge 2$, the multiplicative-family homomorphism `mulPermHom K L` is injective.
-/
theorem mulPermHom_injective (hdeg : 2 ≤ Module.finrank K L) :
    Function.Injective (mulPermHom K L) := by
  intro c d hcd
  obtain ⟨a, ha⟩ := exists_notMem_range_of_two_le_finrank hdeg
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact ha ⟨0, map_zero _⟩
  have h := DFunLike.congr_fun hcd a
  rw [mulPermHom_apply, mulPermHom_apply, Polynomial.IsPermutation.toEquiv_apply,
    Polynomial.IsPermutation.toEquiv_apply, eval_mulPoly_notMem _ ha,
    eval_mulPoly_notMem _ ha] at h
  exact CircleUnit.ext ((algebraMap K L).injective (sub_right_inj.mp (mul_left_cancel₀ ha0 h)))

end ImplicitMultiplicative

/-- When $[L : K] \ge 2$, `CircleUnit K` is isomorphic as a group to `mulPermSubgroup K L`. -/
noncomputable def circleUnitEquivMulPermSubgroup (hdeg : 2 ≤ Module.finrank K L) :
    CircleUnit K ≃* mulPermSubgroup K L :=
  MonoidHom.ofInjective (mulPermHom_injective hdeg)

/-- Definitional characterization of `circleUnitEquivMulPermSubgroup`. -/
theorem circleUnitEquivMulPermSubgroup_def (hdeg : 2 ≤ Module.finrank K L) :
    (circleUnitEquivMulPermSubgroup K L hdeg : CircleUnit K → mulPermSubgroup K L) =
      (mulPermHom K L).rangeRestrict :=
  rfl

/-- When $[L : K] \ge 2$, the multiplicative group $K^\times$ is isomorphic to
`mulPermSubgroup K L`. -/
noncomputable def unitsEquivMulPermSubgroup (hdeg : 2 ≤ Module.finrank K L) :
    Kˣ ≃* mulPermSubgroup K L :=
  (circleUnitMulEquiv K).symm.trans (circleUnitEquivMulPermSubgroup K L hdeg)

/-- Definitional characterization of `unitsEquivMulPermSubgroup`. -/
theorem unitsEquivMulPermSubgroup_def (hdeg : 2 ≤ Module.finrank K L) :
    unitsEquivMulPermSubgroup K L hdeg =
      (circleUnitMulEquiv K).symm.trans (circleUnitEquivMulPermSubgroup K L hdeg) :=
  rfl

section ImplicitMultiplicativeEquivs

variable {K L}

/-- Coercing `circleUnitEquivMulPermSubgroup K L hdeg c` to `Equiv.Perm L` yields the permutation
induced by `mulPoly K L c.val`. -/
@[simp, grind =]
theorem coe_circleUnitEquivMulPermSubgroup_apply (hdeg : 2 ≤ Module.finrank K L)
    (c : CircleUnit K) :
    (circleUnitEquivMulPermSubgroup K L hdeg c : Equiv.Perm L) =
      (mulPoly_isPermutation K L c.val c.ne_one).toEquiv :=
  rfl

/-- Evaluating `mulPermHom K L` on the inverse image under `circleUnitEquivMulPermSubgroup`
recovers the underlying permutation. -/
theorem mulPermHom_circleUnitEquivMulPermSubgroup_symm (hdeg : 2 ≤ Module.finrank K L)
    (σ : mulPermSubgroup K L) :
    mulPermHom K L ((circleUnitEquivMulPermSubgroup K L hdeg).symm σ) = (σ : Equiv.Perm L) :=
  Subtype.ext_iff.mp ((circleUnitEquivMulPermSubgroup K L hdeg).apply_symm_apply σ)

/-- Coercing `unitsEquivMulPermSubgroup K L hdeg u` to `Equiv.Perm L` yields the permutation
induced by `mulPoly K L (1 - (u : K))`. -/
@[simp, grind =]
theorem coe_unitsEquivMulPermSubgroup_apply (hdeg : 2 ≤ Module.finrank K L) (u : Kˣ) :
    (unitsEquivMulPermSubgroup K L hdeg u : Equiv.Perm L) =
      (mulPoly_isPermutation K L (1 - (u : K)) (fun h ↦ u.ne_zero (sub_eq_self.mp h))).toEquiv :=
  rfl

end ImplicitMultiplicativeEquivs

end MultiplicativeGroupHom

end MultiplicativeGroup

/-! ### 4. Evaluation Form of the Linking Identity -/

section EvaluationLink

/-- Pointwise evaluation identity relating the additive and multiplicative permutation families:
$x (f_{c+}(x) - x + 1) = f_{c*}(x)$ for all $c \in K$ and $x \in L$. -/
theorem eval_X_mul_addPoly_sub_X_add_one {K L : Type*} [Field K] [Field L] [Algebra K L]
    (c : K) (x : L) :
    x * ((addPoly K L c).eval x - x + 1) = (mulPoly K L c).eval x := by
  have h := congrArg (Polynomial.eval x) (X_mul_addPoly_sub_X_add_one (K := K) (L := L) c)
  simpa only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
    Polynomial.eval_X, Polynomial.eval_one] using h

end EvaluationLink

end Papers.arxiv_2310_12466
