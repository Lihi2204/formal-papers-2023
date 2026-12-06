module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Vicent Pérez-Calabuig,
   Paola Stefanelli, "Set-theoretical solutions of the pentagon equation on Clifford
   semigroups", arXiv:2301.09944v1, https://arxiv.org/abs/2301.09944v1, DOI:
   https://doi.org/10.1007/s00233-024-10421-1. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09944.CliffordProperties

/-!
# Description of Idempotent-Invariant Pentagon Solutions on Clifford Semigroups

This module formalizes Section 3 of `arXiv:2301.09944v1` (Mazzotta, Pérez-Calabuig, and
Stefanelli, *Set-theoretical solutions of the pentagon equation on Clifford semigroups*, lines
477–720):

1. **Idempotent-invariant solutions**: `IsIdempotentInvariant`
   ($\theta_a(e) = \theta_a(f)$ for all $a \in S$ and $e, f \in E(S)$), verified on the constant
   idempotent family `cliffordConstTheta`.
2. **Non-constant idempotent-invariant example**: the idempotent
   endomorphism `threeElemGamma` on `ThreeElemClifford` ($\{1, a, b\}$ with
   $\gamma(1) = \gamma(a) = a$ and $\gamma(b) = b$) and its induced solution `threeElemInvTheta`,
   shown to be distinct from `cliffordConstTheta e` for every $e$.
3. **Congruence transversals and representative-map construction**: systems of representatives
   `IsCongruenceTransversal` for congruences `ρ : Con S`, the map family `ofRepresentativeMap`
   ($\theta^\mu_a(b) = \mu(a)^* \mu(a b)$), and proof that any group congruence transversal map
   satisfying $\mu(a b) = \mu(a) \mu(a)^* \mu(a b)$ yields an $E(S)$-invariant pentagon solution.
4. **Structural identities**: for any $E(S)$-invariant pentagon
   solution $\theta$, $\theta_e = \theta_f$, $\theta_{a e} = \theta_a$, $\theta_a(e) \in E(S)$,
   $\theta_e \circ \theta_a = \theta_e$, $\theta_a(b) = \theta_a(e b)$, and
   $(\theta_e(a))^* = \theta_{e a}(a^*)$.
5. **Congruence pair of the kernel and complete characterization**:
   simplification of `cliffordKernel θ` to $\{a \in S \mid \forall e \in E(S),\; \theta_e(a) \in
   E(S)\}$, construction of the universal-trace congruence pair
   `IsIdempotentInvariant.cliffordCongruencePair`, the complete structure theorem
   `IsIdempotentInvariant.description_theorem`, and the isomorphism criterion
   `IsIdempotentInvariant.areSemigroupPentagonIsomorphic_iff`.

## Main declarations

- `IsIdempotentInvariant`, `isIdempotentInvariant_cliffordConstTheta`,
  `isSemigroupPentagon_and_isIdempotentInvariant_cliffordConstTheta`.
- `threeElemGamma`, `threeElemGamma_idem`, `threeElemInvTheta`,
  `isSemigroupPentagon_threeElemInvTheta`, `isIdempotentInvariant_threeElemInvTheta`,
  `threeElemInvTheta_ne_cliffordConstTheta`.
- `IsCongruenceTransversal`, `ofRepresentativeMap`, `isSemigroupPentagon_ofRepresentativeMap`,
  `isIdempotentInvariant_ofRepresentativeMap`,
  `ofRepresentativeMap_pentagon_and_idempotentInvariant`,
  `ofRepresentativeMap_threeElem_witness`.
- `IsIdempotentInvariant.theta_idempotent_eq`, `IsIdempotentInvariant.theta_mul_idempotent`,
  `IsIdempotentInvariant.theta_apply_idempotent_mem`, `IsIdempotentInvariant.theta_idempotent_comp`,
  `IsIdempotentInvariant.theta_idempotent_mul`, `IsIdempotentInvariant.star_theta_idempotent`.
- `IsIdempotentInvariant.mem_cliffordKernel_iff`,
  `IsIdempotentInvariant.isCongruencePair_cliffordKernel`,
  `IsIdempotentInvariant.cliffordCongruencePair`.
- `IsIdempotentInvariant.theta_idempotent_cond`, `IsIdempotentInvariant.theta_eq_star_theta_mul`,
  `IsIdempotentInvariant.eq_ofRepresentativeMap_theta`,
  `IsIdempotentInvariant.isGroupCongruence_conOfPair`,
  `IsIdempotentInvariant.rel_theta_idempotent_self`,
  `IsIdempotentInvariant.isSystemOfRepresentatives_range_theta`,
  `IsIdempotentInvariant.description_theorem`.
- `IsIdempotentInvariant.isSemigroupPentagonIso_iff`,
  `IsIdempotentInvariant.areSemigroupPentagonIsomorphic_iff`,
  `IsIdempotentInvariant.image_range_theta_eq_of_isSemigroupPentagonIso`,
  `not_areSemigroupPentagonIsomorphic_of_image_range_eq`.

## Source correspondence

References `main.tex` (`arXiv:2301.09944v1`, Section 3):
- Definition 10 (lines 484–492): `IsIdempotentInvariant`,
  `isIdempotentInvariant_cliffordConstTheta`,
  `isSemigroupPentagon_and_isIdempotentInvariant_cliffordConstTheta`.
- Example 2 (lines 495–497): `threeElemGamma`, `threeElemGamma_idem`,
  `threeElemInvTheta`, `isSemigroupPentagon_threeElemInvTheta`,
  `isIdempotentInvariant_threeElemInvTheta`, `threeElemInvTheta_ne_cliffordConstTheta`.
- Proposition 11 (lines 505–550):
  `IsCongruenceTransversal`, `ofRepresentativeMap`, `isSemigroupPentagon_ofRepresentativeMap`,
  `isIdempotentInvariant_ofRepresentativeMap`,
  `ofRepresentativeMap_pentagon_and_idempotentInvariant`,
  `ofRepresentativeMap_threeElem_witness`.
- Lemma 12 (lines 555–597):
  `IsIdempotentInvariant.theta_idempotent_eq`, `IsIdempotentInvariant.theta_mul_idempotent`,
  `IsIdempotentInvariant.theta_apply_idempotent_mem`, `IsIdempotentInvariant.theta_idempotent_comp`,
  `IsIdempotentInvariant.theta_idempotent_mul`, `IsIdempotentInvariant.star_theta_idempotent`.
- Theorem 13 (Howie's congruence-pair correspondence, lines 612–618, formalized in
  `PaperLib.GroupTheory.InverseSemigroup.CongruencePair`):
  `PaperLib.InverseSemigroup.pairOfCon`, `PaperLib.InverseSemigroup.conOfPair`,
  `PaperLib.InverseSemigroup.conKer_conOfPair`, `PaperLib.InverseSemigroup.conTrace_conOfPair`,
  `PaperLib.InverseSemigroup.conOfPair_pairOfCon`,
  `PaperLib.InverseSemigroup.pairOfCon_conOfPair`,
  `PaperLib.InverseSemigroup.conOrderIsoCongruencePair`,
  `PaperLib.Semigroup.IsCliffordSemigroup.isCongruencePair_iff`,
  `PaperLib.InverseSemigroup.exists_nonSymmetric_rel_of_not_star_mem`,
  `PaperLib.InverseSemigroup.not_left_mul_compat_of_not_trace_mul_star_self`.
- Lemma 14 (lines 623–640):
  `IsIdempotentInvariant.mem_cliffordKernel_iff`,
  `IsIdempotentInvariant.isCongruencePair_cliffordKernel`,
  `IsIdempotentInvariant.cliffordCongruencePair`.
- Theorem 15 (lines 647–709):
  `IsIdempotentInvariant.theta_idempotent_cond`, `IsIdempotentInvariant.theta_eq_star_theta_mul`,
  `IsIdempotentInvariant.isGroupCongruence_conOfPair`,
  `IsIdempotentInvariant.rel_theta_idempotent_self`,
  `IsIdempotentInvariant.isSystemOfRepresentatives_range_theta`,
  `IsIdempotentInvariant.description_theorem`.
- Proposition 16 (lines 713–719):
  `IsIdempotentInvariant.isSemigroupPentagonIso_iff`,
  `IsIdempotentInvariant.areSemigroupPentagonIsomorphic_iff`,
  `IsIdempotentInvariant.image_range_theta_eq_of_isSemigroupPentagonIso`.

## Formalization Notes

In `main.tex` (`arXiv:2301.09944v1`, Section 3, Proposition 16, line
714), the second solution is written $t(u, v) = (u v, \theta_u(v))$ as a typographical slip for
$t(u, v) = (u v, \eta_u(v))$ (as used in the conclusion and proof), and the parenthetical gloss
paraphrasing equivariance $\psi \circ \theta_e = \eta_e \circ \psi$ as sending the representative
set $\theta_e(S)$ into $\eta_e(\psi(S))$ holds in the forward direction
(`IsIdempotentInvariant.image_range_theta_eq_of_isSemigroupPentagonIso`) but is strictly weaker than
$\psi \circ \theta_e = \eta_e \circ \psi$ in general (see
`not_areSemigroupPentagonIsomorphic_of_image_range_eq` on
`Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 4 × ZMod 2))`). Minor typographical slips
in the proof displays at line 530 ($\mu(\mu(x)^{-1} \mu(x y)) = \mu(y)$) and line 594
($\theta_{e a}(a^{-1})$ on the right-hand side) do not affect the statements.
-/

public section

namespace Papers.arxiv_2301_09944

open YangBaxter PaperLib.PentagonEquation

/-! ### 1. Definition 10 and Constant Idempotent Solutions -/

section Definition10

/-- A semigroup map family $\theta : S \to S \to S$ on an inverse semigroup `S` is
*idempotent-invariant* ($E(S)$-invariant) if $\theta_a(e) = \theta_a(f)$ for all $a \in S$ and all
idempotents $e, f \in E(S)$. -/
@[nolint defsWithUnderscore]
def IsIdempotentInvariant {S : Type*} [InverseSemigroup S] (θ : S → S → S) : Prop :=
  ∀ a : S, ∀ ⦃e f : S⦄,
    e ∈ InverseSemigroup.idempotents S → f ∈ InverseSemigroup.idempotents S → θ a e = θ a f

lemma isIdempotentInvariant_def {S : Type*} [InverseSemigroup S] (θ : S → S → S) :
    IsIdempotentInvariant θ =
      (∀ a : S, ∀ ⦃e f : S⦄,
        e ∈ InverseSemigroup.idempotents S → f ∈ InverseSemigroup.idempotents S →
          θ a e = θ a f) := by
  rfl

@[grind =]
theorem isIdempotentInvariant_iff {S : Type*} [InverseSemigroup S] {θ : S → S → S} :
    IsIdempotentInvariant θ ↔
      ∀ a : S, ∀ ⦃e f : S⦄,
        e ∈ InverseSemigroup.idempotents S → f ∈ InverseSemigroup.idempotents S →
          θ a e = θ a f := by
  exact Iff.rfl

/-- For any element $e \in S$ of an inverse semigroup, the constant family `cliffordConstTheta e`
is idempotent-invariant. -/
theorem isIdempotentInvariant_cliffordConstTheta {S : Type*} [InverseSemigroup S] (e : S) :
    IsIdempotentInvariant (cliffordConstTheta e) := fun a _ _ _ _ ↦ by
  simp only [cliffordConstTheta_apply]

/-- For any idempotent $e \in E(S)$, `cliffordConstTheta e` ($\mathcal{E}(a, b) = (a b, e)$) is an
idempotent-invariant semigroup pentagon solution on `S`. -/
theorem isSemigroupPentagon_and_isIdempotentInvariant_cliffordConstTheta
    {S : Type*} [InverseSemigroup S] {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    IsPentagonTheta (cliffordConstTheta e) ∧
      IsIdempotentInvariant (cliffordConstTheta e) :=
  ⟨isSemigroupPentagon_cliffordConstTheta he, isIdempotentInvariant_cliffordConstTheta e⟩

end Definition10

/-! ### 2. Example 2 on `ThreeElemClifford` -/

section Example2

/-- The semigroup endomorphism $\gamma$ on `ThreeElemClifford` ($\{1, a, b\}$) sending
$1 \mapsto a$, $a \mapsto a$, and $b \mapsto b$. -/
@[nolint defsWithUnderscore]
def threeElemGamma : ThreeElemClifford →ₙ* ThreeElemClifford where
  toFun
    | ⟨true, _⟩ => threeA
    | ⟨false, v⟩ => ⟨false, v⟩
  map_mul' x y := by
    rcases threeElemClifford_cases x with rfl | rfl | rfl <;>
      rcases threeElemClifford_cases y with rfl | rfl | rfl <;>
      simp only [threeOne_mul, mul_threeOne, threeA_mul_threeA,
        threeA_mul_threeB, threeB_mul_threeA, threeB_mul_threeB] <;>
      rfl

@[simp, grind =]
lemma threeElemGamma_threeOne : threeElemGamma threeOne = threeA := by rfl

@[simp, grind =]
lemma threeElemGamma_threeA : threeElemGamma threeA = threeA := by rfl

@[simp, grind =]
lemma threeElemGamma_threeB : threeElemGamma threeB = threeB := by rfl

/-- On `ThreeElemClifford`, `threeElemGamma` agrees with left multiplication by `threeA`. -/
theorem threeElemGamma_eq_threeA_mul (x : ThreeElemClifford) :
    threeElemGamma x = threeA * x := by
  rcases threeElemClifford_cases x with rfl | rfl | rfl
  · exact (mul_threeOne threeA).symm
  · exact threeA_mul_threeA.symm
  · exact threeA_mul_threeB.symm

/-- The endomorphism `threeElemGamma` on `ThreeElemClifford` is idempotent. -/
theorem threeElemGamma_idem (x : ThreeElemClifford) :
    threeElemGamma (threeElemGamma x) = threeElemGamma x := by
  rcases threeElemClifford_cases x with rfl | rfl | rfl <;> rfl

/-- The semigroup map family $\theta_x(y) = \gamma(y)$ on `ThreeElemClifford` induced by
`threeElemGamma`. -/
@[nolint defsWithUnderscore]
def threeElemInvTheta :
    ThreeElemClifford → ThreeElemClifford → ThreeElemClifford :=
  ofIdempotentEnd threeElemGamma

lemma threeElemInvTheta_def : threeElemInvTheta = ofIdempotentEnd threeElemGamma := by rfl

@[simp, grind =]
lemma threeElemInvTheta_apply (x y : ThreeElemClifford) :
    threeElemInvTheta x y = threeElemGamma y := ofIdempotentEnd_apply threeElemGamma x y

/-- `threeElemInvTheta` satisfies the semigroup pentagon axioms on `ThreeElemClifford`. -/
theorem isSemigroupPentagon_threeElemInvTheta : IsPentagonTheta threeElemInvTheta :=
  isPentagonTheta_ofIdempotentEnd threeElemGamma_idem

/-- `threeElemInvTheta` is idempotent-invariant on `ThreeElemClifford`. -/
theorem isIdempotentInvariant_threeElemInvTheta : IsIdempotentInvariant threeElemInvTheta := by
  intro x e f he hf
  rw [idempotents_threeElemClifford] at he hf
  rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;>
    simp only [threeElemInvTheta_apply, threeElemGamma_threeOne, threeElemGamma_threeA]

/-- `threeElemInvTheta` is distinct from `cliffordConstTheta e` for every element
`e : ThreeElemClifford`. -/
theorem threeElemInvTheta_ne_cliffordConstTheta (e : ThreeElemClifford) :
    threeElemInvTheta ≠ cliffordConstTheta e := by
  intro h
  have ha : threeA = e := by
    simpa only [threeElemInvTheta_apply, threeElemGamma_threeA, cliffordConstTheta_apply] using
      congr_fun (congr_fun h threeOne) threeA
  have hb : threeB = e := by
    simpa only [threeElemInvTheta_apply, threeElemGamma_threeB, cliffordConstTheta_apply] using
      congr_fun (congr_fun h threeOne) threeB
  exact threeA_ne_threeB (ha.trans hb.symm)

end Example2

/-! ### 3. Congruence Transversals and Proposition 11 -/

section Proposition11

/-- A subset $R \subseteq S$ of a semigroup `S` is a *system of representatives* (congruence
transversal) for a multiplicative congruence `ρ : Con S` if every congruence class in `ρ.Quotient`
contains a unique element of `R`. -/
@[nolint defsWithUnderscore]
def IsCongruenceTransversal {S : Type*} [Semigroup S] (ρ : Con S) (R : Set S) : Prop :=
  ∀ q : ρ.Quotient, ∃! r : S, r ∈ R ∧ (r : ρ.Quotient) = q

lemma isCongruenceTransversal_def {S : Type*} [Semigroup S] (ρ : Con S) (R : Set S) :
    IsCongruenceTransversal ρ R = ∀ q : ρ.Quotient, ∃! r : S, r ∈ R ∧ (r : ρ.Quotient) = q := by
  rfl

@[grind =]
theorem isCongruenceTransversal_iff {S : Type*} [Semigroup S] {ρ : Con S} {R : Set S} :
    IsCongruenceTransversal ρ R ↔ ∀ q : ρ.Quotient, ∃! r : S, r ∈ R ∧ (r : ρ.Quotient) = q := by
  exact Iff.rfl

/-- Elementwise characterization of `IsCongruenceTransversal`: every $a \in S$ is `ρ`-related to a
unique representative $r \in R$. -/
theorem isCongruenceTransversal_iff_forall_existsUnique_rel
    {S : Type*} [Semigroup S] {ρ : Con S} {R : Set S} :
    IsCongruenceTransversal ρ R ↔ ∀ a : S, ∃! r : S, r ∈ R ∧ ρ r a := by
  rw [isCongruenceTransversal_iff]
  constructor
  · intro hR a
    obtain ⟨r, ⟨hrR, hrq⟩, huniq⟩ := hR (a : ρ.Quotient)
    exact ⟨r, ⟨hrR, ρ.eq.mp hrq⟩, fun r' ⟨hr'R, hr'a⟩ ↦ huniq r' ⟨hr'R, ρ.eq.mpr hr'a⟩⟩
  · intro hR q
    refine Con.induction_on q fun a ↦ ?_
    obtain ⟨r, ⟨hrR, hra⟩, huniq⟩ := hR a
    exact ⟨r, ⟨hrR, ρ.eq.mpr hra⟩, fun r' ⟨hr'R, hr'q⟩ ↦ huniq r' ⟨hr'R, ρ.eq.mp hr'q⟩⟩

/-- Two elements of a congruence transversal `R` that are `ρ`-related must be equal. -/
theorem IsCongruenceTransversal.eq_of_rel {S : Type*} [Semigroup S] {ρ : Con S} {R : Set S}
    (hR : IsCongruenceTransversal ρ R) {r₁ r₂ : S} (hr₁ : r₁ ∈ R) (hr₂ : r₂ ∈ R)
    (hrel : ρ r₁ r₂) : r₁ = r₂ :=
  (hR (r₂ : ρ.Quotient)).unique ⟨hr₁, ρ.eq.mpr hrel⟩ ⟨hr₂, rfl⟩

/-- The semigroup map family $\theta^\mu_a(b) = \mu(a)^* \mu(a b)$ induced by a map $\mu : S \to S$
on an inverse semigroup `S`. -/
@[nolint defsWithUnderscore]
def ofRepresentativeMap {S : Type*} [InverseSemigroup S] (μ : S → S) (a b : S) : S :=
  star (μ a) * μ (a * b)

lemma ofRepresentativeMap_def {S : Type*} [InverseSemigroup S] (μ : S → S) (a b : S) :
    ofRepresentativeMap μ a b = star (μ a) * μ (a * b) := by rfl

@[simp, grind =]
lemma ofRepresentativeMap_apply {S : Type*} [InverseSemigroup S] (μ : S → S) (a b : S) :
    ofRepresentativeMap μ a b = star (μ a) * μ (a * b) := by rfl

/-- If `ρ` is a group congruence on an inverse semigroup `S`, `R` is a system of representatives of
`S / ρ`, and `μ : S → S` selects `μ a ∈ R` in the `ρ`-class of `a` while satisfying
$\mu(a b) = \mu(a) \mu(a)^* \mu(a b)$ for all $a, b \in S$, then `ofRepresentativeMap μ` satisfies
`YangBaxter.IsPentagonTheta`. -/
theorem isSemigroupPentagon_ofRepresentativeMap {S : Type*} [InverseSemigroup S]
    {ρ : Con S} (hgrp : ρ.IsGroupCongruence) {R : Set S} (hR : IsCongruenceTransversal ρ R)
    {μ : S → S} (hμ_mem : ∀ a : S, μ a ∈ R) (hμ_rel : ∀ a : S, ρ (μ a) a)
    (hμ_cond : ∀ a b : S, μ (a * b) = μ a * star (μ a) * μ (a * b)) :
    IsPentagonTheta (ofRepresentativeMap μ) := by
  have hμ_inv_mul : ∀ x y : S, μ (star (μ x) * μ (x * y)) = μ y := fun x y ↦ by
    have : Nonempty S := ⟨x⟩
    have hidem := InverseSemigroup.isGroupCongruence_iff_forall_idempotent_rel.mp hgrp
    have h1 : ρ (star (μ x) * μ (x * y)) (star x * (x * y)) :=
      ρ.mul (InverseSemigroup.star_rel_of_rel ρ (hμ_rel x)) (hμ_rel (x * y))
    have h2 : ρ ((star x * x) * y) ((y * star y) * y) :=
      ρ.mul (hidem (star x * x) (InverseSemigroup.star_mul_self_mem_idempotents x)
        (y * star y) (InverseSemigroup.mul_star_self_mem_idempotents y)) (ρ.refl y)
    rw [← mul_assoc (star x) x y] at h1
    rw [InverseSemigroup.mul_star_mul_self y] at h2
    have h3 : ρ (μ (star (μ x) * μ (x * y))) (μ y) :=
      ρ.trans (hμ_rel _) (ρ.trans (ρ.trans h1 h2) (ρ.symm (hμ_rel y)))
    exact hR.eq_of_rel (hμ_mem _) (hμ_mem y) h3
  refine ⟨fun a b c ↦ ?_, fun a b c ↦ ?_⟩
  · simp only [ofRepresentativeMap_apply]
    calc
      (star (μ a) * μ (a * b)) * (star (μ (a * b)) * μ (a * b * c))
          = star (μ a) * (μ (a * b) * star (μ (a * b)) * μ ((a * b) * c)) := by
            simp only [mul_assoc]
      _ = star (μ a) * μ ((a * b) * c) := by rw [← hμ_cond (a * b) c]
      _ = star (μ a) * μ (a * (b * c)) := by rw [mul_assoc]
  · simp only [ofRepresentativeMap_apply]
    have hprod :
        (star (μ a) * μ (a * b)) * (star (μ (a * b)) * μ (a * b * c)) =
          star (μ a) * μ (a * (b * c)) := by
      calc
        (star (μ a) * μ (a * b)) * (star (μ (a * b)) * μ (a * b * c))
            = star (μ a) * (μ (a * b) * star (μ (a * b)) * μ ((a * b) * c)) := by
              simp only [mul_assoc]
        _ = star (μ a) * μ ((a * b) * c) := by rw [← hμ_cond (a * b) c]
        _ = star (μ a) * μ (a * (b * c)) := by rw [mul_assoc]
    rw [hprod, hμ_inv_mul a b, hμ_inv_mul a (b * c)]

/-- If `ρ` is a group congruence on an inverse semigroup `S`, `R` is a system of representatives of
`S / ρ`, and `μ : S → S` selects `μ a ∈ R` in the `ρ`-class of `a`, then `ofRepresentativeMap μ` is
idempotent-invariant. -/
theorem isIdempotentInvariant_ofRepresentativeMap {S : Type*} [InverseSemigroup S]
    {ρ : Con S} (hgrp : ρ.IsGroupCongruence) {R : Set S} (hR : IsCongruenceTransversal ρ R)
    {μ : S → S} (hμ_mem : ∀ a : S, μ a ∈ R) (hμ_rel : ∀ a : S, ρ (μ a) a) :
    IsIdempotentInvariant (ofRepresentativeMap μ) := by
  intro a e f he hf
  have : Nonempty S := ⟨a⟩
  have hef : ρ e f :=
    InverseSemigroup.isGroupCongruence_iff_forall_idempotent_rel.mp hgrp e he f hf
  have haef : ρ (μ (a * e)) (μ (a * f)) :=
    ρ.trans (hμ_rel (a * e)) (ρ.trans (ρ.mul (ρ.refl a) hef) (ρ.symm (hμ_rel (a * f))))
  simp only [ofRepresentativeMap_apply, hR.eq_of_rel (hμ_mem (a * e)) (hμ_mem (a * f)) haef]

/-- Representative-map construction of idempotent-invariant solutions: under a group congruence `ρ`,
a system of representatives `R` of `S / ρ`, and a selector `μ : S → S` into `R` with
`ρ (μ a) a` and $\mu(a b) = \mu(a) \mu(a)^* \mu(a b)$, `ofRepresentativeMap μ` is an
idempotent-invariant semigroup pentagon solution on `S`. -/
theorem ofRepresentativeMap_pentagon_and_idempotentInvariant {S : Type*} [InverseSemigroup S]
    {ρ : Con S} (hgrp : ρ.IsGroupCongruence) {R : Set S} (hR : IsCongruenceTransversal ρ R)
    {μ : S → S} (hμ_mem : ∀ a : S, μ a ∈ R) (hμ_rel : ∀ a : S, ρ (μ a) a)
    (hμ_cond : ∀ a b : S, μ (a * b) = μ a * star (μ a) * μ (a * b)) :
    IsPentagonTheta (ofRepresentativeMap μ) ∧
      IsIdempotentInvariant (ofRepresentativeMap μ) :=
  ⟨isSemigroupPentagon_ofRepresentativeMap hgrp hR hμ_mem hμ_rel hμ_cond,
    isIdempotentInvariant_ofRepresentativeMap hgrp hR hμ_mem hμ_rel⟩

/-- Unconditional non-degenerate joint witness for Proposition 11 on `ThreeElemClifford` via the
2-class group congruence induced by `threeElemGamma` with transversal `{threeA, threeB}`. -/
theorem ofRepresentativeMap_threeElem_witness :
    ∃ (ρ : Con ThreeElemClifford) (R : Set ThreeElemClifford)
      (μ : ThreeElemClifford → ThreeElemClifford),
      ρ.IsGroupCongruence ∧ IsCongruenceTransversal ρ R ∧
        (∀ a : ThreeElemClifford, μ a ∈ R) ∧ (∀ a : ThreeElemClifford, ρ (μ a) a) ∧
        (∀ a b : ThreeElemClifford, μ (a * b) = μ a * star (μ a) * μ (a * b)) ∧
        IsPentagonTheta (ofRepresentativeMap μ) ∧
        IsIdempotentInvariant (ofRepresentativeMap μ) ∧
        Nontrivial R ∧ ∃ a b : ThreeElemClifford, ¬ ρ a b := by
  let ρ : Con ThreeElemClifford :=
    { r := fun x y ↦ threeElemGamma x = threeElemGamma y
      iseqv := ⟨fun _ ↦ rfl, fun h ↦ h.symm, fun h₁ h₂ ↦ h₁.trans h₂⟩
      mul' := fun h₁ h₂ ↦ by
        simp only [map_mul, h₁, h₂] }
  let R : Set ThreeElemClifford := {threeA, threeB}
  have hgrp : ρ.IsGroupCongruence := by
    have : Nonempty ThreeElemClifford := ⟨threeOne⟩
    refine InverseSemigroup.isGroupCongruence_iff_forall_idempotent_rel.mpr fun e he f hf ↦ ?_
    rw [idempotents_threeElemClifford] at he hf
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> rfl
  have hμ_mem : ∀ a : ThreeElemClifford, threeElemGamma a ∈ R := fun a ↦ by
    rcases threeElemClifford_cases a with rfl | rfl | rfl <;> simp [R]
  have hμ_rel : ∀ a : ThreeElemClifford, ρ (threeElemGamma a) a := threeElemGamma_idem
  have hR : IsCongruenceTransversal ρ R := by
    rw [isCongruenceTransversal_iff_forall_existsUnique_rel]
    intro a
    refine ⟨threeElemGamma a, ⟨hμ_mem a, hμ_rel a⟩, ?_⟩
    rintro r ⟨hrR, hr⟩
    rcases hrR with rfl | rfl
    · exact threeElemGamma_threeA.symm.trans hr
    · exact threeElemGamma_threeB.symm.trans hr
  have hμ_cond : ∀ a b : ThreeElemClifford,
      threeElemGamma (a * b) =
        threeElemGamma a * star (threeElemGamma a) * threeElemGamma (a * b) := fun a b ↦ by
    rcases threeElemClifford_cases a with rfl | rfl | rfl <;>
      rcases threeElemClifford_cases b with rfl | rfl | rfl <;>
      simp [threeElemGamma_threeOne, threeElemGamma_threeA, threeElemGamma_threeB]
  have hsol := ofRepresentativeMap_pentagon_and_idempotentInvariant
    hgrp hR hμ_mem hμ_rel hμ_cond
  have hnt : Nontrivial R :=
    ⟨⟨threeA, by simp [R]⟩, ⟨threeB, by simp [R]⟩, fun h ↦
      threeA_ne_threeB (congrArg Subtype.val h)⟩
  exact ⟨ρ, R, threeElemGamma, hgrp, hR, hμ_mem, hμ_rel, hμ_cond, hsol.1, hsol.2, hnt,
    threeA, threeB, threeA_ne_threeB⟩

end Proposition11

/-! ### 4. Structural Identities -/

section Lemma12

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- For an idempotent-invariant semigroup pentagon solution `θ` on an inverse semigroup `S`,
$\theta_e = \theta_f$ for all idempotents $e, f \in E(S)$. -/
theorem IsIdempotentInvariant.theta_idempotent_eq (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e f : S} (he : e ∈ InverseSemigroup.idempotents S)
    (hf : f ∈ InverseSemigroup.idempotents S) : θ e = θ f := by
  have hmul_eq : ∀ {u v : S}, u ∈ InverseSemigroup.idempotents S →
      v ∈ InverseSemigroup.idempotents S → θ u = θ (v * u) := by
    intro u v hu hv
    have hvu : v * u ∈ InverseSemigroup.idempotents S := InverseSemigroup.mul_mem_idempotents hv hu
    have hvv_u : v * (v * u) = v * u := by
      rw [← mul_assoc, InverseSemigroup.mem_idempotents_iff.mp hv]
    funext c
    calc
      θ u c = θ (θ v u) (θ (v * u) c) := (hθ.theta_theta_eq v u c).symm
      _ = θ (θ v (v * u)) (θ (v * (v * u)) c) := by rw [hinv v hu hvu, hvv_u]
      _ = θ (v * u) c := hθ.theta_theta_eq v (v * u) c
  rw [hmul_eq he hf, hmul_eq hf he, InverseSemigroup.comm_of_idempotent hf he]

/-- Right-idempotent absorption in the subscript: for an idempotent-invariant semigroup pentagon
solution `θ` on an inverse semigroup `S`, $\theta_{a e} = \theta_a$ for all $a \in S$ and
$e \in E(S)$. -/
theorem IsIdempotentInvariant.theta_mul_idempotent (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) (a : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) : θ (a * e) = θ a := by
  have hsaa : star a * a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents a
  have hsaae : (star a * a) * e ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_mem_idempotents hsaa he
  have hθ_sae : θ (star a) (a * e) = θ (star a) a := by
    calc
      θ (star a) (a * e) = θ (star a) a * θ (star a * a) e := (hθ.mul_theta_mul (star a) a e).symm
      _ = θ (star a) a * θ (star a * a) (star a * a) := by rw [hinv (star a * a) he hsaa]
      _ = θ (star a) (a * (star a * a)) := hθ.mul_theta_mul (star a) a (star a * a)
      _ = θ (star a) a := by rw [← mul_assoc a (star a) a, InverseSemigroup.mul_star_mul_self a]
  funext c
  calc
    θ (a * e) c = θ (θ (star a) (a * e)) (θ (star a * (a * e)) c) :=
      (hθ.theta_theta_eq (star a) (a * e) c).symm
    _ = θ (θ (star a) a) (θ ((star a * a) * e) c) := by rw [hθ_sae, mul_assoc (star a) a e]
    _ = θ (θ (star a) a) (θ (star a * a) c) := by rw [hinv.theta_idempotent_eq hθ hsaae hsaa]
    _ = θ a c := hθ.theta_theta_eq (star a) a c

/-- Every idempotent-invariant semigroup pentagon solution `θ` maps idempotents to idempotents:
$\theta_a(e) \in E(S)$ for all $a \in S$ and $e \in E(S)$. -/
theorem IsIdempotentInvariant.theta_apply_idempotent_mem (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) (a : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) : θ a e ∈ InverseSemigroup.idempotents S := by
  rw [InverseSemigroup.mem_idempotents_iff]
  calc
    θ a e * θ a e = θ a e * θ (a * e) e := by rw [hinv.theta_mul_idempotent hθ a he]
    _ = θ a (e * e) := hθ.mul_theta_mul a e e
    _ = θ a e := by rw [InverseSemigroup.mem_idempotents_iff.mp he]

/-- Left-absorption of $\theta_a$ by $\theta_e$: for an idempotent-invariant semigroup pentagon
solution `θ`, $\theta_e \circ \theta_a = \theta_e$ for all $a \in S$ and $e \in E(S)$. -/
theorem IsIdempotentInvariant.theta_idempotent_comp (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) (a : S) {e : S}
    (he : e ∈ InverseSemigroup.idempotents S) : θ e ∘ θ a = θ e := by
  funext c
  have hθae : θ a e ∈ InverseSemigroup.idempotents S := hinv.theta_apply_idempotent_mem hθ a he
  calc
    θ e (θ a c) = θ (θ a e) (θ (a * e) c) := by
      rw [hinv.theta_idempotent_eq hθ he hθae, hinv.theta_mul_idempotent hθ a he]
    _ = θ e c := hθ.theta_theta_eq a e c

/-- Left-idempotent invariance in the argument: for an idempotent-invariant semigroup pentagon
solution `θ`, $\theta_a(b) = \theta_a(e b)$ for all $a, b \in S$ and $e \in E(S)$. -/
theorem IsIdempotentInvariant.theta_idempotent_mul (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    (a b : S) : θ a b = θ a (e * b) := by
  have hbb : b * star b ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents b
  calc
    θ a b = θ a ((b * star b) * b) := by rw [InverseSemigroup.mul_star_mul_self b]
    _ = θ a (b * star b) * θ (a * (b * star b)) b := (hθ.mul_theta_mul a (b * star b) b).symm
    _ = θ a e * θ (a * e) b := by
          rw [hinv a hbb he, hinv.theta_mul_idempotent hθ a hbb,
            hinv.theta_mul_idempotent hθ a he]
    _ = θ a (e * b) := hθ.mul_theta_mul a e b

/-- Involution formula at an idempotent subscript: for an idempotent-invariant semigroup pentagon
solution `θ`, $(\theta_e(a))^* = \theta_{e a}(a^*)$ for all $e \in E(S)$ and $a \in S$. -/
theorem IsIdempotentInvariant.star_theta_idempotent (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    (a : S) : star (θ e a) = θ (e * a) (star a) := by
  symm
  refine (InverseSemigroup.isSemigroupInverse_iff_eq_star (θ e a) (θ (e * a) (star a))).mp ?_
  rw [isSemigroupInverse_iff]
  have haa : a * star a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents a
  have hsaa : star a * a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents a
  have heaa : (e * a) * star a ∈ InverseSemigroup.idempotents S := by
    rw [mul_assoc]
    exact InverseSemigroup.mul_mem_idempotents he haa
  refine ⟨?_, ?_⟩
  · calc
      θ e a * θ (e * a) (star a) * θ e a
          = θ e (a * star a) * θ (e * (a * star a)) a := by
            rw [hθ.mul_theta_mul e a (star a), hinv.theta_mul_idempotent hθ e haa]
      _ = θ e ((a * star a) * a) := hθ.mul_theta_mul e (a * star a) a
      _ = θ e a := by rw [InverseSemigroup.mul_star_mul_self a]
  · calc
      θ (e * a) (star a) * θ e a * θ (e * a) (star a)
          = (θ (e * a) (star a) * θ ((e * a) * star a) a) * θ (e * a) (star a) := by
            rw [hinv.theta_idempotent_eq hθ he heaa]
      _ = θ (e * a) (star a * a) * θ ((e * a) * (star a * a)) (star a) := by
            rw [hθ.mul_theta_mul (e * a) (star a) a, hinv.theta_mul_idempotent hθ (e * a) hsaa]
      _ = θ (e * a) ((star a * a) * star a) := hθ.mul_theta_mul (e * a) (star a * a) (star a)
      _ = θ (e * a) (star a) := by rw [InverseSemigroup.star_mul_self_mul_star a]

end Lemma12

/-! ### 5. Kernel Congruence Pair -/

section Lemma14

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- For an idempotent-invariant semigroup pentagon solution `θ`, the kernel `cliffordKernel θ`
simplifies to $\{a \in S \mid \forall e \in E(S),\; \theta_e(a) \in E(S)\}$. -/
theorem IsIdempotentInvariant.mem_cliffordKernel_iff (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {a : S} :
    a ∈ cliffordKernel θ ↔
      ∀ e ∈ InverseSemigroup.idempotents S, θ e a ∈ InverseSemigroup.idempotents S := by
  rw [Papers.arxiv_2301_09944.mem_cliffordKernel_iff]
  refine ⟨fun ha e he ↦ ?_, fun ha e he _ ↦ ha e he⟩
  have haa : a * star a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents a
  have hle : cliffordLE (a * star a) a :=
    (cliffordLE_mul_star_self_left a a).mpr (cliffordLE_refl a)
  rw [hinv.theta_idempotent_eq hθ he haa]
  exact ha (a * star a) haa hle

/-- Right-idempotent cancellation for `cliffordKernel θ` on a Clifford semigroup `S`: if `θ` is an
idempotent-invariant pentagon solution, $e \in E(S)$, and $a e \in \mathrm{cliffordKernel}\,\theta$,
then $a \in \mathrm{cliffordKernel}\,\theta$. -/
theorem IsIdempotentInvariant.mem_cliffordKernel_of_mul_idempotent
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {a e : S} (he : e ∈ InverseSemigroup.idempotents S)
    (hae : a * e ∈ cliffordKernel θ) : a ∈ cliffordKernel θ := by
  rw [hinv.mem_cliffordKernel_iff hθ] at hae ⊢
  intro f hf
  rw [hinv.theta_idempotent_mul hθ he f a, hC e he a]
  exact hae f hf

/-- On a Clifford semigroup `S`, `(cliffordKernel θ, ⊤)` is a congruence pair for every
idempotent-invariant semigroup pentagon solution `θ`. -/
theorem IsIdempotentInvariant.isCongruencePair_cliffordKernel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    PaperLib.InverseSemigroup.IsCongruencePair (cliffordKernel θ)
      (⊤ : Con (Semigroup.IdempotentPoset S)) :=
  PaperLib.InverseSemigroup.isCongruencePair_top_iff.mpr
    ⟨isNormalSubsemigroup_cliffordKernel hC hθ,
      fun {_ _} he hae ↦ hinv.mem_cliffordKernel_of_mul_idempotent hC hθ he hae⟩

/-- Bundled congruence pair `(cliffordKernelNormal, ⊤)` associated to an idempotent-invariant
semigroup pentagon solution `θ` on a Clifford semigroup `S`. -/
@[nolint defsWithUnderscore]
def IsIdempotentInvariant.cliffordCongruencePair
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) : PaperLib.InverseSemigroup.CongruencePair S :=
  PaperLib.InverseSemigroup.CongruencePair.ofTopTrace (cliffordKernelNormal hC hθ)
    (fun {_ _} he hae ↦ (mem_cliffordKernelNormal_iff hC hθ).mpr
      (hinv.mem_cliffordKernel_of_mul_idempotent hC hθ he
        ((mem_cliffordKernelNormal_iff hC hθ).mp hae)))

lemma IsIdempotentInvariant.cliffordCongruencePair_def
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    hinv.cliffordCongruencePair hC hθ =
      PaperLib.InverseSemigroup.CongruencePair.ofTopTrace (cliffordKernelNormal hC hθ)
        (fun {_ _} he hae ↦ (mem_cliffordKernelNormal_iff hC hθ).mpr
          (hinv.mem_cliffordKernel_of_mul_idempotent hC hθ he
            ((mem_cliffordKernelNormal_iff hC hθ).mp hae))) := by
  rfl

@[simp, grind =]
lemma IsIdempotentInvariant.cliffordCongruencePair_ker
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    (hinv.cliffordCongruencePair hC hθ).ker = cliffordKernelNormal hC hθ := by
  rfl

@[simp, grind =]
lemma IsIdempotentInvariant.cliffordCongruencePair_trace
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    (hinv.cliffordCongruencePair hC hθ).trace = ⊤ := by
  rfl

end Lemma14

/-! ### 6. Complete Description of Idempotent-Invariant Solutions -/

section Theorem15

variable {S : Type*} [InverseSemigroup S] {θ : S → S → S}

/-- For every idempotent-invariant semigroup pentagon solution `θ` on an inverse semigroup `S` and
every $e \in E(S)$, the map $\theta_e$ satisfies
$\theta_e(a b) = \theta_e(a) (\theta_e(a))^* \theta_e(a b)$ for all $a, b \in S$. -/
theorem IsIdempotentInvariant.theta_idempotent_cond (hθ : IsPentagonTheta θ)
    {e : S} (a b : S) :
    θ e (a * b) = θ e a * star (θ e a) * θ e (a * b) := by
  calc
    θ e (a * b) = θ e a * θ (e * a) b := (hθ.mul_theta_mul e a b).symm
    _ = (θ e a * star (θ e a) * θ e a) * θ (e * a) b := by
          rw [InverseSemigroup.mul_star_mul_self (θ e a)]
    _ = θ e a * star (θ e a) * (θ e a * θ (e * a) b) := by simp only [mul_assoc]
    _ = θ e a * star (θ e a) * θ e (a * b) := by rw [hθ.mul_theta_mul e a b]

/-- Reconstruction identity for idempotent-invariant solutions: for every $e \in E(S)$ and
$a, b \in S$, $\theta_a(b) = (\theta_e(a))^* \theta_e(a b)$. -/
theorem IsIdempotentInvariant.theta_eq_star_theta_mul (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    (a b : S) : θ a b = star (θ e a) * θ e (a * b) := by
  have hsaa : star a * a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents a
  have haa : a * star a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents a
  calc
    θ a b = θ a ((star a * a) * b) := hinv.theta_idempotent_mul hθ hsaa a b
    _ = θ a (star a * (a * b)) := by rw [mul_assoc]
    _ = θ a (star a) * θ (a * star a) (a * b) := (hθ.mul_theta_mul a (star a) (a * b)).symm
    _ = star (θ (a * star a) a) * θ (a * star a) (a * b) := by rw [theta_star_self hθ a]
    _ = star (θ e a) * θ e (a * b) := by rw [hinv.theta_idempotent_eq hθ haa he]

/-- Every idempotent-invariant semigroup pentagon solution `θ` equals `ofRepresentativeMap (θ e)`
for any idempotent $e \in E(S)$. -/
theorem IsIdempotentInvariant.eq_ofRepresentativeMap_theta (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    θ = ofRepresentativeMap (θ e) :=
  funext fun a ↦ funext fun b ↦ hinv.theta_eq_star_theta_mul hθ he a b

/-- On a nonempty Clifford semigroup `S`, the congruence induced by
`hinv.cliffordCongruencePair hC hθ` is a group congruence. -/
theorem IsIdempotentInvariant.isGroupCongruence_conOfPair_of_nonempty [Nonempty S]
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    (PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ)).IsGroupCongruence :=
  (PaperLib.InverseSemigroup.isGroupCongruence_conOfPair_iff _).mpr
    (hinv.cliffordCongruencePair_trace hC hθ)

/-- Given any element $x \in S$ (in particular any $e \in E(S)$), the congruence induced by
`hinv.cliffordCongruencePair hC hθ` is a group congruence. -/
theorem IsIdempotentInvariant.isGroupCongruence_conOfPair
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) (x : S) :
    (PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ)).IsGroupCongruence :=
  have : Nonempty S := ⟨x⟩
  hinv.isGroupCongruence_conOfPair_of_nonempty hC hθ

/-- For every idempotent $e \in E(S)$ and element $a \in S$ of a Clifford semigroup `S`,
$\theta_e(a)$ lies in the `conOfPair (hinv.cliffordCongruencePair hC hθ)`-congruence class of $a$.
-/
theorem IsIdempotentInvariant.rel_theta_idempotent_self
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    (a : S) :
    PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ) (θ e a) a := by
  have haa : a * star a ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents a
  have hk_left : star a * θ e a ∈ cliffordKernel θ := by
    rw [hinv.mem_cliffordKernel_iff hθ]
    intro f hf
    rw [hinv.theta_idempotent_eq hθ hf he]
    have hcomp : θ e (star a * θ e a) = θ e (θ a (star a * θ e a)) :=
      (congr_fun (hinv.theta_idempotent_comp hθ a he) (star a * θ e a)).symm
    have hinner : θ a (star a * θ e a) = star (θ e a) * θ e a := by
      calc
        θ a (star a * θ e a) = θ a (star a) * θ (a * star a) (θ e a) :=
          (hθ.mul_theta_mul a (star a) (θ e a)).symm
        _ = star (θ (a * star a) a) * θ (a * star a) (θ e a) := by rw [theta_star_self hθ a]
        _ = star (θ e a) * θ e (θ e a) := by rw [hinv.theta_idempotent_eq hθ haa he]
        _ = star (θ e a) * θ e a :=
          congrArg (star (θ e a) * ·) (congr_fun (hinv.theta_idempotent_comp hθ e he) a)
    rw [hcomp, hinner]
    exact hinv.theta_apply_idempotent_mem hθ e (InverseSemigroup.star_mul_self_mem_idempotents _)
  have hk_conj : (θ e a * star a) * (a * star a) ∈ cliffordKernel θ := by
    have hc := (isNormalSubsemigroup_cliffordKernel hC hθ).conj_star_mem a hk_left
    have heq : a * (star a * θ e a) * star a = (θ e a * star a) * (a * star a) := by
      calc
        a * (star a * θ e a) * star a = (a * star a) * (θ e a * star a) := by simp only [mul_assoc]
        _ = (θ e a * star a) * (a * star a) := hC (a * star a) haa (θ e a * star a)
    rwa [heq] at hc
  refine (PaperLib.InverseSemigroup.conOfPair_rel _).mpr ?_
  rw [hinv.cliffordCongruencePair_trace hC hθ, hinv.cliffordCongruencePair_ker hC hθ,
    mem_cliffordKernelNormal_iff]
  exact ⟨trivial, hinv.mem_cliffordKernel_of_mul_idempotent hC hθ haa hk_conj⟩

/-- Elements of a Clifford semigroup `S` related by `conOfPair (hinv.cliffordCongruencePair hC hθ)`
have the same image under $\theta_e$ for every $e \in E(S)$. -/
theorem IsIdempotentInvariant.theta_idempotent_eq_of_rel
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S)
    {a b : S}
    (hab : PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ) a b) :
    θ e a = θ e b := by
  have hab_ker : a * star b ∈ cliffordKernel θ := by
    have hmem := ((PaperLib.InverseSemigroup.conOfPair_rel _).mp hab).2
    rwa [hinv.cliffordCongruencePair_ker hC hθ, mem_cliffordKernelNormal_iff] at hmem
  have hu : θ e (a * star b) ∈ InverseSemigroup.idempotents S :=
    (hinv.mem_cliffordKernel_iff hθ).mp hab_ker e he
  have hbb : b * star b ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_star_self_mem_idempotents b
  have hsbb : star b * b ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.star_mul_self_mem_idempotents b
  have hebb : e * (b * star b) ∈ InverseSemigroup.idempotents S :=
    InverseSemigroup.mul_mem_idempotents he hbb
  have hθe_bb : θ e (b * star b) = θ e (a * star b) := by
    calc
      θ e (b * star b) = θ e (θ e (a * star b)) := hinv e hbb hu
      _ = θ e (a * star b) := congr_fun (hinv.theta_idempotent_comp hθ e he) (a * star b)
  have hθeab_b : θ (e * (a * star b)) b = θ e b := by
    calc
      θ (e * (a * star b)) b = θ ((a * star b) * e) b := by rw [hC e he (a * star b)]
      _ = θ (a * star b) b := by rw [hinv.theta_mul_idempotent hθ (a * star b) he]
      _ = θ (θ e (a * star b)) (θ (e * (a * star b)) b) :=
            (hθ.theta_theta_eq e (a * star b) b).symm
      _ = θ e (θ (e * (a * star b)) b) := by rw [hinv.theta_idempotent_eq hθ hu he]
      _ = θ e b := congr_fun (hinv.theta_idempotent_comp hθ (e * (a * star b)) he) b
  symm
  calc
    θ e b = θ e ((b * star b) * b) := by rw [InverseSemigroup.mul_star_mul_self b]
    _ = θ e (b * star b) * θ (e * (b * star b)) b := (hθ.mul_theta_mul e (b * star b) b).symm
    _ = θ e (a * star b) * θ e b := by
          rw [hθe_bb, hinv.theta_idempotent_eq hθ hebb he]
    _ = θ e (a * star b) * θ (e * (a * star b)) b := by rw [hθeab_b]
    _ = θ e ((a * star b) * b) := hθ.mul_theta_mul e (a * star b) b
    _ = θ e (a * (star b * b)) := by rw [mul_assoc]
    _ = θ e ((star b * b) * a) := by rw [← hC (star b * b) hsbb a]
    _ = θ e a := (hinv.theta_idempotent_mul hθ hsbb e a).symm

/-- For every idempotent $e \in E(S)$ of a Clifford semigroup `S`, the image `Set.range (θ e)` is a
system of representatives for `conOfPair (hinv.cliffordCongruencePair hC hθ)`. -/
theorem IsIdempotentInvariant.isSystemOfRepresentatives_range_theta
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    IsCongruenceTransversal
      (PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ))
      (Set.range (θ e)) := by
  let ρ := PaperLib.InverseSemigroup.conOfPair (hinv.cliffordCongruencePair hC hθ)
  rw [isCongruenceTransversal_iff_forall_existsUnique_rel]
  intro a
  refine ⟨θ e a, ⟨⟨a, rfl⟩, hinv.rel_theta_idempotent_self hC hθ he a⟩, ?_⟩
  rintro _ ⟨⟨b, rfl⟩, hrel_ba⟩
  have hba : ρ b a :=
    ρ.trans (ρ.symm (hinv.rel_theta_idempotent_self hC hθ he b)) hrel_ba
  exact hinv.theta_idempotent_eq_of_rel hC hθ he hba

/-- Complete structural description of idempotent-invariant solutions on a Clifford semigroup `S`:
for every $e \in E(S)$, $\theta_e$ satisfies
$\theta_e(a b) = \theta_e(a) (\theta_e(a))^* \theta_e(a b)$,
$\theta_a(b) = (\theta_e(a))^* \theta_e(a b)$, and there exists a congruence pair $P$ with kernel
`cliffordKernel θ` and universal trace `⊤` such that `conOfPair P` is a group congruence,
`Set.range (θ e)` is a system of representatives of `S / conOfPair P`, and $(\theta_e(a), a) \in
\mathrm{conOfPair}\,P$ for all $a \in S$. -/
theorem IsIdempotentInvariant.description_theorem
    (hC : Semigroup.IsCliffordSemigroup S) (hθ : IsPentagonTheta θ)
    (hinv : IsIdempotentInvariant θ) :
    (∀ e ∈ InverseSemigroup.idempotents S, ∀ a b : S,
      θ e (a * b) = θ e a * star (θ e a) * θ e (a * b)) ∧
    (∀ e ∈ InverseSemigroup.idempotents S, ∀ a b : S,
      θ a b = star (θ e a) * θ e (a * b)) ∧
    ∃ P : PaperLib.InverseSemigroup.CongruencePair S,
      (P.ker : Set S) = cliffordKernel θ ∧ P.trace = ⊤ ∧
      ∀ e ∈ InverseSemigroup.idempotents S,
        (PaperLib.InverseSemigroup.conOfPair P).IsGroupCongruence ∧
        IsCongruenceTransversal (PaperLib.InverseSemigroup.conOfPair P) (Set.range (θ e)) ∧
        ∀ a : S, PaperLib.InverseSemigroup.conOfPair P (θ e a) a :=
  ⟨fun _ _ a b ↦ IsIdempotentInvariant.theta_idempotent_cond hθ a b,
    fun _ he a b ↦ hinv.theta_eq_star_theta_mul hθ he a b,
    hinv.cliffordCongruencePair hC hθ,
    by rw [hinv.cliffordCongruencePair_ker hC hθ, coe_cliffordKernelNormal],
    hinv.cliffordCongruencePair_trace hC hθ,
    fun e he ↦ ⟨hinv.isGroupCongruence_conOfPair hC hθ e,
      hinv.isSystemOfRepresentatives_range_theta hC hθ he,
      hinv.rel_theta_idempotent_self hC hθ he⟩⟩

end Theorem15

/-! ### 7. Isomorphism Criterion for Idempotent-Invariant Solutions -/

section Proposition16

variable {S : Type*} [InverseSemigroup S]

/-- A semigroup automorphism $\psi : S \simeq_* S$ is an isomorphism between two
idempotent-invariant pentagon solutions $\theta$ and $\eta$ on `S` if and only if
$\psi(\theta_e(a)) = \eta_e(\psi(a))$ for all $e \in E(S)$ and $a \in S$. -/
theorem IsIdempotentInvariant.isSemigroupPentagonIso_iff {θ η : S → S → S}
    (hθ : IsPentagonTheta θ) (hθ_inv : IsIdempotentInvariant θ)
    (hη : IsPentagonTheta η) (hη_inv : IsIdempotentInvariant η)
    (ψ : S ≃* S) :
    IsPentagonThetaIso θ η ψ ↔
      ∀ e ∈ InverseSemigroup.idempotents S, ∀ a : S, ψ (θ e a) = η e (ψ a) := by
  rw [YangBaxter.isPentagonThetaIso_iff]
  constructor
  · intro hψ e he a
    have hψe : ψ e ∈ InverseSemigroup.idempotents S := by
      rw [InverseSemigroup.mem_idempotents_iff, ← map_mul,
        InverseSemigroup.mem_idempotents_iff.mp he]
    rw [hψ e a, hη_inv.theta_idempotent_eq hη hψe he]
  · intro h a b
    have he : a * star a ∈ InverseSemigroup.idempotents S :=
      InverseSemigroup.mul_star_self_mem_idempotents a
    calc
      ψ (θ a b) = ψ (star (θ (a * star a) a) * θ (a * star a) (a * b)) := by
        rw [hθ_inv.theta_eq_star_theta_mul hθ he a b]
      _ = ψ (star (θ (a * star a) a)) * ψ (θ (a * star a) (a * b)) := map_mul ψ _ _
      _ = star (ψ (θ (a * star a) a)) * ψ (θ (a * star a) (a * b)) :=
        congrArg (· * ψ (θ (a * star a) (a * b)))
          (InverseSemigroup.map_star ψ.toMulHom (θ (a * star a) a))
      _ = star (η (a * star a) (ψ a)) * η (a * star a) (ψ (a * b)) := by
        rw [h _ he a, h _ he (a * b)]
      _ = star (η (a * star a) (ψ a)) * η (a * star a) (ψ a * ψ b) := by
        rw [map_mul ψ a b]
      _ = η (ψ a) (ψ b) := (hη_inv.theta_eq_star_theta_mul hη he (ψ a) (ψ b)).symm

/-- Two idempotent-invariant semigroup pentagon solutions $\theta$ and $\eta$ on an inverse
semigroup `S` are isomorphic if and only if there exists an automorphism $\psi : S \simeq_* S$
satisfying $\psi(\theta_e(a)) = \eta_e(\psi(a))$ for all $e \in E(S)$ and $a \in S$. -/
theorem IsIdempotentInvariant.areSemigroupPentagonIsomorphic_iff {θ η : S → S → S}
    (hθ : IsPentagonTheta θ) (hθ_inv : IsIdempotentInvariant θ)
    (hη : IsPentagonTheta η) (hη_inv : IsIdempotentInvariant η) :
    AreSemigroupPentagonIsomorphic θ η ↔
      ∃ ψ : S ≃* S, ∀ e ∈ InverseSemigroup.idempotents S, ∀ a : S, ψ (θ e a) = η e (ψ a) :=
  (PaperLib.PentagonEquation.areSemigroupPentagonIsomorphic_iff θ η).trans
    (exists_congr fun ψ ↦ hθ_inv.isSemigroupPentagonIso_iff hθ hη hη_inv ψ)

/-- Any isomorphism $\psi : S \simeq_* S$ between idempotent-invariant pentagon solutions $\theta$
and $\eta$ maps the representative set `Set.range (θ e)` onto `η e '' (ψ '' Set.univ)` (which
equals `Set.range (η e)`). -/
theorem IsIdempotentInvariant.image_range_theta_eq_of_isSemigroupPentagonIso
    {θ η : S → S → S} (hθ : IsPentagonTheta θ) (hθ_inv : IsIdempotentInvariant θ)
    (hη : IsPentagonTheta η) (hη_inv : IsIdempotentInvariant η)
    {ψ : S ≃* S} (hψ : IsPentagonThetaIso θ η ψ)
    {e : S} (he : e ∈ InverseSemigroup.idempotents S) :
    ψ '' Set.range (θ e) = η e '' (ψ '' Set.univ) ∧
      ψ '' Set.range (θ e) = Set.range (η e) := by
  have heq := (hθ_inv.isSemigroupPentagonIso_iff hθ hη hη_inv ψ).mp hψ e he
  have himg : ψ '' Set.range (θ e) = Set.range (η e) := by
    ext y
    constructor
    · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
      exact ⟨ψ a, (heq a).symm⟩
    · rintro ⟨b, rfl⟩
      exact ⟨θ e (ψ.symm b), ⟨ψ.symm b, rfl⟩,
        (heq (ψ.symm b)).trans (congrArg (η e) (ψ.apply_symm_apply b))⟩
  have huniv : ψ '' (Set.univ : Set S) = Set.univ :=
    Set.eq_univ_of_forall fun y ↦ ⟨ψ.symm y, trivial, ψ.apply_symm_apply y⟩
  refine ⟨?_, himg⟩
  rw [huniv, Set.image_univ]
  exact himg

private def c4x2Subgroup1 : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) where
  carrier := {x | (Multiplicative.toAdd x).2 = 0 ∧
    ((Multiplicative.toAdd x).1 = 0 ∨ (Multiplicative.toAdd x).1 = 2)}
  one_mem' := ⟨rfl, Or.inl rfl⟩
  mul_mem' {a b} := by revert a b; decide
  inv_mem' {a} := by revert a; decide

private def c4x2Subgroup2 : Subgroup (Multiplicative (ZMod 4 × ZMod 2)) where
  carrier := {x | (Multiplicative.toAdd x).1 = 0}
  one_mem' := rfl
  mul_mem' {a b} := by revert a b; decide
  inv_mem' {a} := by revert a; decide

private def c4x2Rep1 (x : Multiplicative (ZMod 4 × ZMod 2)) :
    Multiplicative (ZMod 4 × ZMod 2) :=
  let p := Multiplicative.toAdd x
  if p.2 = 0 then
    Multiplicative.ofAdd (((p.1.val % 2 : ℕ) : ZMod 4), (0 : ZMod 2))
  else
    Multiplicative.ofAdd ((2 + ((p.1.val % 2 : ℕ) : ZMod 4)), (1 : ZMod 2))

private def c4x2Rep2 (x : Multiplicative (ZMod 4 × ZMod 2)) :
    Multiplicative (ZMod 4 × ZMod 2) :=
  let p := Multiplicative.toAdd x
  Multiplicative.ofAdd (p.1, if p.1.val < 2 then (0 : ZMod 2) else (1 : ZMod 2))

private lemma isGroupTransversal_c4x2Rep1 : IsGroupTransversal c4x2Subgroup1 c4x2Rep1 := by
  rw [isGroupTransversal_iff]
  refine ⟨fun x ↦ ?_, fun {x y} ↦ ?_⟩
  · change (Multiplicative.toAdd ((c4x2Rep1 x)⁻¹ * x)).2 = 0 ∧
      ((Multiplicative.toAdd ((c4x2Rep1 x)⁻¹ * x)).1 = 0 ∨
        (Multiplicative.toAdd ((c4x2Rep1 x)⁻¹ * x)).1 = 2)
    revert x; decide
  · change ((Multiplicative.toAdd (x⁻¹ * y)).2 = 0 ∧
      ((Multiplicative.toAdd (x⁻¹ * y)).1 = 0 ∨
        (Multiplicative.toAdd (x⁻¹ * y)).1 = 2)) → c4x2Rep1 x = c4x2Rep1 y
    revert x y; decide

private lemma isGroupTransversal_c4x2Rep2 : IsGroupTransversal c4x2Subgroup2 c4x2Rep2 := by
  rw [isGroupTransversal_iff]
  refine ⟨fun x ↦ ?_, fun {x y} ↦ ?_⟩
  · change (Multiplicative.toAdd ((c4x2Rep2 x)⁻¹ * x)).1 = 0
    revert x; decide
  · change (Multiplicative.toAdd (x⁻¹ * y)).1 = 0 → c4x2Rep2 x = c4x2Rep2 y
    revert x y; decide

/-- Witness on the 8-element Clifford group `Semigroup.GroupAsInverseSemigroup (Multiplicative
(ZMod 4 × ZMod 2))` showing that the set-image condition
`∃ ψ : S ≃* S, ∀ e ∈ idempotents S, ψ '' Set.range (θ e) = η e '' (ψ '' Set.univ)` does not suffice
for `AreSemigroupPentagonIsomorphic θ η`: there exist two idempotent-invariant pentagon solutions
`θ` and `η` sharing the exact same transversal set `Set.range (θ 1) = Set.range (η 1)` (witnessed
by `ψ = MulEquiv.refl S`) while admitting no semigroup pentagon isomorphism. -/
theorem not_areSemigroupPentagonIsomorphic_of_image_range_eq :
    let S := Semigroup.GroupAsInverseSemigroup (Multiplicative (ZMod 4 × ZMod 2))
    Semigroup.IsCliffordSemigroup S ∧
      ∃ θ η : S → S → S,
        IsPentagonTheta θ ∧ IsIdempotentInvariant θ ∧
        IsPentagonTheta η ∧ IsIdempotentInvariant η ∧
        (∃ ψ : S ≃* S, ∀ e ∈ InverseSemigroup.idempotents S,
          ψ '' Set.range (θ e) = η e '' (ψ '' Set.univ)) ∧
        ¬ AreSemigroupPentagonIsomorphic θ η := by
  let G := Multiplicative (ZMod 4 × ZMod 2)
  let S := Semigroup.GroupAsInverseSemigroup G
  let μ₁ : S → S := fun x ↦ ⟨c4x2Rep1 x.val⟩
  let μ₂ : S → S := fun x ↦ ⟨c4x2Rep2 x.val⟩
  let θ : S → S → S := ofRepresentativeMap μ₁
  let η : S → S → S := ofRepresentativeMap μ₂
  let hG_equiv : S ≃* G :=
    { toFun := Semigroup.GroupAsInverseSemigroup.val
      invFun := Semigroup.GroupAsInverseSemigroup.mk
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_mul' := fun _ _ ↦ rfl }
  have hθ_iso : IsPentagonThetaIso θ (groupTheta c4x2Rep1) hG_equiv := fun x y ↦ by
    simp only [θ, ofRepresentativeMap_apply, groupTheta_apply]
    rfl
  have hη_iso : IsPentagonThetaIso η (groupTheta c4x2Rep2) hG_equiv := fun x y ↦ by
    simp only [η, ofRepresentativeMap_apply, groupTheta_apply]
    rfl
  have hθ : IsPentagonTheta θ :=
    hθ_iso.isPentagonTheta_iff.mpr
      (isPentagonTheta_groupTheta_of_isGroupTransversal isGroupTransversal_c4x2Rep1)
  have hη : IsPentagonTheta η :=
    hη_iso.isPentagonTheta_iff.mpr
      (isPentagonTheta_groupTheta_of_isGroupTransversal isGroupTransversal_c4x2Rep2)
  have hidem_eq : ∀ {e : S}, e ∈ InverseSemigroup.idempotents S → e = 1 :=
    fun he ↦ mul_left_cancel (he.trans (mul_one _).symm)
  have hθ_inv : IsIdempotentInvariant θ := fun a e f he hf ↦ by
    rw [hidem_eq he, hidem_eq hf]
  have hη_inv : IsIdempotentInvariant η := fun a e f he hf ↦ by
    rw [hidem_eq he, hidem_eq hf]
  have hμ₁_one : μ₁ 1 = 1 := Semigroup.GroupAsInverseSemigroup.ext (by decide)
  have hμ₂_one : μ₂ 1 = 1 := Semigroup.GroupAsInverseSemigroup.ext (by decide)
  have hθ1_eq : θ 1 = μ₁ := by
    funext x
    change (μ₁ 1)⁻¹ * μ₁ (1 * x) = μ₁ x
    rw [hμ₁_one, inv_one, one_mul, one_mul]
  have hη1_eq : η 1 = μ₂ := by
    funext x
    change (μ₂ 1)⁻¹ * μ₂ (1 * x) = μ₂ x
    rw [hμ₂_one, inv_one, one_mul, one_mul]
  refine ⟨Semigroup.GroupAsInverseSemigroup.isCliffordSemigroup G,
    ⟨θ, η, hθ, hθ_inv, hη, hη_inv, ?_, ?_⟩⟩
  · refine ⟨MulEquiv.refl S, fun e he ↦ ?_⟩
    rw [hidem_eq he, hθ1_eq, hη1_eq, MulEquiv.coe_refl, Set.image_id, Set.image_id,
      Set.image_univ]
    have hrange : ∀ y : G, (∃ x : G, c4x2Rep1 x = y) ↔ (∃ x : G, c4x2Rep2 x = y) := by
      decide
    ext ⟨y⟩
    simp only [Set.mem_range, μ₁, μ₂, Semigroup.GroupAsInverseSemigroup.ext_iff]
    exact ⟨fun ⟨⟨x⟩, hx⟩ ↦ let ⟨x', hx'⟩ := (hrange y).mp ⟨x, hx⟩; ⟨⟨x'⟩, hx'⟩,
      fun ⟨⟨x⟩, hx⟩ ↦ let ⟨x', hx'⟩ := (hrange y).mpr ⟨x, hx⟩; ⟨⟨x'⟩, hx'⟩⟩
  · intro h
    rcases (PaperLib.PentagonEquation.areSemigroupPentagonIsomorphic_iff θ η).mp h with ⟨ψ, hψ⟩
    have h1_idem : (1 : S) ∈ InverseSemigroup.idempotents S :=
      InverseSemigroup.mem_idempotents_iff.mpr (mul_one (1 : S))
    have heq := (hθ_inv.isSemigroupPentagonIso_iff hθ hη hη_inv ψ).mp hψ 1 h1_idem
    rw [hθ1_eq, hη1_eq] at heq
    have hψ_one : ψ 1 = 1 := by
      apply mul_left_cancel (a := ψ 1)
      rw [← map_mul, mul_one, mul_one]
    let u : S := ⟨Multiplicative.ofAdd ((1 : ZMod 4), (0 : ZMod 2))⟩
    have huu_ne : u * u ≠ 1 := by
      intro h
      have hv : u.val * u.val = 1 := congrArg Semigroup.GroupAsInverseSemigroup.val h
      exact absurd hv (by decide)
    have hμ₁_uu : μ₁ (u * u) = 1 := Semigroup.GroupAsInverseSemigroup.ext (by decide)
    have hη_sq : μ₂ (ψ u * ψ u) = 1 := by
      rw [← map_mul ψ u u, ← heq (u * u), hμ₁_uu, hψ_one]
    have hsq_not_one : ∀ w : G, w * w ≠ 1 → c4x2Rep2 (w * w) ≠ 1 := by decide
    have hψu_sq : (ψ u).val * (ψ u).val = 1 := by
      by_contra hne
      exact hsq_not_one (ψ u).val hne (congrArg Semigroup.GroupAsInverseSemigroup.val hη_sq)
    have hψ_uu_eq : ψ (u * u) = ψ 1 := by
      rw [map_mul ψ u u, hψ_one]
      exact Semigroup.GroupAsInverseSemigroup.ext hψu_sq
    exact huu_ne (ψ.injective hψ_uu_eq)

end Proposition16

end Papers.arxiv_2301_09944
