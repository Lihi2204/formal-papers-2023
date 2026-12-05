module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Caleb Ji, "A note on regular polyhedra over
   finite fields", arXiv:2304.03345v1 (2023-04-06), https://arxiv.org/abs/2304.03345v1. Original
   paper copyright (c) 2023 Caleb Ji, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   author is implied. See README.md.
-/

public import PaperLib.GroupTheory.TriangleGroup.Coxeter
public import PaperLib.GroupTheory.TriangleGroup.EuclideanStructure
public import PaperLib.GroupTheory.TriangleGroup.Symmetry
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.GroupTheory.TriangleGroup.Dihedral
public import TauCeti.GroupTheory.TriangleGroup.Polyhedral
public import TauCeti.GroupTheory.TriangleGroup.Regular

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Group
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import TauCeti.GroupTheory.Perm.Basic
import TauCeti.GroupTheory.TriangleGroup.Cyclic

/-!
# Cartographic Groups, Polyhedral Trichotomy, and Riemann–Hurwitz Classifications

Following Sections 1.2–1.3 and Sections 3.1–3.2 of Caleb Ji, *A note on regular polyhedra over
finite fields* (`arXiv:2304.03345v1`), this module formalizes under standard Lean axioms
Grothendieck's cartographic group $\underline{C}_2$, the oriented cartographic group
$\underline{C}_2^+$ and its normal index-$2$ embedding into $\underline{C}_2$, the Belyi folding
polynomial $f(z) = 4z(1 - z)$, the regular polyhedron quotients $G_{p, q}$ together with their
spherical, Euclidean, and hyperbolic angle trichotomy, the Riemann–Hurwitz formula for regular
2-maps, the complete combinatorial classifications of finite regular 2-maps of genus $0$ and
genus $1$, and the $k \times k$ square-grid torus regular maps of degree $4k^2$ and genus $1$.

## Main declarations

* `Papers.arxiv_2304_03345.CartographicGroup`, `Papers.arxiv_2304_03345.sigmaV`,
  `Papers.arxiv_2304_03345.sigmaE`, `Papers.arxiv_2304_03345.sigmaF`,
  `Papers.arxiv_2304_03345.cartographicLift`,
  `Papers.arxiv_2304_03345.cartographicGroupEquivCoxeter`: Grothendieck's cartographic group
  $\underline{C}_2 = \langle \sigma_v, \sigma_e, \sigma_f \mid \sigma_v^2 = \sigma_e^2 =
  \sigma_f^2 = (\sigma_v \sigma_f)^2 = 1 \rangle$, universal property, and isomorphism with the
  Coxeter reflection group $W(0, 2, 0)$.
* `Papers.arxiv_2304_03345.OrientedCartographicGroup`, `Papers.arxiv_2304_03345.rhoV`,
  `Papers.arxiv_2304_03345.rhoE`, `Papers.arxiv_2304_03345.rhoF`,
  `Papers.arxiv_2304_03345.orientedCartographicLift`,
  `Papers.arxiv_2304_03345.orientedCartographicEquivTriangle`,
  `Papers.arxiv_2304_03345.orientedCartographicEquivTwoGen`: oriented cartographic group
  $\underline{C}_2^+ = \langle \rho_v, \rho_e, \rho_f \mid \rho_f \rho_e \rho_v = \rho_e^2 = 1
  \rangle$, universal property, isomorphism with $\Delta(0, 2, 0)$, and two-generator presentation
  $\langle \rho_v, \rho_f \mid (\rho_v \rho_f)^2 = 1 \rangle$.
* `Papers.arxiv_2304_03345.orientedToCartographic`,
  `Papers.arxiv_2304_03345.orientedToCartographic_injective`,
  `Papers.arxiv_2304_03345.index_range_orientedToCartographic`: injective homomorphism
  $\underline{C}_2^+ \hookrightarrow \underline{C}_2$ onto a normal subgroup of index $2$.
* `Papers.arxiv_2304_03345.belyiFoldPoly`: the Belyi folding polynomial $4 X (1 - X)$ over any
  commutative ring $R$.
* `Papers.arxiv_2304_03345.RegularPolyhedronQuotient`,
  `Papers.arxiv_2304_03345.regularPolyhedronQuotientEquivTriangle`,
  `Papers.arxiv_2304_03345.regularPolyhedronQuotientSwap`,
  `Papers.arxiv_2304_03345.finite_regularPolyhedronQuotient_iff_angle`,
  `Papers.arxiv_2304_03345.finite_regularPolyhedronQuotient_iff_platonic`,
  `Papers.arxiv_2304_03345.euclidean_regularPolyhedronQuotient_iff`,
  `Papers.arxiv_2304_03345.infinite_regularPolyhedronQuotient_of_euclidean`,
  `Papers.arxiv_2304_03345.infinite_regularPolyhedronQuotient_of_hyperbolic`: regular polyhedron
  quotients $G_{p, q} = \underline{C}_2^+ / \langle\!\langle \rho_v^p, \rho_f^q \rangle\!\rangle$,
  Platonic and dihedral group identifications ($A_4$, $S_4$, $A_5$, $D_n$), and the spherical,
  Euclidean, and hyperbolic trichotomy.
* `Papers.arxiv_2304_03345.regularMapVertexCount`,
  `Papers.arxiv_2304_03345.regularMapEdgeCount`,
  `Papers.arxiv_2304_03345.regularMapFaceCount`,
  `Papers.arxiv_2304_03345.riemann_hurwitz_regular_map`,
  `Papers.arxiv_2304_03345.genus_zero_regular_map_classification`,
  `Papers.arxiv_2304_03345.genus_one_regular_map_classification`: cell counts, Riemann–Hurwitz
  genus identity, and complete genus $0$ and genus $1$ combinatorial classifications for finite
  regular 2-maps.
* `Papers.arxiv_2304_03345.SquareGridGroup`,
  `Papers.arxiv_2304_03345.natCard_squareGridGroup`,
  `Papers.arxiv_2304_03345.squareGridRegularMap`,
  `Papers.arxiv_2304_03345.genus_squareGridRegularMap`: the $k \times k$ square-grid group
  $(\mathbb{Z}/k\mathbb{Z})^2 \rtimes (\mathbb{Z}/4\mathbb{Z})$ of order $4k^2$ and its canonical
  genus-$1$ regular map.

## Source correspondence

* Section 1.2, cartographic group, oriented cartographic group, index-$2$ subgroup, and Belyi
  folding polynomial (lines 226–240): `cartographicRelators`, `CartographicGroup`, `sigmaV`,
  `sigmaE`, `sigmaF`, `cartographicGroupEquivCoxeter`, `orientedCartographicRelators`,
  `OrientedCartographicGroup`, `rhoV`, `rhoE`, `rhoF`, `orientedCartographicEquivTriangle`,
  `orientedCartographicEquivTwoGen`, `orientedToCartographic`, `orientedToCartographic_injective`,
  `index_range_orientedToCartographic`, `belyiFoldPoly`.
* Section 1.3, regular polyhedron quotients $G_{p, q}$, Table 1 Platonic classification, and
  Euclidean/hyperbolic trichotomy (lines 244–267): `RegularPolyhedronQuotient`,
  `regularPolyhedronQuotientEquivTriangle`, `regularPolyhedronQuotientSwap`,
  `finite_regularPolyhedronQuotient_iff_angle`, `finite_regularPolyhedronQuotient_iff_platonic`,
  `regularPolyhedronQuotient33Equiv`, `regularPolyhedronQuotient34Equiv`,
  `regularPolyhedronQuotient43Equiv`, `regularPolyhedronQuotient35Equiv`,
  `regularPolyhedronQuotient53Equiv`, `regularPolyhedronQuotient2nEquiv`,
  `regularPolyhedronQuotientn2Equiv`, `euclidean_regularPolyhedronQuotient_iff`,
  `infinite_regularPolyhedronQuotient_of_euclidean`,
  `infinite_regularPolyhedronQuotient_of_hyperbolic`.
* Section 3, Riemann–Hurwitz formula, Section 3.1 genus-$0$ classification, and Section 3.2
  genus-$1$ classification and square-grid maps (lines 384–393 and 451–456):
  `regularMapVertexCount`, `regularMapEdgeCount`, `regularMapFaceCount`,
  `riemann_hurwitz_regular_map`, `genus_eq_zero_of_sigma1_eq_one`,
  `genus_zero_regular_map_classification`, `genus_one_regular_map_classification`,
  `SquareGridGroup`, `natCard_squareGridGroup`, `squareGridRegularMap`,
  `isRegular_squareGridRegularMap`, `genus_squareGridRegularMap`.

## Formalization Notes

* In Section 1.3, Table 1 (line 259), the icosahedron row prints `(3, 5)` a second time instead of
  its dual pair `(5, 3)`; `finite_regularPolyhedronQuotient_iff_platonic` records the five genuine
  pairs `{(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)}`, and `regularPolyhedronQuotient53Equiv` proves
  $G_{5, 3} \simeq^* A_5$.
-/

public section

namespace Papers.arxiv_2304_03345

/-! ### 1. Grothendieck's Cartographic Group $\underline{C}_2$ -/

section CartographicGroup

/-- Defining relators of Grothendieck's cartographic group
$\underline{C}_2 = \langle \sigma_v, \sigma_e, \sigma_f \mid \sigma_v^2 = \sigma_e^2 =
\sigma_f^2 = (\sigma_v \sigma_f)^2 = 1 \rangle$ in `FreeGroup (Fin 3)`. -/
def cartographicRelators : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, FreeGroup.of 2 ^ 2,
    (FreeGroup.of 0 * FreeGroup.of 2) ^ 2}
/-- Defining formula for `cartographicRelators`. -/
theorem cartographicRelators_def :
    cartographicRelators =
      {FreeGroup.of 0 ^ 2, FreeGroup.of 1 ^ 2, FreeGroup.of 2 ^ 2,
        (FreeGroup.of 0 * FreeGroup.of 2) ^ 2} := (rfl)

/-- Grothendieck's cartographic group $\underline{C}_2$, presented on three involutive flag
reflections $\sigma_v, \sigma_e, \sigma_f$ with $(\sigma_v \sigma_f)^2 = 1$. -/
abbrev CartographicGroup : Type := PresentedGroup cartographicRelators

/-- The vertex-reflection generator $\sigma_v$ of `CartographicGroup`. -/
def sigmaV : CartographicGroup := PresentedGroup.of 0
/-- Defining formula for `sigmaV`. -/
theorem sigmaV_def : sigmaV = PresentedGroup.of 0 := (rfl)
/-- The edge-reflection generator $\sigma_e$ of `CartographicGroup`. -/
def sigmaE : CartographicGroup := PresentedGroup.of 1
/-- Defining formula for `sigmaE`. -/
theorem sigmaE_def : sigmaE = PresentedGroup.of 1 := (rfl)
/-- The face-reflection generator $\sigma_f$ of `CartographicGroup`. -/
def sigmaF : CartographicGroup := PresentedGroup.of 2
/-- Defining formula for `sigmaF`. -/
theorem sigmaF_def : sigmaF = PresentedGroup.of 2 := (rfl)

/-- The vertex reflection $\sigma_v$ is an involution ($\sigma_v^2 = 1$). -/
@[simp, grind =] theorem sigmaV_sq : sigmaV ^ 2 = 1 := by
  rw [sigmaV_def, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [cartographicRelators])
/-- The edge reflection $\sigma_e$ is an involution ($\sigma_e^2 = 1$). -/
@[simp, grind =] theorem sigmaE_sq : sigmaE ^ 2 = 1 := by
  rw [sigmaE_def, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [cartographicRelators])
/-- The face reflection $\sigma_f$ is an involution ($\sigma_f^2 = 1$). -/
@[simp, grind =] theorem sigmaF_sq : sigmaF ^ 2 = 1 := by
  rw [sigmaF_def, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [cartographicRelators])
/-- The product $\sigma_v \sigma_f$ has square $1$ in `CartographicGroup`. -/
@[simp, grind =] theorem sigmaV_mul_sigmaF_sq : (sigmaV * sigmaF) ^ 2 = 1 := by
  rw [sigmaV_def, sigmaF_def, PresentedGroup.of, PresentedGroup.of, ← map_mul, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [cartographicRelators])

/-- Inverse of $\sigma_v$ equals $\sigma_v$. -/
@[simp, grind =] theorem inv_sigmaV : sigmaV⁻¹ = sigmaV :=
  (eq_inv_of_mul_eq_one_left (by simpa [sq] using sigmaV_sq)).symm
/-- Inverse of $\sigma_e$ equals $\sigma_e$. -/
@[simp, grind =] theorem inv_sigmaE : sigmaE⁻¹ = sigmaE :=
  (eq_inv_of_mul_eq_one_left (by simpa [sq] using sigmaE_sq)).symm
/-- Inverse of $\sigma_f$ equals $\sigma_f$. -/
@[simp, grind =] theorem inv_sigmaF : sigmaF⁻¹ = sigmaF :=
  (eq_inv_of_mul_eq_one_left (by simpa [sq] using sigmaF_sq)).symm

/-- Vertex and face reflections commute in `CartographicGroup`:
$\sigma_v \sigma_f = \sigma_f \sigma_v$. -/
theorem sigmaV_mul_sigmaF_comm : sigmaV * sigmaF = sigmaF * sigmaV := by
  have h1 : (sigmaV * sigmaF) * (sigmaV * sigmaF) = 1 := by simpa [sq] using sigmaV_mul_sigmaF_sq
  calc sigmaV * sigmaF = (sigmaV * sigmaF)⁻¹ := eq_inv_of_mul_eq_one_left h1
    _ = sigmaF * sigmaV := by rw [mul_inv_rev, inv_sigmaF, inv_sigmaV]

/-- Universal property of `CartographicGroup`: any triple $(s_v, s_e, s_f)$ in a group $G$
satisfying $s_v^2 = s_e^2 = s_f^2 = (s_v s_f)^2 = 1$ defines a group homomorphism
`CartographicGroup →* G`. -/
def cartographicLift {G : Type*} [Group G] (sv se sf : G)
    (hsv : sv ^ 2 = 1) (hse : se ^ 2 = 1) (hsf : sf ^ 2 = 1) (hvf : (sv * sf) ^ 2 = 1) :
    CartographicGroup →* G :=
  PresentedGroup.toGroup (f := ![sv, se, sf]) <| by
    rintro _ (rfl | rfl | rfl | rfl) <;> simp [hsv, hse, hsf, hvf]
/-- Defining formula for `cartographicLift`. -/
theorem cartographicLift_def {G : Type*} [Group G] (sv se sf : G)
    (hsv : sv ^ 2 = 1) (hse : se ^ 2 = 1) (hsf : sf ^ 2 = 1) (hvf : (sv * sf) ^ 2 = 1) :
    cartographicLift sv se sf hsv hse hsf hvf =
      PresentedGroup.toGroup (f := ![sv, se, sf]) (by
        rintro _ (rfl | rfl | rfl | rfl) <;> simp [hsv, hse, hsf, hvf]) := (rfl)
/-- `cartographicLift` maps `sigmaV` to `sv`. -/
@[simp, grind =] theorem cartographicLift_sigmaV {G : Type*} [Group G] (sv se sf : G)
    (hsv : sv ^ 2 = 1) (hse : se ^ 2 = 1) (hsf : sf ^ 2 = 1) (hvf : (sv * sf) ^ 2 = 1) :
    cartographicLift sv se sf hsv hse hsf hvf sigmaV = sv := PresentedGroup.toGroup.of _
/-- `cartographicLift` maps `sigmaE` to `se`. -/
@[simp, grind =] theorem cartographicLift_sigmaE {G : Type*} [Group G] (sv se sf : G)
    (hsv : sv ^ 2 = 1) (hse : se ^ 2 = 1) (hsf : sf ^ 2 = 1) (hvf : (sv * sf) ^ 2 = 1) :
    cartographicLift sv se sf hsv hse hsf hvf sigmaE = se := PresentedGroup.toGroup.of _
/-- `cartographicLift` maps `sigmaF` to `sf`. -/
@[simp, grind =] theorem cartographicLift_sigmaF {G : Type*} [Group G] (sv se sf : G)
    (hsv : sv ^ 2 = 1) (hse : se ^ 2 = 1) (hsf : sf ^ 2 = 1) (hvf : (sv * sf) ^ 2 = 1) :
    cartographicLift sv se sf hsv hse hsf hvf sigmaF = sf := PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `CartographicGroup` are equal if they agree on `sigmaV`, `sigmaE`,
and `sigmaF`. -/
@[ext]
theorem cartographic_hom_ext {G : Type*} [Group G] {f g : CartographicGroup →* G}
    (hv : f sigmaV = g sigmaV) (he : f sigmaE = g sigmaE) (hf : f sigmaF = g sigmaF) : f = g :=
  PresentedGroup.ext fun i ↦ by fin_cases i <;> assumption

/-- Equivalence between homomorphisms `CartographicGroup →* G` and triples of involutions
$(s_v, s_e, s_f)$ in $G$ satisfying $(s_v s_f)^2 = 1$. -/
def cartographicHomEquiv {G : Type*} [Group G] :
    (CartographicGroup →* G) ≃
      {g : G × G × G //
        g.1 ^ 2 = 1 ∧ g.2.1 ^ 2 = 1 ∧ g.2.2 ^ 2 = 1 ∧ (g.1 * g.2.2) ^ 2 = 1} where
  toFun f := ⟨(f sigmaV, f sigmaE, f sigmaF), by
    simp only [← map_mul, ← map_pow, sigmaV_sq, sigmaE_sq, sigmaF_sq, sigmaV_mul_sigmaF_sq,
      map_one, and_self]⟩
  invFun g := cartographicLift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2
  left_inv f := by ext <;> simp
  right_inv g := by ext <;> simp
/-- Evaluation of `cartographicHomEquiv` at a homomorphism `f`. -/
@[simp, grind =] theorem cartographicHomEquiv_apply {G : Type*} [Group G]
    (f : CartographicGroup →* G) :
    (cartographicHomEquiv f : G × G × G) = (f sigmaV, f sigmaE, f sigmaF) := (rfl)
/-- Inverse evaluation of `cartographicHomEquiv` via `cartographicLift`. -/
@[simp, grind =] theorem cartographicHomEquiv_symm_apply {G : Type*} [Group G]
    (g : {g : G × G × G //
      g.1 ^ 2 = 1 ∧ g.2.1 ^ 2 = 1 ∧ g.2.2 ^ 2 = 1 ∧ (g.1 * g.2.2) ^ 2 = 1}) :
    cartographicHomEquiv.symm g =
      cartographicLift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2 := (rfl)

private theorem isLiftable_cartographicLetter :
    (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
      (by decide) (by decide) (by decide)).IsLiftable ![sigmaV, sigmaE, sigmaF] := by
  intro i j
  rw [TauCeti.TriangleGroup.triangleCoxeterMatrix_def]
  fin_cases i <;> fin_cases j <;>
    first
    | (simp; done)
    | (simpa [sq] using sigmaV_sq)
    | (simpa [sq] using sigmaE_sq)
    | (simpa [sq] using sigmaF_sq)
    | (simpa using sigmaV_mul_sigmaF_sq)
    | (have hfv : (sigmaF * sigmaV) ^ 2 = 1 := by
         rw [← sigmaV_mul_sigmaF_comm, sigmaV_mul_sigmaF_sq]
       simpa using hfv)

/-- Canonical isomorphism identifying `CartographicGroup` with the full reflection triangle Coxeter
group $W(0, 2, 0)$ via $\sigma_v \mapsto s_0$, $\sigma_e \mapsto s_1$, $\sigma_f \mapsto s_2$. -/
def cartographicGroupEquivCoxeter :
    CartographicGroup ≃*
      (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).Group :=
  let M := TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0 (by decide) (by decide) (by decide)
  let cs := M.toCoxeterSystem
  have h02 : (cs.simple 0 * cs.simple 2) ^ 2 = 1 := by
    have hpow := cs.simple_mul_simple_pow 0 2
    have hM : M 0 2 = 2 := by rw [TauCeti.TriangleGroup.triangleCoxeterMatrix_def]
    rwa [hM] at hpow
  let toW := cartographicLift (cs.simple 0) (cs.simple 1) (cs.simple 2)
    (cs.simple_sq 0) (cs.simple_sq 1) (cs.simple_sq 2) h02
  let fromW := cs.lift ⟨![sigmaV, sigmaE, sigmaF], isLiftable_cartographicLetter⟩
  MonoidHom.toMulEquiv toW fromW
    (by
      ext
      · change fromW (cs.simple 0) = sigmaV; simp [fromW]
      · change fromW (cs.simple 1) = sigmaE; simp [fromW]
      · change fromW (cs.simple 2) = sigmaF; simp [fromW])
    (cs.ext_simple fun i ↦ by
      fin_cases i
      · change toW (fromW (cs.simple 0)) = cs.simple 0; simp [toW, fromW]
      · change toW (fromW (cs.simple 1)) = cs.simple 1; simp [toW, fromW]
      · change toW (fromW (cs.simple 2)) = cs.simple 2; simp [toW, fromW])
/-- Defining formula for `cartographicGroupEquivCoxeter` on elements of `CartographicGroup`. -/
theorem cartographicGroupEquivCoxeter_def (g : CartographicGroup) :
    cartographicGroupEquivCoxeter g =
      let M := TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)
      let cs := M.toCoxeterSystem
      have h02 : (cs.simple 0 * cs.simple 2) ^ 2 = 1 := by
        have hpow := cs.simple_mul_simple_pow 0 2
        have hM : M 0 2 = 2 := by rw [TauCeti.TriangleGroup.triangleCoxeterMatrix_def]
        rwa [hM] at hpow
      cartographicLift (cs.simple 0) (cs.simple 1) (cs.simple 2)
        (cs.simple_sq 0) (cs.simple_sq 1) (cs.simple_sq 2) h02 g := (rfl)
/-- `cartographicGroupEquivCoxeter` maps `sigmaV` to `s₀`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_sigmaV :
    cartographicGroupEquivCoxeter sigmaV =
      (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 0 := by
  rw [cartographicGroupEquivCoxeter_def, cartographicLift_sigmaV]; rfl
/-- `cartographicGroupEquivCoxeter` maps `sigmaE` to `s₁`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_sigmaE :
    cartographicGroupEquivCoxeter sigmaE =
      (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 1 := by
  rw [cartographicGroupEquivCoxeter_def, cartographicLift_sigmaE]; rfl
/-- `cartographicGroupEquivCoxeter` maps `sigmaF` to `s₂`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_sigmaF :
    cartographicGroupEquivCoxeter sigmaF =
      (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 2 := by
  rw [cartographicGroupEquivCoxeter_def, cartographicLift_sigmaF]; rfl
/-- `cartographicGroupEquivCoxeter.symm` maps `s₀` to `sigmaV`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_symm_simple_zero :
    cartographicGroupEquivCoxeter.symm
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 0) = sigmaV :=
  cartographicGroupEquivCoxeter.symm_apply_eq.mpr cartographicGroupEquivCoxeter_sigmaV.symm
/-- `cartographicGroupEquivCoxeter.symm` maps `s₁` to `sigmaE`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_symm_simple_one :
    cartographicGroupEquivCoxeter.symm
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 1) = sigmaE :=
  cartographicGroupEquivCoxeter.symm_apply_eq.mpr cartographicGroupEquivCoxeter_sigmaE.symm
/-- `cartographicGroupEquivCoxeter.symm` maps `s₂` to `sigmaF`. -/
@[simp, grind =] theorem cartographicGroupEquivCoxeter_symm_simple_two :
    cartographicGroupEquivCoxeter.symm
      ((TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
        (by decide) (by decide) (by decide)).simple 2) = sigmaF :=
  cartographicGroupEquivCoxeter.symm_apply_eq.mpr cartographicGroupEquivCoxeter_sigmaF.symm

end CartographicGroup

/-! ### 2. Oriented Cartographic Group $\underline{C}_2^+$, Index-$2$ Embedding, and Belyi Fold -/

section OrientedCartographicGroup

/-- Defining relators of the oriented cartographic group
$\underline{C}_2^+ = \langle \rho_v, \rho_e, \rho_f \mid \rho_f \rho_e \rho_v = \rho_e^2 = 1
\rangle$ in `FreeGroup (Fin 3)`. -/
def orientedCartographicRelators : Set (FreeGroup (Fin 3)) :=
  {FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 0, FreeGroup.of 1 ^ 2}
/-- Defining formula for `orientedCartographicRelators`. -/
theorem orientedCartographicRelators_def :
    orientedCartographicRelators =
      {FreeGroup.of 2 * FreeGroup.of 1 * FreeGroup.of 0, FreeGroup.of 1 ^ 2} := (rfl)

/-- The oriented cartographic group $\underline{C}_2^+$, generated by counterclockwise rotations
$\rho_v, \rho_e, \rho_f$ around vertices, edges, and faces with $\rho_f \rho_e \rho_v = 1$ and
$\rho_e^2 = 1$. -/
abbrev OrientedCartographicGroup : Type := PresentedGroup orientedCartographicRelators

/-- Counterclockwise vertex-rotation generator $\rho_v$ of `OrientedCartographicGroup`. -/
def rhoV : OrientedCartographicGroup := PresentedGroup.of 0
/-- Defining formula for `rhoV`. -/
theorem rhoV_def : rhoV = PresentedGroup.of 0 := (rfl)
/-- Counterclockwise edge-rotation generator $\rho_e$ of `OrientedCartographicGroup`. -/
def rhoE : OrientedCartographicGroup := PresentedGroup.of 1
/-- Defining formula for `rhoE`. -/
theorem rhoE_def : rhoE = PresentedGroup.of 1 := (rfl)
/-- Counterclockwise face-rotation generator $\rho_f$ of `OrientedCartographicGroup`. -/
def rhoF : OrientedCartographicGroup := PresentedGroup.of 2
/-- Defining formula for `rhoF`. -/
theorem rhoF_def : rhoF = PresentedGroup.of 2 := (rfl)

/-- Defining product relation $\rho_f \rho_e \rho_v = 1$ in `OrientedCartographicGroup`. -/
@[simp, grind =] theorem rhoF_mul_rhoE_mul_rhoV : rhoF * rhoE * rhoV = 1 := by
  rw [rhoF_def, rhoE_def, rhoV_def, PresentedGroup.of, PresentedGroup.of, PresentedGroup.of,
    ← map_mul, ← map_mul]
  exact PresentedGroup.one_of_mem (by simp [orientedCartographicRelators])
/-- Defining involution relation $\rho_e^2 = 1$ in `OrientedCartographicGroup`. -/
@[simp, grind =] theorem rhoE_sq : rhoE ^ 2 = 1 := by
  rw [rhoE_def, PresentedGroup.of, ← map_pow]
  exact PresentedGroup.one_of_mem (by simp [orientedCartographicRelators])
/-- Inverse of $\rho_e$ equals $\rho_e$. -/
@[simp, grind =] theorem inv_rhoE : rhoE⁻¹ = rhoE :=
  (eq_inv_of_mul_eq_one_left (by simpa [sq] using rhoE_sq)).symm

/-- Elimination formula $\rho_e = (\rho_v \rho_f)^{-1}$ in `OrientedCartographicGroup`. -/
theorem rhoE_eq : rhoE = (rhoV * rhoF)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  calc rhoV * rhoF * rhoE = rhoV * (rhoF * rhoE * rhoV) * rhoV⁻¹ := by group
    _ = 1 := by rw [rhoF_mul_rhoE_mul_rhoV, mul_one, mul_inv_cancel]
/-- The product $\rho_v \rho_f$ has square $1$ in `OrientedCartographicGroup`. -/
@[simp, grind =] theorem rhoV_mul_rhoF_sq : (rhoV * rhoF) ^ 2 = 1 := by
  have h : (rhoV * rhoF)⁻¹ ^ 2 = 1 := by rw [← rhoE_eq, rhoE_sq]
  rwa [inv_pow, inv_eq_one] at h
/-- The product $\rho_f \rho_v$ has square $1$ in `OrientedCartographicGroup`. -/
@[simp, grind =] theorem rhoF_mul_rhoV_sq : (rhoF * rhoV) ^ 2 = 1 := by
  have h : rhoF * rhoV = rhoF * (rhoV * rhoF) * rhoF⁻¹ := by group
  rw [h, conj_pow, rhoV_mul_rhoF_sq, mul_one, mul_inv_cancel]

/-- The two generators $\rho_v$ and $\rho_f$ generate `OrientedCartographicGroup`. -/
@[simp] theorem closure_rhoV_rhoF :
    Subgroup.closure ({rhoV, rhoF} : Set OrientedCartographicGroup) = ⊤ := by
  refine eq_top_iff.mpr fun g _ ↦ PresentedGroup.generated_by _ _ (fun j ↦ ?_) g
  have hv := Subgroup.subset_closure (Set.mem_insert rhoV {rhoF})
  have hf := Subgroup.subset_closure (Set.mem_insert_of_mem rhoV (rfl : rhoF ∈ {rhoF}))
  fin_cases j
  · exact hv
  · change rhoE ∈ _; rw [rhoE_eq]; exact inv_mem (mul_mem hv hf)
  · exact hf

/-- Universal property of `OrientedCartographicGroup`: any triple $(r_v, r_e, r_f)$ in $G$
satisfying $r_f r_e r_v = 1$ and $r_e^2 = 1$ defines a homomorphism
`OrientedCartographicGroup →* G`. -/
def orientedCartographicLift {G : Type*} [Group G] (rv re rf : G)
    (hprod : rf * re * rv = 1) (he : re ^ 2 = 1) : OrientedCartographicGroup →* G :=
  PresentedGroup.toGroup (f := ![rv, re, rf]) <| by rintro _ (rfl | rfl) <;> simp [hprod, he]
/-- Defining formula for `orientedCartographicLift`. -/
theorem orientedCartographicLift_def {G : Type*} [Group G] (rv re rf : G)
    (hprod : rf * re * rv = 1) (he : re ^ 2 = 1) :
    orientedCartographicLift rv re rf hprod he =
      PresentedGroup.toGroup (f := ![rv, re, rf]) (by
        rintro _ (rfl | rfl) <;> simp [hprod, he]) := (rfl)
/-- `orientedCartographicLift` maps `rhoV` to `rv`. -/
@[simp, grind =] theorem orientedCartographicLift_rhoV {G : Type*} [Group G] (rv re rf : G)
    (hprod : rf * re * rv = 1) (he : re ^ 2 = 1) :
    orientedCartographicLift rv re rf hprod he rhoV = rv := PresentedGroup.toGroup.of _
/-- `orientedCartographicLift` maps `rhoE` to `re`. -/
@[simp, grind =] theorem orientedCartographicLift_rhoE {G : Type*} [Group G] (rv re rf : G)
    (hprod : rf * re * rv = 1) (he : re ^ 2 = 1) :
    orientedCartographicLift rv re rf hprod he rhoE = re := PresentedGroup.toGroup.of _
/-- `orientedCartographicLift` maps `rhoF` to `rf`. -/
@[simp, grind =] theorem orientedCartographicLift_rhoF {G : Type*} [Group G] (rv re rf : G)
    (hprod : rf * re * rv = 1) (he : re ^ 2 = 1) :
    orientedCartographicLift rv re rf hprod he rhoF = rf := PresentedGroup.toGroup.of _

/-- Two homomorphisms out of `OrientedCartographicGroup` are equal if they agree on `rhoV` and
`rhoF`. -/
@[ext] theorem orientedCartographic_hom_ext {M : Type*} [Monoid M]
    {f g : OrientedCartographicGroup →* M}
    (hv : f rhoV = g rhoV) (hf : f rhoF = g rhoF) : f = g :=
  MonoidHom.eq_of_eqOn_dense closure_rhoV_rhoF <| by rintro _ (rfl | rfl) <;> assumption

/-- Equivalence between homomorphisms `OrientedCartographicGroup →* G` and triples
$(r_v, r_e, r_f)$ in $G$ satisfying $r_f r_e r_v = 1$ and $r_e^2 = 1$. -/
def orientedCartographicHomEquiv {G : Type*} [Group G] :
    (OrientedCartographicGroup →* G) ≃
      {g : G × G × G // g.2.2 * g.2.1 * g.1 = 1 ∧ g.2.1 ^ 2 = 1} where
  toFun f := ⟨(f rhoV, f rhoE, f rhoF), by
    simp only [← map_mul, ← map_pow, rhoF_mul_rhoE_mul_rhoV, rhoE_sq, map_one, and_self]⟩
  invFun g := orientedCartographicLift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2
  left_inv f := by ext <;> simp
  right_inv g := by
    ext1; have hfe := orientedCartographicLift_rhoE g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2
    ext <;> simp [hfe]
/-- Evaluation of `orientedCartographicHomEquiv` at a homomorphism `f`. -/
@[simp, grind =] theorem orientedCartographicHomEquiv_apply {G : Type*} [Group G]
    (f : OrientedCartographicGroup →* G) :
    (orientedCartographicHomEquiv f : G × G × G) = (f rhoV, f rhoE, f rhoF) := (rfl)
/-- Inverse evaluation of `orientedCartographicHomEquiv` via `orientedCartographicLift`. -/
@[simp, grind =] theorem orientedCartographicHomEquiv_symm_apply {G : Type*} [Group G]
    (g : {g : G × G × G // g.2.2 * g.2.1 * g.1 = 1 ∧ g.2.1 ^ 2 = 1}) :
    orientedCartographicHomEquiv.symm g =
      orientedCartographicLift g.1.1 g.1.2.1 g.1.2.2 g.2.1 g.2.2 := (rfl)

/-- Canonical isomorphism identifying `OrientedCartographicGroup` with the oriented triangle group
$\Delta(0, 2, 0)$ via $\rho_v \mapsto x$, $\rho_e \mapsto y$, $\rho_f \mapsto z$. -/
def orientedCartographicEquivTriangle :
    OrientedCartographicGroup ≃* TauCeti.TriangleGroup 0 2 0 :=
  MonoidHom.toMulEquiv
    (orientedCartographicLift (TauCeti.TriangleGroup.x 0 2 0) (TauCeti.TriangleGroup.y 0 2 0)
      (TauCeti.TriangleGroup.z 0 2 0) (TauCeti.TriangleGroup.z_mul_y_mul_x 0 2 0)
      (TauCeti.TriangleGroup.y_pow 0 2 0))
    (TauCeti.TriangleGroup.lift rhoV rhoE rhoF (pow_zero _) rhoE_sq (pow_zero _)
      rhoF_mul_rhoE_mul_rhoV)
    (by ext <;> simp) (by ext <;> simp)
/-- Defining formula for `orientedCartographicEquivTriangle`. -/
theorem orientedCartographicEquivTriangle_def (g : OrientedCartographicGroup) :
    orientedCartographicEquivTriangle g =
      orientedCartographicLift (TauCeti.TriangleGroup.x 0 2 0) (TauCeti.TriangleGroup.y 0 2 0)
        (TauCeti.TriangleGroup.z 0 2 0) (TauCeti.TriangleGroup.z_mul_y_mul_x 0 2 0)
        (TauCeti.TriangleGroup.y_pow 0 2 0) g := (rfl)
/-- `orientedCartographicEquivTriangle` maps `rhoV` to `x 0 2 0`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_rhoV :
    orientedCartographicEquivTriangle rhoV = TauCeti.TriangleGroup.x 0 2 0 := by
  simp [orientedCartographicEquivTriangle]
/-- `orientedCartographicEquivTriangle` maps `rhoE` to `y 0 2 0`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_rhoE :
    orientedCartographicEquivTriangle rhoE = TauCeti.TriangleGroup.y 0 2 0 := by
  simp [orientedCartographicEquivTriangle]
/-- `orientedCartographicEquivTriangle` maps `rhoF` to `z 0 2 0`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_rhoF :
    orientedCartographicEquivTriangle rhoF = TauCeti.TriangleGroup.z 0 2 0 := by
  simp [orientedCartographicEquivTriangle]
/-- `orientedCartographicEquivTriangle.symm` maps `x 0 2 0` to `rhoV`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_symm_x :
    orientedCartographicEquivTriangle.symm (TauCeti.TriangleGroup.x 0 2 0) = rhoV :=
  orientedCartographicEquivTriangle.symm_apply_eq.mpr orientedCartographicEquivTriangle_rhoV.symm
/-- `orientedCartographicEquivTriangle.symm` maps `y 0 2 0` to `rhoE`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_symm_y :
    orientedCartographicEquivTriangle.symm (TauCeti.TriangleGroup.y 0 2 0) = rhoE :=
  orientedCartographicEquivTriangle.symm_apply_eq.mpr orientedCartographicEquivTriangle_rhoE.symm
/-- `orientedCartographicEquivTriangle.symm` maps `z 0 2 0` to `rhoF`. -/
@[simp, grind =] theorem orientedCartographicEquivTriangle_symm_z :
    orientedCartographicEquivTriangle.symm (TauCeti.TriangleGroup.z 0 2 0) = rhoF :=
  orientedCartographicEquivTriangle.symm_apply_eq.mpr orientedCartographicEquivTriangle_rhoF.symm

/-- Two-generator presentation isomorphism
$\underline{C}_2^+ \simeq^* \langle a, b \mid (a b)^2 = 1 \rangle$ obtained by eliminating
$\rho_e = (\rho_v \rho_f)^{-1}$. -/
def orientedCartographicEquivTwoGen :
    OrientedCartographicGroup ≃*
      PresentedGroup ({(FreeGroup.of 0 * FreeGroup.of 1) ^ 2} : Set (FreeGroup (Fin 2))) :=
  let hrel :
      ((PresentedGroup.of 0 :
        PresentedGroup ({(FreeGroup.of 0 * FreeGroup.of 1) ^ 2} : Set (FreeGroup (Fin 2)))) *
          PresentedGroup.of 1) ^ 2 = 1 := by
    rw [PresentedGroup.of, PresentedGroup.of, ← map_mul, ← map_pow]
    exact PresentedGroup.one_of_mem (Set.mem_singleton _)
  MonoidHom.toMulEquiv
    (orientedCartographicLift (PresentedGroup.of 0)
      (PresentedGroup.of 0 * PresentedGroup.of 1)⁻¹ (PresentedGroup.of 1)
      (by group) (by rw [inv_pow, hrel, inv_one]))
    (PresentedGroup.toGroup (f := ![rhoV, rhoF]) (by rintro _ rfl; simp))
    (by ext <;> simp [PresentedGroup.toGroup.of])
    (PresentedGroup.ext fun j ↦ by fin_cases j <;> simp [PresentedGroup.toGroup.of])
/-- `orientedCartographicEquivTwoGen` maps `rhoV` to the first generator `of 0`. -/
@[simp, grind =] theorem orientedCartographicEquivTwoGen_rhoV :
    orientedCartographicEquivTwoGen rhoV = PresentedGroup.of 0 := by
  simp [orientedCartographicEquivTwoGen]
/-- `orientedCartographicEquivTwoGen` maps `rhoF` to the second generator `of 1`. -/
@[simp, grind =] theorem orientedCartographicEquivTwoGen_rhoF :
    orientedCartographicEquivTwoGen rhoF = PresentedGroup.of 1 := by
  simp [orientedCartographicEquivTwoGen]
/-- `orientedCartographicEquivTwoGen` maps `rhoE` to `(of 0 * of 1)⁻¹`. -/
@[simp, grind =] theorem orientedCartographicEquivTwoGen_rhoE :
    orientedCartographicEquivTwoGen rhoE = (PresentedGroup.of 0 * PresentedGroup.of 1)⁻¹ := by
  simp [orientedCartographicEquivTwoGen]

/-- Embedding homomorphism $\underline{C}_2^+ \to \underline{C}_2$ sending
$\rho_v \mapsto \sigma_f \sigma_e$, $\rho_e \mapsto \sigma_v \sigma_f$, and
$\rho_f \mapsto \sigma_e \sigma_v$. -/
def orientedToCartographic : OrientedCartographicGroup →* CartographicGroup :=
  orientedCartographicLift (sigmaF * sigmaE) (sigmaV * sigmaF) (sigmaE * sigmaV)
    (by calc (sigmaE * sigmaV) * (sigmaV * sigmaF) * (sigmaF * sigmaE)
          = sigmaE * (sigmaV ^ 2) * (sigmaF ^ 2) * sigmaE := by simp [sq, mul_assoc]
        _ = 1 := by rw [sigmaV_sq, sigmaF_sq, mul_one, mul_one, ← sq, sigmaE_sq])
    sigmaV_mul_sigmaF_sq
/-- Defining formula for `orientedToCartographic`. -/
theorem orientedToCartographic_def :
    orientedToCartographic =
      orientedCartographicLift (sigmaF * sigmaE) (sigmaV * sigmaF) (sigmaE * sigmaV)
        (by calc (sigmaE * sigmaV) * (sigmaV * sigmaF) * (sigmaF * sigmaE)
              = sigmaE * (sigmaV ^ 2) * (sigmaF ^ 2) * sigmaE := by simp [sq, mul_assoc]
            _ = 1 := by rw [sigmaV_sq, sigmaF_sq, mul_one, mul_one, ← sq, sigmaE_sq])
        sigmaV_mul_sigmaF_sq := (rfl)
/-- `orientedToCartographic` maps `rhoV` to `sigmaF * sigmaE`. -/
@[simp, grind =] theorem orientedToCartographic_rhoV :
    orientedToCartographic rhoV = sigmaF * sigmaE := by simp [orientedToCartographic]
/-- `orientedToCartographic` maps `rhoE` to `sigmaV * sigmaF`. -/
@[simp, grind =] theorem orientedToCartographic_rhoE :
    orientedToCartographic rhoE = sigmaV * sigmaF := by simp [orientedToCartographic]
/-- `orientedToCartographic` maps `rhoF` to `sigmaE * sigmaV`. -/
@[simp, grind =] theorem orientedToCartographic_rhoF :
    orientedToCartographic rhoF = sigmaE * sigmaV := by simp [orientedToCartographic]

private theorem cartographicGroupEquivCoxeter_comp_orientedToCartographic :
    cartographicGroupEquivCoxeter.toMonoidHom.comp orientedToCartographic =
      (TauCeti.TriangleGroup.toReflectionGroup
        (a := 0) (b := 2) (c := 0) (by decide) (by decide) (by decide)).comp
        orientedCartographicEquivTriangle.toMonoidHom := by
  ext <;> simp

/-- The homomorphism `orientedToCartographic : OrientedCartographicGroup →* CartographicGroup`
is injective. -/
theorem orientedToCartographic_injective : Function.Injective orientedToCartographic := by
  refine Function.Injective.of_comp (f := cartographicGroupEquivCoxeter.toMonoidHom) ?_
  change Function.Injective (cartographicGroupEquivCoxeter.toMonoidHom.comp orientedToCartographic)
  rw [cartographicGroupEquivCoxeter_comp_orientedToCartographic]
  exact (TauCeti.TriangleGroup.toReflectionGroup_injective
    (a := 0) (b := 2) (c := 0) (by decide) (by decide) (by decide)).comp
    orientedCartographicEquivTriangle.injective

/-- The image of `orientedToCartographic` is the subgroup generated by
`{sigmaF * sigmaE, sigmaV * sigmaF, sigmaE * sigmaV}`. -/
theorem range_orientedToCartographic :
    orientedToCartographic.range =
      Subgroup.closure {sigmaF * sigmaE, sigmaV * sigmaF, sigmaE * sigmaV} := by
  rw [MonoidHom.range_eq_map, ← closure_rhoV_rhoF, MonoidHom.map_closure]
  simp only [Set.image_pair, orientedToCartographic_rhoV, orientedToCartographic_rhoF]
  refine le_antisymm (Subgroup.closure_mono ?_) ?_
  · rintro _ (rfl | rfl)
    · exact Set.mem_insert _ _
    · exact Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ rfl)
  · rw [Subgroup.closure_le]
    rintro _ (rfl | rfl | rfl)
    · exact Subgroup.subset_closure (Set.mem_insert _ _)
    · have hv : sigmaF * sigmaE ∈
          Subgroup.closure ({sigmaF * sigmaE, sigmaE * sigmaV} : Set CartographicGroup) :=
        Subgroup.subset_closure (Set.mem_insert _ _)
      have hf : sigmaE * sigmaV ∈
          Subgroup.closure ({sigmaF * sigmaE, sigmaE * sigmaV} : Set CartographicGroup) :=
        Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
      have heq : (sigmaF * sigmaE) * (sigmaE * sigmaV) = sigmaV * sigmaF := by
        rw [mul_assoc, ← mul_assoc sigmaE sigmaE sigmaV, ← sq, sigmaE_sq, one_mul,
          ← sigmaV_mul_sigmaF_comm]
      exact heq ▸ mul_mem hv hf
    · exact Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))

private theorem comap_evenLengthSubgroup_eq_range :
    (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
      (by decide) (by decide) (by decide)).toCoxeterSystem.evenLengthSubgroup.comap
        cartographicGroupEquivCoxeter.toMonoidHom =
      orientedToCartographic.range := by
  rw [← TauCeti.TriangleGroup.range_toReflectionGroup
    (a := 0) (b := 2) (c := 0) (by decide) (by decide) (by decide)]
  ext g
  simp only [Subgroup.mem_comap, MonoidHom.mem_range, MulEquiv.coe_toMonoidHom]
  constructor
  · rintro ⟨t, ht⟩
    refine ⟨orientedCartographicEquivTriangle.symm t, cartographicGroupEquivCoxeter.injective ?_⟩
    simpa [ht] using DFunLike.congr_fun cartographicGroupEquivCoxeter_comp_orientedToCartographic
      (orientedCartographicEquivTriangle.symm t)
  · rintro ⟨x, rfl⟩
    refine ⟨orientedCartographicEquivTriangle x, ?_⟩
    have hc := DFunLike.congr_fun cartographicGroupEquivCoxeter_comp_orientedToCartographic x
    simpa using hc.symm

/-- The image of `orientedToCartographic` is a normal subgroup of `CartographicGroup`. -/
instance instNormalRangeOrientedToCartographic : orientedToCartographic.range.Normal := by
  rw [← comap_evenLengthSubgroup_eq_range]; infer_instance
/-- The image of `orientedToCartographic` has index $2$ in `CartographicGroup`. -/
theorem index_range_orientedToCartographic : orientedToCartographic.range.index = 2 := by
  let cs := (TauCeti.TriangleGroup.triangleCoxeterMatrix 0 2 0
    (by decide) (by decide) (by decide)).toCoxeterSystem
  rw [← comap_evenLengthSubgroup_eq_range]
  exact (Subgroup.index_comap_of_surjective cs.evenLengthSubgroup
    cartographicGroupEquivCoxeter.surjective).trans cs.index_evenLengthSubgroup

end OrientedCartographicGroup

section BelyiFoldingPolynomial

/-- The Belyi folding polynomial $f(X) = 4 X (1 - X)$ over a commutative ring $R$, which maps
$\{0, 1\} \mapsto 0$ and sends the critical point $1/2$ to $1$ with ramification order $2$. -/
noncomputable def belyiFoldPoly (R : Type*) [CommRing R] : Polynomial R :=
  4 * Polynomial.X * (1 - Polynomial.X)
/-- Defining formula for `belyiFoldPoly R`. -/
theorem belyiFoldPoly_def (R : Type*) [CommRing R] :
    belyiFoldPoly R = 4 * Polynomial.X * (1 - Polynomial.X) := (rfl)
/-- `belyiFoldPoly R` evaluates to $0$ at $0$. -/
@[simp, grind =] theorem eval_zero_belyiFoldPoly (R : Type*) [CommRing R] :
    Polynomial.eval (0 : R) (belyiFoldPoly R) = 0 := by simp [belyiFoldPoly]
/-- `belyiFoldPoly R` evaluates to $0$ at $1$. -/
@[simp, grind =] theorem eval_one_belyiFoldPoly (R : Type*) [CommRing R] :
    Polynomial.eval (1 : R) (belyiFoldPoly R) = 0 := by simp [belyiFoldPoly]
/-- Algebraic ramification identity $4 X (1 - X) - 1 = -(2 X - 1)^2$ in `Polynomial R`. -/
theorem belyiFoldPoly_sub_one (R : Type*) [CommRing R] :
    belyiFoldPoly R - 1 = -(2 * Polynomial.X - 1) ^ 2 := by rw [belyiFoldPoly_def]; ring

/-- When $2$ is a unit in $R$, `belyiFoldPoly R` evaluates to $1$ at the inverse of $2$. -/
theorem eval_inv_two_belyiFoldPoly {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    Polynomial.eval (↑h2.unit⁻¹ : R) (belyiFoldPoly R) = 1 := by
  have hsub := congrArg (Polynomial.eval (↑h2.unit⁻¹ : R)) (belyiFoldPoly_sub_one R)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, h2.mul_val_inv, sub_self,
    zero_pow (by decide : 2 ≠ 0), neg_zero] at hsub
  exact sub_eq_zero.mp hsub
/-- Over any commutative ring $R$ where `IsUnit (2 : R)`, evaluating `belyiFoldPoly R` at
`Ring.inverse 2` yields $1$. -/
theorem eval_ringInverse_two_belyiFoldPoly {R : Type*} [CommRing R] (h2 : IsUnit (2 : R)) :
    Polynomial.eval (Ring.inverse (2 : R)) (belyiFoldPoly R) = 1 := by
  rw [← IsUnit.unit_spec h2, Ring.inverse_unit]; exact eval_inv_two_belyiFoldPoly h2
/-- Over a field $K$ where `(2 : K)` is a unit, evaluating `belyiFoldPoly K` at `2⁻¹` yields
$1$. -/
theorem eval_inv_two_belyiFoldPoly_field {K : Type*} [Field K] (h2 : IsUnit (2 : K)) :
    Polynomial.eval (2⁻¹ : K) (belyiFoldPoly K) = 1 := by
  have hsub := congrArg (Polynomial.eval (2⁻¹ : K)) (belyiFoldPoly_sub_one K)
  simp only [Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_neg, Polynomial.eval_pow,
    Polynomial.eval_mul, Polynomial.eval_ofNat, Polynomial.eval_X, mul_inv_cancel₀ h2.ne_zero,
    sub_self, zero_pow (by decide : 2 ≠ 0), neg_zero] at hsub
  exact sub_eq_zero.mp hsub

/-- Formal derivative of `belyiFoldPoly R` equals $4 (1 - 2 X)$. -/
@[simp, grind =] theorem derivative_belyiFoldPoly (R : Type*) [CommRing R] :
    Polynomial.derivative (belyiFoldPoly R) = 4 * (1 - 2 * Polynomial.X) := by
  have h4 : (4 : Polynomial R) = Polynomial.C 4 := (map_ofNat Polynomial.C 4).symm
  rw [belyiFoldPoly_def, h4, Polynomial.derivative_mul, Polynomial.derivative_C_mul_X,
    Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X, zero_sub, ← h4]
  ring

end BelyiFoldingPolynomial

/-! ### 3. Regular Polyhedron Quotients $G_{p, q}$ and the Angle Trichotomy -/

section RegularPolyhedronQuotients

/-- The regular polyhedron quotient group
$G_{p, q} = \underline{C}_2^+ / \langle\!\langle \rho_v^p, \rho_f^q \rangle\!\rangle$. -/
abbrev RegularPolyhedronQuotient (p q : ℕ) : Type :=
  OrientedCartographicGroup ⧸
    Subgroup.normalClosure ({rhoV ^ p, rhoF ^ q} : Set OrientedCartographicGroup)

/-- Canonical vertex-rotation image in `RegularPolyhedronQuotient p q`. -/
def quotRhoV (p q : ℕ) : RegularPolyhedronQuotient p q := QuotientGroup.mk rhoV
/-- Defining formula for `quotRhoV p q`. -/
theorem quotRhoV_def (p q : ℕ) : quotRhoV p q = QuotientGroup.mk rhoV := (rfl)
/-- Canonical edge-rotation image in `RegularPolyhedronQuotient p q`. -/
def quotRhoE (p q : ℕ) : RegularPolyhedronQuotient p q := QuotientGroup.mk rhoE
/-- Defining formula for `quotRhoE p q`. -/
theorem quotRhoE_def (p q : ℕ) : quotRhoE p q = QuotientGroup.mk rhoE := (rfl)
/-- Canonical face-rotation image in `RegularPolyhedronQuotient p q`. -/
def quotRhoF (p q : ℕ) : RegularPolyhedronQuotient p q := QuotientGroup.mk rhoF
/-- Defining formula for `quotRhoF p q`. -/
theorem quotRhoF_def (p q : ℕ) : quotRhoF p q = QuotientGroup.mk rhoF := (rfl)

/-- Vertex-order relation $(\overline{\rho}_v)^p = 1$ in `RegularPolyhedronQuotient p q`. -/
@[simp, grind =] theorem quotRhoV_pow (p q : ℕ) : quotRhoV p q ^ p = 1 := by
  rw [quotRhoV_def, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (Set.mem_insert _ _)
/-- Edge-involution relation $(\overline{\rho}_e)^2 = 1$ in `RegularPolyhedronQuotient p q`. -/
@[simp, grind =] theorem quotRhoE_sq (p q : ℕ) : quotRhoE p q ^ 2 = 1 := by
  rw [quotRhoE_def, ← QuotientGroup.mk_pow, rhoE_sq, QuotientGroup.mk_one]
/-- Face-order relation $(\overline{\rho}_f)^q = 1$ in `RegularPolyhedronQuotient p q`. -/
@[simp, grind =] theorem quotRhoF_pow (p q : ℕ) : quotRhoF p q ^ q = 1 := by
  rw [quotRhoF_def, ← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
  exact Subgroup.subset_normalClosure (Set.mem_insert_of_mem _ rfl)
/-- Product relation $\overline{\rho}_f \overline{\rho}_e \overline{\rho}_v = 1$ in
`RegularPolyhedronQuotient p q`. -/
@[simp, grind =] theorem quotRhoF_mul_quotRhoE_mul_quotRhoV (p q : ℕ) :
    quotRhoF p q * quotRhoE p q * quotRhoV p q = 1 := by
  rw [quotRhoF_def, quotRhoE_def, quotRhoV_def, ← QuotientGroup.mk_mul, ← QuotientGroup.mk_mul,
    rhoF_mul_rhoE_mul_rhoV, QuotientGroup.mk_one]

/-- Canonical isomorphism identifying `RegularPolyhedronQuotient p q` with the oriented triangle
group $\Delta(p, 2, q)$. -/
def regularPolyhedronQuotientEquivTriangle (p q : ℕ) :
    RegularPolyhedronQuotient p q ≃* TauCeti.TriangleGroup p 2 q :=
  let N : Subgroup OrientedCartographicGroup := Subgroup.normalClosure {rhoV ^ p, rhoF ^ q}
  let toTri : OrientedCartographicGroup →* TauCeti.TriangleGroup p 2 q :=
    orientedCartographicLift (TauCeti.TriangleGroup.x p 2 q) (TauCeti.TriangleGroup.y p 2 q)
      (TauCeti.TriangleGroup.z p 2 q) (TauCeti.TriangleGroup.z_mul_y_mul_x p 2 q)
      (TauCeti.TriangleGroup.y_pow p 2 q)
  MonoidHom.toMulEquiv
    (QuotientGroup.lift N toTri <| Subgroup.normalClosure_le_normal <| by
      rintro g (rfl | rfl) <;> simp [toTri, MonoidHom.mem_ker])
    (TauCeti.TriangleGroup.lift (quotRhoV p q) (quotRhoE p q) (quotRhoF p q)
      (quotRhoV_pow p q) (quotRhoE_sq p q) (quotRhoF_pow p q)
      (quotRhoF_mul_quotRhoE_mul_quotRhoV p q))
    (QuotientGroup.monoidHom_ext N <| by
      ext
      · simp only [MonoidHom.comp_apply, QuotientGroup.coe_mk', QuotientGroup.lift_mk, toTri,
          orientedCartographicLift_rhoV, TauCeti.TriangleGroup.lift_x, quotRhoV_def]; rfl
      · simp only [MonoidHom.comp_apply, QuotientGroup.coe_mk', QuotientGroup.lift_mk, toTri,
          orientedCartographicLift_rhoF, TauCeti.TriangleGroup.lift_z, quotRhoF_def]; rfl)
    (by ext <;> simp [toTri, quotRhoV_def, quotRhoE_def])
/-- `regularPolyhedronQuotientEquivTriangle p q` maps `quotRhoV p q` to `x p 2 q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_quotRhoV (p q : ℕ) :
    regularPolyhedronQuotientEquivTriangle p q (quotRhoV p q) = TauCeti.TriangleGroup.x p 2 q := by
  simp [regularPolyhedronQuotientEquivTriangle, quotRhoV_def]
/-- `regularPolyhedronQuotientEquivTriangle p q` maps `quotRhoE p q` to `y p 2 q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_quotRhoE (p q : ℕ) :
    regularPolyhedronQuotientEquivTriangle p q (quotRhoE p q) = TauCeti.TriangleGroup.y p 2 q := by
  simp [regularPolyhedronQuotientEquivTriangle, quotRhoE_def]
/-- `regularPolyhedronQuotientEquivTriangle p q` maps `quotRhoF p q` to `z p 2 q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_quotRhoF (p q : ℕ) :
    regularPolyhedronQuotientEquivTriangle p q (quotRhoF p q) = TauCeti.TriangleGroup.z p 2 q := by
  simp [regularPolyhedronQuotientEquivTriangle, quotRhoF_def]
/-- Inverse of `regularPolyhedronQuotientEquivTriangle p q` maps `x p 2 q` to `quotRhoV p q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_symm_x (p q : ℕ) :
    (regularPolyhedronQuotientEquivTriangle p q).symm (TauCeti.TriangleGroup.x p 2 q) =
      quotRhoV p q :=
  (regularPolyhedronQuotientEquivTriangle p q).symm_apply_eq.mpr
    (regularPolyhedronQuotientEquivTriangle_quotRhoV p q).symm
/-- Inverse of `regularPolyhedronQuotientEquivTriangle p q` maps `y p 2 q` to `quotRhoE p q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_symm_y (p q : ℕ) :
    (regularPolyhedronQuotientEquivTriangle p q).symm (TauCeti.TriangleGroup.y p 2 q) =
      quotRhoE p q :=
  (regularPolyhedronQuotientEquivTriangle p q).symm_apply_eq.mpr
    (regularPolyhedronQuotientEquivTriangle_quotRhoE p q).symm
/-- Inverse of `regularPolyhedronQuotientEquivTriangle p q` maps `z p 2 q` to `quotRhoF p q`. -/
@[simp, grind =] theorem regularPolyhedronQuotientEquivTriangle_symm_z (p q : ℕ) :
    (regularPolyhedronQuotientEquivTriangle p q).symm (TauCeti.TriangleGroup.z p 2 q) =
      quotRhoF p q :=
  (regularPolyhedronQuotientEquivTriangle p q).symm_apply_eq.mpr
    (regularPolyhedronQuotientEquivTriangle_quotRhoF p q).symm

/-- Polyhedral duality isomorphism $G_{p, q} \simeq^* G_{q, p}$ exchanging vertex and face
orders. -/
def regularPolyhedronQuotientSwap (p q : ℕ) :
    RegularPolyhedronQuotient p q ≃* RegularPolyhedronQuotient q p :=
  ((regularPolyhedronQuotientEquivTriangle p q).trans (TauCeti.TriangleGroup.swapXZ p 2 q)).trans
    (regularPolyhedronQuotientEquivTriangle q p).symm
/-- Defining formula for `regularPolyhedronQuotientSwap p q`. -/
theorem regularPolyhedronQuotientSwap_def (p q : ℕ) :
    regularPolyhedronQuotientSwap p q =
      ((regularPolyhedronQuotientEquivTriangle p q).trans
        (TauCeti.TriangleGroup.swapXZ p 2 q)).trans
        (regularPolyhedronQuotientEquivTriangle q p).symm := (rfl)
/-- `regularPolyhedronQuotientSwap p q` maps `quotRhoV p q` to `(quotRhoF q p)⁻¹`. -/
@[simp, grind =] theorem regularPolyhedronQuotientSwap_quotRhoV (p q : ℕ) :
    regularPolyhedronQuotientSwap p q (quotRhoV p q) = (quotRhoF q p)⁻¹ := by
  simp [regularPolyhedronQuotientSwap]
/-- `regularPolyhedronQuotientSwap p q` maps `quotRhoE p q` to `(quotRhoE q p)⁻¹`. -/
@[simp, grind =] theorem regularPolyhedronQuotientSwap_quotRhoE (p q : ℕ) :
    regularPolyhedronQuotientSwap p q (quotRhoE p q) = (quotRhoE q p)⁻¹ := by
  simp [regularPolyhedronQuotientSwap]
/-- `regularPolyhedronQuotientSwap p q` maps `quotRhoF p q` to `(quotRhoV q p)⁻¹`. -/
@[simp, grind =] theorem regularPolyhedronQuotientSwap_quotRhoF (p q : ℕ) :
    regularPolyhedronQuotientSwap p q (quotRhoF p q) = (quotRhoV q p)⁻¹ := by
  simp [regularPolyhedronQuotientSwap]

private theorem angle_lt_two_pi_iff_inv_sum_gt_half {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) < 2 * Real.pi ↔
      (1 : ℚ) / 2 < 1 / (p : ℚ) + 1 / (q : ℚ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have h1 : (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) < 2 * Real.pi ↔
      (p : ℝ) * ((q : ℝ) - 2) < 2 * q := by
    have hpi := Real.pi_pos
    constructor <;> intro h
    · have hdiv : (p : ℝ) * ((q : ℝ) - 2) * Real.pi / q < 2 * Real.pi := by
        simpa only [← mul_div_assoc, mul_assoc] using h
      have hmul := (div_lt_iff₀ hqR).mp hdiv
      nlinarith
    · have hdiv : (p : ℝ) * ((q : ℝ) - 2) * Real.pi / q < 2 * Real.pi :=
        (div_lt_iff₀ hqR).mpr (by nlinarith)
      simpa only [← mul_div_assoc, mul_assoc] using hdiv
  have h2 : ((p : ℝ) * ((q : ℝ) - 2) < 2 * q) ↔ ((p : ℚ) * ((q : ℚ) - 2) < 2 * q) := by
    have hcast : (((p : ℚ) * ((q : ℚ) - 2) : ℚ) : ℝ) < ((2 * (q : ℚ) : ℚ) : ℝ) ↔
        (p : ℚ) * ((q : ℚ) - 2) < 2 * q := Rat.cast_lt
    simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat] using hcast
  have h3 : (p : ℚ) * ((q : ℚ) - 2) < 2 * q ↔ (1 : ℚ) / 2 < 1 / (p : ℚ) + 1 / (q : ℚ) := by
    rw [div_add_div _ _ hpQ.ne' hqQ.ne', div_lt_div_iff₀ (by norm_num) (mul_pos hpQ hqQ)]
    constructor <;> intro h <;> linarith
  exact h1.trans (h2.trans h3)

private theorem angle_eq_two_pi_iff_inv_sum_eq_half {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) = 2 * Real.pi ↔
      (1 : ℚ) / 2 = 1 / (p : ℚ) + 1 / (q : ℚ) := by
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  have h1 : (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) = 2 * Real.pi ↔
      (p : ℝ) * ((q : ℝ) - 2) = 2 * q := by
    constructor
    · intro h
      have hdiv : (p : ℝ) * ((q : ℝ) - 2) * Real.pi / q = 2 * Real.pi := by
        simpa only [← mul_div_assoc, mul_assoc] using h
      have hmul := (div_eq_iff hqR.ne').mp hdiv
      apply mul_right_cancel₀ Real.pi_pos.ne'; linarith
    · intro h; rw [← mul_div_assoc, ← mul_assoc, h]; field_simp [hqR.ne']
  have h2 : ((p : ℝ) * ((q : ℝ) - 2) = 2 * q) ↔ ((p : ℚ) * ((q : ℚ) - 2) = 2 * q) := by
    have hcast : (((p : ℚ) * ((q : ℚ) - 2) : ℚ) : ℝ) = ((2 * (q : ℚ) : ℚ) : ℝ) ↔
        (p : ℚ) * ((q : ℚ) - 2) = 2 * q := Rat.cast_inj
    simpa [Rat.cast_mul, Rat.cast_sub, Rat.cast_natCast, Rat.cast_ofNat] using hcast
  have h3 : (p : ℚ) * ((q : ℚ) - 2) = 2 * q ↔ (1 : ℚ) / 2 = 1 / (p : ℚ) + 1 / (q : ℚ) := by
    rw [div_add_div _ _ hpQ.ne' hqQ.ne', div_eq_div_iff (by norm_num) (mul_pos hpQ hqQ).ne']
    constructor <;> intro h <;> linarith
  exact h1.trans (h2.trans h3)

/-- **Spherical angle finiteness criterion**: for all positive integers $p, q > 0$, the regular
polyhedron quotient $G_{p, q}$ is finite if and only if the vertex angle sum satisfies
$p \cdot \frac{(q - 2)\pi}{q} < 2\pi$. -/
theorem finite_regularPolyhedronQuotient_iff_angle {p q : ℕ} (hp : 0 < p) (hq : 0 < q) :
    Finite (RegularPolyhedronQuotient p q) ↔
      (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) < 2 * Real.pi := by
  rw [(regularPolyhedronQuotientEquivTriangle p q).toEquiv.finite_iff,
    TauCeti.TriangleGroup.finite_iff, angle_lt_two_pi_iff_inv_sum_gt_half hp hq]
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq
  simp only [TauCeti.orbifoldEulerChar_def, one_div]
  constructor
  · rintro ((⟨rfl, -⟩ | ⟨h2, -⟩ | ⟨rfl, -⟩) | ⟨-, -, -, hchi⟩)
    · norm_num; linarith [inv_pos.mpr hqQ]
    · omega
    · norm_num; linarith [inv_pos.mpr hpQ]
    · norm_num at hchi ⊢; linarith
  · intro hsum; refine Or.inr ⟨hp.ne', by decide, hq.ne', ?_⟩; norm_num at hsum ⊢; linarith

/-- **Platonic classification of finite regular polyhedron quotients**: for $p \ge 3$ and $q \ge 3$,
$G_{p, q}$ is finite if and only if $(p, q)$ is one of the five Platonic pairs
$\{(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)\}$. -/
theorem finite_regularPolyhedronQuotient_iff_platonic {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    Finite (RegularPolyhedronQuotient p q) ↔
      (p, q) ∈ ({(3, 3), (3, 4), (4, 3), (3, 5), (5, 3)} : Set (ℕ × ℕ)) := by
  rw [finite_regularPolyhedronQuotient_iff_angle (by omega) (by omega),
    angle_lt_two_pi_iff_inv_sum_gt_half (by omega) (by omega)]
  have hpQ : (0 : ℚ) < p := by positivity
  have hqQ : (0 : ℚ) < q := by positivity
  constructor
  · intro hsum
    rw [div_add_div _ _ hpQ.ne' hqQ.ne', div_lt_div_iff₀ (by norm_num) (mul_pos hpQ hqQ)] at hsum
    have hnat : p * q < 2 * p + 2 * q := by
      exact_mod_cast (by linarith : (p : ℚ) * q < 2 * p + 2 * q)
    have hp5 : p ≤ 5 := by nlinarith
    have hq5 : q ≤ 5 := by nlinarith
    interval_cases p <;> interval_cases q <;> first | omega | decide
  · rintro (h | h | h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> norm_num

/-- Tetrahedron isomorphism: $G_{3, 3} \simeq^* A_4$. -/
noncomputable def regularPolyhedronQuotient33Equiv :
    RegularPolyhedronQuotient 3 3 ≃* alternatingGroup (Fin 4) :=
  ((regularPolyhedronQuotientEquivTriangle 3 3).trans
    (TauCeti.TriangleGroup.swapXY 3 2 3)).trans TauCeti.TriangleGroup.equivTetrahedral
/-- The tetrahedral quotient $G_{3, 3}$ has order $12$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient33 :
    Nat.card (RegularPolyhedronQuotient 3 3) = 12 := by
  rw [Nat.card_congr regularPolyhedronQuotient33Equiv.toEquiv,
    ← TauCeti.TriangleGroup.natCard_two_three_three]
  exact Nat.card_congr TauCeti.TriangleGroup.equivTetrahedral.symm.toEquiv

/-- Cube isomorphism: $G_{3, 4} \simeq^* S_4$. -/
noncomputable def regularPolyhedronQuotient34Equiv :
    RegularPolyhedronQuotient 3 4 ≃* Equiv.Perm (Fin 4) :=
  ((regularPolyhedronQuotientEquivTriangle 3 4).trans
    (TauCeti.TriangleGroup.swapXY 3 2 4)).trans TauCeti.TriangleGroup.equivOctahedral
/-- The cube quotient $G_{3, 4}$ has order $24$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient34 :
    Nat.card (RegularPolyhedronQuotient 3 4) = 24 := by
  rw [Nat.card_congr regularPolyhedronQuotient34Equiv.toEquiv, Nat.card_perm, Nat.card_fin]; decide

/-- Octahedron isomorphism: $G_{4, 3} \simeq^* S_4$. -/
noncomputable def regularPolyhedronQuotient43Equiv :
    RegularPolyhedronQuotient 4 3 ≃* Equiv.Perm (Fin 4) :=
  (regularPolyhedronQuotientSwap 4 3).trans regularPolyhedronQuotient34Equiv
/-- The octahedral quotient $G_{4, 3}$ has order $24$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient43 :
    Nat.card (RegularPolyhedronQuotient 4 3) = 24 := by
  rw [Nat.card_congr (regularPolyhedronQuotientSwap 4 3).toEquiv,
    natCard_regularPolyhedronQuotient34]

/-- Dodecahedron isomorphism: $G_{3, 5} \simeq^* A_5$. -/
noncomputable def regularPolyhedronQuotient35Equiv :
    RegularPolyhedronQuotient 3 5 ≃* alternatingGroup (Fin 5) :=
  ((regularPolyhedronQuotientEquivTriangle 3 5).trans
    (TauCeti.TriangleGroup.swapXY 3 2 5)).trans TauCeti.TriangleGroup.equivIcosahedral
/-- The dodecahedral quotient $G_{3, 5}$ has order $60$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient35 :
    Nat.card (RegularPolyhedronQuotient 3 5) = 60 := by
  rw [Nat.card_congr regularPolyhedronQuotient35Equiv.toEquiv,
    ← TauCeti.TriangleGroup.natCard_two_three_five]
  exact Nat.card_congr TauCeti.TriangleGroup.equivIcosahedral.symm.toEquiv

/-- Icosahedron isomorphism: $G_{5, 3} \simeq^* A_5$. -/
noncomputable def regularPolyhedronQuotient53Equiv :
    RegularPolyhedronQuotient 5 3 ≃* alternatingGroup (Fin 5) :=
  (regularPolyhedronQuotientSwap 5 3).trans regularPolyhedronQuotient35Equiv
/-- The icosahedral quotient $G_{5, 3}$ has order $60$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient53 :
    Nat.card (RegularPolyhedronQuotient 5 3) = 60 := by
  rw [Nat.card_congr (regularPolyhedronQuotientSwap 5 3).toEquiv,
    natCard_regularPolyhedronQuotient35]

/-- Dihedral hosohedron isomorphism: $G_{2, n} \simeq^* D_n$ for every $n : \mathbb{N}$. -/
noncomputable def regularPolyhedronQuotient2nEquiv (n : ℕ) :
    RegularPolyhedronQuotient 2 n ≃* DihedralGroup n :=
  (regularPolyhedronQuotientEquivTriangle 2 n).trans (TauCeti.TriangleGroup.equivDihedral n)
/-- Cardinality of $G_{2, n}$ is $2n$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotient2n (n : ℕ) :
    Nat.card (RegularPolyhedronQuotient 2 n) = 2 * n := by
  rw [Nat.card_congr (regularPolyhedronQuotientEquivTriangle 2 n).toEquiv,
    TauCeti.TriangleGroup.natCard_two_two]

/-- Dihedral dihedron isomorphism: $G_{n, 2} \simeq^* D_n$ for every $n : \mathbb{N}$. -/
noncomputable def regularPolyhedronQuotientn2Equiv (n : ℕ) :
    RegularPolyhedronQuotient n 2 ≃* DihedralGroup n :=
  (regularPolyhedronQuotientSwap n 2).trans
    ((regularPolyhedronQuotientEquivTriangle 2 n).trans (TauCeti.TriangleGroup.equivDihedral n))
/-- Cardinality of $G_{n, 2}$ is $2n$. -/
@[simp, grind =] theorem natCard_regularPolyhedronQuotientn2 (n : ℕ) :
    Nat.card (RegularPolyhedronQuotient n 2) = 2 * n := by
  rw [Nat.card_congr (regularPolyhedronQuotientSwap n 2).toEquiv,
    natCard_regularPolyhedronQuotient2n]

/-- **Euclidean angle classification**: for $p \ge 3$ and $q \ge 3$, the Euclidean angle equality
$p \cdot \frac{(q - 2)\pi}{q} = 2\pi$ holds if and only if $(p, q)$ is one of the three planar
tilings $\{(3, 6), (4, 4), (6, 3)\}$ (hexagons, squares, triangles). -/
theorem euclidean_regularPolyhedronQuotient_iff {p q : ℕ} (hp : 3 ≤ p) (hq : 3 ≤ q) :
    (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) = 2 * Real.pi ↔
      (p, q) ∈ ({(3, 6), (4, 4), (6, 3)} : Set (ℕ × ℕ)) := by
  rw [angle_eq_two_pi_iff_inv_sum_eq_half (by omega) (by omega)]
  have hpQ : (0 : ℚ) < p := by positivity
  have hqQ : (0 : ℚ) < q := by positivity
  constructor
  · intro hsum
    rw [div_add_div _ _ hpQ.ne' hqQ.ne', div_eq_div_iff (by norm_num) (mul_pos hpQ hqQ).ne'] at hsum
    have hnat : p * q = 2 * p + 2 * q := by
      exact_mod_cast (by linarith : (p : ℚ) * q = 2 * p + 2 * q)
    have hp6 : p ≤ 6 := by nlinarith
    have hq6 : q ≤ 6 := by nlinarith
    interval_cases p <;> interval_cases q <;> first | omega | decide
  · rintro (h | h | h) <;> rcases Prod.mk.inj h with ⟨rfl, rfl⟩ <;> norm_num

/-- Every Euclidean regular polyhedron quotient ($p \cdot \frac{(q - 2)\pi}{q} = 2\pi$ with
$p, q > 0$) is infinite. -/
theorem infinite_regularPolyhedronQuotient_of_euclidean {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (heuc : (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q) = 2 * Real.pi) :
    Infinite (RegularPolyhedronQuotient p q) := by
  rw [← not_finite_iff_infinite, finite_regularPolyhedronQuotient_iff_angle hp hq, heuc]
  exact lt_irrefl _
/-- Every hyperbolic regular polyhedron quotient ($2\pi < p \cdot \frac{(q - 2)\pi}{q}$ with
$p, q > 0$) is infinite. -/
theorem infinite_regularPolyhedronQuotient_of_hyperbolic {p q : ℕ} (hp : 0 < p) (hq : 0 < q)
    (hhyp : 2 * Real.pi < (p : ℝ) * (((q : ℝ) - 2) * Real.pi / q)) :
    Infinite (RegularPolyhedronQuotient p q) := by
  rw [← not_finite_iff_infinite, finite_regularPolyhedronQuotient_iff_angle hp hq]
  exact not_lt_of_gt hhyp

end RegularPolyhedronQuotients

/-! ### 4. Riemann–Hurwitz Formula, Genus $0$ & Genus $1$ Classifications, and `SquareGridGroup` -/

section RiemannHurwitzAndClassifications

/-- Number of vertices $V$ of a permutation triple (dessin / map) `t`, counted as the number of
orbits of the vertex monodromy `t.σ0`. -/
noncomputable def regularMapVertexCount {d : ℕ} (t : TauCeti.PermutationTriple d) : ℕ :=
  TauCeti.orbitCount t.σ0
/-- Defining formula for `regularMapVertexCount`. -/
theorem regularMapVertexCount_def {d : ℕ} (t : TauCeti.PermutationTriple d) :
    regularMapVertexCount t = TauCeti.orbitCount t.σ0 := (rfl)
/-- Number of edges $E$ of a permutation triple (dessin / map) `t`, counted as the number of
orbits of the edge monodromy `t.σ1`. -/
noncomputable def regularMapEdgeCount {d : ℕ} (t : TauCeti.PermutationTriple d) : ℕ :=
  TauCeti.orbitCount t.σ1
/-- Defining formula for `regularMapEdgeCount`. -/
theorem regularMapEdgeCount_def {d : ℕ} (t : TauCeti.PermutationTriple d) :
    regularMapEdgeCount t = TauCeti.orbitCount t.σ1 := (rfl)
/-- Number of faces $F$ of a permutation triple (dessin / map) `t`, counted as the number of
orbits of the face monodromy `t.σinf`. -/
noncomputable def regularMapFaceCount {d : ℕ} (t : TauCeti.PermutationTriple d) : ℕ :=
  TauCeti.orbitCount t.σinf
/-- Defining formula for `regularMapFaceCount`. -/
theorem regularMapFaceCount_def {d : ℕ} (t : TauCeti.PermutationTriple d) :
    regularMapFaceCount t = TauCeti.orbitCount t.σinf := (rfl)

private theorem minimalPeriod_eq_orderOf_of_mem_monodromyGroup {d : ℕ}
    {t : TauCeti.PermutationTriple d} (ht : t.IsRegular) {σ : Equiv.Perm (Fin d)}
    (hσ : σ ∈ t.monodromyGroup) (x : Fin d) : Function.minimalPeriod σ x = orderOf σ := by
  apply Nat.dvd_antisymm
  · exact (by rw [Function.IsPeriodicPt, Function.IsFixedPt, ← Equiv.Perm.coe_pow,
      pow_orderOf_eq_one, Equiv.Perm.one_apply] :
      Function.IsPeriodicPt σ (orderOf σ) x).minimalPeriod_dvd
  · refine orderOf_dvd_of_pow_eq_one (by_contra fun hne ↦ ?_)
    have hsupp := ht.support_eq_univ_of_mem_monodromyGroup (pow_mem hσ _) hne
    have hfix : (σ ^ Function.minimalPeriod σ x) x = x := by
      rw [Equiv.Perm.coe_pow]; exact Function.isPeriodicPt_minimalPeriod σ x
    exact (Equiv.Perm.mem_support.mp (hsupp ▸ Finset.mem_univ x)) hfix

private theorem degree_eq_orderOf_mul_orbitCount_of_mem_monodromyGroup {d : ℕ}
    {t : TauCeti.PermutationTriple d} (ht : t.IsRegular) {σ : Equiv.Perm (Fin d)}
    (hσ : σ ∈ t.monodromyGroup) : d = orderOf σ * TauCeti.orbitCount σ := by
  classical
  have hmem_part : ∀ k ∈ σ.partition.parts, k = orderOf σ := by
    intro k hk
    rw [← Equiv.Perm.fullCycleType_def, Equiv.Perm.fullCycleType_eq_map_card_orbit,
      Multiset.mem_map] at hk
    obtain ⟨ω, -, rfl⟩ := hk
    refine Quotient.inductionOn' ω fun x ↦ ?_
    rw [MulAction.orbitRel.Quotient.orbit_mk, Nat.card_coe_set_eq,
      (by ext y; exact (Equiv.Perm.sameCycle_iff_mem_orbit_zpowers σ).symm :
        MulAction.orbit (Subgroup.zpowers σ) x = {y | σ.SameCycle x y}),
      Equiv.Perm.ncard_setOf_sameCycle]
    exact minimalPeriod_eq_orderOf_of_mem_monodromyGroup ht hσ x
  have hrep := Multiset.eq_replicate.mpr ⟨rfl, hmem_part⟩
  have hsum : σ.partition.parts.sum = d := by simpa using σ.partition.parts_sum
  have hsum_rep : σ.partition.parts.sum = σ.partition.parts.card • orderOf σ := by
    conv_lhs => rw [hrep]; exact Multiset.sum_replicate _ _
  calc d = σ.partition.parts.sum := hsum.symm
    _ = σ.partition.parts.card • orderOf σ := hsum_rep
    _ = orderOf σ * TauCeti.orbitCount σ := by
      rw [smul_eq_mul, mul_comm, Equiv.Perm.orbitCount_eq_card_parts_partition]

/-- For a regular map `t` with `t.σ1 ^ 2 = 1` and `t.σ1 ≠ 1`, the edge monodromy `t.σ1` has exact
order $2$. -/
theorem orderOf_sigma1_eq_two_of_ne_one {d : ℕ} {t : TauCeti.PermutationTriple d}
    (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) : orderOf t.σ1 = 2 := by
  have hdvd : orderOf t.σ1 ∣ 2 := orderOf_dvd_of_pow_eq_one h1
  have hpos := orderOf_pos t.σ1
  have hne1 : orderOf t.σ1 ≠ 1 := mt orderOf_eq_one_iff.mp hne
  have hle := Nat.le_of_dvd (by decide) hdvd
  omega

/-- Degree-edge identity $d = 2 E$ for any regular map with `t.σ1 ^ 2 = 1` and `t.σ1 ≠ 1`. -/
theorem degree_eq_two_mul_regularMapEdgeCount {d : ℕ} {t : TauCeti.PermutationTriple d}
    (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) : d = 2 * regularMapEdgeCount t := by
  simpa [orderOf_sigma1_eq_two_of_ne_one h1 hne, regularMapEdgeCount_def] using
    degree_eq_orderOf_mul_orbitCount_of_mem_monodromyGroup ht t.σ1_mem_monodromyGroup
/-- Vertex-edge incidence identity $2 E = p V$ (`p = orderOf t.σ0`) for a regular map with
`t.σ1 ^ 2 = 1` and `t.σ1 ≠ 1`. -/
theorem two_mul_regularMapEdgeCount_eq_orderOf_sigma0_mul_vertexCount {d : ℕ}
    {t : TauCeti.PermutationTriple d} (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) :
    2 * regularMapEdgeCount t = orderOf t.σ0 * regularMapVertexCount t :=
  (degree_eq_two_mul_regularMapEdgeCount ht h1 hne).symm.trans
    (degree_eq_orderOf_mul_orbitCount_of_mem_monodromyGroup ht t.σ0_mem_monodromyGroup)
/-- Face-edge incidence identity $2 E = q F$ (`q = orderOf t.σinf`) for a regular map with
`t.σ1 ^ 2 = 1` and `t.σ1 ≠ 1`. -/
theorem two_mul_regularMapEdgeCount_eq_orderOf_sigmainf_mul_faceCount {d : ℕ}
    {t : TauCeti.PermutationTriple d} (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) :
    2 * regularMapEdgeCount t = orderOf t.σinf * regularMapFaceCount t :=
  (degree_eq_two_mul_regularMapEdgeCount ht h1 hne).symm.trans
    (degree_eq_orderOf_mul_orbitCount_of_mem_monodromyGroup ht t.σinf_mem_monodromyGroup)

/-- **Riemann–Hurwitz formula for regular 2-maps**: for any regular permutation triple `t` of
degree `d` with `t.σ1 ^ 2 = 1` and `t.σ1 ≠ 1`,
$2g - 2 = -2d + (3d - V - E - F) = E\left(1 - \frac{2}{p} - \frac{2}{q}\right)$,
where $p = \mathrm{ord}(\sigma_0)$ and $q = \mathrm{ord}(\sigma_\infty)$. -/
theorem riemann_hurwitz_regular_map {d : ℕ} {t : TauCeti.PermutationTriple d}
    (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) :
    2 * (t.genus : ℚ) - 2 =
        -2 * (d : ℚ) +
          (3 * (d : ℚ) - regularMapVertexCount t - regularMapEdgeCount t -
            regularMapFaceCount t) ∧
      2 * (t.genus : ℚ) - 2 =
        (regularMapEdgeCount t : ℚ) *
          (1 - 2 / (orderOf t.σ0 : ℚ) - 2 / (orderOf t.σinf : ℚ)) := by
  have hchi_int : 2 - 2 * (t.genus : ℤ) =
      (regularMapVertexCount t : ℤ) + regularMapEdgeCount t + regularMapFaceCount t - d := by
    rw [ht.isConnected.two_sub_two_mul_genus, TauCeti.PermutationTriple.eulerChar_def,
      regularMapVertexCount_def, regularMapEdgeCount_def, regularMapFaceCount_def]
  have hchi_rat : 2 - 2 * (t.genus : ℚ) =
      (regularMapVertexCount t : ℚ) + regularMapEdgeCount t + regularMapFaceCount t - d := by
    exact_mod_cast hchi_int
  have hfirst : 2 * (t.genus : ℚ) - 2 =
      -2 * (d : ℚ) +
        (3 * (d : ℚ) - regularMapVertexCount t - regularMapEdgeCount t -
          regularMapFaceCount t) := by linarith
  refine ⟨hfirst, ?_⟩
  have hd : (d : ℚ) = 2 * regularMapEdgeCount t := by
    exact_mod_cast degree_eq_two_mul_regularMapEdgeCount ht h1 hne
  have hp_pos : (0 : ℚ) < orderOf t.σ0 := Nat.cast_pos.mpr (orderOf_pos t.σ0)
  have hq_pos : (0 : ℚ) < orderOf t.σinf := Nat.cast_pos.mpr (orderOf_pos t.σinf)
  have hv_rat : (regularMapVertexCount t : ℚ) = 2 * regularMapEdgeCount t / orderOf t.σ0 := by
    rw [eq_div_iff hp_pos.ne', mul_comm]
    exact_mod_cast (two_mul_regularMapEdgeCount_eq_orderOf_sigma0_mul_vertexCount ht h1 hne).symm
  have hf_rat : (regularMapFaceCount t : ℚ) = 2 * regularMapEdgeCount t / orderOf t.σinf := by
    rw [eq_div_iff hq_pos.ne', mul_comm]
    exact_mod_cast (two_mul_regularMapEdgeCount_eq_orderOf_sigmainf_mul_faceCount ht h1 hne).symm
  rw [hfirst, hd, hv_rat, hf_rat]; ring

/-- Degenerate edge-monodromy case: if `t` is regular and `t.σ1 = 1`, then `t` is cyclic and its
genus is $0$. -/
theorem genus_eq_zero_of_sigma1_eq_one {d : ℕ} {t : TauCeti.PermutationTriple d}
    (ht : t.IsRegular) (h1 : t.σ1 = 1) : t.genus = 0 := by
  have hd_pos := Nat.pos_of_ne_zero ht.isConnected.ne_zero
  have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
  have h0_pos := t.σ0.orbitCount_pos
  have hinf_pos := t.σinf.orbitCount_pos
  have h1_orb : TauCeti.orbitCount t.σ1 = d := by rw [h1, TauCeti.orbitCount_one, Nat.card_fin]
  have hge : (2 : ℤ) ≤ t.eulerChar := by
    rw [TauCeti.PermutationTriple.eulerChar_def, h1_orb]; omega
  rw [TauCeti.PermutationTriple.genus_def, le_antisymm ht.isConnected.eulerChar_le_two hge]
  norm_num

/-- **Genus $0$ classification of finite regular 2-maps**: every regular permutation triple `t`
with `t.σ1 ^ 2 = 1`, `t.σ1 ≠ 1`, and `t.genus = 0` either belongs to one of the five Platonic
triples $(p, q, E) \in \{(3, 3, 6), (3, 4, 12), (4, 3, 12), (3, 5, 30), (5, 3, 30)\}$ or is a
dihedral map $(2, n, n)$ or $(n, 2, n)$ with $n > 0$ (including the degenerate single-edge
hosohedron/dihedron $n = 1$). -/
theorem genus_zero_regular_map_classification {d : ℕ} {t : TauCeti.PermutationTriple d}
    (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hne : t.σ1 ≠ 1) (hg : t.genus = 0) :
    (orderOf t.σ0, orderOf t.σinf, regularMapEdgeCount t) ∈
        ({(3, 3, 6), (3, 4, 12), (4, 3, 12), (3, 5, 30), (5, 3, 30)} : Set (ℕ × ℕ × ℕ)) ∨
      ∃ n > 0,
        (orderOf t.σ0, orderOf t.σinf, regularMapEdgeCount t) = (2, n, n) ∨
          (orderOf t.σ0, orderOf t.σinf, regularMapEdgeCount t) = (n, 2, n) := by
  have hrh := (riemann_hurwitz_regular_map ht h1 hne).2
  set p := orderOf t.σ0; set q := orderOf t.σinf; set E := regularMapEdgeCount t
  rw [hg, Nat.cast_zero, mul_zero, zero_sub] at hrh
  have hp_pos := orderOf_pos t.σ0; have hq_pos := orderOf_pos t.σinf
  have hd_pos := Nat.pos_of_ne_zero ht.isConnected.ne_zero
  have hd_eq := degree_eq_two_mul_regularMapEdgeCount ht h1 hne
  have hE_pos : 0 < E := by omega
  by_cases hp1 : p = 1
  · right; refine ⟨1, Nat.one_pos, Or.inr ?_⟩
    have h0_eq : t.σ0 = 1 := orderOf_eq_one_iff.mp hp1
    have hq2 : q = 2 := by
      dsimp [q]; rw [t.σinf_eq_inv, h0_eq, mul_one, orderOf_inv]
      exact orderOf_sigma1_eq_two_of_ne_one h1 hne
    rw [hp1, hq2] at hrh ⊢; norm_num at hrh
    exact Prod.ext rfl (Prod.ext rfl (by exact_mod_cast hrh))
  · by_cases hq1 : q = 1
    · right; refine ⟨1, Nat.one_pos, Or.inl ?_⟩
      have hinf_eq : t.σinf = 1 := orderOf_eq_one_iff.mp hq1
      have h0_eq : t.σ0 = t.σ1⁻¹ := by
        have hprod := t.product_eq_one; rw [hinf_eq, one_mul] at hprod
        exact eq_inv_of_mul_eq_one_right hprod
      have hp2 : p = 2 := by
        dsimp [p]; rw [h0_eq, orderOf_inv]; exact orderOf_sigma1_eq_two_of_ne_one h1 hne
      rw [hp2, hq1] at hrh ⊢; norm_num at hrh
      exact Prod.ext rfl (Prod.ext rfl (by exact_mod_cast hrh))
    · by_cases hp2 : p = 2
      · right; refine ⟨q, hq_pos, Or.inl ?_⟩
        have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq_pos.ne'
        rw [hp2, Nat.cast_ofNat] at hrh
        have hEq : (E : ℚ) = q := by
          have hsub : (1 - 2 / (2 : ℚ) - 2 / (q : ℚ)) = -(2 / (q : ℚ)) := by ring
          rw [hsub, mul_neg, mul_div_assoc', eq_comm, neg_eq_iff_eq_neg, neg_neg,
            div_eq_iff hqQ] at hrh; linarith
        exact Prod.ext hp2 (Prod.ext rfl (by exact_mod_cast hEq))
      · by_cases hq2 : q = 2
        · right; refine ⟨p, hp_pos, Or.inr ?_⟩
          have hpQ : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_pos.ne'
          rw [hq2, Nat.cast_ofNat] at hrh
          have hEp : (E : ℚ) = p := by
            have hsub : (1 - 2 / (p : ℚ) - 2 / (2 : ℚ)) = -(2 / (p : ℚ)) := by ring
            rw [hsub, mul_neg, mul_div_assoc', eq_comm, neg_eq_iff_eq_neg, neg_neg,
              div_eq_iff hpQ] at hrh; linarith
          exact Prod.ext rfl (Prod.ext hq2 (by exact_mod_cast hEp))
        · left
          have hp3 : 3 ≤ p := by omega
          have hq3 : 3 ≤ q := by omega
          have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp_pos
          have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
          have hEQ : (0 : ℚ) < E := Nat.cast_pos.mpr hE_pos
          have hneg : 1 - 2 / (p : ℚ) - 2 / (q : ℚ) < 0 := by
            by_contra hnonneg; push Not at hnonneg
            linarith [mul_nonneg hEQ.le hnonneg]
          have hsum : (1 : ℚ) / 2 < 1 / (p : ℚ) + 1 / (q : ℚ) := by
            ring_nf at hneg ⊢; linarith
          rw [div_add_div _ _ hpQ.ne' hqQ.ne',
            div_lt_div_iff₀ (by norm_num) (mul_pos hpQ hqQ)] at hsum
          have hnat : p * q < 2 * p + 2 * q := by
            exact_mod_cast (by linarith : (p : ℚ) * q < 2 * p + 2 * q)
          have hp5 : p ≤ 5 := by nlinarith
          have hq5 : q ≤ 5 := by nlinarith
          interval_cases p <;> interval_cases q
          · norm_num at hrh; have hE : E = 6 := by exact_mod_cast (by linarith : (E : ℚ) = 6)
            simp [hE]
          · norm_num at hrh; have hE : E = 12 := by exact_mod_cast (by linarith : (E : ℚ) = 12)
            simp [hE]
          · norm_num at hrh; have hE : E = 30 := by exact_mod_cast (by linarith : (E : ℚ) = 30)
            simp [hE]
          · norm_num at hrh; have hE : E = 12 := by exact_mod_cast (by linarith : (E : ℚ) = 12)
            simp [hE]
          · omega
          · omega
          · norm_num at hrh; have hE : E = 30 := by exact_mod_cast (by linarith : (E : ℚ) = 30)
            simp [hE]
          · omega
          · omega

/-- **Genus $1$ classification of finite regular 2-maps**: every regular permutation triple `t`
with `t.σ1 ^ 2 = 1` and `t.genus = 1` satisfies `t.σ1 ≠ 1`, has vertex-face order pair
$(p, q) \in \{(3, 6), (4, 4), (6, 3)\}$, and admits a surjective group homomorphism onto its
monodromy group from either $G_{4, 4}$ or $G_{6, 3}$. -/
theorem genus_one_regular_map_classification {d : ℕ} {t : TauCeti.PermutationTriple d}
    (ht : t.IsRegular) (h1 : t.σ1 ^ 2 = 1) (hg : t.genus = 1) :
    t.σ1 ≠ 1 ∧
      (orderOf t.σ0, orderOf t.σinf) ∈ ({(3, 6), (4, 4), (6, 3)} : Set (ℕ × ℕ)) ∧
      ((∃ φ : RegularPolyhedronQuotient 4 4 →* t.monodromyGroup, Function.Surjective φ) ∨
        (∃ ψ : RegularPolyhedronQuotient 6 3 →* t.monodromyGroup, Function.Surjective ψ)) := by
  have hne : t.σ1 ≠ 1 := fun heq ↦ by have := genus_eq_zero_of_sigma1_eq_one ht heq; omega
  have hrh := (riemann_hurwitz_regular_map ht h1 hne).2
  set p := orderOf t.σ0; set q := orderOf t.σinf; set E := regularMapEdgeCount t
  rw [hg, Nat.cast_one, mul_one, sub_self] at hrh
  have hp_pos := orderOf_pos t.σ0; have hq_pos := orderOf_pos t.σinf
  have hd_pos := Nat.pos_of_ne_zero ht.isConnected.ne_zero
  have hd_eq := degree_eq_two_mul_regularMapEdgeCount ht h1 hne
  have hE_pos : 0 < E := by omega
  have hzero : 1 - 2 / (p : ℚ) - 2 / (q : ℚ) = 0 :=
    (mul_eq_zero.mp hrh.symm).resolve_left (Nat.cast_ne_zero.mpr hE_pos.ne')
  have hpQ : (0 : ℚ) < p := Nat.cast_pos.mpr hp_pos
  have hqQ : (0 : ℚ) < q := Nat.cast_pos.mpr hq_pos
  have hsum : (1 : ℚ) / 2 = 1 / (p : ℚ) + 1 / (q : ℚ) := by ring_nf at hzero ⊢; linarith
  rw [div_add_div _ _ hpQ.ne' hqQ.ne', div_eq_div_iff (by norm_num) (mul_pos hpQ hqQ).ne'] at hsum
  have hnat : p * q = 2 * p + 2 * q := by
    exact_mod_cast (by linarith : (p : ℚ) * q = 2 * p + 2 * q)
  have hp3 : 3 ≤ p := by nlinarith
  have hq3 : 3 ≤ q := by nlinarith
  have hp6 : p ≤ 6 := by nlinarith
  have hq6 : q ≤ 6 := by nlinarith
  have hmem : (p, q) ∈ ({(3, 6), (4, 4), (6, 3)} : Set (ℕ × ℕ)) := by
    interval_cases p <;> interval_cases q <;> first | omega | decide
  refine ⟨hne, hmem, ?_⟩
  have hsurj_of_pow (a c : ℕ) (ha : t.σ0 ^ a = 1) (hc : t.σinf ^ c = 1) :
      ∃ φ : RegularPolyhedronQuotient a c →* t.monodromyGroup, Function.Surjective φ := by
    let ρ := TauCeti.TriangleGroup.toPerm t ha h1 hc
    let eRange := MulEquiv.subgroupCongr (TauCeti.TriangleGroup.range_toPerm t ha h1 hc)
    exact ⟨eRange.toMonoidHom.comp
      (ρ.rangeRestrict.comp (regularPolyhedronQuotientEquivTriangle a c).toMonoidHom),
      eRange.surjective.comp
        (ρ.rangeRestrict_surjective.comp (regularPolyhedronQuotientEquivTriangle a c).surjective)⟩
  rcases hmem with hpair | hpair | hpair <;> obtain ⟨hp_eq, hq_eq⟩ := Prod.mk.inj hpair
  · right
    have h3 : t.σ0 ^ 3 = 1 := by dsimp [p] at hp_eq; rw [← hp_eq, pow_orderOf_eq_one]
    have h6 : t.σinf ^ 6 = 1 := by dsimp [q] at hq_eq; rw [← hq_eq, pow_orderOf_eq_one]
    obtain ⟨φ₀, hφ₀⟩ := hsurj_of_pow 3 6 h3 h6
    exact ⟨φ₀.comp (regularPolyhedronQuotientSwap 6 3).toMonoidHom,
      hφ₀.comp (regularPolyhedronQuotientSwap 6 3).surjective⟩
  · left
    have h4a : t.σ0 ^ 4 = 1 := by dsimp [p] at hp_eq; rw [← hp_eq, pow_orderOf_eq_one]
    have h4c : t.σinf ^ 4 = 1 := by dsimp [q] at hq_eq; rw [← hq_eq, pow_orderOf_eq_one]
    exact hsurj_of_pow 4 4 h4a h4c
  · right
    have h6 : t.σ0 ^ 6 = 1 := by dsimp [p] at hp_eq; rw [← hp_eq, pow_orderOf_eq_one]
    have h3 : t.σinf ^ 3 = 1 := by dsimp [q] at hq_eq; rw [← hq_eq, pow_orderOf_eq_one]
    exact hsurj_of_pow 6 3 h6 h3

end RiemannHurwitzAndClassifications

section SquareGridGroup

/-- Witness that `(2, 4, 4)` is a Euclidean signature. -/
theorem isEuclideanSignature_two_four_four : TauCeti.IsEuclideanSignature 2 4 4 :=
  (TauCeti.isEuclideanSignature_rows_iff 2 4 4).mpr (Or.inr (Or.inl rfl))

/-- The $k \times k$ square-grid torus group
$(\mathbb{Z}/k\mathbb{Z})^2 \rtimes (\mathbb{Z}/4\mathbb{Z})$ obtained by reducing the $(2, 4, 4)$
Euclidean wallpaper action modulo $k$. -/
abbrev SquareGridGroup (k : ℕ) : Type :=
  Multiplicative (ZMod k × ZMod k) ⋊[TauCeti.TriangleGroup.wallpaperModActOfEuclidean
    isEuclideanSignature_two_four_four k]
      Multiplicative (ZMod (Nat.lcm (Nat.lcm 2 4) 4))

/-- Exact cardinality $|(\mathbb{Z}/k\mathbb{Z})^2 \rtimes (\mathbb{Z}/4\mathbb{Z})| = 4 k^2$. -/
@[grind =] theorem natCard_squareGridGroup (k : ℕ) :
    Nat.card (SquareGridGroup k) = 4 * k ^ 2 := by
  have hlcm : Nat.lcm (Nat.lcm 2 4) 4 = 4 := by decide
  exact (TauCeti.TriangleGroup.natCard_torusSemidirect isEuclideanSignature_two_four_four k).trans
    (by rw [hlcm])
/-- For $0 < k$, `SquareGridGroup k` is finite. -/
theorem finite_squareGridGroup {k : ℕ} (hk : 0 < k) : Finite (SquareGridGroup k) :=
  TauCeti.TriangleGroup.finite_torusSemidirect_of_pos isEuclideanSignature_two_four_four hk

/-- Surjective quotient homomorphism $G_{4, 4} \twoheadrightarrow \mathrm{SquareGridGroup}(k)$
composing $G_{4, 4} \simeq^* \Delta(4, 2, 4) \simeq^* \Delta(2, 4, 4)$ with the modulo-$k$ torus
quotient. -/
def squareGridQuotientHom (k : ℕ) : RegularPolyhedronQuotient 4 4 →* SquareGridGroup k :=
  (TauCeti.TriangleGroup.torusQuotientHom isEuclideanSignature_two_four_four k).comp
    ((TauCeti.TriangleGroup.swapXY 4 2 4).toMonoidHom.comp
      (regularPolyhedronQuotientEquivTriangle 4 4).toMonoidHom)
/-- For every $k : \mathbb{N}$, `squareGridQuotientHom k` is surjective. -/
theorem squareGridQuotientHom_surjective (k : ℕ) :
    Function.Surjective (squareGridQuotientHom k) :=
  (TauCeti.TriangleGroup.torusQuotientHom_surjective isEuclideanSignature_two_four_four k).comp
    ((TauCeti.TriangleGroup.swapXY 4 2 4).surjective.comp
      (regularPolyhedronQuotientEquivTriangle 4 4).surjective)

/-- Surjective triangle-group homomorphism $\Delta(4, 2, 4) \twoheadrightarrow
\mathrm{SquareGridGroup}(k)$ sending $(x, y, z)$ to the vertex, edge, and face rotations of the
$k \times k$ square grid on the torus. -/
def triangleToSquareGridHom (k : ℕ) : TauCeti.TriangleGroup 4 2 4 →* SquareGridGroup k :=
  (TauCeti.TriangleGroup.torusQuotientHom isEuclideanSignature_two_four_four k).comp
    (TauCeti.TriangleGroup.swapXY 4 2 4).toMonoidHom
/-- `triangleToSquareGridHom k` is surjective for every $k : \mathbb{N}$. -/
theorem triangleToSquareGridHom_surjective (k : ℕ) :
    Function.Surjective (triangleToSquareGridHom k) :=
  (TauCeti.TriangleGroup.torusQuotientHom_surjective isEuclideanSignature_two_four_four k).comp
    (TauCeti.TriangleGroup.swapXY 4 2 4).surjective

private theorem index_ker_triangleToSquareGridHom (k : ℕ) :
    (triangleToSquareGridHom k).ker.index = 4 * k ^ 2 := by
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr (triangleToSquareGridHom_surjective k),
    Subgroup.card_top, natCard_squareGridGroup]

private noncomputable def squareGridCosetEquiv {k : ℕ} (hk : 0 < k) :
    TauCeti.TriangleGroup 4 2 4 ⧸ (triangleToSquareGridHom k).ker ≃ Fin (4 * k ^ 2) := by
  have hcard : Nat.card (TauCeti.TriangleGroup 4 2 4 ⧸ (triangleToSquareGridHom k).ker) =
      4 * k ^ 2 :=
    (Subgroup.index_eq_card _).symm.trans (index_ker_triangleToSquareGridHom k)
  have hpos : 0 < 4 * k ^ 2 := by positivity
  have : Finite (TauCeti.TriangleGroup 4 2 4 ⧸ (triangleToSquareGridHom k).ker) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact hpos.ne')
  exact Finite.equivFinOfCardEq hcard

/-- Canonical $k \times k$ square-grid regular map of degree $4 k^2$ for $0 < k$, constructed as
the coset triple of $\ker(\Delta(4, 2, 4) \twoheadrightarrow \mathrm{SquareGridGroup}(k))$. -/
noncomputable def squareGridRegularMap {k : ℕ} (hk : 0 < k) :
    TauCeti.PermutationTriple (4 * k ^ 2) :=
  TauCeti.TriangleGroup.cosetTriple (triangleToSquareGridHom k).ker (squareGridCosetEquiv hk)
/-- For $0 < k$, `squareGridRegularMap hk` is a regular permutation triple. -/
theorem isRegular_squareGridRegularMap {k : ℕ} (hk : 0 < k) :
    (squareGridRegularMap hk).IsRegular := by
  rw [squareGridRegularMap, TauCeti.TriangleGroup.isRegular_cosetTriple_iff]
  exact (triangleToSquareGridHom k).normal_ker

private noncomputable abbrev squareGridToPerm {k : ℕ} (hk : 0 < k) :
    TauCeti.TriangleGroup 4 2 4 →* Equiv.Perm (Fin (4 * k ^ 2)) :=
  TauCeti.TriangleGroup.toPerm (squareGridRegularMap hk)
    (TauCeti.TriangleGroup.cosetTriple_σ0_pow (triangleToSquareGridHom k).ker
      (squareGridCosetEquiv hk))
    (TauCeti.TriangleGroup.cosetTriple_σ1_pow (triangleToSquareGridHom k).ker
      (squareGridCosetEquiv hk))
    (TauCeti.TriangleGroup.cosetTriple_σinf_pow (triangleToSquareGridHom k).ker
      (squareGridCosetEquiv hk))

/-- The monodromy group of `squareGridRegularMap hk` is isomorphic to `SquareGridGroup k`. -/
noncomputable def monodromyGroupSquareGridEquiv {k : ℕ} (hk : 0 < k) :
    (squareGridRegularMap hk).monodromyGroup ≃* SquareGridGroup k :=
  have hker := TauCeti.TriangleGroup.ker_toPerm_cosetTriple_of_normal
    (triangleToSquareGridHom k).ker (squareGridCosetEquiv hk)
  ((MulEquiv.subgroupCongr (TauCeti.TriangleGroup.range_toPerm _ _ _ _)).symm.trans
    (QuotientGroup.quotientKerEquivRange (squareGridToPerm hk)).symm).trans
    ((QuotientGroup.quotientMulEquivOfEq hker).trans
      (QuotientGroup.quotientKerEquivOfSurjective (triangleToSquareGridHom k)
        (triangleToSquareGridHom_surjective k)))

private theorem monodromyGroupSquareGridEquiv_apply_toPerm {k : ℕ} (hk : 0 < k)
    (g : TauCeti.TriangleGroup 4 2 4)
    (hg : squareGridToPerm hk g ∈ (squareGridRegularMap hk).monodromyGroup) :
    monodromyGroupSquareGridEquiv hk ⟨_, hg⟩ = triangleToSquareGridHom k g := by
  have hmem : (⟨squareGridToPerm hk g, hg⟩ : (squareGridRegularMap hk).monodromyGroup) =
      MulEquiv.subgroupCongr (TauCeti.TriangleGroup.range_toPerm _ _ _ _)
        (QuotientGroup.quotientKerEquivRange (squareGridToPerm hk) (QuotientGroup.mk g)) := by
    ext1; rfl
  rw [hmem]
  change (QuotientGroup.quotientKerEquivOfSurjective (triangleToSquareGridHom k)
    (triangleToSquareGridHom_surjective k))
      ((QuotientGroup.quotientMulEquivOfEq _)
        ((QuotientGroup.quotientKerEquivRange (squareGridToPerm hk)).symm
          ((MulEquiv.subgroupCongr _).symm
            ((MulEquiv.subgroupCongr _)
              ((QuotientGroup.quotientKerEquivRange (squareGridToPerm hk))
                (QuotientGroup.mk g)))))) =
    triangleToSquareGridHom k g
  rw [MulEquiv.symm_apply_apply, MulEquiv.symm_apply_apply]; rfl

private theorem orderOf_squareGridRegularMap_gen {k m : ℕ} (hk : 0 < k)
    (g : TauCeti.TriangleGroup 4 2 4) (σ : Equiv.Perm (Fin (4 * k ^ 2)))
    (hpow : σ ^ m = 1) (hmemσ : σ ∈ (squareGridRegularMap hk).monodromyGroup)
    (htoPerm : squareGridToPerm hk g = σ)
    (r : ZMod (Nat.lcm (Nat.lcm 2 4) 4)) (hord : addOrderOf r = m)
    (hright : (SemidirectProduct.rightHom : SquareGridGroup k →*
        Multiplicative (ZMod (Nat.lcm (Nat.lcm 2 4) 4))) (triangleToSquareGridHom k g) =
      (Multiplicative.ofAdd r)⁻¹) :
    orderOf σ = m := by
  have himg : orderOf (triangleToSquareGridHom k g) = orderOf σ := by
    rw [← monodromyGroupSquareGridEquiv_apply_toPerm hk g (htoPerm ▸ hmemσ),
      MulEquiv.orderOf_eq, Subgroup.orderOf_mk, htoPerm]
  have hdvd := orderOf_map_dvd (SemidirectProduct.rightHom : SquareGridGroup k →*
    Multiplicative (ZMod (Nat.lcm (Nat.lcm 2 4) 4))) (triangleToSquareGridHom k g)
  rw [hright, orderOf_inv, orderOf_ofAdd_eq_addOrderOf, hord, himg] at hdvd
  exact Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hpow) hdvd

/-- Vertex monodromy order of `squareGridRegularMap hk` is $4$. -/
@[simp, grind =] theorem orderOf_squareGridRegularMap_sigma0 {k : ℕ} (hk : 0 < k) :
    orderOf (squareGridRegularMap hk).σ0 = 4 :=
  orderOf_squareGridRegularMap_gen hk (TauCeti.TriangleGroup.x 4 2 4) _
    (TauCeti.TriangleGroup.cosetTriple_σ0_pow _ _)
    (squareGridRegularMap hk).σ0_mem_monodromyGroup
    (TauCeti.TriangleGroup.toPerm_x _ _ _ _) 1
    (by rw [ZMod.addOrderOf_one]; decide) (by simp [triangleToSquareGridHom]; rfl)

/-- Edge monodromy order of `squareGridRegularMap hk` is $2$. -/
@[simp, grind =] theorem orderOf_squareGridRegularMap_sigma1 {k : ℕ} (hk : 0 < k) :
    orderOf (squareGridRegularMap hk).σ1 = 2 :=
  orderOf_squareGridRegularMap_gen hk (TauCeti.TriangleGroup.y 4 2 4) _
    (TauCeti.TriangleGroup.cosetTriple_σ1_pow _ _)
    (squareGridRegularMap hk).σ1_mem_monodromyGroup
    (TauCeti.TriangleGroup.toPerm_y _ _ _ _) ((2 : ℕ) : ZMod _)
    (by rw [ZMod.addOrderOf_coe' _ (by decide)]; decide) (by simp [triangleToSquareGridHom]; rfl)

/-- Face monodromy order of `squareGridRegularMap hk` is $4$. -/
@[simp, grind =] theorem orderOf_squareGridRegularMap_sigmainf {k : ℕ} (hk : 0 < k) :
    orderOf (squareGridRegularMap hk).σinf = 4 :=
  orderOf_squareGridRegularMap_gen hk (TauCeti.TriangleGroup.z 4 2 4) _
    (TauCeti.TriangleGroup.cosetTriple_σinf_pow _ _)
    (squareGridRegularMap hk).σinf_mem_monodromyGroup
    (TauCeti.TriangleGroup.toPerm_z _ _ _ _) 1
    (by rw [ZMod.addOrderOf_one]; decide) (by simp [triangleToSquareGridHom]; rfl)

/-- For every $k > 0$, the canonical $k \times k$ square-grid regular map of degree $4 k^2$ has
genus $1$. -/
@[simp, grind =] theorem genus_squareGridRegularMap {k : ℕ} (hk : 0 < k) :
    (squareGridRegularMap hk).genus = 1 := by
  have ht := isRegular_squareGridRegularMap hk
  have hb := TauCeti.TriangleGroup.cosetTriple_σ1_pow (triangleToSquareGridHom k).ker
    (squareGridCosetEquiv hk)
  have hne : (squareGridRegularMap hk).σ1 ≠ 1 := fun h1 ↦ by
    have hord := orderOf_squareGridRegularMap_sigma1 hk; rw [h1, orderOf_one] at hord; omega
  have hrh := (riemann_hurwitz_regular_map ht hb hne).2
  rw [orderOf_squareGridRegularMap_sigma0 hk, orderOf_squareGridRegularMap_sigmainf hk] at hrh
  exact_mod_cast (by norm_num at hrh; linarith : ((squareGridRegularMap hk).genus : ℚ) = 1)

end SquareGridGroup

end Papers.arxiv_2304_03345

end
