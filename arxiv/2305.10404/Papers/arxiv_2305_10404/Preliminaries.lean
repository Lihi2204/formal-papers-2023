module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Om Prakash, Shikha Patel, Habibul Islam,
   "$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes",
   arXiv:2305.10404 (v1), https://arxiv.org/abs/2305.10404. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.CyclicCode
public import PaperLib.InformationTheory.Coding.SingletonBound
public import Mathlib.RingTheory.AdjoinRoot
public import TauCeti.InformationTheory.Coding.Duality
public import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance

/-!
# Preliminaries: Classical Linear Codes and Mixed-Alphabet $\mathbb{F}_q\mathcal{R}$-Linear Codes

Formalization of Section 2 (Preliminaries) of Om Prakash, Shikha Patel, and Habibul Islam,
*"$\mathbb{F}_q\mathcal{R}$-skew cyclic codes and their application to quantum codes"*
(`arXiv:2305.10404v1`):

1. **Classical linear codes over $\mathbb{F}_q$**: linear codes of length $n$ over a field $F$
   (`TauCeti.LinearCode F (Fin n)`), Hamming weight (`TauCeti.hammingNorm`), Hamming distance
   (`TauCeti.hammingDist`), minimum Hamming distance (`Set.hammingMinDist`), Euclidean inner
   product (`dotProduct`), dual code (`Submodule.euclideanDual`), self-orthogonal and self-dual
   codes (`Submodule.IsSelfOrthogonal`, `Submodule.IsSelfDual`), the Singleton bound
   $d \le n - k + 1$, Maximum Distance Separable (`TauCeti.IsMDS`), almost MDS (`IsAlmostMDS`),
   and distance-optimal (`IsOptimalLinearCode`) predicates.
2. **The finite commutative non-chain ring $\mathcal{R} = \mathbb{F}_q[u]/\langle u^2 - u\rangle$**:
   the ring carrier `IdempRing R` representing $R + u R$ with $u^2 = u$, its `CommRing`,
   `Algebra R`, `Fintype` ($\lvert\mathcal{R}\rvert = q^2$), and `CharP` instances, the explicit
   $R$-algebra isomorphism `IdempRing.equivAdjoinRoot : IdempRing R ≃ₐ[R] AdjoinRoot (X^2 - X)`,
   orthogonal idempotents $\xi_1 = 1 - u$ and $\xi_2 = u$ satisfying $\xi_i^2 = \xi_i$,
   $\xi_1 \xi_2 = 0$, and $\xi_1 + \xi_2 = 1$, the Chinese Remainder decomposition isomorphism
   `IdempRing.equivProd : IdempRing R ≃ₐ[R] R × R` sending $a + u b = \xi_1 a + \xi_2 (a + b)$ to
   $(a, a + b)$, the unit characterization $a + u b \in \mathcal{R}^\times \iff a \in R^\times \land
   a + b \in R^\times$, and the non-chain ideal structure with incomparable maximal ideals
   $\langle u \rangle$ and $\langle 1 - u \rangle$.
3. **Linear codes over $\mathcal{R}$ and component codes $\mathcal{C}_1, \mathcal{C}_2$**:
   $\mathcal{R}$-linear codes `Submodule (IdempRing R) (Fin n → IdempRing R)`, sum $B_1 \oplus B_2$
   and direct product $B_1 \otimes B_2$, component codes
   $\mathcal{C}_1 = \{\mathbf{a} \in R^n \mid \exists \mathbf{b}, \mathbf{a} + u\mathbf{b} \in
   \mathcal{C}\}$ and
   $\mathcal{C}_2 = \{\mathbf{a} + \mathbf{b} \in R^n \mid \mathbf{a} + u\mathbf{b} \in
   \mathcal{C}\}$, unique decomposition $\mathcal{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2
   \mathcal{C}_2$, explicit coordinate scalar multiplication formula, and componentwise Euclidean
   duality $\mathcal{C}^\perp = \xi_1 \mathcal{C}_1^\perp \oplus \xi_2 \mathcal{C}_2^\perp$.
4. **Mixed-alphabet $\mathbb{F}_q\mathcal{R}$-linear codes of length $(\alpha, \beta)$**:
   the ring homomorphism $\eta : \mathcal{R} \to+* R$ defined by $\eta(a + u b) = a$, the induced
   $\mathcal{R}$-module action $s * (x, y) = (\eta(s) x, s y)$ on $R \times \mathcal{R}$ and
   $R^\alpha \times \mathcal{R}^\beta$, $\mathbb{F}_q\mathcal{R}$-linear codes (`MixedLinearCode`),
   the $\mathcal{R}$-valued inner product
   $l \cdot l' = u \sum_{i=0}^{\alpha-1} x_i x'_i + \sum_{j=0}^{\beta-1} y_j y'_j$, and the dual
   code $\mathcal{C}^\perp$ (`mixedDual`).

## Main declarations

* `Papers.arxiv_2305_10404.HasCodeParameters`, `Papers.arxiv_2305_10404.singleton_bound`,
  `Papers.arxiv_2305_10404.IsAlmostMDS`, `Papers.arxiv_2305_10404.IsOptimalLinearCode`.
* `Papers.arxiv_2305_10404.IdempRing`, `Papers.arxiv_2305_10404.IdempRing.u`,
  `Papers.arxiv_2305_10404.IdempRing.xi1`, `Papers.arxiv_2305_10404.IdempRing.xi2`,
  `Papers.arxiv_2305_10404.IdempRing.equivProd`,
  `Papers.arxiv_2305_10404.IdempRing.equivAdjoinRoot`,
  `Papers.arxiv_2305_10404.IdempRing.isUnit_iff`,
  `Papers.arxiv_2305_10404.IdempRing.eta`.
* `Papers.arxiv_2305_10404.ringCodeComp1`, `Papers.arxiv_2305_10404.ringCodeComp2`,
  `Papers.arxiv_2305_10404.ringCodeFromComps`,
  `Papers.arxiv_2305_10404.ringCode_eq_ringCodeFromComps`,
  `Papers.arxiv_2305_10404.euclideanDual_ringCodeFromComps`.
* `Papers.arxiv_2305_10404.MixedWord`, `Papers.arxiv_2305_10404.MixedLinearCode`,
  `Papers.arxiv_2305_10404.mixedInner`, `Papers.arxiv_2305_10404.mixedDual`,
  `Papers.arxiv_2305_10404.mem_mixedDual_iff_dotProduct_eq_zero`,
  `Papers.arxiv_2305_10404.mixedProjAlpha`, `Papers.arxiv_2305_10404.mixedProjBeta`,
  `Papers.arxiv_2305_10404.mixedCodeProd`, `Papers.arxiv_2305_10404.IsSeparableMixedCode`,
  `Papers.arxiv_2305_10404.mixedDual_eq_mixedCodeProd`,
  `Papers.arxiv_2305_10404.IdempRing.liftEnd`, `Papers.arxiv_2305_10404.IdempRing.liftAut`,
  `Papers.arxiv_2305_10404.skewShift`, `Papers.arxiv_2305_10404.IsSkewCyclicCode`,
  `Papers.arxiv_2305_10404.mixedSkewShift`, `Papers.arxiv_2305_10404.IsMixedSkewCyclicCode`.

## Source correspondence

* `Quantum_codes_from_FqR-skew_cyclic_codes.tex`:
  * Section 2, lines 100–107 (classical linear codes, Hamming distance, Euclidean dual, Singleton
    bound, MDS, almost MDS, optimal codes).
  * Section 2, lines 108–123 (the ring $\mathcal{R} = \mathbb{F}_q[u]/\langle u^2 - u\rangle$,
    idempotents $\xi_1, \xi_2$, units, component codes $\mathcal{C}_1, \mathcal{C}_2$).
  * Section 2, lines 129–132 (automorphism $\theta$, Definition 2 of skew cyclic codes).
  * Section 2, lines 144–154 (homomorphism $\eta$, scalar multiplication $*$, Definition 3 of
    $\mathbb{F}_q\mathcal{R}$-linear codes, inner product $l \cdot l'$, and dual code
    $\mathcal{C}^\perp$).
  * Section 3, lines 160–162 (Definition 4 of $\mathbb{F}_q\mathcal{R}$-skew cyclic codes) and
    lines 239–244 (Definition 5 of separable codes).
-/

@[expose] public section

open Matrix Polynomial TauCeti

namespace Papers.arxiv_2305_10404

/-! ### 1. Classical linear codes over a field, Singleton bound, MDS, almost MDS, optimal codes -/

section ClassicalCodes

variable {F : Type*} [Field F] [DecidableEq F]

/-- A linear code `C` of length `n` over `F` has parameters `[n, k, d]` when its dimension is `k`
and its minimum Hamming distance is `d`. -/
def HasCodeParameters {n : ℕ} (C : LinearCode F (Fin n)) (k d : ℕ) : Prop :=
  Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d

/-- Definitional unfolding of `HasCodeParameters`. -/
theorem hasCodeParameters_def {n : ℕ} (C : LinearCode F (Fin n)) (k d : ℕ) :
    HasCodeParameters C k d ↔
      Module.finrank F C = k ∧ (C : Set (Fin n → F)).hammingMinDist = d :=
  Iff.rfl

/-- **Singleton bound** (Section 2, line 105): for any nonzero linear code `C` of length `n`,
dimension `k`, and minimum Hamming distance `d`, one has `d ≤ n - k + 1` (equivalently
`k + d ≤ n + 1`). -/
theorem singleton_bound {n : ℕ} {C : LinearCode F (Fin n)} (hC : C ≠ ⊥) :
    (C : Set (Fin n → F)).hammingMinDist ≤ n - Module.finrank F C + 1 := by
  have h := TauCeti.finrank_add_hammingMinDist_le_card_add_one hC
  have hle : Module.finrank F C ≤ n := by
    simpa [Module.finrank_fintype_fun_eq_card] using Submodule.finrank_le C
  rw [Fintype.card_fin] at h
  omega

/-- A nonzero linear code `C` of length `n` over `F` is *almost MDS* (Section 2, line 106) if
its minimum Hamming distance is one unit less than the Singleton MDS bound, i.e.,
`Module.finrank F C + (C : Set (Fin n → F)).hammingMinDist = n`. -/
def IsAlmostMDS {n : ℕ} (C : LinearCode F (Fin n)) : Prop :=
  C ≠ ⊥ ∧ Module.finrank F C + (C : Set (Fin n → F)).hammingMinDist = n

/-- Definitional unfolding of `IsAlmostMDS`. -/
theorem isAlmostMDS_def {n : ℕ} (C : LinearCode F (Fin n)) :
    IsAlmostMDS C ↔
      C ≠ ⊥ ∧ Module.finrank F C + (C : Set (Fin n → F)).hammingMinDist = n :=
  Iff.rfl

/-- For an almost MDS code of length `n`, the minimum distance equals `n - finrank F C`. -/
theorem IsAlmostMDS.hammingMinDist_eq {n : ℕ} {C : LinearCode F (Fin n)} (hC : IsAlmostMDS C) :
    (C : Set (Fin n → F)).hammingMinDist = n - Module.finrank F C := by
  have := hC.2
  omega

/-- An almost MDS code is not MDS. -/
theorem IsAlmostMDS.not_isMDS {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : IsAlmostMDS C) : ¬ TauCeti.IsMDS C := by
  intro hmds
  have h1 := ((TauCeti.isMDS_def C).mp hmds).2
  rw [Fintype.card_fin] at h1
  have h2 := hC.2
  omega

/-- A linear code `C` of length `n` over `F` is *optimal* (Section 2, line 107) if it has the
highest possible minimum Hamming distance among all linear codes of the same length `n` and
dimension `Module.finrank F C`. -/
def IsOptimalLinearCode {n : ℕ} (C : LinearCode F (Fin n)) : Prop :=
  ∀ D : LinearCode F (Fin n), Module.finrank F D = Module.finrank F C →
    (D : Set (Fin n → F)).hammingMinDist ≤ (C : Set (Fin n → F)).hammingMinDist

/-- Definitional unfolding of `IsOptimalLinearCode`. -/
theorem isOptimalLinearCode_def {n : ℕ} (C : LinearCode F (Fin n)) :
    IsOptimalLinearCode C ↔
      ∀ D : LinearCode F (Fin n), Module.finrank F D = Module.finrank F C →
        (D : Set (Fin n → F)).hammingMinDist ≤ (C : Set (Fin n → F)).hammingMinDist :=
  Iff.rfl

/-- Every MDS linear code is distance-optimal for its length and dimension. -/
theorem IsMDS.isOptimalLinearCode {n : ℕ} {C : LinearCode F (Fin n)}
    (hC : TauCeti.IsMDS C) : IsOptimalLinearCode C := by
  intro D hdim
  obtain ⟨hC0, hCe⟩ := (TauCeti.isMDS_def C).mp hC
  have hntC : Nontrivial C := Submodule.nontrivial_iff_ne_bot.mpr hC0
  have hpos : 0 < Module.finrank F C := Module.finrank_pos
  have hntD : Nontrivial D := Module.finrank_pos_iff.mp (hdim.symm ▸ hpos)
  have hD0 : D ≠ ⊥ := Submodule.nontrivial_iff_ne_bot.mp hntD
  have hD := TauCeti.finrank_add_hammingMinDist_le_card_add_one hD0
  rw [Fintype.card_fin] at hD hCe
  omega

end ClassicalCodes

/-! ### 2. The finite commutative non-chain ring $\mathcal{R} = R[u]/\langle u^2 - u\rangle$ -/

/-- The commutative ring $\mathcal{R} = R + u R = R[u]/\langle u^2 - u\rangle$ with $u^2 = u$
(Section 2, line 108). An element `⟨a, b⟩ : IdempRing R` represents $a + u b$ with $a, b \in R$. -/
@[ext]
structure IdempRing (R : Type*) where
  /-- The constant component $a \in R$ of $a + u b \in \mathcal{R}$. -/
  fst : R
  /-- The $u$-component $b \in R$ of $a + u b \in \mathcal{R}$. -/
  snd : R
  deriving DecidableEq

namespace IdempRing

section Fintype

variable {R : Type*}

/-- Equivalence of `IdempRing R` with `R × R` on raw `(fst, snd)` coordinates. -/
def rawEquivProd : IdempRing R ≃ R × R where
  toFun x := (x.fst, x.snd)
  invFun p := ⟨p.1, p.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFintype [Fintype R] : Fintype (IdempRing R) :=
  Fintype.ofEquiv (R × R) rawEquivProd.symm

/-- The ring $\mathcal{R} = \mathbb{F}_q + u\mathbb{F}_q$ has $q^2$ elements (Section 2,
line 108). -/
@[simp]
theorem card_idempRing [Fintype R] : Fintype.card (IdempRing R) = Fintype.card R ^ 2 := by
  rw [Fintype.card_congr rawEquivProd, Fintype.card_prod, sq]

end Fintype

section CommRing

variable {R : Type*} [CommRing R]

instance instZero : Zero (IdempRing R) := ⟨⟨0, 0⟩⟩
instance instOne : One (IdempRing R) := ⟨⟨1, 0⟩⟩
instance instAdd : Add (IdempRing R) := ⟨fun x y ↦ ⟨x.fst + y.fst, x.snd + y.snd⟩⟩
instance instNeg : Neg (IdempRing R) := ⟨fun x ↦ ⟨-x.fst, -x.snd⟩⟩
instance instSub : Sub (IdempRing R) := ⟨fun x y ↦ ⟨x.fst - y.fst, x.snd - y.snd⟩⟩
instance instMul : Mul (IdempRing R) :=
  ⟨fun x y ↦ ⟨x.fst * y.fst, x.fst * y.snd + x.snd * y.fst + x.snd * y.snd⟩⟩
instance instSMulNat : SMul ℕ (IdempRing R) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instSMulInt : SMul ℤ (IdempRing R) := ⟨fun n x ↦ ⟨n • x.fst, n • x.snd⟩⟩
instance instNatCast : NatCast (IdempRing R) := ⟨fun n ↦ ⟨n, 0⟩⟩
instance instIntCast : IntCast (IdempRing R) := ⟨fun n ↦ ⟨n, 0⟩⟩

@[simp, grind =] theorem zero_fst : (0 : IdempRing R).fst = 0 := rfl
@[simp, grind =] theorem zero_snd : (0 : IdempRing R).snd = 0 := rfl
@[simp, grind =] theorem one_fst : (1 : IdempRing R).fst = 1 := rfl
@[simp, grind =] theorem one_snd : (1 : IdempRing R).snd = 0 := rfl
@[simp, grind =] theorem add_fst (x y : IdempRing R) : (x + y).fst = x.fst + y.fst := rfl
@[simp, grind =] theorem add_snd (x y : IdempRing R) : (x + y).snd = x.snd + y.snd := rfl
@[simp, grind =] theorem neg_fst (x : IdempRing R) : (-x).fst = -x.fst := rfl
@[simp, grind =] theorem neg_snd (x : IdempRing R) : (-x).snd = -x.snd := rfl
@[simp, grind =] theorem sub_fst (x y : IdempRing R) : (x - y).fst = x.fst - y.fst := rfl
@[simp, grind =] theorem sub_snd (x y : IdempRing R) : (x - y).snd = x.snd - y.snd := rfl
@[simp, grind =] theorem mul_fst (x y : IdempRing R) : (x * y).fst = x.fst * y.fst := rfl
@[simp, grind =] theorem mul_snd (x y : IdempRing R) :
    (x * y).snd = x.fst * y.snd + x.snd * y.fst + x.snd * y.snd := rfl
@[simp, grind =] theorem nsmul_fst (n : ℕ) (x : IdempRing R) : (n • x).fst = n • x.fst := rfl
@[simp, grind =] theorem nsmul_snd (n : ℕ) (x : IdempRing R) : (n • x).snd = n • x.snd := rfl
@[simp, grind =] theorem zsmul_fst (n : ℤ) (x : IdempRing R) : (n • x).fst = n • x.fst := rfl
@[simp, grind =] theorem zsmul_snd (n : ℤ) (x : IdempRing R) : (n • x).snd = n • x.snd := rfl
@[simp, grind =] theorem natCast_fst (n : ℕ) : (n : IdempRing R).fst = n := rfl
@[simp, grind =] theorem natCast_snd (n : ℕ) : (n : IdempRing R).snd = 0 := rfl
@[simp, grind =] theorem intCast_fst (n : ℤ) : (n : IdempRing R).fst = n := rfl
@[simp, grind =] theorem intCast_snd (n : ℤ) : (n : IdempRing R).snd = 0 := rfl

instance instCommRing : CommRing (IdempRing R) where
  add_assoc x y z := by ext <;> simp [add_assoc]
  zero_add x := by ext <;> simp
  add_zero x := by ext <;> simp
  nsmul := (· • ·)
  nsmul_zero x := by ext <;> simp
  nsmul_succ n x := by ext <;> simp [add_mul]
  sub_eq_add_neg x y := by ext <;> simp [sub_eq_add_neg]
  zsmul := (· • ·)
  zsmul_zero' x := by ext <;> simp
  zsmul_succ' n x := by ext <;> simp [Nat.succ_eq_add_one, add_mul]
  zsmul_neg' n x := by ext <;> simp <;> ring
  neg_add_cancel x := by ext <;> simp
  add_comm x y := by ext <;> simp [add_comm]
  mul_assoc x y z := by ext <;> simp <;> ring
  one_mul x := by ext <;> simp
  mul_one x := by ext <;> simp
  zero_mul x := by ext <;> simp
  mul_zero x := by ext <;> simp
  left_distrib x y z := by ext <;> simp <;> ring
  right_distrib x y z := by ext <;> simp <;> ring
  mul_comm x y := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp

instance instSMul : SMul R (IdempRing R) := ⟨fun c x ↦ ⟨c * x.fst, c * x.snd⟩⟩

@[simp, grind =] theorem smul_fst (c : R) (x : IdempRing R) : (c • x).fst = c * x.fst := rfl
@[simp, grind =] theorem smul_snd (c : R) (x : IdempRing R) : (c • x).snd = c * x.snd := rfl

/-- The canonical scalar inclusion $R \to+* \mathcal{R}$ sending $a \mapsto a + u \cdot 0$. -/
def ofBase : R →+* IdempRing R where
  toFun a := ⟨a, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp, grind =] theorem ofBase_fst (a : R) : (ofBase a).fst = a := rfl
@[simp, grind =] theorem ofBase_snd (a : R) : (ofBase a).snd = 0 := rfl

instance instAlgebra : Algebra R (IdempRing R) where
  algebraMap := ofBase
  commutes' _ _ := mul_comm _ _
  smul_def' c x := by ext <;> simp [ofBase]

@[simp, grind =] theorem algebraMap_fst (a : R) : (algebraMap R (IdempRing R) a).fst = a := rfl
@[simp, grind =] theorem algebraMap_snd (a : R) : (algebraMap R (IdempRing R) a).snd = 0 := rfl

instance instNontrivial [Nontrivial R] : Nontrivial (IdempRing R) :=
  ⟨⟨0, 1, fun h ↦ zero_ne_one (congrArg fst h)⟩⟩

/-- The ring $\mathcal{R}$ has the same characteristic $p$ as $R$ (Section 2, line 108). -/
instance instCharP (p : ℕ) [CharP R p] : CharP (IdempRing R) p where
  cast_eq_zero_iff n := by
    rw [IdempRing.ext_iff, natCast_fst, natCast_snd, zero_fst, zero_snd, eq_self, and_true,
      CharP.cast_eq_zero_iff R p]

/-- The idempotent generator $u \in \mathcal{R}$ satisfying $u^2 = u$. -/
def u : IdempRing R := ⟨0, 1⟩

@[simp, grind =] theorem u_fst : (u : IdempRing R).fst = 0 := rfl
@[simp, grind =] theorem u_snd : (u : IdempRing R).snd = 1 := rfl

/-- The defining idempotent relation $u * u = u$ in $\mathcal{R}$. -/
@[simp]
theorem u_mul_u : (u : IdempRing R) * u = u := by ext <;> simp

/-- The defining idempotent relation $u^2 = u$ in $\mathcal{R}$ (Section 2, line 69). -/
@[simp]
theorem u_sq : (u : IdempRing R) ^ 2 = u := by rw [sq, u_mul_u]

/-- The first orthogonal idempotent $\xi_1 = 1 - u \in \mathcal{R}$ (Section 2, line 109). -/
def xi1 : IdempRing R := 1 - u

/-- The second orthogonal idempotent $\xi_2 = u \in \mathcal{R}$ (Section 2, line 110). -/
def xi2 : IdempRing R := u

@[simp, grind =] theorem xi1_fst : (xi1 : IdempRing R).fst = 1 := by simp [xi1]
@[simp, grind =] theorem xi1_snd : (xi1 : IdempRing R).snd = -1 := by simp [xi1]
@[simp, grind =] theorem xi2_fst : (xi2 : IdempRing R).fst = 0 := rfl
@[simp, grind =] theorem xi2_snd : (xi2 : IdempRing R).snd = 1 := rfl

/-- $\xi_1 = 1 - u$ is idempotent: $\xi_1 * \xi_1 = \xi_1$ (Section 2, line 110). -/
@[simp]
theorem xi1_mul_xi1 : (xi1 : IdempRing R) * xi1 = xi1 := by ext <;> simp

/-- $\xi_1^2 = \xi_1$ (Section 2, line 110). -/
@[simp]
theorem xi1_sq : (xi1 : IdempRing R) ^ 2 = xi1 := by rw [sq, xi1_mul_xi1]

/-- $\xi_2 = u$ is idempotent: $\xi_2 * \xi_2 = \xi_2$ (Section 2, line 110). -/
@[simp]
theorem xi2_mul_xi2 : (xi2 : IdempRing R) * xi2 = xi2 := by ext <;> simp

/-- $\xi_2^2 = \xi_2$ (Section 2, line 110). -/
@[simp]
theorem xi2_sq : (xi2 : IdempRing R) ^ 2 = xi2 := by rw [sq, xi2_mul_xi2]

/-- Orthogonality $\xi_1 \xi_2 = 0$ (Section 2, line 110). -/
@[simp]
theorem xi1_mul_xi2 : (xi1 : IdempRing R) * xi2 = 0 := by ext <;> simp

/-- Orthogonality $\xi_2 \xi_1 = 0$ (Section 2, line 110). -/
@[simp]
theorem xi2_mul_xi1 : (xi2 : IdempRing R) * xi1 = 0 := by ext <;> simp

/-- Completeness $\xi_1 + \xi_2 = 1$ (Section 2, line 110). -/
@[simp]
theorem xi1_add_xi2 : (xi1 : IdempRing R) + xi2 = 1 := by ext <;> simp

/-- The second idempotent coordinate $a + b$ of $a + u b = \xi_1 a + \xi_2 (a + b)$. -/
def idempSnd (x : IdempRing R) : R := x.fst + x.snd

theorem idempSnd_def (x : IdempRing R) : idempSnd x = x.fst + x.snd := rfl

@[simp, grind =]
theorem idempSnd_mk (a b : R) : idempSnd ⟨a, b⟩ = a + b := rfl

@[simp, grind =] theorem idempSnd_zero : idempSnd (0 : IdempRing R) = 0 := by simp [idempSnd]
@[simp, grind =] theorem idempSnd_one : idempSnd (1 : IdempRing R) = 1 := by simp [idempSnd]
@[simp, grind =] theorem idempSnd_add (x y : IdempRing R) :
    idempSnd (x + y) = idempSnd x + idempSnd y := by simp [idempSnd]; ring
@[simp, grind =] theorem idempSnd_neg (x : IdempRing R) :
    idempSnd (-x) = -idempSnd x := by simp [idempSnd]; ring
@[simp, grind =] theorem idempSnd_sub (x y : IdempRing R) :
    idempSnd (x - y) = idempSnd x - idempSnd y := by simp [idempSnd]; ring
@[simp, grind =] theorem idempSnd_mul (x y : IdempRing R) :
    idempSnd (x * y) = idempSnd x * idempSnd y := by simp [idempSnd]; ring
@[simp, grind =] theorem idempSnd_smul (c : R) (x : IdempRing R) :
    idempSnd (c • x) = c * idempSnd x := by simp [idempSnd]; ring
@[simp, grind =] theorem idempSnd_u : idempSnd (u : IdempRing R) = 1 := by simp [idempSnd]
@[simp, grind =] theorem idempSnd_xi1 : idempSnd (xi1 : IdempRing R) = 0 := by simp [idempSnd]
@[simp, grind =] theorem idempSnd_xi2 : idempSnd (xi2 : IdempRing R) = 1 := by simp [idempSnd]

/-- Every element of $\mathcal{R}$ is uniquely written in the $(1, u)$-basis as $a + u b$. -/
theorem eq_fst_add_u_smul_snd (x : IdempRing R) :
    x = algebraMap R (IdempRing R) x.fst + x.snd • u := by
  ext <;> simp

/-- Construct an element of $\mathcal{R}$ from its idempotent coordinates $(a_1, a_2)$ as
$\xi_1 a_1 + \xi_2 a_2 = a_1 + u (a_2 - a_1)$ (Section 2, line 111). -/
def ofIdemp (a₁ a₂ : R) : IdempRing R :=
  a₁ • xi1 + a₂ • xi2

@[simp, grind =]
theorem ofIdemp_fst (a₁ a₂ : R) : (ofIdemp a₁ a₂).fst = a₁ := by simp [ofIdemp]

@[simp, grind =]
theorem ofIdemp_snd (a₁ a₂ : R) : (ofIdemp a₁ a₂).snd = a₂ - a₁ := by
  simp [ofIdemp, sub_eq_add_neg, add_comm]

@[simp, grind =]
theorem ofIdemp_idempSnd (a₁ a₂ : R) : idempSnd (ofIdemp a₁ a₂) = a₂ := by
  simp [idempSnd]

/-- Every element $r = a + u b \in \mathcal{R}$ decomposes as $r = \xi_1 a + \xi_2 (a + b)$
(Section 2, lines 111–112). -/
theorem eq_ofIdemp (x : IdempRing R) : x = ofIdemp x.fst x.idempSnd := by
  ext <;> simp [idempSnd]

/-- Two elements of $\mathcal{R}$ are equal if and only if their idempotent coordinates `fst` and
`idempSnd` agree. -/
theorem ext_idemp {x y : IdempRing R} (h₁ : x.fst = y.fst) (h₂ : x.idempSnd = y.idempSnd) :
    x = y := by
  rw [eq_ofIdemp x, eq_ofIdemp y, h₁, h₂]

/-- Uniqueness of the idempotent decomposition $r = \xi_1 a_1 + \xi_2 a_2$ (Section 2, line 111). -/
theorem ofIdemp_inj {a₁ a₂ b₁ b₂ : R} (h : ofIdemp a₁ a₂ = ofIdemp b₁ b₂) :
    a₁ = b₁ ∧ a₂ = b₂ :=
  ⟨by simpa using congrArg fst h, by simpa using congrArg idempSnd h⟩

/-- Explicit scalar multiplication formula in $\mathcal{R}$ (Section 2, lines 118–123):
$(a + u b)(a_i + u b_i) = a a_i + u(b a_i + (b + a) b_i) = \xi_1 r + \xi_2 (r + t)$ where
$r = a a_i$ and $t = b a_i + b b_i + a b_i$. -/
theorem mul_mk_eq_ofIdemp (a b aᵢ bᵢ : R) :
    (⟨a, b⟩ : IdempRing R) * ⟨aᵢ, bᵢ⟩ =
      ofIdemp (a * aᵢ) (a * aᵢ + (b * aᵢ + b * bᵢ + a * bᵢ)) := by
  ext <;> simp; ring

/-- The Chinese Remainder $R$-algebra isomorphism $\mathcal{R} \simeq_R R \times R$ induced by
the orthogonal idempotents $\xi_1 = 1 - u$ and $\xi_2 = u$, sending $a + u b \mapsto (a, a + b)$
(Section 2, line 111). -/
def equivProd : IdempRing R ≃ₐ[R] R × R where
  toFun x := (x.fst, x.idempSnd)
  invFun p := ofIdemp p.1 p.2
  left_inv x := (eq_ofIdemp x).symm
  right_inv p := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_add' x y := by ext <;> simp
  commutes' a := by ext <;> simp [idempSnd]

@[simp, grind =]
theorem equivProd_apply (x : IdempRing R) : equivProd x = (x.fst, x.idempSnd) := rfl

@[simp, grind =]
theorem equivProd_symm_apply (p : R × R) : equivProd.symm p = ofIdemp p.1 p.2 := rfl

/-- The canonical $R$-algebra isomorphism between `IdempRing R` and the quotient polynomial ring
`AdjoinRoot (X ^ 2 - X : R[X])` $= R[u]/\langle u^2 - u\rangle$ (Section 2, line 108). -/
noncomputable def equivAdjoinRoot : IdempRing R ≃ₐ[R] AdjoinRoot (X ^ 2 - X : R[X]) :=
  AlgEquiv.ofAlgHom
    { toFun := fun x ↦
        AdjoinRoot.of (X ^ 2 - X) x.fst +
          AdjoinRoot.of (X ^ 2 - X) x.snd * AdjoinRoot.root (X ^ 2 - X)
      map_one' := by simp
      map_mul' := fun x y ↦ by
        have hroot :
            AdjoinRoot.root (X ^ 2 - X : R[X]) * AdjoinRoot.root (X ^ 2 - X : R[X]) =
              AdjoinRoot.root (X ^ 2 - X : R[X]) := by
          have hr := AdjoinRoot.eval₂_root (X ^ 2 - X : R[X])
          simp only [eval₂_sub, eval₂_X, sq, eval₂_mul] at hr
          exact sub_eq_zero.mp hr
        calc
          AdjoinRoot.of (X ^ 2 - X) (x * y).fst +
              AdjoinRoot.of (X ^ 2 - X) (x * y).snd * AdjoinRoot.root (X ^ 2 - X)
            = (AdjoinRoot.of (X ^ 2 - X) x.fst +
                AdjoinRoot.of (X ^ 2 - X) x.snd * AdjoinRoot.root (X ^ 2 - X)) *
              (AdjoinRoot.of (X ^ 2 - X) y.fst +
                AdjoinRoot.of (X ^ 2 - X) y.snd * AdjoinRoot.root (X ^ 2 - X)) -
              AdjoinRoot.of (X ^ 2 - X) (x.snd * y.snd) *
                (AdjoinRoot.root (X ^ 2 - X) * AdjoinRoot.root (X ^ 2 - X) -
                  AdjoinRoot.root (X ^ 2 - X)) := by
            simp only [mul_fst, mul_snd, map_mul, map_add]
            ring
          _ = _ := by rw [hroot, sub_self, mul_zero, sub_zero]
      map_zero' := by simp
      map_add' := fun x y ↦ by simp only [add_fst, add_snd, map_add]; ring
      commutes' := fun r ↦ by simp }
    (AdjoinRoot.liftAlgHom (X ^ 2 - X) (Algebra.ofId R (IdempRing R)) u
      (by simp))
    (by
      apply AdjoinRoot.algHom_ext
      simp [u])
    (by
      ext ⟨a, b⟩ <;> simp [u])

/-- **Unit characterization in $\mathcal{R}$** (Section 2, line 112): $a + u b \in \mathcal{R}$ is
a unit if and only if $a$ and $a + b$ are units in $R$. -/
theorem isUnit_iff {x : IdempRing R} :
    IsUnit x ↔ IsUnit x.fst ∧ IsUnit (x.fst + x.snd) := by
  rw [← MulEquiv.isUnit_map (equivProd (R := R)).toRingEquiv.toMulEquiv, Prod.isUnit_iff]
  rfl

/-- Over a field $F$, $a + u b \in \mathcal{R}$ is a unit if and only if $a \ne 0$ and
$a + b \ne 0$ (Section 2, line 112). -/
theorem isUnit_iff_ne_zero {F : Type*} [Field F] {x : IdempRing F} :
    IsUnit x ↔ x.fst ≠ 0 ∧ x.fst + x.snd ≠ 0 := by
  rw [isUnit_iff, _root_.isUnit_iff_ne_zero, _root_.isUnit_iff_ne_zero]

/-- The ring $\mathcal{R}$ is a non-chain ring (Section 2, lines 108–109): the ideals $\langle u
\rangle$ and $\langle 1 - u \rangle$ are incomparable whenever $R$ is nontrivial. -/
theorem not_le_ideal_span_u_and_xi1 [Nontrivial R] :
    ¬ (Ideal.span ({u} : Set (IdempRing R)) ≤ Ideal.span ({xi1} : Set (IdempRing R))) ∧
      ¬ (Ideal.span ({xi1} : Set (IdempRing R)) ≤ Ideal.span ({u} : Set (IdempRing R))) := by
  constructor
  · intro h
    have hu : (u : IdempRing R) ∈ Ideal.span ({xi1} : Set (IdempRing R)) :=
      h (Ideal.subset_span (Set.mem_singleton u))
    rw [Ideal.mem_span_singleton] at hu
    obtain ⟨c, hc⟩ := hu
    have h2 := congrArg idempSnd hc
    simp only [idempSnd_u, idempSnd_mul, idempSnd_xi1, zero_mul] at h2
    exact one_ne_zero h2
  · intro h
    have hx : (xi1 : IdempRing R) ∈ Ideal.span ({u} : Set (IdempRing R)) :=
      h (Ideal.subset_span (Set.mem_singleton xi1))
    rw [Ideal.mem_span_singleton] at hx
    obtain ⟨c, hc⟩ := hx
    have h1 := congrArg fst hc
    simp only [xi1_fst, mul_fst, u_fst, zero_mul] at h1
    exact one_ne_zero h1

/-- The projection ring homomorphism $\eta : \mathcal{R} \to+* R$ defined by $\eta(a + u b) = a$
(Section 2, lines 144–145). -/
def eta : IdempRing R →+* R where
  toFun x := x.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

@[simp, grind =] theorem eta_apply (x : IdempRing R) : eta x = x.fst := rfl
@[simp, grind =] theorem eta_u : eta (u : IdempRing R) = 0 := rfl
@[grind =] theorem eta_xi1 : eta (xi1 : IdempRing R) = 1 := by simp [xi1]
@[simp, grind =] theorem eta_xi2 : eta (xi2 : IdempRing R) = 0 := rfl
@[grind =] theorem eta_ofIdemp (a₁ a₂ : R) : eta (ofIdemp a₁ a₂) = a₁ := by simp
@[simp, grind =] theorem eta_algebraMap (a : R) : eta (algebraMap R (IdempRing R) a) = a := rfl

/-- The second idempotent projection ring homomorphism $\mathcal{R} \to+* R$ sending
$a + u b = \xi_1 a + \xi_2 (a + b) \mapsto a + b$. -/
def idempSndHom : IdempRing R →+* R where
  toFun x := x.idempSnd
  map_one' := by simp
  map_mul' _ _ := by simp
  map_zero' := by simp
  map_add' _ _ := by simp

@[simp, grind =] theorem idempSndHom_apply (x : IdempRing R) : idempSndHom x = x.idempSnd := rfl

end CommRing

end IdempRing

/-! ### 3. Linear codes over $\mathcal{R}$ and component codes $\mathcal{C}_1, \mathcal{C}_2$ -/

section RingCodes

variable {R : Type*} [CommRing R]

/-- Coordinatewise idempotent lift $\xi_1 v_1 + \xi_2 v_2 \in \mathcal{R}^n$ of two words
$v_1, v_2 \in R^n$. -/
def wordOfIdemp {n : ℕ} (v₁ v₂ : Fin n → R) : Fin n → IdempRing R :=
  fun i ↦ IdempRing.ofIdemp (v₁ i) (v₂ i)

@[simp, grind =]
theorem wordOfIdemp_apply {n : ℕ} (v₁ v₂ : Fin n → R) (i : Fin n) :
    wordOfIdemp v₁ v₂ i = IdempRing.ofIdemp (v₁ i) (v₂ i) := rfl

@[grind =]
theorem fst_wordOfIdemp {n : ℕ} (v₁ v₂ : Fin n → R) (i : Fin n) :
    (wordOfIdemp v₁ v₂ i).fst = v₁ i := by simp

@[grind =]
theorem idempSnd_wordOfIdemp {n : ℕ} (v₁ v₂ : Fin n → R) (i : Fin n) :
    (wordOfIdemp v₁ v₂ i).idempSnd = v₂ i := by simp

theorem eta_fst_wordOfIdemp {n : ℕ} (v₁ v₂ : Fin n → R) :
    (fun i ↦ (wordOfIdemp v₁ v₂ i).fst) = v₁ := by
  ext i; simp

theorem eta_idempSnd_wordOfIdemp {n : ℕ} (v₁ v₂ : Fin n → R) :
    (fun i ↦ (wordOfIdemp v₁ v₂ i).idempSnd) = v₂ := by
  ext i; simp

@[simp]
theorem wordOfIdemp_zero_zero (n : ℕ) :
    wordOfIdemp (0 : Fin n → R) (0 : Fin n → R) = 0 := by
  ext i <;> simp [wordOfIdemp, IdempRing.ofIdemp]

@[simp]
theorem wordOfIdemp_add {n : ℕ} (u₁ u₂ v₁ v₂ : Fin n → R) :
    wordOfIdemp (u₁ + v₁) (u₂ + v₂) = wordOfIdemp u₁ u₂ + wordOfIdemp v₁ v₂ := by
  ext i <;> simp [wordOfIdemp, IdempRing.ofIdemp]; ring

@[simp]
theorem wordOfIdemp_smul {n : ℕ} (c : R) (v₁ v₂ : Fin n → R) :
    wordOfIdemp (c • v₁) (c • v₂) = c • wordOfIdemp v₁ v₂ := by
  ext i <;> simp [wordOfIdemp, IdempRing.ofIdemp]

@[simp]
theorem xi1_smul_word {n : ℕ} (w : Fin n → IdempRing R) :
    (IdempRing.xi1 : IdempRing R) • w = wordOfIdemp (fun i ↦ (w i).fst) 0 := by
  ext i : 1
  apply IdempRing.ext_idemp <;> simp

@[simp]
theorem xi2_smul_word {n : ℕ} (w : Fin n → IdempRing R) :
    (IdempRing.xi2 : IdempRing R) • w = wordOfIdemp 0 (fun i ↦ (w i).idempSnd) := by
  ext i : 1
  apply IdempRing.ext_idemp <;> simp

/-- Every word $w \in \mathcal{R}^n$ decomposes uniquely as
$w = \xi_1 \mathbf{a} + \xi_2 (\mathbf{a} + \mathbf{b})$. -/
theorem eq_wordOfIdemp {n : ℕ} (w : Fin n → IdempRing R) :
    w = wordOfIdemp (fun i ↦ (w i).fst) (fun i ↦ (w i).idempSnd) := by
  ext i : 1
  exact IdempRing.eq_ofIdemp (w i)

/-- The first component code $\mathcal{C}_1 = \{\mathbf{a} \in R^n \mid \exists \mathbf{b} \in R^n,
\mathbf{a} + u\mathbf{b} \in \mathcal{C}\}$ of an $\mathcal{R}$-linear code $\mathcal{C} \subseteq
\mathcal{R}^n$ (Section 2, line 114). -/
def ringCodeComp1 {n : ℕ} (C : LinearCode (IdempRing R) (Fin n)) : LinearCode R (Fin n) where
  carrier := {a : Fin n → R | ∃ b : Fin n → R, (fun i ↦ (⟨a i, b i⟩ : IdempRing R)) ∈ C}
  zero_mem' := ⟨0, C.zero_mem⟩
  add_mem' := by
    rintro a₁ a₂ ⟨b₁, hb₁⟩ ⟨b₂, hb₂⟩
    refine ⟨b₁ + b₂, ?_⟩
    convert C.add_mem hb₁ hb₂
  smul_mem' c := by
    rintro a ⟨b, hb⟩
    refine ⟨c • b, ?_⟩
    convert C.smul_mem (algebraMap R (IdempRing R) c) hb using 1
    ext i <;> simp

/-- The second component code $\mathcal{C}_2 = \{\mathbf{a} + \mathbf{b} \in R^n \mid
\mathbf{a} + u\mathbf{b} \in \mathcal{C}\}$ of an $\mathcal{R}$-linear code $\mathcal{C} \subseteq
\mathcal{R}^n$ (Section 2, line 115). -/
def ringCodeComp2 {n : ℕ} (C : LinearCode (IdempRing R) (Fin n)) : LinearCode R (Fin n) where
  carrier := {d : Fin n → R | ∃ a b : Fin n → R, a + b = d ∧
    (fun i ↦ (⟨a i, b i⟩ : IdempRing R)) ∈ C}
  zero_mem' := ⟨0, 0, add_zero 0, C.zero_mem⟩
  add_mem' := by
    rintro d₁ d₂ ⟨a₁, b₁, rfl, h₁⟩ ⟨a₂, b₂, rfl, h₂⟩
    refine ⟨a₁ + a₂, b₁ + b₂, by abel, ?_⟩
    convert C.add_mem h₁ h₂
  smul_mem' c := by
    rintro d ⟨a, b, rfl, h⟩
    refine ⟨c • a, c • b, (smul_add c a b).symm, ?_⟩
    convert C.smul_mem (algebraMap R (IdempRing R) c) h using 1
    ext i <;> simp

/-- A word $a \in R^n$ lies in $\mathcal{C}_1$ if and only if $\xi_1 a \in \mathcal{C}$. -/
@[simp, grind =]
theorem mem_ringCodeComp1_iff {n : ℕ} {C : LinearCode (IdempRing R) (Fin n)} {a : Fin n → R} :
    a ∈ ringCodeComp1 C ↔ wordOfIdemp a 0 ∈ C := by
  constructor
  · rintro ⟨b, hb⟩
    have h := C.smul_mem IdempRing.xi1 hb
    simpa [xi1_smul_word] using h
  · intro ha
    exact ⟨-a, by
      convert ha using 1
      ext i <;> simp [wordOfIdemp, IdempRing.ofIdemp]⟩

/-- A word $d \in R^n$ lies in $\mathcal{C}_2$ if and only if $\xi_2 d \in \mathcal{C}$. -/
@[simp, grind =]
theorem mem_ringCodeComp2_iff {n : ℕ} {C : LinearCode (IdempRing R) (Fin n)} {d : Fin n → R} :
    d ∈ ringCodeComp2 C ↔ wordOfIdemp 0 d ∈ C := by
  constructor
  · rintro ⟨a, b, rfl, hab⟩
    have h := C.smul_mem IdempRing.xi2 hab
    convert h using 1
    ext i : 1
    apply IdempRing.ext_idemp <;> simp
  · intro hd
    exact ⟨0, d, zero_add d, by
      convert hd using 1
      ext i <;> simp [wordOfIdemp, IdempRing.ofIdemp]⟩

/-- Construct an $\mathcal{R}$-linear code $\xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2
\subseteq \mathcal{R}^n$ from two $R$-linear codes $\mathcal{C}_1, \mathcal{C}_2 \subseteq R^n$
(Section 2, line 117). -/
def ringCodeFromComps {n : ℕ} (C₁ C₂ : LinearCode R (Fin n)) :
    LinearCode (IdempRing R) (Fin n) where
  carrier := {w : Fin n → IdempRing R |
    (fun i ↦ (w i).fst) ∈ C₁ ∧ (fun i ↦ (w i).idempSnd) ∈ C₂}
  zero_mem' := by
    refine ⟨C₁.zero_mem, ?_⟩
    convert C₂.zero_mem
    simp
  add_mem' {x y} hx hy := by
    refine ⟨C₁.add_mem hx.1 hy.1, ?_⟩
    convert C₂.add_mem hx.2 hy.2 using 1
    ext i; simp
  smul_mem' s {w} hw := by
    refine ⟨?_, ?_⟩
    · change s.fst • (fun i ↦ (w i).fst) ∈ C₁
      exact C₁.smul_mem s.fst hw.1
    · convert C₂.smul_mem s.idempSnd hw.2 using 1
      ext i; simp

theorem mem_ringCodeFromComps_iff {n : ℕ} {C₁ C₂ : LinearCode R (Fin n)}
    {w : Fin n → IdempRing R} :
    w ∈ ringCodeFromComps C₁ C₂ ↔
      (fun i ↦ (w i).fst) ∈ C₁ ∧ (fun i ↦ (w i).idempSnd) ∈ C₂ :=
  Iff.rfl

@[simp, grind =]
theorem wordOfIdemp_mem_ringCodeFromComps_iff {n : ℕ} {C₁ C₂ : LinearCode R (Fin n)}
    {v₁ v₂ : Fin n → R} :
    wordOfIdemp v₁ v₂ ∈ ringCodeFromComps C₁ C₂ ↔ v₁ ∈ C₁ ∧ v₂ ∈ C₂ := by
  rw [mem_ringCodeFromComps_iff, eta_fst_wordOfIdemp, eta_idempSnd_wordOfIdemp]

/-- Every $\mathcal{R}$-linear code $\mathcal{C} \subseteq \mathcal{R}^n$ decomposes uniquely as
$\mathcal{C} = \xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$ (Section 2, line 117). -/
theorem ringCode_eq_ringCodeFromComps {n : ℕ} (C : LinearCode (IdempRing R) (Fin n)) :
    C = ringCodeFromComps (ringCodeComp1 C) (ringCodeComp2 C) := by
  ext w
  rw [mem_ringCodeFromComps_iff, mem_ringCodeComp1_iff, mem_ringCodeComp2_iff]
  constructor
  · intro hw
    exact ⟨by simpa only [xi1_smul_word] using C.smul_mem IdempRing.xi1 hw,
      by simpa only [xi2_smul_word] using C.smul_mem IdempRing.xi2 hw⟩
  · rintro ⟨h₁, h₂⟩
    have hsum := C.add_mem h₁ h₂
    rw [← wordOfIdemp_add, add_zero, zero_add, ← eq_wordOfIdemp] at hsum
    exact hsum

@[simp]
theorem ringCodeComp1_ringCodeFromComps {n : ℕ} (C₁ C₂ : LinearCode R (Fin n)) :
    ringCodeComp1 (ringCodeFromComps C₁ C₂) = C₁ := by
  ext a
  simp

@[simp]
theorem ringCodeComp2_ringCodeFromComps {n : ℕ} (C₁ C₂ : LinearCode R (Fin n)) :
    ringCodeComp2 (ringCodeFromComps C₁ C₂) = C₂ := by
  ext d
  simp

/-- Two $\mathcal{R}$-linear codes $\xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$ and
$\xi_1 \mathcal{D}_1 \oplus \xi_2 \mathcal{D}_2$ are equal if and only if $\mathcal{C}_1 =
\mathcal{D}_1$ and $\mathcal{C}_2 = \mathcal{D}_2$. -/
theorem ringCodeFromComps_inj {n : ℕ} {C₁ C₂ D₁ D₂ : LinearCode R (Fin n)} :
    ringCodeFromComps C₁ C₂ = ringCodeFromComps D₁ D₂ ↔ C₁ = D₁ ∧ C₂ = D₂ := by
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun ⟨h₁, h₂⟩ ↦ by rw [h₁, h₂]⟩
  · rw [← ringCodeComp1_ringCodeFromComps C₁ C₂, h, ringCodeComp1_ringCodeFromComps]
  · rw [← ringCodeComp2_ringCodeFromComps C₁ C₂, h, ringCodeComp2_ringCodeFromComps]

/-- Inclusion of $\mathcal{R}$-linear codes decomposes componentwise. -/
@[simp]
theorem ringCodeFromComps_le_ringCodeFromComps_iff {n : ℕ} {C₁ C₂ D₁ D₂ : LinearCode R (Fin n)} :
    ringCodeFromComps C₁ C₂ ≤ ringCodeFromComps D₁ D₂ ↔ C₁ ≤ D₁ ∧ C₂ ≤ D₂ := by
  constructor
  · intro h
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have hw : wordOfIdemp a 0 ∈ ringCodeFromComps C₁ C₂ := by simp [ha]
      exact (wordOfIdemp_mem_ringCodeFromComps_iff.mp (h hw)).1
    · have hw : wordOfIdemp 0 b ∈ ringCodeFromComps C₁ C₂ := by simp [hb]
      exact (wordOfIdemp_mem_ringCodeFromComps_iff.mp (h hw)).2
  · rintro ⟨h₁, h₂⟩ w ⟨hw₁, hw₂⟩
    exact ⟨h₁ hw₁, h₂ hw₂⟩

/-- The dot product in $\mathcal{R}^n$ decomposes into the dot products of the two idempotent
coordinate projections. -/
theorem dotProduct_idempRing_eq {n : ℕ} (y y' : Fin n → IdempRing R) :
    y ⬝ᵥ y' =
      IdempRing.ofIdemp
        ((fun j ↦ (y j).fst) ⬝ᵥ (fun j ↦ (y' j).fst))
        ((fun j ↦ (y j).idempSnd) ⬝ᵥ (fun j ↦ (y' j).idempSnd)) := by
  apply IdempRing.ext_idemp
  · rw [IdempRing.ofIdemp_fst, ← IdempRing.eta_apply]
    simp [dotProduct]
  · rw [IdempRing.ofIdemp_idempSnd, ← IdempRing.idempSndHom_apply]
    simp [dotProduct]

/-- The Euclidean dual of $\xi_1 \mathcal{C}_1 \oplus \xi_2 \mathcal{C}_2$ is
$\xi_1 \mathcal{C}_1^\perp \oplus \xi_2 \mathcal{C}_2^\perp$. -/
@[simp]
theorem euclideanDual_ringCodeFromComps {n : ℕ} (C₁ C₂ : LinearCode R (Fin n)) :
    (ringCodeFromComps C₁ C₂).euclideanDual =
      ringCodeFromComps C₁.euclideanDual C₂.euclideanDual := by
  ext y
  rw [Submodule.mem_euclideanDual, mem_ringCodeFromComps_iff, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  constructor
  · intro hy
    refine ⟨fun a ha ↦ ?_, fun b hb ↦ ?_⟩
    · have h := hy (wordOfIdemp a 0) (by simp [ha])
      simpa [dotProduct_idempRing_eq] using congrArg IdempRing.fst h
    · have h := hy (wordOfIdemp 0 b) (by simp [hb])
      simpa [dotProduct_idempRing_eq] using congrArg IdempRing.idempSnd h
  · rintro ⟨h₁, h₂⟩ x ⟨hx₁, hx₂⟩
    rw [dotProduct_idempRing_eq, h₁ _ hx₁, h₂ _ hx₂]
    ext <;> simp

/-- Componentwise dual-containing characterization for $\mathcal{R}$-linear codes:
$\mathscr{C}^\perp \subseteq \mathscr{C}$ if and only if $\mathcal{C}_1^\perp \subseteq
\mathcal{C}_1$ and $\mathcal{C}_2^\perp \subseteq \mathcal{C}_2$. -/
theorem euclideanDual_le_ringCode_iff {n : ℕ} (C : LinearCode (IdempRing R) (Fin n)) :
    C.euclideanDual ≤ C ↔
      (ringCodeComp1 C).euclideanDual ≤ ringCodeComp1 C ∧
        (ringCodeComp2 C).euclideanDual ≤ ringCodeComp2 C := by
  conv_lhs => rw [ringCode_eq_ringCodeFromComps C]
  rw [euclideanDual_ringCodeFromComps, ringCodeFromComps_le_ringCodeFromComps_iff]

end RingCodes

/-! ### 4. Mixed-alphabet $\mathbb{F}_q\mathcal{R}$-linear codes of length $(\alpha, \beta)$ -/

section MixedWordDefs

/-- The mixed-alphabet word space $R^\alpha \times \mathcal{R}^\beta$ of length $(\alpha, \beta)$
(Section 2, line 147). -/
abbrev MixedWord (R : Type*) (α β : ℕ) :=
  (Fin α → R) × (Fin β → IdempRing R)

end MixedWordDefs

section MixedModuleInsts

variable {R : Type*} [CommRing R]

/-- The $\mathcal{R}$-module structure on the base ring $R$ via the projection ring homomorphism
$\eta : \mathcal{R} \to+* R$, so that $s * x = \eta(s) x$ (Section 2, line 146). -/
instance instModuleIdempRingBase : Module (IdempRing R) R :=
  Module.compHom R (IdempRing.eta : IdempRing R →+* R)

@[simp, grind =]
theorem idempRing_smul_base_def (s : IdempRing R) (x : R) :
    s • x = IdempRing.eta s * x := rfl

instance instIsScalarTowerBaseIdempRing : IsScalarTower R (IdempRing R) R where
  smul_assoc c s x := by
    change (c • s).fst * x = c * (s.fst * x)
    simp [mul_assoc]

instance instSMulCommClassBaseIdempRing : SMulCommClass R (IdempRing R) R where
  smul_comm c s x := by
    change c * (s.fst * x) = s.fst * (c * x)
    ring

@[simp, grind =]
theorem idempRing_smul_mixedWord_fst {α β : ℕ} (s : IdempRing R) (l : MixedWord R α β)
    (i : Fin α) : (s • l).1 i = IdempRing.eta s * l.1 i := rfl

@[simp, grind =]
theorem idempRing_smul_mixedWord_snd {α β : ℕ} (s : IdempRing R) (l : MixedWord R α β)
    (j : Fin β) : (s • l).2 j = s * l.2 j := rfl

end MixedModuleInsts

section MixedLinearCodeDef

/-- **Definition 3** (Section 2, line 149): an $\mathbb{F}_q\mathcal{R}$-linear code of length
$(\alpha, \beta)$ is an $\mathcal{R}$-submodule of $\mathbb{F}_q^\alpha \times
\mathcal{R}^\beta$. -/
abbrev MixedLinearCode (R : Type*) [CommRing R] (α β : ℕ) :=
  Submodule (IdempRing R) (MixedWord R α β)

end MixedLinearCodeDef

section MixedLinearCodes

variable {R : Type*} [CommRing R]

/-- The $\mathcal{R}$-valued inner product on $R^\alpha \times \mathcal{R}^\beta$ defined by
$l \cdot l' = u \sum_{i=0}^{\alpha-1} x_i x'_i + \sum_{j=0}^{\beta-1} y_j y'_j$ (Section 2,
line 153). -/
def mixedInner {α β : ℕ} (l l' : MixedWord R α β) : IdempRing R :=
  (l.1 ⬝ᵥ l'.1) • IdempRing.u + (l.2 ⬝ᵥ l'.2)

/-- Definitional unfolding of `mixedInner`. -/
theorem mixedInner_def {α β : ℕ} (l l' : MixedWord R α β) :
    mixedInner l l' = (l.1 ⬝ᵥ l'.1) • IdempRing.u + (l.2 ⬝ᵥ l'.2) := rfl

/-- `mixedInner` is symmetric: $l \cdot l' = l' \cdot l$. -/
theorem mixedInner_comm {α β : ℕ} (l l' : MixedWord R α β) :
    mixedInner l l' = mixedInner l' l := by
  simp only [mixedInner, dotProduct_comm]

@[simp]
theorem mixedInner_zero_left {α β : ℕ} (l : MixedWord R α β) :
    mixedInner 0 l = 0 := by
  simp [mixedInner]

@[simp]
theorem mixedInner_zero_right {α β : ℕ} (l : MixedWord R α β) :
    mixedInner l 0 = 0 := by
  simp [mixedInner]

@[simp]
theorem mixedInner_add_left {α β : ℕ} (l₁ l₂ l' : MixedWord R α β) :
    mixedInner (l₁ + l₂) l' = mixedInner l₁ l' + mixedInner l₂ l' := by
  simp only [mixedInner, Prod.fst_add, Prod.snd_add, add_dotProduct, add_smul]
  abel

@[simp]
theorem mixedInner_add_right {α β : ℕ} (l l₁' l₂' : MixedWord R α β) :
    mixedInner l (l₁' + l₂') = mixedInner l l₁' + mixedInner l l₂' := by
  rw [mixedInner_comm, mixedInner_add_left, mixedInner_comm l₁', mixedInner_comm l₂']

@[simp, grind =]
theorem mixedInner_fst {α β : ℕ} (l l' : MixedWord R α β) :
    (mixedInner l l').fst = (fun j ↦ (l.2 j).fst) ⬝ᵥ (fun j ↦ (l'.2 j).fst) := by
  simp [mixedInner, dotProduct_idempRing_eq]

@[simp, grind =]
theorem mixedInner_idempSnd {α β : ℕ} (l l' : MixedWord R α β) :
    (mixedInner l l').idempSnd =
      (l.1 ⬝ᵥ l'.1) + ((fun j ↦ (l.2 j).idempSnd) ⬝ᵥ (fun j ↦ (l'.2 j).idempSnd)) := by
  simp [mixedInner, dotProduct_idempRing_eq]

/-- Acting on $l$ by $\xi_2 = u$ zeroes the first $\alpha$ coordinates and projects the last $\beta$
coordinates onto $\xi_2$. -/
theorem mixedInner_xi2_smul_left {α β : ℕ} (l l' : MixedWord R α β) :
    mixedInner ((IdempRing.xi2 : IdempRing R) • l) l' =
      ((fun j ↦ (l.2 j).idempSnd) ⬝ᵥ (fun j ↦ (l'.2 j).idempSnd)) • IdempRing.xi2 := by
  apply IdempRing.ext_idemp <;> simp [dotProduct]

/-- For an $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$, a word $l' \in R^\alpha \times
\mathcal{R}^\beta$ satisfies $l \cdot l' = 0$ for all $l \in \mathcal{C}$ if and only if
$l_1 \cdot l'_1 = 0$ in $R$ and $l_2 \cdot l'_2 = 0$ in $\mathcal{R}$ for all $l = (l_1, l_2) \in
\mathcal{C}$. -/
theorem forall_mixedInner_eq_zero_iff {α β : ℕ} (C : MixedLinearCode R α β)
    (l' : MixedWord R α β) :
    (∀ l ∈ C, mixedInner l l' = 0) ↔
      ∀ l ∈ C, l.1 ⬝ᵥ l'.1 = 0 ∧ l.2 ⬝ᵥ l'.2 = 0 := by
  constructor
  · intro h l hl
    have h1 := h l hl
    have h2 := h ((IdempRing.xi2 : IdempRing R) • l) (C.smul_mem IdempRing.xi2 hl)
    have hfst : (fun j ↦ (l.2 j).fst) ⬝ᵥ (fun j ↦ (l'.2 j).fst) = 0 := by
      simpa using congrArg IdempRing.fst h1
    have hsnd2 : (fun j ↦ (l.2 j).idempSnd) ⬝ᵥ (fun j ↦ (l'.2 j).idempSnd) = 0 := by
      have := congrArg IdempRing.idempSnd h2
      simpa [mixedInner_xi2_smul_left] using this
    have hx : l.1 ⬝ᵥ l'.1 = 0 := by
      have := congrArg IdempRing.idempSnd h1
      simpa [hsnd2] using this
    refine ⟨hx, ?_⟩
    rw [dotProduct_idempRing_eq, hfst, hsnd2]
    ext <;> simp
  · intro h l hl
    obtain ⟨h1, h2⟩ := h l hl
    simp [mixedInner, h1, h2]

/-- The dual code $\mathcal{C}^\perp = \{l' \in R^\alpha \times \mathcal{R}^\beta \mid \forall l \in
\mathcal{C}, l \cdot l' = 0\}$ of an $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$
(Section 2, line 154). -/
def mixedDual {α β : ℕ} (C : MixedLinearCode R α β) : MixedLinearCode R α β where
  carrier := {l' : MixedWord R α β | ∀ l ∈ C, mixedInner l l' = 0}
  zero_mem' l _ := mixedInner_zero_right l
  add_mem' {l₁' l₂'} h₁ h₂ l hl := by
    rw [mixedInner_add_right, h₁ l hl, h₂ l hl, add_zero]
  smul_mem' s {l'} hl' := by
    rw [Set.mem_ofPred_eq, forall_mixedInner_eq_zero_iff] at hl' ⊢
    intro l hl
    obtain ⟨h1, h2⟩ := hl' l hl
    refine ⟨?_, ?_⟩
    · change l.1 ⬝ᵥ (s.fst • l'.1) = 0
      rw [dotProduct_smul, h1, smul_zero]
    · change l.2 ⬝ᵥ (s • l'.2) = 0
      rw [dotProduct_smul, h2, smul_zero]

@[simp, grind =]
theorem mem_mixedDual_iff {α β : ℕ} {C : MixedLinearCode R α β} {l' : MixedWord R α β} :
    l' ∈ mixedDual C ↔ ∀ l ∈ C, mixedInner l l' = 0 :=
  Iff.rfl

/-- Coordinatewise characterization of membership in the dual code $\mathcal{C}^\perp$:
$l' \in \mathcal{C}^\perp$ if and only if $l_1 \cdot l'_1 = 0$ and $l_2 \cdot l'_2 = 0$ for all
$l = (l_1, l_2) \in \mathcal{C}$. -/
theorem mem_mixedDual_iff_dotProduct_eq_zero {α β : ℕ} {C : MixedLinearCode R α β}
    {l' : MixedWord R α β} :
    l' ∈ mixedDual C ↔ ∀ l ∈ C, l.1 ⬝ᵥ l'.1 = 0 ∧ l.2 ⬝ᵥ l'.2 = 0 :=
  forall_mixedInner_eq_zero_iff C l'

/-- Mixed-alphabet duality reverses inclusion. -/
theorem mixedDual_antitone {α β : ℕ} : Antitone (mixedDual (R := R) (α := α) (β := β)) :=
  fun _ _ h _ hl' l hl ↦ hl' l (h hl)

/-- An $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is *self-orthogonal* if
$\mathcal{C} \subseteq \mathcal{C}^\perp$. -/
def IsMixedSelfOrthogonal {α β : ℕ} (C : MixedLinearCode R α β) : Prop :=
  C ≤ mixedDual C

/-- An $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is *self-dual* if
$\mathcal{C} = \mathcal{C}^\perp$. -/
def IsMixedSelfDual {α β : ℕ} (C : MixedLinearCode R α β) : Prop :=
  C = mixedDual C

/-- An $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is *dual-containing* if
$\mathcal{C}^\perp \subseteq \mathcal{C}$. -/
def IsMixedDualContaining {α β : ℕ} (C : MixedLinearCode R α β) : Prop :=
  mixedDual C ≤ C

/-- The canonical projection $\mathcal{C}_\alpha = \{x \in R^\alpha \mid \exists y \in
\mathcal{R}^\beta, (x, y) \in \mathcal{C}\}$ of an $\mathbb{F}_q\mathcal{R}$-linear code
$\mathcal{C}$ onto the first $\alpha$ coordinates (Section 3, Definition 5, line 241). -/
def mixedProjAlpha {α β : ℕ} (C : MixedLinearCode R α β) : LinearCode R (Fin α) where
  carrier := {x : Fin α → R | ∃ y : Fin β → IdempRing R, (x, y) ∈ C}
  zero_mem' := ⟨0, C.zero_mem⟩
  add_mem' := by
    rintro x₁ x₂ ⟨y₁, hy₁⟩ ⟨y₂, hy₂⟩
    exact ⟨y₁ + y₂, C.add_mem hy₁ hy₂⟩
  smul_mem' c := by
    rintro x ⟨y, hy⟩
    exact ⟨(algebraMap R (IdempRing R) c) • y, C.smul_mem (algebraMap R (IdempRing R) c) hy⟩

/-- The canonical projection $\mathcal{C}_\beta = \{y \in \mathcal{R}^\beta \mid \exists x \in
R^\alpha, (x, y) \in \mathcal{C}\}$ of an $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ onto
the last $\beta$ coordinates (Section 3, Definition 5, line 241). -/
def mixedProjBeta {α β : ℕ} (C : MixedLinearCode R α β) : LinearCode (IdempRing R) (Fin β) where
  carrier := {y : Fin β → IdempRing R | ∃ x : Fin α → R, (x, y) ∈ C}
  zero_mem' := ⟨0, C.zero_mem⟩
  add_mem' := by
    rintro y₁ y₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    exact ⟨x₁ + x₂, C.add_mem hx₁ hx₂⟩
  smul_mem' s := by
    rintro y ⟨x, hx⟩
    exact ⟨s • x, C.smul_mem s hx⟩

@[simp, grind =]
theorem mem_mixedProjAlpha_iff {α β : ℕ} {C : MixedLinearCode R α β} {x : Fin α → R} :
    x ∈ mixedProjAlpha C ↔ ∃ y : Fin β → IdempRing R, (x, y) ∈ C :=
  Iff.rfl

@[simp, grind =]
theorem mem_mixedProjBeta_iff {α β : ℕ} {C : MixedLinearCode R α β}
    {y : Fin β → IdempRing R} :
    y ∈ mixedProjBeta C ↔ ∃ x : Fin α → R, (x, y) ∈ C :=
  Iff.rfl

/-- Direct product $C' \otimes \mathscr{C} \subseteq R^\alpha \times \mathcal{R}^\beta$ of an
$R$-linear code $C' \subseteq R^\alpha$ and an $\mathcal{R}$-linear code $\mathscr{C} \subseteq
\mathcal{R}^\beta$ as an $\mathbb{F}_q\mathcal{R}$-linear code. -/
def mixedCodeProd {α β : ℕ} (C' : LinearCode R (Fin α))
    (D : LinearCode (IdempRing R) (Fin β)) : MixedLinearCode R α β where
  carrier := {l : MixedWord R α β | l.1 ∈ C' ∧ l.2 ∈ D}
  zero_mem' := ⟨C'.zero_mem, D.zero_mem⟩
  add_mem' hx hy := ⟨C'.add_mem hx.1 hy.1, D.add_mem hx.2 hy.2⟩
  smul_mem' s {_} hl := ⟨C'.smul_mem s.fst hl.1, D.smul_mem s hl.2⟩

@[simp, grind =]
theorem mem_mixedCodeProd_iff {α β : ℕ} {C' : LinearCode R (Fin α)}
    {D : LinearCode (IdempRing R) (Fin β)} {l : MixedWord R α β} :
    l ∈ mixedCodeProd C' D ↔ l.1 ∈ C' ∧ l.2 ∈ D :=
  Iff.rfl

@[simp]
theorem mixedProjAlpha_mixedCodeProd {α β : ℕ} (C' : LinearCode R (Fin α))
    (D : LinearCode (IdempRing R) (Fin β)) :
    mixedProjAlpha (mixedCodeProd C' D) = C' := by
  ext x
  simp only [mem_mixedProjAlpha_iff, mem_mixedCodeProd_iff]
  exact ⟨fun ⟨_, hx, _⟩ ↦ hx, fun hx ↦ ⟨0, hx, D.zero_mem⟩⟩

@[simp]
theorem mixedProjBeta_mixedCodeProd {α β : ℕ} (C' : LinearCode R (Fin α))
    (D : LinearCode (IdempRing R) (Fin β)) :
    mixedProjBeta (mixedCodeProd C' D) = D := by
  ext y
  simp only [mem_mixedProjBeta_iff, mem_mixedCodeProd_iff]
  exact ⟨fun ⟨_, _, hy⟩ ↦ hy, fun hy ↦ ⟨0, C'.zero_mem, hy⟩⟩

@[simp]
theorem mixedCodeProd_le_mixedCodeProd_iff {α β : ℕ} {C₁' C₂' : LinearCode R (Fin α)}
    {D₁ D₂ : LinearCode (IdempRing R) (Fin β)} :
    mixedCodeProd C₁' D₁ ≤ mixedCodeProd C₂' D₂ ↔ C₁' ≤ C₂' ∧ D₁ ≤ D₂ := by
  constructor
  · intro h
    refine ⟨fun x hx ↦ ?_, fun y hy ↦ ?_⟩
    · have hmem : (x, (0 : Fin β → IdempRing R)) ∈ mixedCodeProd C₁' D₁ := ⟨hx, D₁.zero_mem⟩
      exact (h hmem).1
    · have hmem : ((0 : Fin α → R), y) ∈ mixedCodeProd C₁' D₁ := ⟨C₁'.zero_mem, hy⟩
      exact (h hmem).2
  · rintro ⟨h1, h2⟩ l ⟨hl1, hl2⟩
    exact ⟨h1 hl1, h2 hl2⟩

/-- Every $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is contained in the direct product of
its canonical projections $\mathcal{C}_\alpha \otimes \mathcal{C}_\beta$. -/
theorem le_mixedCodeProd_proj {α β : ℕ} (C : MixedLinearCode R α β) :
    C ≤ mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C) :=
  fun l hl ↦ ⟨⟨l.2, hl⟩, ⟨l.1, hl⟩⟩

/-- **Definition 5** (Section 3, line 239): an $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$
of length $(\alpha, \beta)$ is *separable* if $\mathcal{C} = \mathcal{C}_\alpha \otimes
\mathcal{C}_\beta$. -/
def IsSeparableMixedCode {α β : ℕ} (C : MixedLinearCode R α β) : Prop :=
  C = mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C)

/-- Definitional unfolding of `IsSeparableMixedCode`. -/
theorem isSeparableMixedCode_def {α β : ℕ} (C : MixedLinearCode R α β) :
    IsSeparableMixedCode C ↔ C = mixedCodeProd (mixedProjAlpha C) (mixedProjBeta C) :=
  Iff.rfl

/-- Every direct-product code $\mathcal{C}' \otimes \mathscr{C}$ is separable. -/
@[simp]
theorem isSeparableMixedCode_mixedCodeProd {α β : ℕ} (C' : LinearCode R (Fin α))
    (D : LinearCode (IdempRing R) (Fin β)) :
    IsSeparableMixedCode (mixedCodeProd C' D) := by
  simp [IsSeparableMixedCode]

/-- An $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is separable if and only if
$(x, 0) \in \mathcal{C}$ for every $(x, y) \in \mathcal{C}$. -/
theorem isSeparableMixedCode_iff_fst_zero_mem {α β : ℕ} (C : MixedLinearCode R α β) :
    IsSeparableMixedCode C ↔ ∀ x y, (x, y) ∈ C → (x, (0 : Fin β → IdempRing R)) ∈ C := by
  constructor
  · intro hC x y hxy
    rw [hC, mem_mixedCodeProd_iff]
    exact ⟨⟨y, hxy⟩, (mixedProjBeta C).zero_mem⟩
  · intro h
    apply le_antisymm (le_mixedCodeProd_proj C)
    rintro ⟨x, y⟩ ⟨⟨y', hxy'⟩, ⟨x', hx'y⟩⟩
    have hx0 : (x, (0 : Fin β → IdempRing R)) ∈ C := h x y' hxy'
    have h0y : ((0 : Fin α → R), y) ∈ C := by
      have := C.sub_mem hx'y (h x' y hx'y)
      simpa using this
    simpa using C.add_mem hx0 h0y

/-- The dual of any $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is always the direct product
of the Euclidean duals of its canonical projections:
$\mathcal{C}^\perp = (\mathcal{C}_\alpha)^\perp \otimes (\mathcal{C}_\beta)^\perp$. -/
theorem mixedDual_eq_mixedCodeProd {α β : ℕ} (C : MixedLinearCode R α β) :
    mixedDual C =
      mixedCodeProd (mixedProjAlpha C).euclideanDual (mixedProjBeta C).euclideanDual := by
  ext ⟨x', y'⟩
  rw [mem_mixedDual_iff_dotProduct_eq_zero, mem_mixedCodeProd_iff, Submodule.mem_euclideanDual,
    Submodule.mem_euclideanDual]
  constructor
  · intro h
    refine ⟨?_, ?_⟩
    · rintro x ⟨y, hxy⟩
      exact (h (x, y) hxy).1
    · rintro y ⟨x, hxy⟩
      exact (h (x, y) hxy).2
  · rintro ⟨h1, h2⟩ ⟨x, y⟩ hxy
    exact ⟨h1 x ⟨y, hxy⟩, h2 y ⟨x, hxy⟩⟩

/-- The dual of a direct-product code $\mathcal{C}' \otimes \mathscr{C}$ is
$\mathcal{C}'^\perp \otimes \mathscr{C}^\perp$. -/
@[simp]
theorem mixedDual_mixedCodeProd {α β : ℕ} (C' : LinearCode R (Fin α))
    (D : LinearCode (IdempRing R) (Fin β)) :
    mixedDual (mixedCodeProd C' D) = mixedCodeProd C'.euclideanDual D.euclideanDual := by
  rw [mixedDual_eq_mixedCodeProd, mixedProjAlpha_mixedCodeProd, mixedProjBeta_mixedCodeProd]

/-- The dual $\mathcal{C}^\perp$ of any $\mathbb{F}_q\mathcal{R}$-linear code $\mathcal{C}$ is
always separable. -/
theorem isSeparableMixedCode_mixedDual {α β : ℕ} (C : MixedLinearCode R α β) :
    IsSeparableMixedCode (mixedDual C) := by
  rw [mixedDual_eq_mixedCodeProd]
  exact isSeparableMixedCode_mixedCodeProd _ _

/-! ### 5. Automorphism extension $\theta$ and skew cyclic shifts (Definitions 2 and 4) -/

/-- The induced ring endomorphism $\theta : \mathcal{R} \to+* \mathcal{R}$ extending a ring
endomorphism $\Theta : R \to+* R$ via $\theta(a + u b) = \Theta(a) + u\Theta(b)$ (Section 2,
line 129). -/
def IdempRing.liftEnd (Θ : R →+* R) : IdempRing R →+* IdempRing R where
  toFun x := ⟨Θ x.fst, Θ x.snd⟩
  map_one' := by ext <;> simp
  map_mul' x y := by ext <;> simp
  map_zero' := by ext <;> simp
  map_add' x y := by ext <;> simp

@[simp, grind =]
theorem IdempRing.liftEnd_fst (Θ : R →+* R) (x : IdempRing R) :
    (IdempRing.liftEnd Θ x).fst = Θ x.fst := rfl

@[simp, grind =]
theorem IdempRing.liftEnd_snd (Θ : R →+* R) (x : IdempRing R) :
    (IdempRing.liftEnd Θ x).snd = Θ x.snd := rfl

@[simp, grind =]
theorem IdempRing.liftEnd_idempSnd (Θ : R →+* R) (x : IdempRing R) :
    (IdempRing.liftEnd Θ x).idempSnd = Θ x.idempSnd := by
  simp [IdempRing.idempSnd]

@[simp]
theorem IdempRing.liftEnd_u (Θ : R →+* R) :
    IdempRing.liftEnd Θ (IdempRing.u : IdempRing R) = IdempRing.u := by
  ext <;> simp

@[simp]
theorem IdempRing.liftEnd_xi1 (Θ : R →+* R) :
    IdempRing.liftEnd Θ (IdempRing.xi1 : IdempRing R) = IdempRing.xi1 := by
  ext <;> simp

@[simp]
theorem IdempRing.liftEnd_xi2 (Θ : R →+* R) :
    IdempRing.liftEnd Θ (IdempRing.xi2 : IdempRing R) = IdempRing.xi2 := by
  ext <;> simp

@[simp]
theorem IdempRing.liftEnd_ofIdemp (Θ : R →+* R) (a₁ a₂ : R) :
    IdempRing.liftEnd Θ (IdempRing.ofIdemp a₁ a₂) = IdempRing.ofIdemp (Θ a₁) (Θ a₂) := by
  apply IdempRing.ext_idemp <;> simp

@[simp]
theorem IdempRing.eta_liftEnd (Θ : R →+* R) (x : IdempRing R) :
    IdempRing.eta (IdempRing.liftEnd Θ x) = Θ (IdempRing.eta x) := rfl

@[simp]
theorem IdempRing.liftEnd_id :
    IdempRing.liftEnd (RingHom.id R) = RingHom.id (IdempRing R) := by
  ext x <;> rfl

theorem IdempRing.liftEnd_comp (Θ₁ Θ₂ : R →+* R) :
    IdempRing.liftEnd (Θ₁.comp Θ₂) = (IdempRing.liftEnd Θ₁).comp (IdempRing.liftEnd Θ₂) := by
  ext x <;> rfl

/-- The induced ring automorphism $\theta : \mathcal{R} \simeq+* \mathcal{R}$ extending an
automorphism $\Theta : R \simeq+* R$. -/
def IdempRing.liftAut (Θ : R ≃+* R) : IdempRing R ≃+* IdempRing R where
  toFun := IdempRing.liftEnd Θ.toRingHom
  invFun := IdempRing.liftEnd Θ.symm.toRingHom
  left_inv x := by ext <;> simp
  right_inv x := by ext <;> simp
  map_mul' := (IdempRing.liftEnd Θ.toRingHom).map_mul
  map_add' := (IdempRing.liftEnd Θ.toRingHom).map_add

/-- The skew cyclic shift
$\delta_\Theta(c) = (\Theta(c_{n-1}), \Theta(c_0), \dots, \Theta(c_{n-2}))$ on words of length $n$
over any semiring $S$ with endomorphism $\Theta : S \to+* S$
(Section 2, Definition 2, line 131). -/
def skewShift {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) (c : Fin n → S) : Fin n → S :=
  fun i ↦ Θ (c ((cyclicShiftPerm n).symm i))

theorem skewShift_def {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) (c : Fin n → S) :
    skewShift Θ n c = fun i ↦ Θ (c ((cyclicShiftPerm n).symm i)) := rfl

@[simp, grind =]
theorem skewShift_apply {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) (c : Fin n → S)
    (i : Fin n) :
    skewShift Θ n c i = Θ (c ((cyclicShiftPerm n).symm i)) := rfl

@[simp]
theorem skewShift_zero {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) :
    skewShift Θ n 0 = 0 := by
  ext i; simp

@[simp]
theorem skewShift_add {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) (c₁ c₂ : Fin n → S) :
    skewShift Θ n (c₁ + c₂) = skewShift Θ n c₁ + skewShift Θ n c₂ := by
  ext i; simp

@[simp]
theorem skewShift_smul {S : Type*} [Semiring S] (Θ : S →+* S) (n : ℕ) (s : S) (c : Fin n → S) :
    skewShift Θ n (s • c) = Θ s • skewShift Θ n c := by
  ext i; simp

/-- When $\Theta = \mathrm{id}$, the skew cyclic shift reduces to the standard cyclic shift
`TauCeti.cyclicShiftEquiv`. -/
@[simp]
theorem skewShift_id {S : Type*} [Semiring S] (n : ℕ) (c : Fin n → S) :
    skewShift (RingHom.id S) n c = cyclicShiftEquiv S n c := rfl

/-- **Definition 2** (Section 2, line 130): a linear code $\mathscr{C}$ of length $n$ over $S$ is a
*skew cyclic code* with respect to $\Theta : S \to+* S$ if $\delta_\Theta(c) \in \mathscr{C}$ for
every codeword $c \in \mathscr{C}$. -/
def IsSkewCyclicCode {S : Type*} [Semiring S] (Θ : S →+* S) {n : ℕ}
    (C : LinearCode S (Fin n)) : Prop :=
  ∀ c ∈ C, skewShift Θ n c ∈ C

/-- Definitional unfolding of `IsSkewCyclicCode`. -/
theorem isSkewCyclicCode_def {S : Type*} [Semiring S] (Θ : S →+* S) {n : ℕ}
    (C : LinearCode S (Fin n)) :
    IsSkewCyclicCode Θ C ↔ ∀ c ∈ C, skewShift Θ n c ∈ C :=
  Iff.rfl

/-- When $\Theta = \mathrm{id}$, `IsSkewCyclicCode` coincides with `TauCeti.IsCyclicCode`. -/
@[simp]
theorem isSkewCyclicCode_id_iff {S : Type*} [Semiring S] {n : ℕ} (C : LinearCode S (Fin n)) :
    IsSkewCyclicCode (RingHom.id S) C ↔ TauCeti.IsCyclicCode C :=
  Iff.rfl

/-- The mixed-alphabet skew cyclic shift $\sigma(x, y) = (\delta_\Theta(x), \delta_\theta(y))$ on
$R^\alpha \times \mathcal{R}^\beta$ (Section 3, Definition 4, line 161). -/
def mixedSkewShift (Θ : R →+* R) {α β : ℕ} (l : MixedWord R α β) : MixedWord R α β :=
  (skewShift Θ α l.1, skewShift (IdempRing.liftEnd Θ) β l.2)

@[simp, grind =]
theorem mixedSkewShift_fst (Θ : R →+* R) {α β : ℕ} (l : MixedWord R α β) :
    (mixedSkewShift Θ l).1 = skewShift Θ α l.1 := rfl

@[simp, grind =]
theorem mixedSkewShift_snd (Θ : R →+* R) {α β : ℕ} (l : MixedWord R α β) :
    (mixedSkewShift Θ l).2 = skewShift (IdempRing.liftEnd Θ) β l.2 := rfl

@[simp]
theorem mixedSkewShift_add (Θ : R →+* R) {α β : ℕ} (l₁ l₂ : MixedWord R α β) :
    mixedSkewShift Θ (l₁ + l₂) = mixedSkewShift Θ l₁ + mixedSkewShift Θ l₂ := by
  ext <;> simp

@[simp]
theorem mixedSkewShift_smul (Θ : R →+* R) {α β : ℕ} (s : IdempRing R) (l : MixedWord R α β) :
    mixedSkewShift Θ (s • l) = IdempRing.liftEnd Θ s • mixedSkewShift Θ l := by
  ext <;> simp

/-- **Definition 4** (Section 3, line 160): an $\mathcal{R}$-submodule $\mathcal{C}$ of
$R^\alpha \times \mathcal{R}^\beta$ is an *$\mathbb{F}_q\mathcal{R}$-skew cyclic code* of length
$(\alpha, \beta)$ with respect to $\Theta$ if $\sigma(c) \in \mathcal{C}$ for every $c \in
\mathcal{C}$. -/
def IsMixedSkewCyclicCode (Θ : R →+* R) {α β : ℕ} (C : MixedLinearCode R α β) : Prop :=
  ∀ c ∈ C, mixedSkewShift Θ c ∈ C

/-- Definitional unfolding of `IsMixedSkewCyclicCode`. -/
theorem isMixedSkewCyclicCode_def (Θ : R →+* R) {α β : ℕ} (C : MixedLinearCode R α β) :
    IsMixedSkewCyclicCode Θ C ↔ ∀ c ∈ C, mixedSkewShift Θ c ∈ C :=
  Iff.rfl

end MixedLinearCodes

end Papers.arxiv_2305_10404
