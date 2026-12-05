module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: F. N. Arzikulov, I. A. Karimjanov, S. M.
   Umrzaqov, "Local and 2-local automorphisms of finite-dimensional nilpotent associative
   algebras", arXiv:2305.13720, https://arxiv.org/abs/2305.13720. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Topology.ContinuousMap.Ideals.Basic
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Definitions and Canonical Model Algebras for `arXiv:2305.13720v1`

This module defines the power filtration $\mathcal{A}^i$ of a non-unital associative algebra,
nilpotency and nilindex, null-filiform and filiform associative algebras, the canonical $n$-
dimensional model algebras $\mu_0$ and $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$, homogeneous
polynomial power coefficients, local automorphisms, and $2$-local automorphisms.

## Main declarations

- `Papers.arxiv_2305_13720.submoduleMul`: product $U \cdot V$ of two `R`-submodules of a
  non-unital associative `R`-algebra.
- `Papers.arxiv_2305_13720.algPow`: power series $\mathcal{A}^i$ ($i \ge 1$) of an algebra.
- `Papers.arxiv_2305_13720.IsNilpotentAlgebra`, `Papers.arxiv_2305_13720.nilindex`:
  nilpotency and index of nilpotency of an associative algebra.
- `Papers.arxiv_2305_13720.IsNullFiliform`: null-filiform algebra predicate
  ($\dim \mathcal{A}^i = (n + 1) - i$ for $1 \le i \le n + 1$).
- `Papers.arxiv_2305_13720.IsFiliform`: filiform algebra predicate
  ($\dim \mathcal{A} = n$ and $\dim \mathcal{A}^i = n - i$ for $2 \le i \le n$).
- `Papers.arxiv_2305_13720.Mu0`: the canonical $n$-dimensional null-filiform associative
  algebra $\mu_0$ with basis $\{e_1, \dots, e_n\}$ and $e_i e_j = e_{i+j}$ ($2 \le i + j \le n$).
- `Papers.arxiv_2305_13720.FiliformModel`, `Papers.arxiv_2305_13720.Mu11`,
  `Papers.arxiv_2305_13720.Mu12`, `Papers.arxiv_2305_13720.Mu13`,
  `Papers.arxiv_2305_13720.Mu14`: the parameterized filiform associative algebra family
  $\mu_{\alpha,\gamma}$ and the four canonical models $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$.
- `Papers.arxiv_2305_13720.homPolyCoeff`: homogeneous degree-$i$ polynomial power sum
  $\sum_{k_1 + \dots + k_i = j} a_{k_1} \cdots a_{k_i}$.
- `Papers.arxiv_2305_13720.IsLocalAutomorphism`,
  `Papers.arxiv_2305_13720.IsProperLocalAutomorphism`: local and proper local automorphisms.
- `Papers.arxiv_2305_13720.IsTwoLocalAutomorphism`: $2$-local automorphisms.

## Source correspondence

- Section 1 (`main.tex`, lines 123–149): `algPow`,
  `IsNilpotentAlgebra`, `nilindex`, `IsNullFiliform`, `IsFiliform`, `Mu0`, `Mu11`, `Mu12`, `Mu13`,
  `Mu14`.
- Section 2 (`main.tex`, lines 156–294): `homPolyCoeff`.
- Section 3 (`main.tex`, lines 301–303): `IsLocalAutomorphism`, `IsProperLocalAutomorphism`.
- Section 4 (`main.tex`, lines 682–792): `IsTwoLocalAutomorphism`.
-/

public section

namespace Papers.arxiv_2305_13720

/-! ### 1. Non-unital algebra equivalences as linear equivalences -/

section NonUnitalAlgEquivBridge

variable {R A B : Type*} [Semiring R] [NonUnitalNonAssocSemiring A] [NonUnitalNonAssocSemiring B]
  [Module R A] [Module R B]

/-- Reinterpret a non-unital `R`-algebra equivalence `e : A ≃ₙₐ[R] B` as an `R`-linear equivalence
`A ≃ₗ[R] B`. -/
def nonUnitalAlgEquivToLinearEquiv (e : A ≃ₙₐ[R] B) : A ≃ₗ[R] B where
  __ := e.toAddEquiv
  map_smul' := e.map_smul'

@[simp]
theorem nonUnitalAlgEquivToLinearEquiv_apply (e : A ≃ₙₐ[R] B) (a : A) :
    nonUnitalAlgEquivToLinearEquiv e a = e a := by rfl

@[simp]
theorem nonUnitalAlgEquivToLinearEquiv_symm_apply (e : A ≃ₙₐ[R] B) (b : B) :
    (nonUnitalAlgEquivToLinearEquiv e).symm b = e.symm b := by rfl

@[simp]
theorem coe_nonUnitalAlgEquivToLinearEquiv (e : A ≃ₙₐ[R] B) :
    ((nonUnitalAlgEquivToLinearEquiv e : A ≃ₗ[R] B) : A → B) = e := by rfl

/-- Construct a non-unital `R`-algebra equivalence from an `R`-linear equivalence that preserves
multiplication. -/
def nonUnitalAlgEquivOfLinearEquiv (e : A ≃ₗ[R] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) : A ≃ₙₐ[R] B where
  __ := e.toAddEquiv
  map_mul' := hmul
  map_smul' := e.map_smul'

@[simp]
theorem nonUnitalAlgEquivOfLinearEquiv_apply (e : A ≃ₗ[R] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) (a : A) :
    nonUnitalAlgEquivOfLinearEquiv e hmul a = e a := by rfl

@[simp]
theorem nonUnitalAlgEquivOfLinearEquiv_symm_apply (e : A ≃ₗ[R] B)
    (hmul : ∀ x y : A, e (x * y) = e x * e y) (b : B) :
    (nonUnitalAlgEquivOfLinearEquiv e hmul).symm b = e.symm b := by rfl

end NonUnitalAlgEquivBridge

/-! ### 2. Algebra power series, nilpotency, null-filiform and filiform algebras -/

section AlgebraPowers

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]

/-- The `R`-submodule $U \cdot V$ spanned by all products $u v$ with $u \in U$ and $v \in V$. -/
def submoduleMul (U V : Submodule R A) : Submodule R A :=
  Submodule.span R {w : A | ∃ u ∈ U, ∃ v ∈ V, u * v = w}

variable {R A}

theorem submoduleMul_def (U V : Submodule R A) :
    submoduleMul R A U V = Submodule.span R {w : A | ∃ u ∈ U, ∃ v ∈ V, u * v = w} := by rfl

theorem mul_mem_submoduleMul {U V : Submodule R A} {u v : A} (hu : u ∈ U) (hv : v ∈ V) :
    u * v ∈ submoduleMul R A U V :=
  Submodule.subset_span ⟨u, hu, v, hv, rfl⟩

theorem submoduleMul_le {U V W : Submodule R A}
    (h : ∀ u ∈ U, ∀ v ∈ V, u * v ∈ W) : submoduleMul R A U V ≤ W := by
  rw [submoduleMul_def, Submodule.span_le]
  rintro _ ⟨u, hu, v, hv, rfl⟩
  exact h u hu v hv

theorem submoduleMul_mono {U₁ U₂ V₁ V₂ : Submodule R A} (hU : U₁ ≤ U₂) (hV : V₁ ≤ V₂) :
    submoduleMul R A U₁ V₁ ≤ submoduleMul R A U₂ V₂ :=
  submoduleMul_le fun _ hu _ hv ↦ mul_mem_submoduleMul (hU hu) (hV hv)

@[simp]
theorem submoduleMul_bot_left (V : Submodule R A) : submoduleMul R A ⊥ V = ⊥ := by
  refine le_antisymm (submoduleMul_le fun u hu v _ ↦ ?_) bot_le
  rw [Submodule.mem_bot] at hu ⊢
  rw [hu, zero_mul]

@[simp]
theorem submoduleMul_bot_right (U : Submodule R A) : submoduleMul R A U ⊥ = ⊥ := by
  refine le_antisymm (submoduleMul_le fun u _ v hv ↦ ?_) bot_le
  rw [Submodule.mem_bot] at hv ⊢
  rw [hv, mul_zero]

variable (R A)

/-- The series of powers $\mathcal{A}^i$ of an associative `R`-algebra $A$, indexed so that
`algPow R A 0 = ⊤`, `algPow R A 1 = ⊤` ($\mathcal{A}^1 = \mathcal{A}$), and for $i \ge 1$,
$\mathcal{A}^{i+1} = \sum_{k=1}^i \mathcal{A}^k \mathcal{A}^{i-k+1}$ (`main.tex`, lines 124–125). -/
def algPow : ℕ → Submodule R A
  | 0 => ⊤
  | 1 => ⊤
  | i + 2 =>
      (Finset.Icc 1 (i + 1)).attach.sup fun x ↦
        have hk := x.2
        have : x.1 < i + 2 := by rw [Finset.mem_Icc] at hk; omega
        have : (i + 1) - x.1 + 1 < i + 2 := by rw [Finset.mem_Icc] at hk; omega
        submoduleMul R A (algPow x.1) (algPow ((i + 1) - x.1 + 1))

@[simp]
theorem algPow_zero : algPow R A 0 = ⊤ := by simp [algPow]

@[simp]
theorem algPow_one : algPow R A 1 = ⊤ := by simp [algPow]

theorem algPow_succ_succ (i : ℕ) :
    algPow R A (i + 2) =
      Finset.sup (Finset.Icc 1 (i + 1)) fun k ↦
        submoduleMul R A (algPow R A k) (algPow R A ((i + 1) - k + 1)) := by
  rw [algPow]
  exact Finset.sup_attach (Finset.Icc 1 (i + 1))
    (fun k ↦ submoduleMul R A (algPow R A k) (algPow R A ((i + 1) - k + 1)))

/-- An algebra $\mathcal{A}$ is nilpotent if $\mathcal{A}^i = 0$ for some $i \ge 1$
(`main.tex`, line 127). -/
def IsNilpotentAlgebra : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ algPow R A i = ⊥

@[simp]
theorem isNilpotentAlgebra_iff :
    IsNilpotentAlgebra R A ↔ ∃ i : ℕ, 1 ≤ i ∧ algPow R A i = ⊥ := Iff.rfl

/-- The index of nilpotency (or nilindex) of $\mathcal{A}$ is the smallest positive integer $i$
satisfying $\mathcal{A}^i = 0$ (`main.tex`, line 127). -/
noncomputable def nilindex : ℕ :=
  sInf {i : ℕ | 1 ≤ i ∧ algPow R A i = ⊥}

theorem nilindex_def :
    nilindex R A = sInf {i : ℕ | 1 ≤ i ∧ algPow R A i = ⊥} := by rfl

/-- An $n$-dimensional algebra $\mathcal{A}$ is *null-filiform* if
$\dim \mathcal{A}^i = (n + 1) - i$ for all $1 \le i \le n + 1$ (`main.tex`, line 129). -/
def IsNullFiliform (n : ℕ) : Prop :=
  Module.finrank R A = n ∧
    ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → Module.finrank R (algPow R A i) = (n + 1) - i

@[simp]
theorem isNullFiliform_iff (n : ℕ) :
    IsNullFiliform R A n ↔
      Module.finrank R A = n ∧
        ∀ i : ℕ, 1 ≤ i → i ≤ n + 1 → Module.finrank R (algPow R A i) = (n + 1) - i := Iff.rfl

/-- An $n$-dimensional algebra $\mathcal{A}$ is *filiform* if $\dim \mathcal{A} = n$ and
$\dim \mathcal{A}^i = n - i$ for all $2 \le i \le n$ (`main.tex`, line 140). -/
def IsFiliform (n : ℕ) : Prop :=
  Module.finrank R A = n ∧
    ∀ i : ℕ, 2 ≤ i → i ≤ n → Module.finrank R (algPow R A i) = n - i

@[simp]
theorem isFiliform_iff (n : ℕ) :
    IsFiliform R A n ↔
      Module.finrank R A = n ∧
        ∀ i : ℕ, 2 ≤ i → i ≤ n → Module.finrank R (algPow R A i) = n - i := Iff.rfl

end AlgebraPowers

/-! ### 3. Local and 2-local automorphisms -/

section LocalAndTwoLocalAutomorphisms

variable (R A : Type*) [CommRing R] [NonUnitalRing A] [Module R A]

/-- A linear map $\Phi : A \to A$ is a *local automorphism* if for every $x \in A$ there exists an
automorphism $\varphi_x : A \simeq_{\mathrm{na}} A$ such that $\Phi(x) = \varphi_x(x)$
(`main.tex`, lines 301–303). -/
def IsLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  ∀ x : A, ∃ φ : A ≃ₙₐ[R] A, Φ x = φ x

/-- A linear map $\Phi : A \to A$ is a *proper local automorphism* if it is a local automorphism
that is not an automorphism (`main.tex`, Remark 3.6, lines 661–672). -/
def IsProperLocalAutomorphism (Φ : A →ₗ[R] A) : Prop :=
  IsLocalAutomorphism R A Φ ∧ ¬ ∃ φ : A ≃ₙₐ[R] A, (nonUnitalAlgEquivToLinearEquiv φ).toLinearMap = Φ

/-- A map $\phi : A \to A$ (not assumed linear a priori) is a *$2$-local automorphism* if for every
$x, y \in A$ there exists an automorphism $\varphi_{x,y} : A \simeq_{\mathrm{na}} A$ such that
$\phi(x) = \varphi_{x,y}(x)$ and $\phi(y) = \varphi_{x,y}(y)$ (`main.tex`, lines 103–105,
682–792). -/
def IsTwoLocalAutomorphism (ϕ : A → A) : Prop :=
  ∀ x y : A, ∃ φ : A ≃ₙₐ[R] A, ϕ x = φ x ∧ ϕ y = φ y

variable {R A}

@[simp]
theorem isLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsLocalAutomorphism R A Φ ↔ ∀ x : A, ∃ φ : A ≃ₙₐ[R] A, Φ x = φ x := Iff.rfl

@[simp]
theorem isProperLocalAutomorphism_iff {Φ : A →ₗ[R] A} :
    IsProperLocalAutomorphism R A Φ ↔
      IsLocalAutomorphism R A Φ ∧
        ¬ ∃ φ : A ≃ₙₐ[R] A, (nonUnitalAlgEquivToLinearEquiv φ).toLinearMap = Φ := Iff.rfl

@[simp]
theorem isTwoLocalAutomorphism_iff {ϕ : A → A} :
    IsTwoLocalAutomorphism R A ϕ ↔ ∀ x y : A, ∃ φ : A ≃ₙₐ[R] A, ϕ x = φ x ∧ ϕ y = φ y := Iff.rfl

/-- Every automorphism of $A$ is a local automorphism. -/
theorem isLocalAutomorphism_of_equiv (φ : A ≃ₙₐ[R] A) :
    IsLocalAutomorphism R A (nonUnitalAlgEquivToLinearEquiv φ).toLinearMap :=
  fun _ ↦ ⟨φ, by rfl⟩

/-- Every automorphism of $A$ is a $2$-local automorphism. -/
theorem isTwoLocalAutomorphism_of_equiv (φ : A ≃ₙₐ[R] A) :
    IsTwoLocalAutomorphism R A φ :=
  fun _ _ ↦ ⟨φ, rfl, rfl⟩

end LocalAndTwoLocalAutomorphisms

/-! ### 4. Homogeneous polynomial power coefficients -/

section HomPolyCoeff

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The homogeneous polynomial coefficient
$$\sum_{k_1 + k_2 + \dots + k_i = j} a_{k_1} \cdot a_{k_2} \cdots a_{k_i}$$
appearing in the automorphism matrices of $\mu_0$ and $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$
(`main.tex`, equation (1), lines 163–164). Here `a : Fin n → R` is $0$-indexed so $a(r)$ represents
$a_{r+1}$, `i : ℕ` is the $1$-indexed power exponent $i \ge 1$, and `j : Fin n` represents the
$1$-indexed target basis index $j.1 + 1 \in \{1, \dots, n\}$. -/
def homPolyCoeff (a : Fin n → R) (i : ℕ) (j : Fin n) : R :=
  ∑ κ ∈ Finset.univ.filter (fun κ : Fin i → Fin n ↦ ∑ r : Fin i, ((κ r).1 + 1) = j.1 + 1),
    ∏ r : Fin i, a (κ r)

theorem homPolyCoeff_def (a : Fin n → R) (i : ℕ) (j : Fin n) :
    homPolyCoeff a i j =
      ∑ κ ∈ Finset.univ.filter (fun κ : Fin i → Fin n ↦ ∑ r : Fin i, ((κ r).1 + 1) = j.1 + 1),
        ∏ r : Fin i, a (κ r) := by rfl

/-- When $j.1 + 1 < i$ (i.e., above the main diagonal), `homPolyCoeff a i j = 0`. -/
theorem homPolyCoeff_eq_zero_of_lt (a : Fin n → R) {i : ℕ} {j : Fin n} (h : j.1 + 1 < i) :
    homPolyCoeff a i j = 0 := by
  rw [homPolyCoeff_def]
  refine Finset.sum_eq_zero fun κ hκ ↦ ?_
  rw [Finset.mem_filter] at hκ
  have hge : i ≤ ∑ r : Fin i, ((κ r).1 + 1) := by
    simpa using Finset.sum_le_sum fun r (_ : r ∈ Finset.univ) ↦ Nat.le_add_left 1 (κ r).1
  omega

/-- For $i = 1$, `homPolyCoeff a 1 j = a j`. -/
@[simp]
theorem homPolyCoeff_one (a : Fin n → R) (j : Fin n) :
    homPolyCoeff a 1 j = a j := by
  rw [homPolyCoeff_def]
  have hfilter :
      Finset.univ.filter (fun κ : Fin 1 → Fin n ↦ ∑ r : Fin 1, ((κ r).1 + 1) = j.1 + 1) =
        {fun _ ↦ j} := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.sum_univ_one,
      Nat.add_right_cancel_iff, Finset.mem_singleton]
    refine ⟨fun h ↦ funext fun r ↦ ?_, fun h ↦ by rw [h]⟩
    have hr : r = 0 := Subsingleton.elim r 0
    rw [hr, Fin.ext_iff, h]
  rw [hfilter, Finset.sum_singleton, Fin.prod_univ_one]

/-- On the main diagonal $i = j.1 + 1$ (with $n \ge 1$),
`homPolyCoeff a (j.1 + 1) j = (a 0) ^ (j.1 + 1)`. -/
theorem homPolyCoeff_diag [NeZero n] (a : Fin n → R) (j : Fin n) :
    homPolyCoeff a (j.1 + 1) j = a 0 ^ (j.1 + 1) := by
  rw [homPolyCoeff_def]
  have hfilter :
      Finset.univ.filter
          (fun κ : Fin (j.1 + 1) → Fin n ↦ ∑ r : Fin (j.1 + 1), ((κ r).1 + 1) = j.1 + 1) =
        {fun _ ↦ 0} := by
    ext κ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · intro h
      have hsum : (∑ r : Fin (j.1 + 1), (κ r).1) + (j.1 + 1) = j.1 + 1 := by
        simpa [Finset.sum_add_distrib] using h
      have hzero : ∑ r : Fin (j.1 + 1), (κ r).1 = 0 := by omega
      rw [Finset.sum_eq_zero_iff] at hzero
      ext r
      simpa using hzero r (Finset.mem_univ r)
    · rintro rfl
      simp
  rw [hfilter, Finset.sum_singleton, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

end HomPolyCoeff

/-! ### 5. The canonical null-filiform associative algebra $\mu_0$ -/

section Mu0

/-- The canonical $n$-dimensional null-filiform associative `R`-algebra $\mu_0$ (`main.tex`,
Theorem 1.1, line 135), with basis $\{e_1, \dots, e_n\}$ and multiplication
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n$ and $0$ otherwise. -/
@[ext]
structure Mu0 (R : Type*) (n : ℕ) where
  /-- Coordinate vector in the canonical basis $\{e_1, \dots, e_n\}$. -/
  coords : Fin n → R

namespace Mu0

variable {R : Type*} {n : ℕ}

instance [Zero R] : Zero (Mu0 R n) := ⟨⟨0⟩⟩
instance [Zero R] : Inhabited (Mu0 R n) := ⟨0⟩
instance [Add R] : Add (Mu0 R n) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance [Neg R] : Neg (Mu0 R n) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance [Sub R] : Sub (Mu0 R n) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance {S : Type*} [SMul S R] : SMul S (Mu0 R n) := ⟨fun s x ↦ ⟨s • x.coords⟩⟩

@[simp] theorem zero_coords [Zero R] : (0 : Mu0 R n).coords = 0 := by rfl
@[simp] theorem add_coords [Add R] (x y : Mu0 R n) :
    (x + y).coords = x.coords + y.coords := by rfl
@[simp] theorem neg_coords [Neg R] (x : Mu0 R n) : (-x).coords = -x.coords := by rfl
@[simp] theorem sub_coords [Sub R] (x y : Mu0 R n) :
    (x - y).coords = x.coords - y.coords := by rfl
@[simp] theorem smul_coords {S : Type*} [SMul S R] (s : S) (x : Mu0 R n) :
    (s • x).coords = s • x.coords := by rfl

instance [AddCommGroup R] : AddCommGroup (Mu0 R n) where
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul m x := m • x
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ m x := by ext i; exact succ_nsmul _ _
  zsmul m x := m • x
  zsmul_zero' x := by ext i; exact zero_zsmul _
  zsmul_succ' m x := by ext i; exact SubNegMonoid.zsmul_succ' m (x.coords i)
  zsmul_neg' m x := by ext i; exact SubNegMonoid.zsmul_neg' m (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _

instance [Ring R] : Module R (Mu0 R n) where
  one_smul x := by ext i; exact one_smul R (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul R (x.coords i)

@[simp]
theorem sum_coords [AddCommGroup R] {ι : Type*} (s : Finset ι) (f : ι → Mu0 R n) (i : Fin n) :
    (∑ a ∈ s, f a).coords i = ∑ a ∈ s, (f a).coords i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable (R n) in
/-- The linear equivalence between `Mu0 R n` and `Fin n → R`. -/
def coordsLinearEquiv [CommRing R] : Mu0 R n ≃ₗ[R] (Fin n → R) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordsLinearEquiv_apply [CommRing R] (x : Mu0 R n) :
    coordsLinearEquiv R n x = x.coords := by rfl

@[simp]
theorem coordsLinearEquiv_symm_apply [CommRing R] (v : Fin n → R) :
    (coordsLinearEquiv R n).symm v = ⟨v⟩ := by rfl

variable (R n) in
/-- The `i`-th canonical basis element $e_{i+1}$ of $\mu_0$. -/
def e [CommRing R] (i : Fin n) : Mu0 R n :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp]
theorem e_coords [CommRing R] (i j : Fin n) :
    (e R n i).coords j = if j = i then 1 else 0 := by rfl

variable (R n) in
/-- The canonical basis $\{e_1, \dots, e_n\}$ of $\mu_0$, indexed by `Fin n` (`i ↦ e_{i+1}`). -/
noncomputable def basis [CommRing R] : Module.Basis (Fin n) R (Mu0 R n) :=
  (Pi.basisFun R (Fin n)).map (coordsLinearEquiv R n).symm

@[simp]
theorem basis_eq_e [CommRing R] (i : Fin n) : basis R n i = e R n i := by
  ext j
  simp [basis, e, Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem basis_repr_apply [CommRing R] (x : Mu0 R n) (i : Fin n) :
    (basis R n).repr x i = x.coords i := by rfl

theorem eq_sum_coords_smul_e [CommRing R] (x : Mu0 R n) :
    x = ∑ i : Fin n, x.coords i • e R n i := by
  ext j
  simp [e_coords]

/-- Multiplication on $\mu_0$: $(x y)_k = \sum_{i + j + 1 = k} x_i y_j$, matching
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n$ (`main.tex`, line 135). -/
instance [CommRing R] : Mul (Mu0 R n) where
  mul x y :=
    ⟨fun k ↦
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        x.coords p.1 * y.coords p.2⟩

@[simp]
theorem mul_coords [CommRing R] (x y : Mu0 R n) (k : Fin n) :
    (x * y).coords k =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        x.coords p.1 * y.coords p.2 := by rfl

/-- In $\mu_0$, $e_i e_j = e_{i+j}$ when $(i+1) + (j+1) \le n$ (i.e. `i.1 + j.1 + 1 < n`). -/
theorem e_mul_e_of_lt [CommRing R] {i j : Fin n} (h : i.1 + j.1 + 1 < n) :
    e R n i * e R n j = e R n ⟨i.1 + j.1 + 1, h⟩ := by
  ext k
  rw [mul_coords, e_coords]
  have hsum :
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        (e R n i).coords p.1 * (e R n j).coords p.2 =
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        if p = (i, j) then (1 : R) else 0 := by
    refine Finset.sum_congr rfl fun p _ ↦ ?_
    simp only [e_coords, Prod.ext_iff]
    split_ifs <;> simp_all
  rw [hsum, Finset.sum_ite_eq']
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Fin.ext_iff]
  split_ifs with h₁ h₂ <;> first | rfl | omega

/-- In $\mu_0$, $e_i e_j = 0$ when $(i+1) + (j+1) > n$ (i.e. `n ≤ i.1 + j.1 + 1`). -/
theorem e_mul_e_of_ge [CommRing R] {i j : Fin n} (h : n ≤ i.1 + j.1 + 1) :
    e R n i * e R n j = 0 := by
  ext k
  rw [mul_coords, zero_coords, Pi.zero_apply]
  refine Finset.sum_eq_zero fun p hp ↦ ?_
  rw [Finset.mem_filter] at hp
  simp only [e_coords]
  split_ifs with h₁ h₂
  · subst h₁ h₂; omega
  · exact mul_zero _
  · exact zero_mul _
  · exact zero_mul _

theorem mul_assoc_mu0 [CommRing R] (x y z : Mu0 R n) :
    x * y * z = x * (y * z) := by
  ext m
  simp only [mul_coords, Finset.sum_mul, Finset.mul_sum]
  let S₁ := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1).sigma
    fun p ↦ Finset.univ.filter fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.1.1
  let S₂ := (Finset.univ.filter fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1).sigma
    fun p ↦ Finset.univ.filter fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.2.1
  change (∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.1.1),
        x.coords q.1 * y.coords q.2 * z.coords p.2) =
    ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1),
      ∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.2.1),
        x.coords p.1 * (y.coords q.1 * z.coords q.2)
  rw [← Finset.sum_sigma (s := Finset.univ.filter _)
        (t := fun p : Fin n × Fin n ↦ Finset.univ.filter
          fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.1.1)
        (f := fun a ↦ x.coords a.2.1 * y.coords a.2.2 * z.coords a.1.2),
      ← Finset.sum_sigma (s := Finset.univ.filter _)
        (t := fun p : Fin n × Fin n ↦ Finset.univ.filter
          fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.2.1)
        (f := fun a ↦ x.coords a.1.1 * (y.coords a.2.1 * z.coords a.2.2))]
  refine Finset.sum_bij
    (fun a ha ↦
      have ha' := Finset.mem_sigma.mp ha
      have hp := (Finset.mem_filter.mp ha'.1).2
      have hq := (Finset.mem_filter.mp ha'.2).2
      ⟨(a.2.1, ⟨a.2.2.1 + a.1.2.1 + 1, by omega⟩), (a.2.2, a.1.2)⟩)
    (fun a ha ↦ by
      rcases a with ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
      rcases Finset.mem_sigma.mp ha with ⟨hp, hq⟩
      rw [Finset.mem_filter] at hp hq
      rcases hp with ⟨_, hp⟩
      rcases hq with ⟨_, hq⟩
      dsimp at hp hq ⊢
      simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
      omega)
    (fun a₁ ha₁ a₂ ha₂ h ↦ by
      rcases a₁ with ⟨⟨p₁a, p₁b⟩, ⟨q₁a, q₁b⟩⟩
      rcases a₂ with ⟨⟨p₂a, p₂b⟩, ⟨q₂a, q₂b⟩⟩
      rcases Finset.mem_sigma.mp ha₁ with ⟨hp₁, hq₁⟩
      rcases Finset.mem_sigma.mp ha₂ with ⟨hp₂, hq₂⟩
      rw [Finset.mem_filter] at hp₁ hq₁ hp₂ hq₂
      rcases hp₁ with ⟨_, hp₁⟩
      rcases hq₁ with ⟨_, hq₁⟩
      rcases hp₂ with ⟨_, hp₂⟩
      rcases hq₂ with ⟨_, hq₂⟩
      dsimp at hp₁ hq₁ hp₂ hq₂ h
      have hfst : q₁a = q₂a := congrArg (fun u ↦ u.1.1) h
      have hsnd1 : q₁b = q₂b := congrArg (fun u ↦ u.2.1) h
      have hsnd2 : p₁b = p₂b := congrArg (fun u ↦ u.2.2) h
      subst hfst hsnd1 hsnd2
      have hp_eq : p₁a = p₂a := Fin.ext (by omega)
      subst hp_eq
      rfl)
    (fun b hb ↦ by
      rcases b with ⟨⟨p₁, p₂⟩, ⟨q₁, q₂⟩⟩
      rcases Finset.mem_sigma.mp hb with ⟨hp, hq⟩
      rw [Finset.mem_filter] at hp hq
      rcases hp with ⟨_, hp⟩
      rcases hq with ⟨_, hq⟩
      dsimp at hp hq
      refine ⟨⟨(⟨p₁.1 + q₁.1 + 1, by omega⟩, q₂), (p₁, q₁)⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Finset.mem_filter, Finset.mem_univ, true_and, and_true]
        omega
      · ext <;> first | rfl | (dsimp; omega))
    (fun a _ ↦ by dsimp; rw [mul_assoc])

instance [CommRing R] : NonUnitalCommRing (Mu0 R n) where
  left_distrib x y z := by
    ext k; simp only [mul_coords, add_coords, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  right_distrib x y z := by
    ext k; simp only [mul_coords, add_coords, Pi.add_apply, add_mul, Finset.sum_add_distrib]
  zero_mul x := by ext k; simp [mul_coords]
  mul_zero x := by ext k; simp [mul_coords]
  mul_assoc := mul_assoc_mu0
  mul_comm x y := by
    ext k
    simp only [mul_coords]
    refine Finset.sum_bij (fun p _ ↦ (p.2, p.1))
      (fun p hp ↦ by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩)
      (fun p₁ _ p₂ _ h ↦ by
        rcases p₁ with ⟨a₁, b₁⟩
        rcases p₂ with ⟨a₂, b₂⟩
        dsimp at h
        exact Prod.ext (Prod.ext_iff.mp h).2 (Prod.ext_iff.mp h).1)
      (fun p hp ↦ ⟨(p.2, p.1), by
        rw [Finset.mem_filter] at hp ⊢
        exact ⟨Finset.mem_univ _, by dsimp; omega⟩, Prod.ext rfl rfl⟩)
      (fun p _ ↦ mul_comm _ _)

instance [CommRing R] : IsScalarTower R (Mu0 R n) (Mu0 R n) where
  smul_assoc r x y := by
    ext k
    simp only [smul_coords, mul_coords, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_assoc]

instance [CommRing R] : SMulCommClass R (Mu0 R n) (Mu0 R n) where
  smul_comm r x y := by
    ext k
    simp only [smul_coords, mul_coords, Pi.smul_apply, smul_eq_mul, Finset.mul_sum, mul_left_comm]

end Mu0

end Mu0

/-! ### 6. The parameterized filiform associative algebra family $\mu_{\alpha,\gamma}$ and
$\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$ -/

section FiliformModel

/-- The parameterized $n$-dimensional filiform associative `R`-algebra $\mu_{\alpha,\gamma}$ with
basis $\{e_1, \dots, e_n\}$ and multiplication $e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$,
$e_1 e_n = \alpha e_{n-1}$, $e_n e_n = \gamma e_{n-1}$, and all other products zero (`main.tex`,
Theorem 1.2, lines 142–149). Specializing $(\alpha, \gamma)$ to $(0, 0), (0, 1), (1, 0), (1, 1)$
yields $\mu_{1,1}, \mu_{1,2}, \mu_{1,3}, \mu_{1,4}$. -/
@[ext]
structure FiliformModel (R : Type*) (n : ℕ) (α γ : R) where
  /-- Coordinate vector in the canonical basis $\{e_1, \dots, e_n\}$. -/
  coords : Fin n → R

namespace FiliformModel

variable {R : Type*} {n : ℕ} {α γ : R}

instance [Zero R] : Zero (FiliformModel R n α γ) := ⟨⟨0⟩⟩
instance [Zero R] : Inhabited (FiliformModel R n α γ) := ⟨0⟩
instance [Add R] : Add (FiliformModel R n α γ) := ⟨fun x y ↦ ⟨x.coords + y.coords⟩⟩
instance [Neg R] : Neg (FiliformModel R n α γ) := ⟨fun x ↦ ⟨-x.coords⟩⟩
instance [Sub R] : Sub (FiliformModel R n α γ) := ⟨fun x y ↦ ⟨x.coords - y.coords⟩⟩
instance {S : Type*} [SMul S R] : SMul S (FiliformModel R n α γ) := ⟨fun s x ↦ ⟨s • x.coords⟩⟩

@[simp] theorem zero_coords [Zero R] : (0 : FiliformModel R n α γ).coords = 0 := by rfl
@[simp] theorem add_coords [Add R] (x y : FiliformModel R n α γ) :
    (x + y).coords = x.coords + y.coords := by rfl
@[simp] theorem neg_coords [Neg R] (x : FiliformModel R n α γ) :
    (-x).coords = -x.coords := by rfl
@[simp] theorem sub_coords [Sub R] (x y : FiliformModel R n α γ) :
    (x - y).coords = x.coords - y.coords := by rfl
@[simp] theorem smul_coords {S : Type*} [SMul S R] (s : S)
    (x : FiliformModel R n α γ) : (s • x).coords = s • x.coords := by rfl

instance [AddCommGroup R] : AddCommGroup (FiliformModel R n α γ) where
  add_assoc x y z := by ext i; exact add_assoc _ _ _
  zero_add x := by ext i; exact zero_add _
  add_zero x := by ext i; exact add_zero _
  nsmul m x := m • x
  nsmul_zero x := by ext i; exact zero_nsmul _
  nsmul_succ m x := by ext i; exact succ_nsmul _ _
  zsmul m x := m • x
  zsmul_zero' x := by ext i; exact zero_zsmul _
  zsmul_succ' m x := by ext i; exact SubNegMonoid.zsmul_succ' m (x.coords i)
  zsmul_neg' m x := by ext i; exact SubNegMonoid.zsmul_neg' m (x.coords i)
  neg_add_cancel x := by ext i; exact neg_add_cancel _
  add_comm x y := by ext i; exact add_comm _ _
  sub_eq_add_neg x y := by ext i; exact sub_eq_add_neg _ _

instance [Ring R] : Module R (FiliformModel R n α γ) where
  one_smul x := by ext i; exact one_smul R (x.coords i)
  mul_smul r s x := by ext i; exact mul_smul r s (x.coords i)
  smul_zero r := by ext i; exact smul_zero r
  smul_add r x y := by ext i; exact smul_add r (x.coords i) (y.coords i)
  add_smul r s x := by ext i; exact add_smul r s (x.coords i)
  zero_smul x := by ext i; exact zero_smul R (x.coords i)

@[simp]
theorem sum_coords [AddCommGroup R] {ι : Type*} (s : Finset ι)
    (f : ι → FiliformModel R n α γ) (i : Fin n) :
    (∑ a ∈ s, f a).coords i = ∑ a ∈ s, (f a).coords i := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | @insert a s ha ih => simp [Finset.sum_insert ha, ih]

variable (R n α γ) in
/-- The linear equivalence between `FiliformModel R n α γ` and `Fin n → R`. -/
def coordsLinearEquiv [CommRing R] : FiliformModel R n α γ ≃ₗ[R] (Fin n → R) where
  toFun := coords
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem coordsLinearEquiv_apply [CommRing R] (x : FiliformModel R n α γ) :
    coordsLinearEquiv R n α γ x = x.coords := by rfl

@[simp]
theorem coordsLinearEquiv_symm_apply [CommRing R] (v : Fin n → R) :
    (coordsLinearEquiv R n α γ).symm v = ⟨v⟩ := by rfl

variable (R n α γ) in
/-- The `i`-th canonical basis element $e_{i+1}$ of `FiliformModel R n α γ`. -/
def e [CommRing R] (i : Fin n) : FiliformModel R n α γ :=
  ⟨fun j ↦ if j = i then 1 else 0⟩

@[simp]
theorem e_coords [CommRing R] (i j : Fin n) :
    (e R n α γ i).coords j = if j = i then 1 else 0 := by rfl

variable (R n α γ) in
/-- The canonical basis $\{e_1, \dots, e_n\}$ of `FiliformModel R n α γ`. -/
noncomputable def basis [CommRing R] : Module.Basis (Fin n) R (FiliformModel R n α γ) :=
  (Pi.basisFun R (Fin n)).map (coordsLinearEquiv R n α γ).symm

@[simp]
theorem basis_eq_e [CommRing R] (i : Fin n) : basis R n α γ i = e R n α γ i := by
  ext j
  simp [basis, e, Pi.basisFun_apply, Pi.single_apply]

@[simp]
theorem basis_repr_apply [CommRing R] (x : FiliformModel R n α γ) (i : Fin n) :
    (basis R n α γ).repr x i = x.coords i := by rfl

theorem eq_sum_coords_smul_e [CommRing R] (x : FiliformModel R n α γ) :
    x = ∑ i : Fin n, x.coords i • e R n α γ i := by
  ext j
  simp [e_coords]

/-- Multiplication on `FiliformModel R n α γ` (`main.tex`, lines 144–148):
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$, $e_1 e_n = \alpha e_{n-1}$, and
$e_n e_n = \gamma e_{n-1}$ (for $n \ge 3$, so $e_1, e_{n-1}, e_n$ are distinct). -/
instance [CommRing R] : Mul (FiliformModel R n α γ) where
  mul x y :=
    ⟨fun k ↦
      (if k.1 + 1 < n then
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
          x.coords p.1 * y.coords p.2
      else 0) +
      (if h : 3 ≤ n ∧ k.1 + 2 = n then
        α * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
          γ * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩
      else 0)⟩

@[simp]
theorem mul_coords [CommRing R] (x y : FiliformModel R n α γ) (k : Fin n) :
    (x * y).coords k =
      (if k.1 + 1 < n then
        ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
          x.coords p.1 * y.coords p.2
      else 0) +
      (if h : 3 ≤ n ∧ k.1 + 2 = n then
        α * x.coords ⟨0, by omega⟩ * y.coords ⟨n - 1, by omega⟩ +
          γ * x.coords ⟨n - 1, by omega⟩ * y.coords ⟨n - 1, by omega⟩
      else 0) := by rfl

theorem mul_coords_last [CommRing R] (x y : FiliformModel R n α γ) {k : Fin n}
    (hk : k.1 + 1 = n) : (x * y).coords k = 0 := by
  rw [mul_coords]
  have h1 : ¬ (k.1 + 1 < n) := by omega
  have h2 : ¬ (3 ≤ n ∧ k.1 + 2 = n) := by omega
  simp [h1, h2]

theorem mul_assoc_filiform [CommRing R] (x y z : FiliformModel R n α γ) :
    x * y * z = x * (y * z) := by
  ext m
  by_cases hm : m.1 + 1 < n
  · have hno_last : ∀ p : Fin n × Fin n, p.1.1 + p.2.1 + 1 = m.1 →
        p.1.1 + 1 < n ∧ p.2.1 + 1 < n ∧ p.1.1 + 2 < n ∧ p.2.1 + 2 < n := by
      intro p hp; omega
    have hL :
        (x * y * z).coords m =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1),
            (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.1.1),
              x.coords q.1 * y.coords q.2) * z.coords p.2 := by
      rw [mul_coords]
      simp only [hm, ↓reduceIte]
      have hnot_extra :
          (if h : 3 ≤ n ∧ m.1 + 2 = n then
            α * (x * y).coords ⟨0, by omega⟩ * z.coords ⟨n - 1, by omega⟩ +
              γ * (x * y).coords ⟨n - 1, by omega⟩ * z.coords ⟨n - 1, by omega⟩
          else 0) = 0 := by
        split_ifs with h
        · have h0 : (x * y).coords ⟨0, by omega⟩ = 0 := by
            rw [mul_coords]
            have h02 : ¬ (3 ≤ n ∧ (0 : ℕ) + 2 = n) := by omega
            dsimp
            simp only [h02, ↓reduceDIte, add_zero, ite_eq_right_iff]
            intro _
            refine Finset.sum_eq_zero fun p hp ↦ ?_
            rw [Finset.mem_filter] at hp; omega
          have hn1 : (x * y).coords ⟨n - 1, by omega⟩ = 0 :=
            mul_coords_last x y (by dsimp; omega)
          simp [h0, hn1]
        · rfl
      rw [hnot_extra, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      obtain ⟨h1, _, h3, _⟩ := hno_last p hp.2
      have hnot3 : ¬ (3 ≤ n ∧ p.1.1 + 2 = n) := by omega
      rw [mul_coords]
      simp [h1, hnot3]
    have hR :
        (x * (y * z)).coords m =
          ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = m.1),
            x.coords p.1 *
              (∑ q ∈ Finset.univ.filter (fun q : Fin n × Fin n ↦ q.1.1 + q.2.1 + 1 = p.2.1),
                y.coords q.1 * z.coords q.2) := by
      rw [mul_coords]
      simp only [hm, ↓reduceIte]
      have hnot_extra :
          (if h : 3 ≤ n ∧ m.1 + 2 = n then
            α * x.coords ⟨0, by omega⟩ * (y * z).coords ⟨n - 1, by omega⟩ +
              γ * x.coords ⟨n - 1, by omega⟩ * (y * z).coords ⟨n - 1, by omega⟩
          else 0) = 0 := by
        split_ifs with h
        · have hn1 : (y * z).coords ⟨n - 1, by omega⟩ = 0 :=
            mul_coords_last y z (by dsimp; omega)
          simp [hn1]
        · rfl
      rw [hnot_extra, add_zero]
      refine Finset.sum_congr rfl fun p hp ↦ ?_
      rw [Finset.mem_filter] at hp
      obtain ⟨_, h2, _, h4⟩ := hno_last p hp.2
      have hnot4 : ¬ (3 ≤ n ∧ p.2.1 + 2 = n) := by omega
      rw [mul_coords]
      simp [h2, hnot4]
    rw [hL, hR]
    exact congrArg (fun u : Mu0 R n ↦ u.coords m)
      (Mu0.mul_assoc_mu0 ⟨x.coords⟩ ⟨y.coords⟩ ⟨z.coords⟩)
  · have hm_last : m.1 + 1 = n := by omega
    rw [mul_coords_last (x * y) z hm_last, mul_coords_last x (y * z) hm_last]

instance [CommRing R] : NonUnitalRing (FiliformModel R n α γ) where
  left_distrib x y z := by
    ext k
    simp only [mul_coords, add_coords, Pi.add_apply, mul_add, Finset.sum_add_distrib]
    split_ifs <;> ring
  right_distrib x y z := by
    ext k
    simp only [mul_coords, add_coords, Pi.add_apply, add_mul, Finset.sum_add_distrib]
    split_ifs <;> ring
  zero_mul x := by
    ext k
    simp only [mul_coords, zero_coords, Pi.zero_apply, zero_mul, mul_zero, add_zero,
      Finset.sum_const_zero, ite_self, dite_eq_ite]
  mul_zero x := by
    ext k
    simp only [mul_coords, zero_coords, Pi.zero_apply, mul_zero, add_zero,
      Finset.sum_const_zero, ite_self, dite_eq_ite]
  mul_assoc := mul_assoc_filiform

instance [CommRing R] : IsScalarTower R (FiliformModel R n α γ) (FiliformModel R n α γ) where
  smul_assoc r x y := by
    ext k
    simp only [smul_coords, mul_coords, Pi.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_dite,
      mul_zero, Finset.mul_sum, mul_assoc]
    split_ifs <;> ring

instance [CommRing R] : SMulCommClass R (FiliformModel R n α γ) (FiliformModel R n α γ) where
  smul_comm r x y := by
    ext k
    simp only [smul_coords, mul_coords, Pi.smul_apply, smul_eq_mul, mul_add, mul_ite, mul_dite,
      mul_zero, Finset.mul_sum, mul_left_comm]

/-- For $2 \le (i+1) + (j+1) \le n - 1$ (i.e. `i.1 + j.1 + 2 < n`),
$e_i e_j = e_{i+j}$ in `FiliformModel R n α γ`. -/
theorem e_mul_e_of_lt [CommRing R] {i j : Fin n} (h : i.1 + j.1 + 2 < n) :
    e R n α γ i * e R n α γ j = e R n α γ ⟨i.1 + j.1 + 1, by omega⟩ := by
  ext k
  rw [mul_coords, e_coords]
  have hextra :
      (if hk : 3 ≤ n ∧ k.1 + 2 = n then
        α * (e R n α γ i).coords ⟨0, by omega⟩ * (e R n α γ j).coords ⟨n - 1, by omega⟩ +
          γ * (e R n α γ i).coords ⟨n - 1, by omega⟩ * (e R n α γ j).coords ⟨n - 1, by omega⟩
      else 0) = 0 := by
    split_ifs with hk
    · have hj_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
        intro heq; have := congrArg Fin.val heq; dsimp at this; omega
      simp [e_coords, hj_ne]
    · rfl
  rw [hextra, add_zero]
  by_cases hk : k.1 + 1 < n
  · simp only [hk, ↓reduceIte]
    have hsum := congrArg (fun u : Mu0 R n ↦ u.coords k)
      (Mu0.e_mul_e_of_lt (R := R) (i := i) (j := j) (by omega))
    simpa [Mu0.mul_coords, Mu0.e_coords] using hsum
  · simp only [hk, ↓reduceIte]
    have hne : k ≠ ⟨i.1 + j.1 + 1, by omega⟩ := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [hne]

private lemma ite_sum_e_mul_e_eq_zero_of_ge [CommRing R] {a b : Fin n}
    (hab : n ≤ a.1 + b.1 + 2) (k : Fin n) :
    (if k.1 + 1 < n then
      ∑ p ∈ Finset.univ.filter (fun p : Fin n × Fin n ↦ p.1.1 + p.2.1 + 1 = k.1),
        (e R n α γ a).coords p.1 * (e R n α γ b).coords p.2
    else 0) = 0 := by
  split_ifs with hk
  · refine Finset.sum_eq_zero fun p hp ↦ ?_
    rw [Finset.mem_filter] at hp
    simp only [e_coords]
    split_ifs with h1 h2
    · subst h1 h2; omega
    · exact mul_zero _
    · exact zero_mul _
    · exact zero_mul _
  · rfl

/-- For $i, j < n - 1$ with $(i+1) + (j+1) \ge n$ (i.e. `n ≤ i.1 + j.1 + 2`),
$e_i e_j = 0$ in `FiliformModel R n α γ`. -/
theorem e_mul_e_of_ge [CommRing R] {i j : Fin n} (hj : j.1 + 1 < n)
    (h : n ≤ i.1 + j.1 + 2) :
    e R n α γ i * e R n α γ j = 0 := by
  ext k
  rw [mul_coords, zero_coords, Pi.zero_apply, ite_sum_e_mul_e_eq_zero_of_ge h, zero_add]
  split_ifs with hk
  · have hj_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [e_coords, hj_ne]
  · rfl

/-- In `FiliformModel R n α γ` ($n \ge 3$), $e_1 e_n = \alpha e_{n-1}$. -/
theorem e_zero_mul_e_last [CommRing R] (hn : 3 ≤ n) :
    e R n α γ ⟨0, by omega⟩ * e R n α γ ⟨n - 1, by omega⟩ =
      α • e R n α γ ⟨n - 2, by omega⟩ := by
  ext k
  rw [mul_coords, smul_coords, Pi.smul_apply, smul_eq_mul, e_coords,
    ite_sum_e_mul_e_eq_zero_of_ge (by dsimp; omega), zero_add]
  have hne : (⟨n - 1, by omega⟩ : Fin n) ≠ ⟨0, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  by_cases hk : k = ⟨n - 2, by omega⟩
  · subst hk
    have hcond : 3 ≤ n ∧ (n - 2) + 2 = n := ⟨hn, by omega⟩
    simp [hcond, e_coords, hne]
  · have hcond : ¬ (3 ≤ n ∧ k.1 + 2 = n) := by
      rintro ⟨_, hk2⟩; apply hk; ext; dsimp; omega
    simp [hcond, hk]

/-- In `FiliformModel R n α γ` ($n \ge 3$), $e_n e_n = \gamma e_{n-1}$. -/
theorem e_last_mul_e_last [CommRing R] (hn : 3 ≤ n) :
    e R n α γ ⟨n - 1, by omega⟩ * e R n α γ ⟨n - 1, by omega⟩ =
      γ • e R n α γ ⟨n - 2, by omega⟩ := by
  ext k
  rw [mul_coords, smul_coords, Pi.smul_apply, smul_eq_mul, e_coords,
    ite_sum_e_mul_e_eq_zero_of_ge (by dsimp; omega), zero_add]
  have hne : (⟨0, by omega⟩ : Fin n) ≠ ⟨n - 1, by omega⟩ := by
    intro heq; have := congrArg Fin.val heq; dsimp at this; omega
  by_cases hk : k = ⟨n - 2, by omega⟩
  · subst hk
    have hcond : 3 ≤ n ∧ (n - 2) + 2 = n := ⟨hn, by omega⟩
    simp [hcond, e_coords, hne]
  · have hcond : ¬ (3 ≤ n ∧ k.1 + 2 = n) := by
      rintro ⟨_, hk2⟩; apply hk; ext; dsimp; omega
    simp [hcond, hk]

/-- In `FiliformModel R n α γ`, $e_i e_n = 0$ for $1 < i + 1 < n$ (i.e. $0 < i.1 < n - 1$). -/
theorem e_mul_e_last_of_pos [CommRing R] {i : Fin n} (hi0 : 0 < i.1) (hin : i.1 + 1 < n) :
    e R n α γ i * e R n α γ ⟨n - 1, by omega⟩ = 0 := by
  ext k
  rw [mul_coords, zero_coords, Pi.zero_apply,
    ite_sum_e_mul_e_eq_zero_of_ge (by dsimp; omega), zero_add]
  split_ifs with hk
  · have hne0 : (⟨0, by omega⟩ : Fin n) ≠ i := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    have hnen : (⟨n - 1, by omega⟩ : Fin n) ≠ i := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [e_coords, hne0, hnen]
  · rfl

/-- In `FiliformModel R n α γ`, $e_n e_j = 0$ for $1 \le j + 1 < n$ (i.e. $j.1 + 1 < n$). -/
theorem e_last_mul_e_of_lt [CommRing R] {j : Fin n} (hjn : j.1 + 1 < n) :
    e R n α γ ⟨n - 1, by omega⟩ * e R n α γ j = 0 := by
  ext k
  rw [mul_coords, zero_coords, Pi.zero_apply,
    ite_sum_e_mul_e_eq_zero_of_ge (by dsimp; omega), zero_add]
  split_ifs with hk
  · have hj_ne : (⟨n - 1, by omega⟩ : Fin n) ≠ j := by
      intro heq; have := congrArg Fin.val heq; dsimp at this; omega
    simp [e_coords, hj_ne]
  · rfl

end FiliformModel

/-- The canonical $n$-dimensional filiform associative algebra $\mu_{1,1}$ (`main.tex`, line 144):
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$, and all other products vanish. -/
abbrev Mu11 (R : Type*) [Zero R] (n : ℕ) : Type _ := FiliformModel R n 0 0

/-- The canonical $n$-dimensional filiform associative algebra $\mu_{1,2}$ (`main.tex`, line 145):
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$, $e_n e_n = e_{n-1}$, and all other products
vanish. -/
abbrev Mu12 (R : Type*) [Zero R] [One R] (n : ℕ) : Type _ := FiliformModel R n 0 1

/-- The canonical $n$-dimensional filiform associative algebra $\mu_{1,3}$ (`main.tex`, line 146):
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$, $e_1 e_n = e_{n-1}$, and all other products
vanish. -/
abbrev Mu13 (R : Type*) [Zero R] [One R] (n : ℕ) : Type _ := FiliformModel R n 1 0

/-- The canonical $n$-dimensional filiform associative algebra $\mu_{1,4}$ (`main.tex`, line 147):
$e_i e_j = e_{i+j}$ for $2 \le i + j \le n - 1$, $e_1 e_n = e_n e_n = e_{n-1}$, and all other
products vanish. -/
abbrev Mu14 (R : Type*) [One R] (n : ℕ) : Type _ := FiliformModel R n 1 1

end FiliformModel

end Papers.arxiv_2305_13720
