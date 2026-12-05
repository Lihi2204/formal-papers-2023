module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksander J. Cianciara, Zachary Coleman,
   S. James Gates, Youngik Tom Lee, Ziyang Zhang, "$\cal N$=2 SUSY and the
   Hexipentisteriruncicantitruncated 7-Simplex", arXiv:2304.09830 (v1),
   https://arxiv.org/abs/2304.09830v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SignedPermutation.Basic
public import Mathlib.LinearAlgebra.Matrix.Kronecker
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2304_09830.Defs
public import TauCeti.LinearAlgebra.Matrix.Pauli

/-!
# Supermultiplet Realizations, Garden Algebras, Bitflip Matrices, and Holoraumy

This module defines the matrix-algebraic and signed-permutation supermultiplet objects studied in
`arXiv:2304.09830v1`:

1. **Pauli Matrices, Projectors, Kronecker Flattening, and Garden Algebras**:
   Pauli matrices and projectors `projPlus`, `projMinus`, `sigmaPlus`, `sigmaMinus` on
   `TauCeti.pauli`, flattened Kronecker products `kronFlatten`, the chiral $2d \times 2d$ lift
   `chiralGamma`, off-shell `IsGardenAlgebra`, rectangular `IsRectGardenAlgebra`, and on-shell
   obstruction `HasOnShellObstruction`.
2. **Signed Permutations, Boolean Factors, and 4D $\mathcal{N}=1, 2$ Supermultiplets**:
   left-to-right boolean factors `boolFactorToNat` and `natToBoolFactor`, `signDiagMatrix`,
   `signedPermMatrix` on `SignedPerm d`, the six 4D $\mathcal{N}=1$ supermultiplet quartets
   (`cmQuartet`, `tmQuartet`, `vmQuartet`, `vm1Quartet`, `vm2Quartet`, `vm3Quartet`), and the
   seven 4D $\mathcal{N}=2$ octets (`ccOctet`, `cvOctet`, `ctOctet`, `origOctet`, `ttOctet`,
   `vvOctet`, `tvOctet`).
3. **Recursive Concatenation, Cyclic 4-Bit Flip Matrices, HYMN, and Holoraumy**:
   `concatPermDiag`, `concatPermOffDiag`, `cyclicFourBitMatrix`, `bitflipCV`, `bitflipCT`,
   `halfBitflipCV`, `halfBitflipCT`, `hymnMatrix`, `signedLeftJumper`, `signedRightJumper`,
   `bosonicHoloraumy`, and `fermionicHoloraumy`.

## Main declarations

- `Papers.arxiv_2304_09830.chiralGamma`
- `Papers.arxiv_2304_09830.IsGardenAlgebra`
- `Papers.arxiv_2304_09830.IsRectGardenAlgebra`
- `Papers.arxiv_2304_09830.HasOnShellObstruction`
- `Papers.arxiv_2304_09830.signedPermMatrix`
- `Papers.arxiv_2304_09830.cmQuartet`, `Papers.arxiv_2304_09830.tmQuartet`,
  `Papers.arxiv_2304_09830.vmQuartet`
- `Papers.arxiv_2304_09830.ccOctet`, `Papers.arxiv_2304_09830.cvOctet`,
  `Papers.arxiv_2304_09830.ctOctet`, `Papers.arxiv_2304_09830.origOctet`
- `Papers.arxiv_2304_09830.bitflipCV`, `Papers.arxiv_2304_09830.bitflipCT`
- `Papers.arxiv_2304_09830.hymnMatrix`
- `Papers.arxiv_2304_09830.bosonicHoloraumy`, `Papers.arxiv_2304_09830.fermionicHoloraumy`

## Source correspondence

- `main.tex:1149-1212`: `pauli1`, `pauli2`, `pauli3`, `sigmaPlus`, `sigmaMinus`, `chiralGamma`,
  `IsGardenAlgebra`, `IsRectGardenAlgebra`, `HasOnShellObstruction`.
- `main.tex:1262-1325`, `main.tex:1434-1440` (`\label{4DN4C1}`--`\label{4DN4C6}`):
  `cmQuartet`, `tmQuartet`, `vmQuartet`, `vm1Quartet`, `vm2Quartet`, `vm3Quartet`, `ccOctet`,
  `cvOctet`, `ctOctet`, `origOctet`, `ttOctet`, `vvOctet`, `tvOctet`.
- `main.tex:1384-1607`: `projPlus`, `projMinus`, `kronFlatten`, `concatPermDiag`,
  `concatPermOffDiag`, `boolFactorToNat`, `natToBoolFactor`, `signDiagMatrix`, `signedPermMatrix`,
  `cyclicFourBitSign`, `cyclicFourBitMatrix`, `bitflipCV`, `bitflipCT`, `halfBitflipCV`,
  `halfBitflipCT`, `hymnMatrix`.
- `main.tex:1714-1754`: `signedLeftJumper`,
  `signedRightJumper`, `bosonicHoloraumy`, `fermionicHoloraumy`.

## Formalization Notes

None in definitions; statement repairs for downstream equations are proved in the corresponding
section modules and documented in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2304_09830

open scoped Matrix Kronecker

/-! ### 1. Pauli Operators, Kronecker Flattening, and Garden Algebras -/

/-- The first Pauli matrix $\sigma^1$ over `ℂ` via `TauCeti.pauli`. -/
noncomputable def pauli1 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![1, 0, 0]

/-- The second Pauli matrix $\sigma^2$ over `ℂ` via `TauCeti.pauli`. -/
noncomputable def pauli2 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 1, 0]

/-- The third Pauli matrix $\sigma^3$ over `ℂ` via `TauCeti.pauli`. -/
noncomputable def pauli3 : Matrix (Fin 2) (Fin 2) ℂ :=
  TauCeti.pauli ![0, 0, 1]

lemma pauli1_def : pauli1 = TauCeti.pauli ![1, 0, 0] := (rfl)
lemma pauli2_def : pauli2 = TauCeti.pauli ![0, 1, 0] := (rfl)
lemma pauli3_def : pauli3 = TauCeti.pauli ![0, 0, 1] := (rfl)

/-- The complex raising Pauli combination $\sigma^+ = \frac{1}{\sqrt{2}}(\sigma^1 + i\sigma^2)$
matching $\frac{1}{\sqrt{2}}\sigma^+ = \frac{1}{2}(\sigma^1 + i\sigma^2)$. -/
noncomputable def sigmaPlus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) • (pauli1 + Complex.I • pauli2)

/-- The complex lowering Pauli combination $\sigma^- = \frac{1}{\sqrt{2}}(\sigma^1 - i\sigma^2)$
matching $\frac{1}{\sqrt{2}}\sigma^- = \frac{1}{2}(\sigma^1 - i\sigma^2)$. -/
noncomputable def sigmaMinus : Matrix (Fin 2) (Fin 2) ℂ :=
  ((Real.sqrt 2 : ℂ) / 2) • (pauli1 - Complex.I • pauli2)

lemma sigmaPlus_def :
    sigmaPlus = ((Real.sqrt 2 : ℂ) / 2) • (pauli1 + Complex.I • pauli2) := (rfl)

lemma sigmaMinus_def :
    sigmaMinus = ((Real.sqrt 2 : ℂ) / 2) • (pauli1 - Complex.I • pauli2) := (rfl)

/-- Real $2 \times 2$ third Pauli matrix $\mathrm{diag}(1, -1)$ over any ring `R`. -/
def realPauli3 (R : Type*) [Ring R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0

/-- Real $2 \times 2$ first Pauli matrix $\sigma^1$ over any semiring `R`. -/
def realPauli1 (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i ≠ j then 1 else 0

/-- Upper-block projector $\mathbf{P}^+ = E_{00}$ (equal to $\frac{1}{2}(I_2 + \sigma^3)$). -/
def projPlus (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then 1 else 0

/-- Lower-block projector $\mathbf{P}^- = E_{11}$ (equal to $\frac{1}{2}(I_2 - \sigma^3)$). -/
def projMinus (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 1 then 1 else 0

/-- Upper-right matrix unit $E_{01} = \frac{1}{\sqrt{2}}\sigma^+$. -/
def unitPlus (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else 0

/-- Lower-left matrix unit $E_{10} = \frac{1}{\sqrt{2}}\sigma^-$. -/
def unitMinus (R : Type*) [Zero R] [One R] : Matrix (Fin 2) (Fin 2) R :=
  Matrix.of fun i j ↦ if i = 1 ∧ j = 0 then 1 else 0

@[simp]
lemma realPauli3_apply (R : Type*) [Ring R] (i j : Fin 2) :
    realPauli3 R i j = if i = 0 ∧ j = 0 then 1 else if i = 1 ∧ j = 1 then -1 else 0 := (rfl)

@[simp]
lemma realPauli1_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    realPauli1 R i j = if i ≠ j then 1 else 0 := (rfl)

@[simp]
lemma projPlus_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    projPlus R i j = if i = 0 ∧ j = 0 then 1 else 0 := (rfl)

@[simp]
lemma projMinus_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    projMinus R i j = if i = 1 ∧ j = 1 then 1 else 0 := (rfl)

@[simp]
lemma unitPlus_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    unitPlus R i j = if i = 0 ∧ j = 1 then 1 else 0 := (rfl)

@[simp]
lemma unitMinus_apply (R : Type*) [Zero R] [One R] (i j : Fin 2) :
    unitMinus R i j = if i = 1 ∧ j = 0 then 1 else 0 := (rfl)

/-- Kronecker product `A ⊗ₖ B` reindexed along `finProdFinEquiv : Fin 2 × Fin d ≃ Fin (2 * d)` so
that `(0, ·)` occupies the upper $d$ indices and `(1, ·)` occupies the lower $d$ indices. -/
def kronFlatten {d : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin d) (Fin d) R) :
    Matrix (Fin (2 * d)) (Fin (2 * d)) R :=
  Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B)

lemma kronFlatten_def {d : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin d) (Fin d) R) :
    kronFlatten A B = Matrix.reindex finProdFinEquiv finProdFinEquiv (A ⊗ₖ B) := (rfl)

@[simp]
lemma kronFlatten_apply {d : ℕ} {R : Type*} [Mul R]
    (A : Matrix (Fin 2) (Fin 2) R) (B : Matrix (Fin d) (Fin d) R)
    (p q : Fin 2 × Fin d) :
    kronFlatten A B (finProdFinEquiv p) (finProdFinEquiv q) = A p.1 q.1 * B p.2 q.2 := by
  simp [kronFlatten]

/-- The $2d \times 2d$ chiral gamma matrix
$\hat{\gamma}_I = E_{01} \otimes L_I + E_{10} \otimes R_I$ associated to a pair $(L_I, R_I)$ of
$d \times d$ matrices. -/
def chiralGamma {d : ℕ} {R : Type*} [Semiring R]
    (L Rm : Matrix (Fin d) (Fin d) R) : Matrix (Fin (2 * d)) (Fin (2 * d)) R :=
  kronFlatten (unitPlus R) L + kronFlatten (unitMinus R) Rm

lemma chiralGamma_def {d : ℕ} {R : Type*} [Semiring R]
    (L Rm : Matrix (Fin d) (Fin d) R) :
    chiralGamma L Rm = kronFlatten (unitPlus R) L + kronFlatten (unitMinus R) Rm := (rfl)

/-- Anticommutator $\{A, B\} = A B + B A$ of two square matrices. -/
def matrixAnticomm {m : Type*} [Fintype m] {R : Type*} [Semiring R]
    (A B : Matrix m m R) : Matrix m m R :=
  A * B + B * A

@[simp]
lemma matrixAnticomm_apply_eq {m : Type*} [Fintype m] {R : Type*} [Semiring R]
    (A B : Matrix m m R) : matrixAnticomm A B = A * B + B * A := (rfl)

/-- Matrix commutator $[A, B] = A B - B A$. -/
def matrixComm {m : Type*} [Fintype m] {R : Type*} [Ring R]
    (A B : Matrix m m R) : Matrix m m R :=
  A * B - B * A

@[simp]
lemma matrixComm_apply_eq {m : Type*} [Fintype m] {R : Type*} [Ring R]
    (A B : Matrix m m R) : matrixComm A B = A * B - B * A := (rfl)

/-- A family of matrix pairs `(L, Rm)` satisfies the off-shell $\mathcal{GR}(d, N)$ Garden algebra
relations if $L_I R_J + L_J R_I = 2 \delta_{IJ} I_d$ and $R_I L_J + R_J L_I = 2 \delta_{IJ} I_d$
for all $I, J$. -/
def IsGardenAlgebra {d N : ℕ} {R : Type*} [Semiring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) : Prop :=
  ∀ I J : Fin N,
    L I * Rm J + L J * Rm I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) ∧
    Rm I * L J + Rm J * L I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R)

@[simp]
lemma isGardenAlgebra_iff {d N : ℕ} {R : Type*} [Semiring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) :
    IsGardenAlgebra L Rm ↔ ∀ I J : Fin N,
      L I * Rm J + L J * Rm I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) ∧
      Rm I * L J + Rm J * L I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin d) (Fin d) R) :=
  (Iff.rfl)

/-- Rectangular generalization of the Garden algebra relations on $d_L \times d_R$ matrices `L`
and $d_R \times d_L$ matrices `Rm`. -/
def IsRectGardenAlgebra {dL dR N : ℕ} {R : Type*} [Semiring R]
    (L : Fin N → Matrix (Fin dL) (Fin dR) R)
    (Rm : Fin N → Matrix (Fin dR) (Fin dL) R) : Prop :=
  ∀ I J : Fin N,
    L I * Rm J + L J * Rm I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin dL) (Fin dL) R) ∧
    Rm I * L J + Rm J * L I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin dR) (Fin dR) R)

@[simp]
lemma isRectGardenAlgebra_iff {dL dR N : ℕ} {R : Type*} [Semiring R]
    (L : Fin N → Matrix (Fin dL) (Fin dR) R)
    (Rm : Fin N → Matrix (Fin dR) (Fin dL) R) :
    IsRectGardenAlgebra L Rm ↔ ∀ I J : Fin N,
      L I * Rm J + L J * Rm I = (if I = J then (2 : R) else 0) • (1 : Matrix (Fin dL) (Fin dL) R) ∧
      Rm I * L J + Rm J * L I =
        (if I = J then (2 : R) else 0) • (1 : Matrix (Fin dR) (Fin dR) R) := (Iff.rfl)

/-- On-shell Clifford obstruction condition:
$\{\hat{\gamma}_I, \hat{\gamma}_J\} = 2\delta_{IJ} I_{2d} +
\sum_{\hat{\alpha}} \mathcal{N}_{IJ}^{\hat{\alpha}} \kappa_{\hat{\alpha}}$ with at least one
non-vanishing obstruction term $\{\hat{\gamma}_I, \hat{\gamma}_J\} \ne 2\delta_{IJ} I_{2d}$. -/
def HasOnShellObstruction {d N M : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R)
    (coeff : Fin N → Fin N → Fin M → R)
    (kappa : Fin M → Matrix (Fin (2 * d)) (Fin (2 * d)) R) : Prop :=
  (∀ I J : Fin N,
    matrixAnticomm (chiralGamma (L I) (Rm I)) (chiralGamma (L J) (Rm J)) =
      (if I = J then (2 : R) else 0) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R) +
        ∑ a : Fin M, coeff I J a • kappa a) ∧
  ∃ I J : Fin N,
    matrixAnticomm (chiralGamma (L I) (Rm I)) (chiralGamma (L J) (Rm J)) ≠
      (if I = J then (2 : R) else 0) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R)

@[simp]
lemma hasOnShellObstruction_iff {d N M : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R)
    (coeff : Fin N → Fin N → Fin M → R)
    (kappa : Fin M → Matrix (Fin (2 * d)) (Fin (2 * d)) R) :
    HasOnShellObstruction L Rm coeff kappa ↔
      (∀ I J : Fin N,
        matrixAnticomm (chiralGamma (L I) (Rm I)) (chiralGamma (L J) (Rm J)) =
          (if I = J then (2 : R) else 0) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R) +
            ∑ a : Fin M, coeff I J a • kappa a) ∧
      ∃ I J : Fin N,
        matrixAnticomm (chiralGamma (L I) (Rm I)) (chiralGamma (L J) (Rm J)) ≠
          (if I = J then (2 : R) else 0) • (1 : Matrix (Fin (2 * d)) (Fin (2 * d)) R) := (Iff.rfl)

/-! ### 2. Signed Permutations, Boolean Factors, and Supermultiplet Realizations -/

/-- Left-to-right binary encoding $\mathcal{R} = \sum_{i=0}^{d-1} b_i 2^i$ of a boolean sign vector
`b : Fin d → Bool`. -/
def boolFactorToNat {d : ℕ} (b : Fin d → Bool) : ℕ :=
  ∑ i : Fin d, if b i then 2 ^ i.val else 0

/-- Decoding a natural number `r` to its length-`d` left-to-right boolean sign vector via
`Nat.testBit`. -/
def natToBoolFactor (d r : ℕ) : Fin d → Bool :=
  fun i ↦ r.testBit i.val

lemma boolFactorToNat_def {d : ℕ} (b : Fin d → Bool) :
    boolFactorToNat b = ∑ i : Fin d, if b i then 2 ^ i.val else 0 := (rfl)

@[simp]
lemma natToBoolFactor_apply (d r : ℕ) (i : Fin d) :
    natToBoolFactor d r i = r.testBit i.val := (rfl)

/-- Diagonal sign matrix $\mathcal{S} = \mathrm{diag}((-1)^{b_1}, \dots, (-1)^{b_d})$ associated to
a boolean sign vector `b : Fin d → Bool`. -/
def signDiagMatrix {d : ℕ} (R : Type*) [Ring R] (b : Fin d → Bool) : Matrix (Fin d) (Fin d) R :=
  Matrix.diagonal fun i ↦ if b i then -1 else 1

lemma signDiagMatrix_def {d : ℕ} (R : Type*) [Ring R] (b : Fin d → Bool) :
    signDiagMatrix R b = Matrix.diagonal fun i ↦ if b i then -1 else 1 := (rfl)

@[simp]
lemma signDiagMatrix_apply {d : ℕ} (R : Type*) [Ring R] (b : Fin d → Bool) (i j : Fin d) :
    signDiagMatrix R b i j = if i = j then (if b i then -1 else 1) else 0 := by
  by_cases h : i = j <;> simp [signDiagMatrix, h]

/-- Signed permutation matrix $\mathbf{L} = \mathcal{S} \cdot \mathcal{P}$ associated to a Coxeter
element `w : SignedPerm d`, using `Equiv.Perm.permMatrix`. -/
def signedPermMatrix {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) : Matrix (Fin d) (Fin d) R :=
  signDiagMatrix R w.sign * w.perm.permMatrix R

lemma signedPermMatrix_def {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) :
    signedPermMatrix R w = signDiagMatrix R w.sign * w.perm.permMatrix R := (rfl)

@[simp]
lemma signedPermMatrix_apply {d : ℕ} (R : Type*) [Ring R] (w : SignedPerm d) (i j : Fin d) :
    signedPermMatrix R w i j = if j = w.perm i then (if w.sign i then -1 else 1) else 0 := by
  rw [signedPermMatrix, signDiagMatrix, Matrix.diagonal_mul]
  change (if w.sign i then (-1 : R) else 1) * w.perm.toPEquiv.toMatrix i j = _
  simp only [PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, Option.mem_def, Option.some_inj, eq_comm]
  split_ifs <;> simp

private def invOfInj {d : ℕ} (f : Fin d → Fin d) (j : Fin d) : Fin d :=
  ((List.finRange d).find? fun i ↦ f i == j).getD j

private lemma invOfInj_right {d : ℕ} {f : Fin d → Fin d} (hf : Function.Injective f) (j : Fin d) :
    f (invOfInj f j) = j := by
  obtain ⟨i₀, rfl⟩ := Finite.injective_iff_surjective.mp hf j
  have hsome : ((List.finRange d).find? fun i ↦ f i == f i₀).isSome :=
    List.find?_isSome.mpr ⟨i₀, List.mem_finRange i₀, beq_self_eq_true _⟩
  obtain ⟨k, hk⟩ := Option.isSome_iff_exists.mp hsome
  rw [invOfInj, hk, Option.getD_some]
  have hpred := List.find?_some hk
  exact eq_of_beq hpred

/-- Construct an `Equiv.Perm (Fin 4)` computably from a 0-indexed injective 4-tuple. -/
def mkPerm4 (f : Fin 4 → Fin 4) (hf : Function.Injective f) : Equiv.Perm (Fin 4) where
  toFun := f
  invFun := invOfInj f
  left_inv i := hf (invOfInj_right hf (f i))
  right_inv := invOfInj_right hf

@[simp]
lemma mkPerm4_apply (f : Fin 4 → Fin 4) (hf : Function.Injective f) (i : Fin 4) :
    mkPerm4 f hf i = f i := (rfl)

/-- Construct an `Equiv.Perm (Fin 8)` computably from a 0-indexed injective 8-tuple. -/
def mkPerm8 (f : Fin 8 → Fin 8) (hf : Function.Injective f) : Equiv.Perm (Fin 8) where
  toFun := f
  invFun := invOfInj f
  left_inv i := hf (invOfInj_right hf (f i))
  right_inv := invOfInj_right hf

@[simp]
lemma mkPerm8_apply (f : Fin 8 → Fin 8) (hf : Function.Injective f) (i : Fin 8) :
    mkPerm8 f hf i = f i := (rfl)

/-- Helper building a `SignedPerm 4` from an injective 0-indexed 4-tuple and sign vector. -/
def mkSignedPerm4 (f : Fin 4 → Fin 4) (hf : Function.Injective f) (s : Fin 4 → Bool) :
    SignedPerm 4 :=
  ⟨mkPerm4 f hf, s⟩

@[simp]
lemma mkSignedPerm4_perm (f : Fin 4 → Fin 4) (hf : Function.Injective f) (s : Fin 4 → Bool) :
    (mkSignedPerm4 f hf s).perm = mkPerm4 f hf := (rfl)

@[simp]
lemma mkSignedPerm4_sign (f : Fin 4 → Fin 4) (hf : Function.Injective f) (s : Fin 4 → Bool) :
    (mkSignedPerm4 f hf s).sign = s := (rfl)

/-- The 4D $\mathcal{N}=1$ Chiral Multiplet (`CM`) signed permutation quartet
$\{\langle 1\bar{4}2\bar{3}\rangle, \langle 23\bar{1}\bar{4}\rangle,
\langle 3\bar{2}\bar{4}1\rangle, \langle 4132\rangle\}$. -/
def cmQuartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 3, 1, 2] (by decide) ![false, true, false, true]
  | 1 => mkSignedPerm4 ![1, 2, 0, 3] (by decide) ![false, false, true, true]
  | 2 => mkSignedPerm4 ![2, 1, 3, 0] (by decide) ![false, true, true, false]
  | 3 => mkSignedPerm4 ![3, 0, 2, 1] (by decide) ![false, false, false, false]

/-- The 4D $\mathcal{N}=1$ Tensor Multiplet (`TM`) signed permutation quartet
$\{\langle 1\bar{3}\bar{4}\bar{2}\rangle, \langle 24\bar{3}1\rangle,
\langle 312\bar{4}\rangle, \langle 4\bar{2}13\rangle\}$. -/
def tmQuartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 2, 3, 1] (by decide) ![false, true, true, true]
  | 1 => mkSignedPerm4 ![1, 3, 2, 0] (by decide) ![false, false, true, false]
  | 2 => mkSignedPerm4 ![2, 0, 1, 3] (by decide) ![false, false, false, true]
  | 3 => mkSignedPerm4 ![3, 1, 0, 2] (by decide) ![false, true, false, false]

/-- The 4D $\mathcal{N}=1$ Vector Multiplet (`VM`) signed permutation quartet
$\{\langle 13\bar{2}\bar{4}\rangle, \langle 2\bar{4}1\bar{3}\rangle,
\langle 3\bar{1}\bar{4}2\rangle, \langle 4231\rangle\}$. -/
def vmQuartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 2, 1, 3] (by decide) ![false, false, true, true]
  | 1 => mkSignedPerm4 ![1, 3, 0, 2] (by decide) ![false, true, false, true]
  | 2 => mkSignedPerm4 ![2, 0, 3, 1] (by decide) ![false, true, true, false]
  | 3 => mkSignedPerm4 ![3, 1, 2, 0] (by decide) ![false, false, false, false]

/-- The 4D $\mathcal{N}=1$ `VM₁` signed permutation quartet
$\{\langle 1\bar{4}\bar{3}2\rangle, \langle \bar{2}\bar{3}41\rangle,
\langle 3\bar{2}1\bar{4}\rangle, \langle 4123\rangle\}$. -/
def vm1Quartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 3, 2, 1] (by decide) ![false, true, true, false]
  | 1 => mkSignedPerm4 ![1, 2, 3, 0] (by decide) ![true, true, false, false]
  | 2 => mkSignedPerm4 ![2, 1, 0, 3] (by decide) ![false, true, false, true]
  | 3 => mkSignedPerm4 ![3, 0, 1, 2] (by decide) ![false, false, false, false]

/-- The 4D $\mathcal{N}=1$ `VM₂` signed permutation quartet
$\{\langle 12\bar{4}\bar{3}\rangle, \langle \bar{2}13\bar{4}\rangle,
\langle 3421\rangle, \langle 4\bar{3}1\bar{2}\rangle\}$. -/
def vm2Quartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 1, 3, 2] (by decide) ![false, false, true, true]
  | 1 => mkSignedPerm4 ![1, 0, 2, 3] (by decide) ![true, false, false, true]
  | 2 => mkSignedPerm4 ![2, 3, 1, 0] (by decide) ![false, false, false, false]
  | 3 => mkSignedPerm4 ![3, 2, 0, 1] (by decide) ![false, true, false, true]

/-- The 4D $\mathcal{N}=1$ `VM₃` (diadem `O`) signed permutation quartet
$\{\langle 12\bar{3}\bar{4}\rangle, \langle \bar{2}1\bar{4}3\rangle,
\langle 3412\rangle, \langle 4\bar{3}\bar{2}1\rangle\}$. -/
def vm3Quartet : Fin 4 → SignedPerm 4
  | 0 => mkSignedPerm4 ![0, 1, 2, 3] (by decide) ![false, false, true, true]
  | 1 => mkSignedPerm4 ![1, 0, 3, 2] (by decide) ![true, false, true, false]
  | 2 => mkSignedPerm4 ![2, 3, 0, 1] (by decide) ![false, false, false, false]
  | 3 => mkSignedPerm4 ![3, 2, 1, 0] (by decide) ![false, true, true, false]

/-- Helper building a `SignedPerm 8` from boolean factor `r` and 0-indexed 8-tuple `f`. -/
def mkSignedPerm8 (r : ℕ) (f : Fin 8 → Fin 8) (hf : Function.Injective f) : SignedPerm 8 :=
  ⟨mkPerm8 f hf, natToBoolFactor 8 r⟩

@[simp]
lemma mkSignedPerm8_perm (r : ℕ) (f : Fin 8 → Fin 8) (hf : Function.Injective f) :
    (mkSignedPerm8 r f hf).perm = mkPerm8 f hf := (rfl)

@[simp]
lemma mkSignedPerm8_sign (r : ℕ) (f : Fin 8 → Fin 8) (hf : Function.Injective f) :
    (mkSignedPerm8 r f hf).sign = natToBoolFactor 8 r := (rfl)

/-- The 4D $\mathcal{N}=2$ Chiral-Chiral (`CC` / `CMCM`) supermultiplet octet. -/
def ccOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 170 ![0, 3, 1, 2, 4, 7, 5, 6] (by decide)
  | 1 => mkSignedPerm8 204 ![1, 2, 0, 3, 5, 6, 4, 7] (by decide)
  | 2 => mkSignedPerm8 102 ![2, 1, 3, 0, 6, 5, 7, 4] (by decide)
  | 3 => mkSignedPerm8 0   ![3, 0, 2, 1, 7, 4, 6, 5] (by decide)
  | 4 => mkSignedPerm8 15  ![4, 7, 5, 6, 0, 3, 1, 2] (by decide)
  | 5 => mkSignedPerm8 105 ![5, 6, 4, 7, 1, 2, 0, 3] (by decide)
  | 6 => mkSignedPerm8 195 ![6, 5, 7, 4, 2, 1, 3, 0] (by decide)
  | 7 => mkSignedPerm8 165 ![7, 4, 6, 5, 3, 0, 2, 1] (by decide)

/-- The 4D $\mathcal{N}=2$ Chiral-Vector (`CV` / `CMVM`) supermultiplet octet. -/
def cvOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 170 ![0, 3, 1, 2, 5, 7, 4, 6] (by decide)
  | 1 => mkSignedPerm8 204 ![1, 2, 0, 3, 4, 6, 5, 7] (by decide)
  | 2 => mkSignedPerm8 6   ![2, 1, 3, 0, 7, 5, 6, 4] (by decide)
  | 3 => mkSignedPerm8 96  ![3, 0, 2, 1, 6, 4, 7, 5] (by decide)
  | 4 => mkSignedPerm8 210 ![4, 7, 5, 6, 1, 3, 0, 2] (by decide)
  | 5 => mkSignedPerm8 180 ![5, 6, 4, 7, 0, 2, 1, 3] (by decide)
  | 6 => mkSignedPerm8 126 ![6, 5, 7, 4, 3, 1, 2, 0] (by decide)
  | 7 => mkSignedPerm8 24  ![7, 4, 6, 5, 2, 0, 3, 1] (by decide)

/-- The 4D $\mathcal{N}=2$ Chiral-Tensor (`CT` / `CMTM`) supermultiplet octet. -/
def ctOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 234 ![0, 3, 1, 2, 4, 6, 7, 5] (by decide)
  | 1 => mkSignedPerm8 76  ![1, 2, 0, 3, 5, 7, 6, 4] (by decide)
  | 2 => mkSignedPerm8 134 ![2, 1, 3, 0, 6, 4, 5, 7] (by decide)
  | 3 => mkSignedPerm8 32  ![3, 0, 2, 1, 7, 5, 4, 6] (by decide)
  | 4 => mkSignedPerm8 11  ![4, 7, 5, 6, 0, 2, 3, 1] (by decide)
  | 5 => mkSignedPerm8 173 ![5, 6, 4, 7, 1, 3, 2, 0] (by decide)
  | 6 => mkSignedPerm8 103 ![6, 5, 7, 4, 2, 0, 1, 3] (by decide)
  | 7 => mkSignedPerm8 193 ![7, 4, 6, 5, 3, 1, 0, 2] (by decide)

/-- The Gates-Rana original (`O`) off-shell supermultiplet octet on the Rana subgroup
$\mathcal{R}_8$. -/
def origOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 0   ![0, 1, 2, 3, 4, 5, 6, 7] (by decide)
  | 1 => mkSignedPerm8 170 ![1, 0, 3, 2, 5, 4, 7, 6] (by decide)
  | 2 => mkSignedPerm8 102 ![2, 3, 0, 1, 6, 7, 4, 5] (by decide)
  | 3 => mkSignedPerm8 60  ![3, 2, 1, 0, 7, 6, 5, 4] (by decide)
  | 4 => mkSignedPerm8 150 ![4, 5, 6, 7, 0, 1, 2, 3] (by decide)
  | 5 => mkSignedPerm8 240 ![5, 4, 7, 6, 1, 0, 3, 2] (by decide)
  | 6 => mkSignedPerm8 90  ![6, 7, 4, 5, 2, 3, 0, 1] (by decide)
  | 7 => mkSignedPerm8 51  ![7, 6, 5, 4, 3, 2, 1, 0] (by decide)

/-- The 4D $\mathcal{N}=2$ Tensor-Tensor (`TT` / `TMTM`) supermultiplet octet. -/
def ttOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 238 ![0, 2, 3, 1, 4, 6, 7, 5] (by decide)
  | 1 => mkSignedPerm8 68  ![1, 3, 2, 0, 5, 7, 6, 4] (by decide)
  | 2 => mkSignedPerm8 136 ![2, 0, 1, 3, 6, 4, 5, 7] (by decide)
  | 3 => mkSignedPerm8 34  ![3, 1, 0, 2, 7, 5, 4, 6] (by decide)
  | 4 => mkSignedPerm8 75  ![4, 6, 7, 5, 0, 2, 3, 1] (by decide)
  | 5 => mkSignedPerm8 225 ![5, 7, 6, 4, 1, 3, 2, 0] (by decide)
  | 6 => mkSignedPerm8 45  ![6, 4, 5, 7, 2, 0, 1, 3] (by decide)
  | 7 => mkSignedPerm8 135 ![7, 5, 4, 6, 3, 1, 0, 2] (by decide)

/-- The 4D $\mathcal{N}=2$ Vector-Vector (`VV` / `VMVM`) supermultiplet octet. -/
def vvOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 204 ![0, 2, 1, 3, 4, 6, 5, 7] (by decide)
  | 1 => mkSignedPerm8 170 ![1, 3, 0, 2, 5, 7, 4, 6] (by decide)
  | 2 => mkSignedPerm8 102 ![2, 0, 3, 1, 6, 4, 7, 5] (by decide)
  | 3 => mkSignedPerm8 0   ![3, 1, 2, 0, 7, 5, 6, 4] (by decide)
  | 4 => mkSignedPerm8 105 ![4, 6, 5, 7, 0, 2, 1, 3] (by decide)
  | 5 => mkSignedPerm8 15  ![5, 7, 4, 6, 1, 3, 0, 2] (by decide)
  | 6 => mkSignedPerm8 195 ![6, 4, 7, 5, 2, 0, 3, 1] (by decide)
  | 7 => mkSignedPerm8 165 ![7, 5, 6, 4, 3, 1, 2, 0] (by decide)

/-- The 4D $\mathcal{N}=2$ Tensor-Vector (`TV` / `TMVM`) supermultiplet octet. -/
def tvOctet : Fin 8 → SignedPerm 8
  | 0 => mkSignedPerm8 174 ![0, 2, 3, 1, 5, 7, 4, 6] (by decide)
  | 1 => mkSignedPerm8 196 ![1, 3, 2, 0, 4, 6, 5, 7] (by decide)
  | 2 => mkSignedPerm8 8   ![2, 0, 1, 3, 7, 5, 6, 4] (by decide)
  | 3 => mkSignedPerm8 98  ![3, 1, 0, 2, 6, 4, 7, 5] (by decide)
  | 4 => mkSignedPerm8 11  ![4, 6, 7, 5, 1, 3, 0, 2] (by decide)
  | 5 => mkSignedPerm8 97  ![5, 7, 6, 4, 0, 2, 1, 3] (by decide)
  | 6 => mkSignedPerm8 173 ![6, 4, 5, 7, 3, 1, 2, 0] (by decide)
  | 7 => mkSignedPerm8 199 ![7, 5, 4, 6, 2, 0, 3, 1] (by decide)

/-! ### 3. Block Concatenation, Cyclic 4-Bit Flips, HYMN, and Holoraumy -/

/-- Block-diagonal concatenation $\sigma \oplus \tau \in S_{2d}$ fixing the upper and lower $d$
blocks (`I = 1, ..., 4` branch of the recursive construction). -/
def concatPermDiag {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (2 * d)) :=
  finProdFinEquiv.permCongr
    ((Equiv.refl (Fin 2)).prodShear fun i : Fin 2 ↦ if i = 0 then σ else τ)

/-- Off-diagonal block concatenation in $S_{2d}$ shifting the first permutation into the upper
values $\{d, \dots, 2d-1\}$ and the second into $\{0, \dots, d-1\}$ (`I = 5, ..., 8` branch). -/
def concatPermOffDiag {d : ℕ} (σ τ : Equiv.Perm (Fin d)) : Equiv.Perm (Fin (2 * d)) :=
  finProdFinEquiv.permCongr
    ((Equiv.swap (0 : Fin 2) 1).prodShear fun i : Fin 2 ↦ if i = 0 then σ else τ)

@[simp]
lemma concatPermDiag_apply {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (a : Fin 2) (k : Fin d) :
    concatPermDiag σ τ (finProdFinEquiv (a, k)) =
      finProdFinEquiv (a, if a = 0 then σ k else τ k) := by
  simp only [concatPermDiag, Equiv.permCongr_apply, Equiv.symm_apply_apply, Equiv.prodShear_apply,
    Equiv.refl_apply]
  split_ifs <;> rfl

@[simp]
lemma concatPermOffDiag_apply {d : ℕ} (σ τ : Equiv.Perm (Fin d)) (a : Fin 2) (k : Fin d) :
    concatPermOffDiag σ τ (finProdFinEquiv (a, k)) =
      finProdFinEquiv (Equiv.swap (0 : Fin 2) 1 a, if a = 0 then σ k else τ k) := by
  simp only [concatPermOffDiag, Equiv.permCongr_apply, Equiv.symm_apply_apply,
    Equiv.prodShear_apply]
  split_ifs <;> rfl

/-- Cyclic 4-neighboring-bit boolean mask on `Fin 8` starting at `start`. -/
def cyclicFourBitSign (start : Fin 8) : Fin 8 → Bool :=
  fun k ↦ decide (((k.val + 8 - start.val) % 8) < 4)

@[simp]
lemma cyclicFourBitSign_apply (start k : Fin 8) :
    cyclicFourBitSign start k = decide (((k.val + 8 - start.val) % 8) < 4) := (rfl)

/-- The $8 \times 8$ diagonal bitflip matrix flipping the 4 cyclic neighboring bits starting at
`start : Fin 8`. -/
def cyclicFourBitMatrix (R : Type*) [Ring R] (start : Fin 8) : Matrix (Fin 8) (Fin 8) R :=
  signDiagMatrix R (cyclicFourBitSign start)

lemma cyclicFourBitMatrix_def (R : Type*) [Ring R] (start : Fin 8) :
    cyclicFourBitMatrix R start = signDiagMatrix R (cyclicFourBitSign start) := (rfl)

/-- The Chiral-Vector bitflip matrix $\mathcal{B}_{(CV)} = \mathrm{diag}(1,1,1,-1,-1,-1,-1,1)$
(cyclic window starting at 0-based index `3`, i.e., 1-based `{4, 5, 6, 7}`). -/
def bitflipCV (R : Type*) [Ring R] : Matrix (Fin 8) (Fin 8) R :=
  cyclicFourBitMatrix R 3

/-- The Chiral-Tensor bitflip matrix $\mathcal{B}_{(CT)} = \mathrm{diag}(-1,1,1,1,1,-1,-1,-1)$
(cyclic window starting at 0-based index `5`, i.e., 1-based `{6, 7, 8, 1}`). -/
def bitflipCT (R : Type*) [Ring R] : Matrix (Fin 8) (Fin 8) R :=
  cyclicFourBitMatrix R 5

/-- The $4 \times 4$ upper block $\mathcal{M}_{(CV)} = \mathrm{diag}(1, 1, 1, -1)$. -/
def halfBitflipCV (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  signDiagMatrix R ![false, false, false, true]

/-- The $4 \times 4$ upper block $\mathcal{M}_{(CT)} = \mathrm{diag}(-1, 1, 1, 1)$. -/
def halfBitflipCT (R : Type*) [Ring R] : Matrix (Fin 4) (Fin 4) R :=
  signDiagMatrix R ![true, false, false, false]

lemma bitflipCV_def (R : Type*) [Ring R] : bitflipCV R = cyclicFourBitMatrix R 3 := (rfl)
lemma bitflipCT_def (R : Type*) [Ring R] : bitflipCT R = cyclicFourBitMatrix R 5 := (rfl)
lemma halfBitflipCV_def (R : Type*) [Ring R] :
    halfBitflipCV R = signDiagMatrix R ![false, false, false, true] := (rfl)
lemma halfBitflipCT_def (R : Type*) [Ring R] :
    halfBitflipCT R = signDiagMatrix R ![true, false, false, false] := (rfl)

/-- The HYMN chirality matrix $\hat{\mathcal{C}} = \hat{\gamma}_0 \hat{\gamma}_1 \cdots
\hat{\gamma}_{N-1}$ of an ordered tuple `(L, Rm)` of $d \times d$ matrices. -/
def hymnMatrix {d N : ℕ} {R : Type*} [Semiring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) : Matrix (Fin (2 * d)) (Fin (2 * d)) R :=
  ((List.finRange N).map fun I ↦ chiralGamma (L I) (Rm I)).prod

lemma hymnMatrix_def {d N : ℕ} {R : Type*} [Semiring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) :
    hymnMatrix L Rm = ((List.finRange N).map fun I ↦ chiralGamma (L I) (Rm I)).prod := (rfl)

/-- Signed matrix left jumper $\tilde{\mathcal{J}}^{(L)}_{AB} = L_A R_B$. -/
def signedLeftJumper {d : ℕ} {R : Type*} [Semiring R]
    (LA RB : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  LA * RB

/-- Signed matrix right jumper $\tilde{\mathcal{J}}^{(R)}_{BA} = R_B L_A$. -/
def signedRightJumper {d : ℕ} {R : Type*} [Semiring R]
    (RB LA : Matrix (Fin d) (Fin d) R) : Matrix (Fin d) (Fin d) R :=
  RB * LA

/-- Bosonic holoraumy matrix $\mathcal{B}_{IJ} = L_I R_J - L_J R_I$. -/
def bosonicHoloraumy {d N : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) (I J : Fin N) : Matrix (Fin d) (Fin d) R :=
  L I * Rm J - L J * Rm I

/-- Fermionic holoraumy matrix $\mathcal{F}_{IJ} = R_I L_J - R_J L_I$. -/
def fermionicHoloraumy {d N : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) (I J : Fin N) : Matrix (Fin d) (Fin d) R :=
  Rm I * L J - Rm J * L I

@[simp]
lemma signedLeftJumper_apply_eq {d : ℕ} {R : Type*} [Semiring R]
    (LA RB : Matrix (Fin d) (Fin d) R) : signedLeftJumper LA RB = LA * RB := (rfl)

@[simp]
lemma signedRightJumper_apply_eq {d : ℕ} {R : Type*} [Semiring R]
    (RB LA : Matrix (Fin d) (Fin d) R) : signedRightJumper RB LA = RB * LA := (rfl)

@[simp]
lemma bosonicHoloraumy_apply_eq {d N : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) (I J : Fin N) :
    bosonicHoloraumy L Rm I J = L I * Rm J - L J * Rm I := (rfl)

@[simp]
lemma fermionicHoloraumy_apply_eq {d N : ℕ} {R : Type*} [Ring R]
    (L Rm : Fin N → Matrix (Fin d) (Fin d) R) (I J : Fin N) :
    fermionicHoloraumy L Rm I J = Rm I * L J - Rm J * L I := (rfl)

end Papers.arxiv_2304_09830
