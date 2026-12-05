module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Cailing Yao, Bingzhe Hou, Xiaoqi Feng,
   "Some invariants of $U(1,1;\mathbb{H})$ and diagonalization", arXiv:2306.12052 (v1),
   https://arxiv.org/abs/2306.12052. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12052.Defs

/-!
# Indefinite Space $\mathbb{H}^{1,1}$, $U(1,1;\mathbb{H})$, and Cao–Parker–Wang Classification

This module formalizes the indefinite quaternionic Hermitian geometry, the $J$-unitary group
$U(1,1;\mathbb{H})$, the quaternionic Möbius action on the unit ball $\mathbb{B}$, and the
Cao–Parker–Wang classification from Section 1 of Cailing Yao, Bingzhe Hou, and Xiaoqi Feng,
*Some invariants of $U(1,1;\mathbb{H})$ and diagonalization* (`arXiv:2306.12052v1`), in Lean with
standard axioms.

1. **Indefinite Hermitian space $\mathbb{H}^{1,1}$ and $U(1,1;\mathbb{H})$**:
   The signature-$(1,1)$ matrix $J = \mathrm{diag}(1, -1)$, the indefinite Hermitian form
   $\langle z, w \rangle = w^* J z = \overline{w_0} z_0 - \overline{w_1} z_1$, the $J$-unitary
   predicate `IsJUnitaryQuat` and subgroup `U11H`, the explicit inverse formula $J T^* J$, the
   five-condition entry characterization of $U(1,1;\mathbb{H})$, and the comparison between complex
   $J$-unitary matrices $U(1,1;\mathbb{C})$ and $\mathrm{SU}(1,1)$.
2. **Quaternionic unit ball $\mathbb{B}$, Möbius action $g_T$, and Cao–Parker–Wang classification**:
   The open unit ball $\mathbb{B} = \{q \in \mathbb{H} \mid \|q\| < 1\}$, well-definedness and ball
   preservation of $g_T(z) = (a z + b)(c z + d)^{-1}$ for $T \in U(1,1;\mathbb{H})$, the group
   homomorphism `quatMobiusPerm : U11H →* Equiv.Perm quatUnitBall` with kernel $\{\pm I_2\}$, and
   the sixfold Cao–Parker–Wang classification (`IsSimpleEllipticCPW`, `IsCompoundEllipticCPW`,
   `IsSimpleParabolicCPW`, `IsCompoundParabolicCPW`, `IsSimpleLoxodromicCPW`,
   `IsCompoundLoxodromicCPW`) with pairwise disjointness, exhaustiveness, and explicit witnesses in
   $U(1,1;\mathbb{H})$ for all six classes.

## Main declarations

* `Papers.arxiv_2306_12052.indefiniteJ`, `Papers.arxiv_2306_12052.quatHyperbolicForm`,
  `Papers.arxiv_2306_12052.IsJUnitaryQuat`, `Papers.arxiv_2306_12052.U11H`,
  `Papers.arxiv_2306_12052.IsU11HSimilar`,
  `Papers.arxiv_2306_12052.isJUnitaryQuat_iff_entry_conditions`:
  $\mathbb{H}^{1,1}$, $U(1,1;\mathbb{H})$, $U(1,1;\mathbb{H})$-similarity, and entry equations.
* `Papers.arxiv_2306_12052.SatisfiesComplexEq11`, `Papers.arxiv_2306_12052.U11CDisplayed`,
  `Papers.arxiv_2306_12052.u11CDisplayed_iff_jUnitary_and_det_eq_one`,
  `Papers.arxiv_2306_12052.exists_satisfiesComplexEq11_not_u11CDisplayed`:
  relationship between complex $U(1,1;\mathbb{C})$ and $\mathrm{SU}(1,1)$.
* `Papers.arxiv_2306_12052.quatUnitBall`, `Papers.arxiv_2306_12052.quatMobiusRaw`,
  `Papers.arxiv_2306_12052.quatMobiusPerm`,
  `Papers.arxiv_2306_12052.mem_ker_quatMobiusPerm_iff`,
  `Papers.arxiv_2306_12052.cpwDelta`, `Papers.arxiv_2306_12052.IsEllipticCPW`,
  `Papers.arxiv_2306_12052.IsParabolicCPW`, `Papers.arxiv_2306_12052.IsLoxodromicCPW`,
  `Papers.arxiv_2306_12052.IsSimpleMobiusCPW`, `Papers.arxiv_2306_12052.cpw_sixfold_exhaustion`:
  quaternionic Möbius action on $\mathbb{B}$, kernel $\{\pm I_2\}$, and Cao–Parker–Wang trichotomy.

## Source correspondence

* `main.tex`, Section 1 (lines 139–204):
  - Lines 139–153 and Equation (1.1):
    `indefiniteJ`, `quatHyperbolicForm`, `IsJUnitaryQuat`, `jUnitaryQuatInv`, `U11H`,
    `IsU11HSimilar`, `isJUnitaryQuat_iff_form_preserved`, `isJUnitaryQuat_iff_entry_conditions`.
  - Lines 154–160 (complex $U(1,1;\mathbb{C})$ vs $\mathrm{SU}(1,1)$):
    `indefiniteJC`, `SatisfiesComplexEq11`, `U11CDisplayed`,
    `satisfiesComplexEq11_iff_jUnitary`, `u11CDisplayed_iff_jUnitary_and_det_eq_one`,
    `exists_satisfiesComplexEq11_not_u11CDisplayed`.
  - Lines 162–204 and Equation (1.2):
    `quatUnitBall`, `quatMobiusRaw`, `denom_ne_zero_of_mem_quatUnitBall`,
    `quatMobiusRaw_mem_quatUnitBall`, `quatMobiusPerm`, `mem_ker_quatMobiusPerm_iff`,
    `cpwDelta`, `IsSimpleEllipticCPW`, `IsCompoundEllipticCPW`, `IsEllipticCPW`,
    `IsSimpleParabolicCPW`, `IsCompoundParabolicCPW`, `IsParabolicCPW`,
    `IsSimpleLoxodromicCPW`, `IsCompoundLoxodromicCPW`, `IsLoxodromicCPW`,
    `IsSimpleMobiusCPW`, `IsCompoundMobiusCPW`, `isSimpleMobiusCPW_iff`,
    `isEllipticCPW_iff_three_cases`, `cpw_sixfold_exhaustion`, `cpw_trichotomy`.

## Formalization Notes

* In `arXiv:2306.12052v1`, Section 1 (lines 154–160), the text defines $U(1,1;\mathbb{C})$ as the
  set of all $2 \times 2$ complex matrices satisfying Equation (1.1) and states "equivalently" the
  displayed description $\{A \in M_2(\mathbb{C}) \mid b = \bar{c},\; d = \bar{a},\;
  |a|^2 - |c|^2 = 1\}$. The displayed set is the special indefinite unitary subgroup
  $\mathrm{SU}(1,1) = \{A \in U(1,1;\mathbb{C}) \mid \det A = 1\}$
  (`u11CDisplayed_iff_jUnitary_and_det_eq_one`); for instance, $A = \mathrm{diag}(i, i) \in
  M_2(\mathbb{C})$ satisfies Equation (1.1) and $A^* J A = J$ with $\det A = -1$, so $d = i \neq
  -i = \bar{a}$ (`exists_satisfiesComplexEq11_not_u11CDisplayed`).
-/

@[expose] public section

open scoped Quaternion Matrix

namespace Papers.arxiv_2306_12052

/-! ### 1. Indefinite Hermitian space $\mathbb{H}^{1,1}$, $U(1,1;\mathbb{H})$, and
$U(1,1;\mathbb{C})$ -/

section IndefiniteUnitary

/-- The signature-$(1,1)$ Hermitian matrix $J = \mathrm{diag}(1, -1)$ in $M_2(\mathbb{H})$. -/
def indefiniteJ : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `indefiniteJ`. -/
theorem indefiniteJ_def :
    indefiniteJ = Matrix.of ![![(1 : ℍ[ℝ]), 0], ![0, -1]] := rfl

@[simp, grind =] theorem indefiniteJ_zero_zero : indefiniteJ 0 0 = 1 := rfl
@[simp, grind =] theorem indefiniteJ_zero_one : indefiniteJ 0 1 = 0 := rfl
@[simp, grind =] theorem indefiniteJ_one_zero : indefiniteJ 1 0 = 0 := rfl
@[simp, grind =] theorem indefiniteJ_one_one : indefiniteJ 1 1 = -1 := rfl

@[simp, grind =]
theorem indefiniteJ_conjTranspose : indefiniteJᴴ = indefiniteJ := by
  ext i j <;> fin_cases i <;> fin_cases j <;> simp [indefiniteJ]

@[simp, grind =]
theorem indefiniteJ_mul_self : indefiniteJ * indefiniteJ = 1 := by
  ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [indefiniteJ, Matrix.mul_apply, Fin.sum_univ_two]

@[simp]
theorem isUnit_indefiniteJ : IsUnit indefiniteJ :=
  ⟨⟨indefiniteJ, indefiniteJ, indefiniteJ_mul_self, indefiniteJ_mul_self⟩, rfl⟩

/-- The indefinite Hermitian form $\langle z, w \rangle = w^* J z$ on $\mathbb{H}^{1,1}$. -/
def quatHyperbolicForm (z w : Fin 2 → ℍ[ℝ]) : ℍ[ℝ] :=
  star w ⬝ᵥ (indefiniteJ *ᵥ z)

/-- Definitional expansion of `quatHyperbolicForm`. -/
theorem quatHyperbolicForm_def (z w : Fin 2 → ℍ[ℝ]) :
    quatHyperbolicForm z w = star w ⬝ᵥ (indefiniteJ *ᵥ z) := rfl

/-- Coordinate expansion $\langle z, w \rangle = \overline{w_0}\,z_0 - \overline{w_1}\,z_1$. -/
@[simp, grind =]
theorem quatHyperbolicForm_apply (z w : Fin 2 → ℍ[ℝ]) :
    quatHyperbolicForm z w = star (w 0) * z 0 - star (w 1) * z 1 := by
  simp [quatHyperbolicForm_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- On the diagonal, $\langle z, z \rangle = (\|z_0\|^2 - \|z_1\|^2) \in \mathbb{R} \subseteq
\mathbb{H}$. -/
theorem quatHyperbolicForm_self (z : Fin 2 → ℍ[ℝ]) :
    quatHyperbolicForm z z = (((‖z 0‖ ^ 2 - ‖z 1‖ ^ 2 : ℝ)) : ℍ[ℝ]) := by
  have hsq : ∀ q : ℍ[ℝ], star q * q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := fun q ↦ by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  rw [quatHyperbolicForm_apply, hsq, hsq, Quaternion.coe_sub]

/-- Conjugate symmetry $\langle w, z \rangle = \overline{\langle z, w \rangle}$ of
`quatHyperbolicForm`. -/
theorem quatHyperbolicForm_symm (z w : Fin 2 → ℍ[ℝ]) :
    quatHyperbolicForm w z = star (quatHyperbolicForm z w) := by
  simp [quatHyperbolicForm_apply]

/-- Right $\mathbb{H}$-linearity of `quatHyperbolicForm` in its first argument:
$\langle z q, w \rangle = \langle z, w \rangle q$. -/
theorem quatHyperbolicForm_mul_right (z w : Fin 2 → ℍ[ℝ]) (q : ℍ[ℝ]) :
    quatHyperbolicForm (fun i ↦ z i * q) w = quatHyperbolicForm z w * q := by
  simp [quatHyperbolicForm_apply, sub_mul, mul_assoc]

/-- Adjoint identity $\langle A z, B w \rangle = w^* (B^* J A) z$ for $2 \times 2$ quaternionic
matrices. -/
theorem quatHyperbolicForm_mulVec (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (z w : Fin 2 → ℍ[ℝ]) :
    quatHyperbolicForm (A *ᵥ z) (B *ᵥ w) = star w ⬝ᵥ ((Bᴴ * indefiniteJ * A) *ᵥ z) := by
  have hstar : star (B *ᵥ w) = star w ᵥ* Bᴴ := by
    ext j <;> simp [Matrix.mulVec, Matrix.vecMul, dotProduct, Fin.sum_univ_two]
  rw [quatHyperbolicForm_def, hstar, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
    ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- Predicate that $A \in M_2(\mathbb{H})$ belongs to $U(1,1;\mathbb{H})$, i.e., $A$ is invertible
and $A^* J A = J$. -/
def IsJUnitaryQuat (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsUnit A ∧ Aᴴ * indefiniteJ * A = indefiniteJ

/-- Definitional expansion of `IsJUnitaryQuat`. -/
theorem isJUnitaryQuat_def (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsJUnitaryQuat A = (IsUnit A ∧ Aᴴ * indefiniteJ * A = indefiniteJ) := rfl

/-- Explicit inverse formula $J T^* J$ for $T \in U(1,1;\mathbb{H})$. -/
def jUnitaryQuatInv (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
  indefiniteJ * Tᴴ * indefiniteJ

/-- Entrywise formula for $J T^* J$:
$\begin{bmatrix} \overline{a} & -\overline{c} \\ -\overline{b} & \overline{d} \end{bmatrix}$. -/
theorem jUnitaryQuatInv_eq_of (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    jUnitaryQuatInv T =
      Matrix.of ![![star (T 0 0), -star (T 1 0)], ![-star (T 0 1), star (T 1 1)]] := by
  refine Matrix.ext fun i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    simp [jUnitaryQuatInv, indefiniteJ, Matrix.mul_apply, Matrix.vecMul, dotProduct,
      Fin.sum_univ_two]

/-- Over $\mathbb{H}$, the single identity $A^* J A = J$ already implies invertibility of $A$ with
two-sided inverse $J A^* J$, so `IsJUnitaryQuat A ↔ Aᴴ * indefiniteJ * A = indefiniteJ`. -/
@[simp, grind =]
theorem isJUnitaryQuat_iff_conjTranspose_mul_eq (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsJUnitaryQuat A ↔ Aᴴ * indefiniteJ * A = indefiniteJ := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  have hleft : jUnitaryQuatInv A * A = 1 := by
    calc
      indefiniteJ * Aᴴ * indefiniteJ * A
        = indefiniteJ * (Aᴴ * indefiniteJ * A) := by simp only [Matrix.mul_assoc]
      _ = indefiniteJ * indefiniteJ := by rw [h]
      _ = 1 := indefiniteJ_mul_self
  exact (Matrix.isUnit_iff_exists_eq_one_mul A).mpr ⟨jUnitaryQuatInv A, hleft⟩

theorem IsJUnitaryQuat.isUnit {A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hA : IsJUnitaryQuat A) :
    IsUnit A := hA.1

theorem IsJUnitaryQuat.conjTranspose_mul_indefiniteJ_mul {A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : IsJUnitaryQuat A) : Aᴴ * indefiniteJ * A = indefiniteJ := hA.2

/-- Left inverse identity $(J T^* J) T = I_2$ for $T \in U(1,1;\mathbb{H})$. -/
theorem jUnitaryQuatInv_mul {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    jUnitaryQuatInv T * T = 1 := by
  calc
    indefiniteJ * Tᴴ * indefiniteJ * T
      = indefiniteJ * (Tᴴ * indefiniteJ * T) := by simp only [Matrix.mul_assoc]
    _ = indefiniteJ * indefiniteJ := by rw [hT.2]
    _ = 1 := indefiniteJ_mul_self

/-- Right inverse identity $T (J T^* J) = I_2$ for $T \in U(1,1;\mathbb{H})$. -/
theorem mul_jUnitaryQuatInv {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    T * jUnitaryQuatInv T = 1 :=
  (Matrix.mul_eq_one_iff_eq_one_mul T (jUnitaryQuatInv T)).mpr (jUnitaryQuatInv_mul hT)

/-- Dual $J$-unitary identity $T J T^* = J$ for $T \in U(1,1;\mathbb{H})$. -/
theorem IsJUnitaryQuat.mul_indefiniteJ_mul_conjTranspose {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) : T * indefiniteJ * Tᴴ = indefiniteJ := by
  calc
    T * indefiniteJ * Tᴴ
      = (T * indefiniteJ * Tᴴ * indefiniteJ) * indefiniteJ := by
          rw [Matrix.mul_assoc _ indefiniteJ indefiniteJ, indefiniteJ_mul_self, Matrix.mul_one]
    _ = (T * jUnitaryQuatInv T) * indefiniteJ := by
          simp only [jUnitaryQuatInv, Matrix.mul_assoc]
    _ = indefiniteJ := by rw [mul_jUnitaryQuatInv hT, Matrix.one_mul]

/-- Closure of `IsJUnitaryQuat` under conjugate transpose. -/
theorem IsJUnitaryQuat.conjTranspose {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    IsJUnitaryQuat Tᴴ := by
  rw [isJUnitaryQuat_iff_conjTranspose_mul_eq, Matrix.conjTranspose_conjTranspose]
  exact hT.mul_indefiniteJ_mul_conjTranspose

/-- Closure of `IsJUnitaryQuat` under `jUnitaryQuatInv`. -/
theorem IsJUnitaryQuat.jUnitaryQuatInv_mem {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) : IsJUnitaryQuat (jUnitaryQuatInv T) := by
  rw [isJUnitaryQuat_iff_conjTranspose_mul_eq]
  calc
    (indefiniteJ * Tᴴ * indefiniteJ)ᴴ * indefiniteJ * (indefiniteJ * Tᴴ * indefiniteJ)
      = indefiniteJ * T * (indefiniteJ * indefiniteJ) * indefiniteJ * Tᴴ * indefiniteJ := by
          simp only [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
            indefiniteJ_conjTranspose, Matrix.mul_assoc]
    _ = indefiniteJ * (T * indefiniteJ * Tᴴ) * indefiniteJ := by
          rw [indefiniteJ_mul_self, Matrix.mul_one]
          simp only [Matrix.mul_assoc]
    _ = indefiniteJ := by
          rw [hT.mul_indefiniteJ_mul_conjTranspose, Matrix.mul_assoc, indefiniteJ_mul_self,
            Matrix.mul_one]

theorem isJUnitaryQuat_one : IsJUnitaryQuat (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  simp [IsJUnitaryQuat]

theorem isJUnitaryQuat_neg_one : IsJUnitaryQuat (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  rw [isJUnitaryQuat_iff_conjTranspose_mul_eq]
  simp

theorem IsJUnitaryQuat.mul {A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hA : IsJUnitaryQuat A) (hB : IsJUnitaryQuat B) : IsJUnitaryQuat (A * B) := by
  rw [isJUnitaryQuat_iff_conjTranspose_mul_eq]
  calc
    (A * B)ᴴ * indefiniteJ * (A * B)
      = Bᴴ * (Aᴴ * indefiniteJ * A) * B := by simp [Matrix.conjTranspose_mul, Matrix.mul_assoc]
    _ = indefiniteJ := by rw [hA.2, hB.2]

/-- Preservation of the indefinite Hermitian form $\langle A z, A w \rangle = \langle z, w \rangle$
characterizes $U(1,1;\mathbb{H})$. -/
theorem isJUnitaryQuat_iff_form_preserved (A : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsJUnitaryQuat A ↔
      ∀ z w : Fin 2 → ℍ[ℝ], quatHyperbolicForm (A *ᵥ z) (A *ᵥ w) = quatHyperbolicForm z w := by
  rw [isJUnitaryQuat_iff_conjTranspose_mul_eq]
  constructor
  · intro h z w
    rw [quatHyperbolicForm_mulVec, h, quatHyperbolicForm_def]
  · intro h
    ext i j <;>
    · have hij := h (Pi.single j 1) (Pi.single i 1)
      rw [quatHyperbolicForm_mulVec, quatHyperbolicForm_def] at hij
      have hsingle : ∀ (M : Matrix (Fin 2) (Fin 2) ℍ[ℝ]),
          star (Pi.single i (1 : ℍ[ℝ])) ⬝ᵥ (M *ᵥ Pi.single j 1) = M i j := fun M ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.single_apply]
      rw [hsingle, hsingle] at hij
      simp [hij]

/-- Five-equation entry characterization of $U(1,1;\mathbb{H})$:
$T = \begin{bmatrix} a & b \\ c & d \end{bmatrix} \in U(1,1;\mathbb{H})$ if and only if
$\|a\| = \|d\|$, $\|b\| = \|c\|$, $\|a\|^2 - \|c\|^2 = 1$, $\overline{a} b = \overline{c} d$, and
$a \overline{c} = b \overline{d}$. -/
theorem isJUnitaryQuat_iff_entry_conditions (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsJUnitaryQuat T ↔
      ‖T 0 0‖ = ‖T 1 1‖ ∧ ‖T 0 1‖ = ‖T 1 0‖ ∧ ‖T 0 0‖ ^ 2 - ‖T 1 0‖ ^ 2 = 1 ∧
        star (T 0 0) * T 0 1 = star (T 1 0) * T 1 1 ∧
        T 0 0 * star (T 1 0) = T 0 1 * star (T 1 1) := by
  have hstar_self : ∀ q : ℍ[ℝ], star q * q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := fun q ↦ by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, ← sq]
  have hself_star : ∀ q : ℍ[ℝ], q * star q = (((‖q‖ ^ 2 : ℝ)) : ℍ[ℝ]) := fun q ↦ by
    rw [Quaternion.self_mul_star, Quaternion.normSq_eq_norm_mul_self, ← sq]
  constructor
  · intro hT
    have hL := hT.conjTranspose_mul_indefiniteJ_mul
    have hR := hT.mul_indefiniteJ_mul_conjTranspose
    have hL00 : (Tᴴ * indefiniteJ * T) 0 0 = indefiniteJ 0 0 := congrFun (congrFun hL 0) 0
    have hL01 : (Tᴴ * indefiniteJ * T) 0 1 = indefiniteJ 0 1 := congrFun (congrFun hL 0) 1
    have hL11 : (Tᴴ * indefiniteJ * T) 1 1 = indefiniteJ 1 1 := congrFun (congrFun hL 1) 1
    have hR00 : (T * indefiniteJ * Tᴴ) 0 0 = indefiniteJ 0 0 := congrFun (congrFun hR 0) 0
    have hR01 : (T * indefiniteJ * Tᴴ) 0 1 = indefiniteJ 0 1 := congrFun (congrFun hR 0) 1
    simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
      indefiniteJ_zero_zero, indefiniteJ_zero_one, indefiniteJ_one_zero, indefiniteJ_one_one,
      mul_zero, add_zero, zero_add, mul_neg, mul_one, neg_mul] at hL00 hL01 hL11 hR00 hR01
    have hac : ‖T 0 0‖ ^ 2 - ‖T 1 0‖ ^ 2 = 1 := by
      have hre := congrArg QuaternionAlgebra.re hL00
      rw [Quaternion.re_add, Quaternion.re_neg, hstar_self, hstar_self, Quaternion.re_coe,
        Quaternion.re_coe, Quaternion.re_one] at hre
      linarith
    have hdb : ‖T 1 1‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1 := by
      have hre := congrArg QuaternionAlgebra.re hL11
      rw [Quaternion.re_add, Quaternion.re_neg, hstar_self, hstar_self, Quaternion.re_coe,
        Quaternion.re_coe, Quaternion.re_neg, Quaternion.re_one] at hre
      linarith
    have hab : ‖T 0 0‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1 := by
      have hre := congrArg QuaternionAlgebra.re hR00
      rw [Quaternion.re_add, Quaternion.re_neg, hself_star, hself_star, Quaternion.re_coe,
        Quaternion.re_coe, Quaternion.re_one] at hre
      linarith
    have hbc_sq : ‖T 0 1‖ ^ 2 = ‖T 1 0‖ ^ 2 := by linarith
    have had_sq : ‖T 0 0‖ ^ 2 = ‖T 1 1‖ ^ 2 := by linarith
    refine ⟨(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp had_sq,
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hbc_sq, hac, ?_, ?_⟩
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hL01)
    · exact eq_of_sub_eq_zero (by simpa [sub_eq_add_neg] using hR01)
  · rintro ⟨had, hbc, hac, h1, _⟩
    rw [isJUnitaryQuat_iff_conjTranspose_mul_eq]
    have hdb : ‖T 1 1‖ ^ 2 - ‖T 0 1‖ ^ 2 = 1 := by rw [← had, hbc]; exact hac
    have h2 : star (T 0 1) * T 0 0 = star (T 1 1) * T 1 0 := by
      simpa using congrArg star h1
    refine Matrix.ext fun i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Fin.zero_eta, Fin.isValue, indefiniteJ_zero_zero, indefiniteJ_zero_one,
        indefiniteJ_one_zero, indefiniteJ_one_one, mul_one, mul_zero, add_zero, zero_add,
        mul_neg, neg_mul, hstar_self]
      rw [← sub_eq_add_neg, ← Quaternion.coe_sub, hac, Quaternion.coe_one]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h1]
    · simp [Matrix.mul_apply, Fin.sum_univ_two, h2]
    · simp only [Matrix.mul_apply, Fin.sum_univ_two, Matrix.conjTranspose_apply,
        Fin.mk_one, Fin.isValue, indefiniteJ_zero_zero, indefiniteJ_zero_one,
        indefiniteJ_one_zero, indefiniteJ_one_one, mul_one, mul_zero, add_zero, zero_add,
        mul_neg, neg_mul, hstar_self]
      rw [← sub_eq_add_neg, ← Quaternion.coe_sub, ← Quaternion.coe_one, ← Quaternion.coe_neg,
        Quaternion.coe_inj]
      linarith

/-- The indefinite quaternionic unitary group $U(1,1;\mathbb{H})$ as a subgroup of
$\mathrm{GL}_2(\mathbb{H})$. -/
def U11H : Subgroup (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ where
  carrier := { g | IsJUnitaryQuat (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) }
  one_mem' := isJUnitaryQuat_one
  mul_mem' h₁ h₂ := h₁.mul h₂
  inv_mem' {g} hg := by
    have hinv : ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
        jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
      calc
        ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
          = ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
              ((g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
                jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) := by
                  rw [mul_jUnitaryQuatInv hg, Matrix.mul_one]
        _ = (((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
              (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *
              jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by rw [Matrix.mul_assoc]
        _ = jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
              rw [Units.inv_mul, Matrix.one_mul]
    change IsJUnitaryQuat ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
    rw [hinv]
    exact hg.jUnitaryQuatInv_mem

@[simp, grind =]
theorem mem_U11H_iff (g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
    g ∈ U11H ↔ IsJUnitaryQuat (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := Iff.rfl

/-- Canonical constructor lifting any $T \in M_2(\mathbb{H})$ satisfying `IsJUnitaryQuat T` to an
element of `U11H`. -/
def mkU11H (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (hT : IsJUnitaryQuat T) : U11H :=
  ⟨⟨T, jUnitaryQuatInv T, mul_jUnitaryQuatInv hT, jUnitaryQuatInv_mul hT⟩, hT⟩

@[simp, grind =]
theorem coe_mkU11H (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (hT : IsJUnitaryQuat T) :
    (((mkU11H T hT : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
      Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = T := rfl

@[simp, grind =]
theorem coe_inv_mkU11H (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (hT : IsJUnitaryQuat T) :
    ((((mkU11H T hT : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ)⁻¹ :
        (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
      Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = jUnitaryQuatInv T := rfl

/-- For $g \in U(1,1;\mathbb{H})$, the matrix inverse of $g$ equals $J g^* J$. -/
theorem val_inv_of_mem_U11H {g : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ} (hg : g ∈ U11H) :
    ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) =
      jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by
  calc
    ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
      = ((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
          ((g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
            jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) := by
              rw [mul_jUnitaryQuatInv hg, Matrix.mul_one]
    _ = (((g⁻¹ : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) *
          (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ])) *
          jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by rw [Matrix.mul_assoc]
    _ = jUnitaryQuatInv (g : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) := by rw [Units.inv_mul, Matrix.one_mul]

/-- $U(1,1;\mathbb{H})$-similarity of $2 \times 2$ quaternionic matrices. -/
def IsU11HSimilar (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsGroupSimilar U11H A B

/-- Definitional expansion of `IsU11HSimilar`. -/
theorem isU11HSimilar_def (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsU11HSimilar A B = IsGroupSimilar U11H A B := rfl

/-- Characterization of `IsU11HSimilar A B` via $X \in U(1,1;\mathbb{H})$ satisfying
$X A (J X^* J) = B$. -/
theorem isU11HSimilar_iff_exists_conj (A B : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsU11HSimilar A B ↔
      ∃ X : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat X ∧
        X * A * jUnitaryQuatInv X = B := by
  rw [isU11HSimilar_def, isGroupSimilar_iff_exists_conj_inv]
  constructor
  · rintro ⟨x, hx, hEq⟩
    exact ⟨x, hx, by rwa [val_inv_of_mem_U11H hx] at hEq⟩
  · rintro ⟨X, hX, hEq⟩
    exact ⟨(mkU11H X hX : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ), hX, hEq⟩

/-- The complex signature-$(1,1)$ Hermitian matrix $J_{\mathbb{C}} = \mathrm{diag}(1, -1)$ in
$M_2(\mathbb{C})$. -/
def indefiniteJC : Matrix (Fin 2) (Fin 2) ℂ :=
  Matrix.of ![![1, 0], ![0, -1]]

/-- Definitional expansion of `indefiniteJC`. -/
theorem indefiniteJC_def :
    indefiniteJC = Matrix.of ![![(1 : ℂ), 0], ![0, -1]] := rfl

/-- Predicate that $A \in M_2(\mathbb{C})$ satisfies the five complex entry conditions analogous to
those defining $U(1,1;\mathbb{H})$. -/
def SatisfiesComplexEq11 (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  ‖A 0 0‖ = ‖A 1 1‖ ∧ ‖A 0 1‖ = ‖A 1 0‖ ∧ ‖A 0 0‖ ^ 2 - ‖A 1 0‖ ^ 2 = 1 ∧
    star (A 0 0) * A 0 1 = star (A 1 0) * A 1 1 ∧
    A 0 0 * star (A 1 0) = A 0 1 * star (A 1 1)

/-- Definitional expansion of `SatisfiesComplexEq11`. -/
theorem satisfiesComplexEq11_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    SatisfiesComplexEq11 A =
      (‖A 0 0‖ = ‖A 1 1‖ ∧ ‖A 0 1‖ = ‖A 1 0‖ ∧ ‖A 0 0‖ ^ 2 - ‖A 1 0‖ ^ 2 = 1 ∧
        star (A 0 0) * A 0 1 = star (A 1 0) * A 1 1 ∧
        A 0 0 * star (A 1 0) = A 0 1 * star (A 1 1)) := rfl

/-- The displayed three-condition subset
$\{A \in M_2(\mathbb{C}) \mid b = \bar{c},\; d = \bar{a},\; |a|^2 - |c|^2 = 1\}$, which equals
$\mathrm{SU}(1,1)$. -/
def U11CDisplayed (A : Matrix (Fin 2) (Fin 2) ℂ) : Prop :=
  A 0 1 = star (A 1 0) ∧ A 1 1 = star (A 0 0) ∧ ‖A 0 0‖ ^ 2 - ‖A 1 0‖ ^ 2 = 1

/-- Definitional expansion of `U11CDisplayed`. -/
theorem u11CDisplayed_def (A : Matrix (Fin 2) (Fin 2) ℂ) :
    U11CDisplayed A =
      (A 0 1 = star (A 1 0) ∧ A 1 1 = star (A 0 0) ∧ ‖A 0 0‖ ^ 2 - ‖A 1 0‖ ^ 2 = 1) := rfl

private theorem norm_coeComplex (z : ℂ) : ‖(z : ℍ[ℝ])‖ = ‖z‖ := by
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def',
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp [sq]

private theorem star_coeComplex (z : ℂ) : star (z : ℍ[ℝ]) = ((star z : ℂ) : ℍ[ℝ]) := by
  ext <;> simp

private theorem coeComplex_inj {z w : ℂ} : (z : ℍ[ℝ]) = (w : ℍ[ℝ]) ↔ z = w :=
  ⟨fun h ↦ Complex.ext (congrArg QuaternionAlgebra.re h) (congrArg QuaternionAlgebra.imI h),
    congrArg Quaternion.coeComplex⟩

/-- Embedding a complex $2 \times 2$ matrix into $M_2(\mathbb{H})$ intertwines
`SatisfiesComplexEq11` with `IsJUnitaryQuat`. -/
theorem isJUnitaryQuat_map_ofComplex_iff (A : Matrix (Fin 2) (Fin 2) ℂ) :
    IsJUnitaryQuat (A.map Quaternion.ofComplex) ↔ SatisfiesComplexEq11 A := by
  rw [isJUnitaryQuat_iff_entry_conditions, satisfiesComplexEq11_def]
  simp only [Matrix.map_apply, Quaternion.coe_ofComplex, norm_coeComplex, star_coeComplex,
    ← Quaternion.coeComplex_mul, coeComplex_inj]

/-- A complex $2 \times 2$ matrix satisfies `SatisfiesComplexEq11` iff
$A^* J_{\mathbb{C}} A = J_{\mathbb{C}}$. -/
theorem satisfiesComplexEq11_iff_jUnitary (A : Matrix (Fin 2) (Fin 2) ℂ) :
    SatisfiesComplexEq11 A ↔ Aᴴ * indefiniteJC * A = indefiniteJC := by
  rw [← isJUnitaryQuat_map_ofComplex_iff, isJUnitaryQuat_iff_conjTranspose_mul_eq]
  have hstar_self : ∀ z : ℂ, star (z : ℍ[ℝ]) = ((star z : ℂ) : ℍ[ℝ]) := star_coeComplex
  have hcoe : ((Aᴴ * indefiniteJC * A).map Quaternion.ofComplex) =
      (A.map Quaternion.ofComplex)ᴴ * indefiniteJ * (A.map Quaternion.ofComplex) := by
    ext i j <;> fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, indefiniteJC, indefiniteJ, hstar_self]
  have hJ : indefiniteJC.map Quaternion.ofComplex = indefiniteJ := by
    ext i j <;> fin_cases i <;> fin_cases j <;> simp [indefiniteJC, indefiniteJ]
  constructor
  · intro h
    ext i j
    have hij := congrFun (congrFun h i) j
    rw [← hcoe, ← hJ] at hij
    simpa only [Matrix.map_apply, Quaternion.coe_ofComplex, coeComplex_inj] using hij
  · intro h
    rw [← hcoe, ← hJ, h]

/-- `U11CDisplayed A` holds if and only if $A \in U(1,1;\mathbb{C})$ (`SatisfiesComplexEq11 A`) and
$\det A = 1$ (i.e., $A \in \mathrm{SU}(1,1)$). -/
theorem u11CDisplayed_iff_jUnitary_and_det_eq_one (A : Matrix (Fin 2) (Fin 2) ℂ) :
    U11CDisplayed A ↔ SatisfiesComplexEq11 A ∧ A.det = 1 := by
  have hstar_self : ∀ z : ℂ, star z * z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [mul_comm, Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  have hself_star : ∀ z : ℂ, z * star z = ((‖z‖ ^ 2 : ℝ) : ℂ) := fun z ↦ by
    rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
  constructor
  · rintro ⟨hb, hd, hac⟩
    have hdet : A.det = 1 := by
      rw [Matrix.det_fin_two, hb, hd, hself_star, mul_comm (star (A 1 0)) (A 1 0), hself_star,
        ← Complex.ofReal_sub, hac, Complex.ofReal_one]
    refine ⟨⟨?_, ?_, hac, ?_, ?_⟩, hdet⟩
    · rw [hd, norm_star]
    · rw [hb, norm_star]
    · rw [hb, hd]; ring
    · rw [hb, hd, star_star]; ring
  · rintro ⟨hEq, hdet⟩
    have hJ : Aᴴ * indefiniteJC * A = indefiniteJC :=
      (satisfiesComplexEq11_iff_jUnitary A).mp hEq
    have hinv_left : (indefiniteJC * Aᴴ * indefiniteJC) * A = 1 := by
      calc
        (indefiniteJC * Aᴴ * indefiniteJC) * A
          = indefiniteJC * (Aᴴ * indefiniteJC * A) := by simp only [Matrix.mul_assoc]
        _ = indefiniteJC * indefiniteJC := by rw [hJ]
        _ = 1 := by
              ext i j; fin_cases i <;> fin_cases j <;>
                simp [indefiniteJC, Matrix.mul_apply, Fin.sum_univ_two]
    have hadj : A.adjugate = indefiniteJC * Aᴴ * indefiniteJC := by
      calc
        A.adjugate = ((indefiniteJC * Aᴴ * indefiniteJC) * A) * A.adjugate := by
          rw [hinv_left, Matrix.one_mul]
        _ = (indefiniteJC * Aᴴ * indefiniteJC) * (A * A.adjugate) := by rw [Matrix.mul_assoc]
        _ = indefiniteJC * Aᴴ * indefiniteJC := by
          rw [Matrix.mul_adjugate, hdet, one_smul, Matrix.mul_one]
    have h00 := congrFun (congrFun hadj 0) 0
    have h01 := congrFun (congrFun hadj 0) 1
    simp only [Matrix.adjugate_fin_two, indefiniteJC, Matrix.mul_apply, Fin.sum_univ_two,
      Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      mul_zero, zero_mul, add_zero, zero_add, mul_neg, mul_one, one_mul] at h00 h01
    exact ⟨neg_inj.mp h01, h00, hEq.2.2.1⟩

/-- Explicit counterexample witnessing that `SatisfiesComplexEq11` is strictly broader than
`U11CDisplayed`: $A = \mathrm{diag}(i, i) \in M_2(\mathbb{C})$ satisfies `SatisfiesComplexEq11 A`
and $A^* J_{\mathbb{C}} A = J_{\mathbb{C}}$ with $\det A = -1$. -/
theorem exists_satisfiesComplexEq11_not_u11CDisplayed :
    ∃ A : Matrix (Fin 2) (Fin 2) ℂ,
      A = Matrix.of ![![Complex.I, 0], ![0, Complex.I]] ∧
        SatisfiesComplexEq11 A ∧
        Aᴴ * indefiniteJC * A = indefiniteJC ∧
        IsJUnitaryQuat (A.map Quaternion.ofComplex) ∧
        A.det = -1 ∧
        ¬ U11CDisplayed A := by
  let A : Matrix (Fin 2) (Fin 2) ℂ := Matrix.of ![![Complex.I, 0], ![0, Complex.I]]
  have hSat : SatisfiesComplexEq11 A := by simp [SatisfiesComplexEq11, A]
  have hdet : A.det = -1 := by simp [A, Matrix.det_fin_two]
  refine ⟨A, rfl, hSat, (satisfiesComplexEq11_iff_jUnitary A).mp hSat,
    (isJUnitaryQuat_map_ofComplex_iff A).mpr hSat, hdet, ?_⟩
  rw [u11CDisplayed_iff_jUnitary_and_det_eq_one]
  rintro ⟨_, h1⟩
  rw [hdet] at h1
  norm_num at h1

end IndefiniteUnitary

/-! ### 2. Quaternionic unit ball $\mathbb{B}$, Möbius action, and Cao–Parker–Wang classification -/

section MobiusAndClassification

/-- The open quaternionic unit ball $\mathbb{B} = \{q \in \mathbb{H} \mid \|q\| < 1\}$. -/
def quatUnitBall : Set ℍ[ℝ] :=
  { q : ℍ[ℝ] | ‖q‖ < 1 }

/-- Definitional expansion of `quatUnitBall`. -/
theorem quatUnitBall_def : quatUnitBall = { q : ℍ[ℝ] | ‖q‖ < 1 } := rfl

@[simp, grind =]
theorem mem_quatUnitBall_iff (q : ℍ[ℝ]) : q ∈ quatUnitBall ↔ ‖q‖ < 1 := Iff.rfl

theorem zero_mem_quatUnitBall : (0 : ℍ[ℝ]) ∈ quatUnitBall := by simp

/-- Raw quaternionic Möbius expression $g_T(z) = (T_{00} z + T_{01})(T_{10} z + T_{11})^{-1}$ for
$T \in M_2(\mathbb{H})$ and $z \in \mathbb{H}$. -/
noncomputable def quatMobiusRaw (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (z : ℍ[ℝ]) : ℍ[ℝ] :=
  (T 0 0 * z + T 0 1) * (T 1 0 * z + T 1 1)⁻¹

/-- Definitional expansion of `quatMobiusRaw`. -/
theorem quatMobiusRaw_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) (z : ℍ[ℝ]) :
    quatMobiusRaw T z = (T 0 0 * z + T 0 1) * (T 1 0 * z + T 1 1)⁻¹ := rfl

@[simp, grind =]
theorem quatMobiusRaw_one (z : ℍ[ℝ]) :
    quatMobiusRaw (1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) z = z := by
  simp [quatMobiusRaw_def]

@[simp, grind =]
theorem quatMobiusRaw_neg_one (z : ℍ[ℝ]) :
    quatMobiusRaw (-1 : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) z = z := by
  simp [quatMobiusRaw_def]

/-- Norm-difference identity $\|T_{00} z + T_{01}\|^2 - \|T_{10} z + T_{11}\|^2 = \|z\|^2 - 1$ for
every $T \in U(1,1;\mathbb{H})$ and $z \in \mathbb{H}$. -/
theorem norm_sq_num_sub_norm_sq_denom_of_isJUnitaryQuat {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) (z : ℍ[ℝ]) :
    ‖T 0 0 * z + T 0 1‖ ^ 2 - ‖T 1 0 * z + T 1 1‖ ^ 2 = ‖z‖ ^ 2 - 1 := by
  let v : Fin 2 → ℍ[ℝ] := ![z, 1]
  have hform := (isJUnitaryQuat_iff_form_preserved T).mp hT v v
  rw [quatHyperbolicForm_self, quatHyperbolicForm_self, Quaternion.coe_inj] at hform
  have hv0 : (T *ᵥ v) 0 = T 0 0 * z + T 0 1 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hv1 : (T *ᵥ v) 1 = T 1 0 * z + T 1 1 := by
    simp [v, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  simpa [hv0, hv1, v] using hform

/-- For $T \in U(1,1;\mathbb{H})$ and $z \in \mathbb{B}$, the denominator $T_{10} z + T_{11}$ of
$g_T(z)$ is nonzero. -/
theorem denom_ne_zero_of_mem_quatUnitBall {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) {z : ℍ[ℝ]} (hz : z ∈ quatUnitBall) :
    T 1 0 * z + T 1 1 ≠ 0 := by
  intro h0
  have hid := norm_sq_num_sub_norm_sq_denom_of_isJUnitaryQuat hT z
  rw [h0, norm_zero, zero_pow two_ne_zero, sub_zero] at hid
  have hz_sq : ‖z‖ ^ 2 < 1 := by
    rw [mem_quatUnitBall_iff] at hz
    nlinarith [norm_nonneg z]
  have hnonneg : 0 ≤ ‖T 0 0 * z + T 0 1‖ ^ 2 := sq_nonneg _
  linarith

/-- Every $T \in U(1,1;\mathbb{H})$ maps the open unit ball $\mathbb{B}$ into itself under
$g_T(z) = (T_{00} z + T_{01})(T_{10} z + T_{11})^{-1}$. -/
theorem quatMobiusRaw_mem_quatUnitBall {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) {z : ℍ[ℝ]} (hz : z ∈ quatUnitBall) :
    quatMobiusRaw T z ∈ quatUnitBall := by
  have hden : T 1 0 * z + T 1 1 ≠ 0 := denom_ne_zero_of_mem_quatUnitBall hT hz
  have hden_pos : 0 < ‖T 1 0 * z + T 1 1‖ := norm_pos_iff.mpr hden
  have hid := norm_sq_num_sub_norm_sq_denom_of_isJUnitaryQuat hT z
  have hz_lt : ‖z‖ < 1 := hz
  have hz_sq : ‖z‖ ^ 2 < 1 := by nlinarith [norm_nonneg z]
  have hnum_lt : ‖T 0 0 * z + T 0 1‖ < ‖T 1 0 * z + T 1 1‖ := by
    nlinarith [norm_nonneg (T 0 0 * z + T 0 1)]
  rw [mem_quatUnitBall_iff, quatMobiusRaw_def, norm_mul, norm_inv]
  exact (mul_inv_lt_iff₀ hden_pos).mpr (by simpa [one_mul] using hnum_lt)

/-- Composition law $g_{T_1 T_2}(z) = g_{T_1}(g_{T_2}(z))$ whenever $T_2 z + T_{2,11}$ is
invertible at $z$. -/
theorem quatMobiusRaw_mul_of_denom_ne_zero (T₁ T₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) {z : ℍ[ℝ]}
    (hden₂ : T₂ 1 0 * z + T₂ 1 1 ≠ 0) :
    quatMobiusRaw (T₁ * T₂) z = quatMobiusRaw T₁ (quatMobiusRaw T₂ z) := by
  let u : ℍ[ℝ] := T₂ 1 0 * z + T₂ 1 1
  let w : ℍ[ℝ] := quatMobiusRaw T₂ z
  have hwu : w * u = T₂ 0 0 * z + T₂ 0 1 := by
    change (T₂ 0 0 * z + T₂ 0 1) * u⁻¹ * u = _
    rw [mul_assoc, inv_mul_cancel₀ hden₂, mul_one]
  have h0 : (T₁ * T₂) 0 0 * z + (T₁ * T₂) 0 1 = (T₁ 0 0 * w + T₁ 0 1) * u := by
    calc
      (T₁ * T₂) 0 0 * z + (T₁ * T₂) 0 1
        = T₁ 0 0 * (T₂ 0 0 * z + T₂ 0 1) + T₁ 0 1 * u := by
            simp only [u, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add, mul_assoc]
            abel
      _ = (T₁ 0 0 * w + T₁ 0 1) * u := by rw [← hwu, add_mul, mul_assoc]
  have h1 : (T₁ * T₂) 1 0 * z + (T₁ * T₂) 1 1 = (T₁ 1 0 * w + T₁ 1 1) * u := by
    calc
      (T₁ * T₂) 1 0 * z + (T₁ * T₂) 1 1
        = T₁ 1 0 * (T₂ 0 0 * z + T₂ 0 1) + T₁ 1 1 * u := by
            simp only [u, Matrix.mul_apply, Fin.sum_univ_two, add_mul, mul_add, mul_assoc]
            abel
      _ = (T₁ 1 0 * w + T₁ 1 1) * u := by rw [← hwu, add_mul, mul_assoc]
  rw [quatMobiusRaw_def, h0, h1, mul_inv_rev, ← mul_assoc, mul_assoc _ u u⁻¹,
    mul_inv_cancel₀ hden₂, mul_one]
  rfl

/-- Composition law $g_{T_1 T_2}(z) = g_{T_1}(g_{T_2}(z))$ for $T_1, T_2 \in U(1,1;\mathbb{H})$ and
$z \in \mathbb{B}$. -/
theorem quatMobiusRaw_mul {T₁ T₂ : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (_hT₁ : IsJUnitaryQuat T₁) (hT₂ : IsJUnitaryQuat T₂) {z : ℍ[ℝ]} (hz : z ∈ quatUnitBall) :
    quatMobiusRaw (T₁ * T₂) z = quatMobiusRaw T₁ (quatMobiusRaw T₂ z) :=
  quatMobiusRaw_mul_of_denom_ne_zero T₁ T₂ (denom_ne_zero_of_mem_quatUnitBall hT₂ hz)

/-- Group homomorphism $U(1,1;\mathbb{H}) \to \mathrm{Perm}(\mathbb{B})$ sending each
$T \in U(1,1;\mathbb{H})$ to the quaternionic Möbius bijection $g_T : \mathbb{B} \to \mathbb{B}$. -/
noncomputable def quatMobiusPerm : U11H →* Equiv.Perm quatUnitBall where
  toFun g :=
    { toFun := fun z ↦
        ⟨quatMobiusRaw (((g : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
          Matrix (Fin 2) (Fin 2) ℍ[ℝ]) z.1, quatMobiusRaw_mem_quatUnitBall g.2 z.2⟩
      invFun := fun z ↦
        ⟨quatMobiusRaw ((((g⁻¹ : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
          Matrix (Fin 2) (Fin 2) ℍ[ℝ])) z.1, quatMobiusRaw_mem_quatUnitBall (g⁻¹).2 z.2⟩
      left_inv := fun z ↦ by
        apply Subtype.ext
        have hcomp := (quatMobiusRaw_mul (g⁻¹).2 g.2 z.2).symm
        simpa using hcomp
      right_inv := fun z ↦ by
        apply Subtype.ext
        have hcomp := (quatMobiusRaw_mul g.2 (g⁻¹).2 z.2).symm
        simpa using hcomp }
  map_one' := by
    ext z <;> simp
  map_mul' g₁ g₂ := by
    ext z
    · exact congrArg QuaternionAlgebra.re (quatMobiusRaw_mul g₁.2 g₂.2 z.2)
    · exact congrArg QuaternionAlgebra.imI (quatMobiusRaw_mul g₁.2 g₂.2 z.2)
    · exact congrArg QuaternionAlgebra.imJ (quatMobiusRaw_mul g₁.2 g₂.2 z.2)
    · exact congrArg QuaternionAlgebra.imK (quatMobiusRaw_mul g₁.2 g₂.2 z.2)

@[simp, grind =]
theorem coe_quatMobiusPerm_apply (g : U11H) (z : quatUnitBall) :
    ((quatMobiusPerm g z : quatUnitBall) : ℍ[ℝ]) =
      quatMobiusRaw (((g : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) :
        Matrix (Fin 2) (Fin 2) ℍ[ℝ]) z.1 := rfl

/-- The kernel of the Möbius action $U(1,1;\mathbb{H}) \to \mathrm{Perm}(\mathbb{B})$ is precisely
$\{I_2, -I_2\}$. -/
theorem mem_ker_quatMobiusPerm_iff (g : U11H) :
    g ∈ quatMobiusPerm.ker ↔
      (((g : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = 1 ∨
      (((g : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) = -1 := by
  let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] :=
    (((g : U11H) : (Matrix (Fin 2) (Fin 2) ℍ[ℝ])ˣ) : Matrix (Fin 2) (Fin 2) ℍ[ℝ])
  have hT : IsJUnitaryQuat T := g.2
  obtain ⟨had, hbc, hac, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff]
  constructor
  · intro hfix
    have hfixBall : ∀ z : ℍ[ℝ], ‖z‖ < 1 → quatMobiusRaw T z = z := fun z hz ↦
      congrArg Subtype.val (hfix ⟨z, hz⟩)
    have hd_ne : T 1 1 ≠ 0 := by
      simpa using denom_ne_zero_of_mem_quatUnitBall hT zero_mem_quatUnitBall
    have hb : T 0 1 = 0 := by
      have h0 := hfixBall 0 (by simp)
      simp only [quatMobiusRaw_def, mul_zero, zero_add] at h0
      exact (mul_eq_zero.mp h0).resolve_right (inv_ne_zero hd_ne)
    have hc : T 1 0 = 0 := by
      rw [hb, norm_zero] at hbc
      exact norm_eq_zero.mp hbc.symm
    have hnorm_a : ‖T 0 0‖ = 1 := by
      rw [hc, norm_zero, zero_pow two_ne_zero, sub_zero] at hac
      nlinarith [norm_nonneg (T 0 0)]
    let halfR : ℍ[ℝ] := ((1 / 2 : ℝ) : ℍ[ℝ])
    have hhalf_norm : ‖halfR‖ < 1 := by
      rw [Quaternion.norm_coe, Real.norm_eq_abs]; norm_num
    have had_eq : T 0 0 = T 1 1 := by
      have hh := hfixBall halfR hhalf_norm
      simp only [quatMobiusRaw_def, hb, hc, add_zero, zero_mul, zero_add] at hh
      have hcomm : T 0 0 * halfR = halfR * T 0 0 := (Quaternion.coe_commutes _ _).symm
      rw [hcomm, mul_assoc] at hh
      have hmul := congrArg (fun q ↦ ((2 : ℝ) : ℍ[ℝ]) * q) hh
      have h2half : ((2 : ℝ) : ℍ[ℝ]) * halfR = 1 := by
        rw [← Quaternion.coe_mul]; norm_num
      have hmul' : T 0 0 * (T 1 1)⁻¹ = 1 := by
        calc
          T 0 0 * (T 1 1)⁻¹ = (((2 : ℝ) : ℍ[ℝ]) * halfR) * (T 0 0 * (T 1 1)⁻¹) := by
            rw [h2half, one_mul]
          _ = ((2 : ℝ) : ℍ[ℝ]) * (halfR * (T 0 0 * (T 1 1)⁻¹)) := by rw [mul_assoc]
          _ = ((2 : ℝ) : ℍ[ℝ]) * halfR := hmul
          _ = 1 := h2half
      exact (mul_inv_eq_one₀ hd_ne).mp hmul'
    have hcomm_ball : ∀ z : ℍ[ℝ], ‖z‖ < 1 → T 0 0 * z = z * T 0 0 := fun z hz ↦ by
      have hz' := hfixBall z hz
      simp only [quatMobiusRaw_def, hb, hc, ← had_eq, add_zero, zero_mul, zero_add] at hz'
      have hmul := congrArg (fun q ↦ q * T 0 0) hz'
      rwa [mul_assoc, inv_mul_cancel₀ (had_eq ▸ hd_ne), mul_one] at hmul
    let hi : ℍ[ℝ] := ⟨0, 1 / 2, 0, 0⟩
    let hj : ℍ[ℝ] := ⟨0, 0, 1 / 2, 0⟩
    have hnorm_hi : ‖hi‖ < 1 := by
      have hns : ‖hi‖ ^ 2 = (1 / 4 : ℝ) := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [hi]; norm_num
      nlinarith [norm_nonneg hi]
    have hnorm_hj : ‖hj‖ < 1 := by
      have hns : ‖hj‖ ^ 2 = (1 / 4 : ℝ) := by
        rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
        simp [hj]; norm_num
      nlinarith [norm_nonneg hj]
    have hci := hcomm_ball hi hnorm_hi
    have hcj := hcomm_ball hj hnorm_hj
    have himJ : (T 0 0).imJ = 0 := by
      have h := congrArg QuaternionAlgebra.imK hci
      simp [hi] at h; linarith
    have himK : (T 0 0).imK = 0 := by
      have h := congrArg QuaternionAlgebra.imJ hci
      simp [hi] at h; linarith
    have himI : (T 0 0).imI = 0 := by
      have h := congrArg QuaternionAlgebra.imK hcj
      simp [hj] at h; linarith
    have ha_coe : T 0 0 = (((T 0 0).re : ℝ) : ℍ[ℝ]) := by
      ext <;> simp [himI, himJ, himK]
    have hre_abs : |(T 0 0).re| = 1 := by
      rw [ha_coe, Quaternion.norm_coe, Real.norm_eq_abs] at hnorm_a
      exact hnorm_a
    rcases abs_eq (by norm_num : (0 : ℝ) ≤ 1) |>.mp hre_abs with hre1 | hre_neg1
    · left
      have ha1 : T 0 0 = 1 := by rw [ha_coe, hre1, Quaternion.coe_one]
      have hT_eq : T = 1 := by
        ext r c <;> fin_cases r <;> fin_cases c <;> simp [T, ha1, hb, hc, ← had_eq]
      exact hT_eq
    · right
      have ha_neg1 : T 0 0 = -1 := by
        rw [ha_coe, hre_neg1, Quaternion.coe_neg, Quaternion.coe_one]
      have hT_eq : T = -1 := by
        ext r c <;> fin_cases r <;> fin_cases c <;> simp [T, ha_neg1, hb, hc, ← had_eq]
      exact hT_eq
  · rintro (h1 | hneg1) z
    · apply Subtype.ext; change quatMobiusRaw T z.1 = z.1
      rw [show T = 1 from h1, quatMobiusRaw_one]
    · apply Subtype.ext; change quatMobiusRaw T z.1 = z.1
      rw [show T = -1 from hneg1, quatMobiusRaw_neg_one]

/-- Characterization of quaternionic Möbius maps fixing every point of $\mathbb{B}$ directly on
matrix representatives $T \in U(1,1;\mathbb{H})$. -/
theorem forall_quatMobiusRaw_eq_self_iff {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]}
    (hT : IsJUnitaryQuat T) :
    (∀ z ∈ quatUnitBall, quatMobiusRaw T z = z) ↔ T = 1 ∨ T = -1 := by
  have h := mem_ker_quatMobiusPerm_iff (mkU11H T hT)
  rw [MonoidHom.mem_ker, Equiv.Perm.ext_iff] at h
  refine Iff.trans ?_ h
  constructor
  · intro hfix z
    exact Subtype.ext (hfix z.1 z.2)
  · intro hfix z hz
    exact congrArg Subtype.val (hfix ⟨z, hz⟩)

/-- Cao–Parker–Wang discriminant
$\triangle = \|\mathrm{Im}(\overline{c}^{-1} b \overline{d} + d)\|^2 -
\|\overline{c}^{-1} b - 1\|^2$ of a $2 \times 2$ quaternionic matrix
$T = \begin{bmatrix} a & b \\ c & d \end{bmatrix}$ (used in the compound case
$b \neq \overline{c}$ and $c \neq 0$). -/
noncomputable def cpwDelta (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : ℝ :=
  ‖((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1).im‖ ^ 2 -
    ‖(star (T 1 0))⁻¹ * T 0 1 - 1‖ ^ 2

/-- Definitional expansion of `cpwDelta`. -/
theorem cpwDelta_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    cpwDelta T =
      ‖((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1).im‖ ^ 2 -
        ‖(star (T 1 0))⁻¹ * T 0 1 - 1‖ ^ 2 := rfl

/-- Cao–Parker–Wang predicate for a simple elliptic matrix in $U(1,1;\mathbb{H})$:
either $b = c = 0$ and $a_0 = d_0$, or $b = \overline{c} \neq 0$ and $d_0^2 < 1$. -/
def IsSimpleEllipticCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  (T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re = (T 1 1).re) ∨
    (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ (T 1 1).re ^ 2 < 1)

theorem isSimpleEllipticCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsSimpleEllipticCPW T =
      ((T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re = (T 1 1).re) ∨
        (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ (T 1 1).re ^ 2 < 1)) := rfl

/-- Cao–Parker–Wang predicate for a compound elliptic matrix in $U(1,1;\mathbb{H})$:
either $b = c = 0$ and $a_0 \neq d_0$, or $b \neq \overline{c}$, $c \neq 0$, and
$\triangle < 0$. -/
def IsCompoundEllipticCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  (T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re ≠ (T 1 1).re) ∨
    (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ cpwDelta T < 0)

theorem isCompoundEllipticCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsCompoundEllipticCPW T =
      ((T 0 1 = 0 ∧ T 1 0 = 0 ∧ (T 0 0).re ≠ (T 1 1).re) ∨
        (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ cpwDelta T < 0)) := rfl

/-- Cao–Parker–Wang predicate for an elliptic matrix in $U(1,1;\mathbb{H})$ (simple or
compound). -/
def IsEllipticCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsSimpleEllipticCPW T ∨ IsCompoundEllipticCPW T

theorem isEllipticCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsEllipticCPW T = (IsSimpleEllipticCPW T ∨ IsCompoundEllipticCPW T) := rfl

/-- Cao–Parker–Wang predicate for a simple parabolic matrix in $U(1,1;\mathbb{H})$:
$b = \overline{c} \neq 0$ and $d_0^2 = 1$. -/
def IsSimpleParabolicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ (T 1 1).re ^ 2 = 1

theorem isSimpleParabolicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsSimpleParabolicCPW T = (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ (T 1 1).re ^ 2 = 1) := rfl

/-- Cao–Parker–Wang predicate for a compound parabolic matrix in $U(1,1;\mathbb{H})$:
$b \neq \overline{c}$, $c \neq 0$, and $\triangle = 0$. -/
def IsCompoundParabolicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ cpwDelta T = 0

theorem isCompoundParabolicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsCompoundParabolicCPW T = (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ cpwDelta T = 0) := rfl

/-- Cao–Parker–Wang predicate for a parabolic matrix in $U(1,1;\mathbb{H})$ (simple or
compound). -/
def IsParabolicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsSimpleParabolicCPW T ∨ IsCompoundParabolicCPW T

theorem isParabolicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsParabolicCPW T = (IsSimpleParabolicCPW T ∨ IsCompoundParabolicCPW T) := rfl

/-- Cao–Parker–Wang predicate for a simple loxodromic matrix in $U(1,1;\mathbb{H})$:
$b = \overline{c} \neq 0$ and $d_0^2 > 1$. -/
def IsSimpleLoxodromicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ 1 < (T 1 1).re ^ 2

theorem isSimpleLoxodromicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsSimpleLoxodromicCPW T = (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ 1 < (T 1 1).re ^ 2) := rfl

/-- Cao–Parker–Wang predicate for a compound loxodromic matrix in $U(1,1;\mathbb{H})$:
$b \neq \overline{c}$, $c \neq 0$, and $\triangle > 0$. -/
def IsCompoundLoxodromicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ 0 < cpwDelta T

theorem isCompoundLoxodromicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsCompoundLoxodromicCPW T = (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ 0 < cpwDelta T) := rfl

/-- Cao–Parker–Wang predicate for a loxodromic matrix in $U(1,1;\mathbb{H})$ (simple or
compound). -/
def IsLoxodromicCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsSimpleLoxodromicCPW T ∨ IsCompoundLoxodromicCPW T

theorem isLoxodromicCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsLoxodromicCPW T = (IsSimpleLoxodromicCPW T ∨ IsCompoundLoxodromicCPW T) := rfl

/-- Cao–Parker–Wang predicate for a simple quaternionic Möbius matrix (simple elliptic, simple
parabolic, or simple loxodromic). -/
def IsSimpleMobiusCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsSimpleEllipticCPW T ∨ IsSimpleParabolicCPW T ∨ IsSimpleLoxodromicCPW T

theorem isSimpleMobiusCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsSimpleMobiusCPW T =
      (IsSimpleEllipticCPW T ∨ IsSimpleParabolicCPW T ∨ IsSimpleLoxodromicCPW T) := rfl

/-- Cao–Parker–Wang predicate for a compound quaternionic Möbius matrix (compound elliptic, compound
parabolic, or compound loxodromic). -/
def IsCompoundMobiusCPW (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) : Prop :=
  IsCompoundEllipticCPW T ∨ IsCompoundParabolicCPW T ∨ IsCompoundLoxodromicCPW T

theorem isCompoundMobiusCPW_def (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsCompoundMobiusCPW T =
      (IsCompoundEllipticCPW T ∨ IsCompoundParabolicCPW T ∨ IsCompoundLoxodromicCPW T) := rfl

/-- Simplified characterization of `IsSimpleMobiusCPW`: a matrix $T$ is simple if and only if
$b = \overline{c}$ and ($c = 0 \implies a_0 = d_0$). -/
theorem isSimpleMobiusCPW_iff (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsSimpleMobiusCPW T ↔ T 0 1 = star (T 1 0) ∧ (T 1 0 = 0 → (T 0 0).re = (T 1 1).re) := by
  rw [isSimpleMobiusCPW_def, isSimpleEllipticCPW_def, isSimpleParabolicCPW_def,
    isSimpleLoxodromicCPW_def]
  constructor
  · rintro ((⟨hb0, hc0, hre⟩ | ⟨hbc, hc, _⟩) | ⟨hbc, hc, _⟩ | ⟨hbc, hc, _⟩)
    · exact ⟨by simp [hb0, hc0], fun _ ↦ hre⟩
    · exact ⟨hbc, fun h0 ↦ absurd h0 hc⟩
    · exact ⟨hbc, fun h0 ↦ absurd h0 hc⟩
    · exact ⟨hbc, fun h0 ↦ absurd h0 hc⟩
  · rintro ⟨hbc, himp⟩
    by_cases hc : T 1 0 = 0
    · exact Or.inl (Or.inl ⟨by simp [hbc, hc], hc, himp hc⟩)
    · rcases lt_trichotomy ((T 1 1).re ^ 2) 1 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hbc, hc, hlt⟩)
      · exact Or.inr (Or.inl ⟨hbc, hc, heq⟩)
      · exact Or.inr (Or.inr ⟨hbc, hc, hgt⟩)

/-- Three-branch characterization of `IsEllipticCPW`: either $b = c = 0$, or
$b = \overline{c} \neq 0$ and $d_0^2 < 1$, or $b \neq \overline{c}$, $c \neq 0$, and
$\triangle < 0$. -/
theorem isEllipticCPW_iff_three_cases (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    IsEllipticCPW T ↔
      (T 0 1 = 0 ∧ T 1 0 = 0) ∨
        (T 0 1 = star (T 1 0) ∧ T 1 0 ≠ 0 ∧ (T 1 1).re ^ 2 < 1) ∨
        (T 0 1 ≠ star (T 1 0) ∧ T 1 0 ≠ 0 ∧ cpwDelta T < 0) := by
  rw [isEllipticCPW_def, isSimpleEllipticCPW_def, isCompoundEllipticCPW_def]
  constructor
  · rintro ((⟨hb, hc, _⟩ | h2) | (⟨hb, hc, _⟩ | h3))
    · exact Or.inl ⟨hb, hc⟩
    · exact Or.inr (Or.inl h2)
    · exact Or.inl ⟨hb, hc⟩
    · exact Or.inr (Or.inr h3)
  · rintro (⟨hb, hc⟩ | h2 | h3)
    · by_cases hre : (T 0 0).re = (T 1 1).re
      · exact Or.inl (Or.inl ⟨hb, hc, hre⟩)
      · exact Or.inr (Or.inl ⟨hb, hc, hre⟩)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inr h3)

/-- Pairwise disjointness of the six Cao–Parker–Wang classes on arbitrary $2 \times 2$ quaternionic
matrices. -/
theorem cpw_sixfold_disjoint (T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]) :
    ¬ (IsSimpleEllipticCPW T ∧ IsCompoundEllipticCPW T) ∧
    ¬ (IsSimpleEllipticCPW T ∧ IsSimpleParabolicCPW T) ∧
    ¬ (IsSimpleEllipticCPW T ∧ IsCompoundParabolicCPW T) ∧
    ¬ (IsSimpleEllipticCPW T ∧ IsSimpleLoxodromicCPW T) ∧
    ¬ (IsSimpleEllipticCPW T ∧ IsCompoundLoxodromicCPW T) ∧
    ¬ (IsCompoundEllipticCPW T ∧ IsSimpleParabolicCPW T) ∧
    ¬ (IsCompoundEllipticCPW T ∧ IsCompoundParabolicCPW T) ∧
    ¬ (IsCompoundEllipticCPW T ∧ IsSimpleLoxodromicCPW T) ∧
    ¬ (IsCompoundEllipticCPW T ∧ IsCompoundLoxodromicCPW T) ∧
    ¬ (IsSimpleParabolicCPW T ∧ IsCompoundParabolicCPW T) ∧
    ¬ (IsSimpleParabolicCPW T ∧ IsSimpleLoxodromicCPW T) ∧
    ¬ (IsSimpleParabolicCPW T ∧ IsCompoundLoxodromicCPW T) ∧
    ¬ (IsCompoundParabolicCPW T ∧ IsSimpleLoxodromicCPW T) ∧
    ¬ (IsCompoundParabolicCPW T ∧ IsCompoundLoxodromicCPW T) ∧
    ¬ (IsSimpleLoxodromicCPW T ∧ IsCompoundLoxodromicCPW T) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨(⟨_, hc0, hre⟩ | ⟨hbc, hc, _⟩), (⟨_, hc0', hne⟩ | ⟨hne_bc, hc', _⟩)⟩
    · exact hne hre
    · exact hc' hc0
    · exact hc hc0'
    · exact hne_bc hbc
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨_, _, hlt⟩), ⟨_, hc, heq⟩⟩
    · exact hc hc0
    · linarith
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨hbc, _, _⟩), ⟨hne_bc, hc, _⟩⟩
    · exact hc hc0
    · exact hne_bc hbc
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨_, _, hlt⟩), ⟨_, hc, hgt⟩⟩
    · exact hc hc0
    · linarith
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨hbc, _, _⟩), ⟨hne_bc, hc, _⟩⟩
    · exact hc hc0
    · exact hne_bc hbc
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨hne_bc, _, _⟩), ⟨hbc, hc, _⟩⟩
    · exact hc hc0
    · exact hne_bc hbc
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨_, _, hlt⟩), ⟨_, hc, heq⟩⟩
    · exact hc hc0
    · linarith
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨hne_bc, _, _⟩), ⟨hbc, hc, _⟩⟩
    · exact hc hc0
    · exact hne_bc hbc
  · rintro ⟨(⟨_, hc0, _⟩ | ⟨_, _, hlt⟩), ⟨_, hc, hgt⟩⟩
    · exact hc hc0
    · linarith
  · rintro ⟨⟨hbc, _, _⟩, ⟨hne_bc, _, _⟩⟩
    exact hne_bc hbc
  · rintro ⟨⟨_, _, heq⟩, ⟨_, _, hgt⟩⟩
    linarith
  · rintro ⟨⟨hbc, _, _⟩, ⟨hne_bc, _, _⟩⟩
    exact hne_bc hbc
  · rintro ⟨⟨hne_bc, _, _⟩, ⟨hbc, _, _⟩⟩
    exact hne_bc hbc
  · rintro ⟨⟨_, _, heq⟩, ⟨_, _, hgt⟩⟩
    linarith
  · rintro ⟨⟨hbc, _, _⟩, ⟨hne_bc, _, _⟩⟩
    exact hne_bc hbc

/-- Every $T \in U(1,1;\mathbb{H})$ falls into at least one (and by `cpw_sixfold_disjoint`,
precisely one) of the six Cao–Parker–Wang classes. -/
theorem cpw_sixfold_exhaustion {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    IsSimpleEllipticCPW T ∨ IsCompoundEllipticCPW T ∨ IsSimpleParabolicCPW T ∨
      IsCompoundParabolicCPW T ∨ IsSimpleLoxodromicCPW T ∨ IsCompoundLoxodromicCPW T := by
  obtain ⟨_, hbc_norm, _, _, _⟩ := (isJUnitaryQuat_iff_entry_conditions T).mp hT
  by_cases hbc : T 0 1 = star (T 1 0)
  · by_cases hc : T 1 0 = 0
    · have hb : T 0 1 = 0 := by simp [hbc, hc]
      by_cases hre : (T 0 0).re = (T 1 1).re
      · exact Or.inl (Or.inl ⟨hb, hc, hre⟩)
      · exact Or.inr (Or.inl (Or.inl ⟨hb, hc, hre⟩))
    · rcases lt_trichotomy ((T 1 1).re ^ 2) 1 with hlt | heq | hgt
      · exact Or.inl (Or.inr ⟨hbc, hc, hlt⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hbc, hc, heq⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hc, hgt⟩))))
  · have hc : T 1 0 ≠ 0 := by
      intro hc0
      have hb0 : T 0 1 = 0 := by
        rw [hc0, norm_zero] at hbc_norm
        exact norm_eq_zero.mp hbc_norm
      exact hbc (by simp [hb0, hc0])
    rcases lt_trichotomy (cpwDelta T) 0 with hlt | heq | hgt
    · exact Or.inr (Or.inl (Or.inr ⟨hbc, hc, hlt⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hbc, hc, heq⟩)))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨hbc, hc, hgt⟩))))

/-- Coarse Cao–Parker–Wang trichotomy on $U(1,1;\mathbb{H})$: every $T \in U(1,1;\mathbb{H})$ is
elliptic, parabolic, or loxodromic, and these three classes are pairwise disjoint. -/
theorem cpw_trichotomy {T : Matrix (Fin 2) (Fin 2) ℍ[ℝ]} (hT : IsJUnitaryQuat T) :
    (IsEllipticCPW T ∨ IsParabolicCPW T ∨ IsLoxodromicCPW T) ∧
      ¬ (IsEllipticCPW T ∧ IsParabolicCPW T) ∧
      ¬ (IsEllipticCPW T ∧ IsLoxodromicCPW T) ∧
      ¬ (IsParabolicCPW T ∧ IsLoxodromicCPW T) := by
  have hd := cpw_sixfold_disjoint T
  refine ⟨?_, ?_, ?_, ?_⟩
  · rcases cpw_sixfold_exhaustion hT with h1 | h2 | h3 | h4 | h5 | h6
    · exact Or.inl (Or.inl h1)
    · exact Or.inl (Or.inr h2)
    · exact Or.inr (Or.inl (Or.inl h3))
    · exact Or.inr (Or.inl (Or.inr h4))
    · exact Or.inr (Or.inr (Or.inl h5))
    · exact Or.inr (Or.inr (Or.inr h6))
  · rintro ⟨(hE1 | hE2), (hP1 | hP2)⟩
    · exact hd.2.1 ⟨hE1, hP1⟩
    · exact hd.2.2.1 ⟨hE1, hP2⟩
    · exact hd.2.2.2.2.2.1 ⟨hE2, hP1⟩
    · exact hd.2.2.2.2.2.2.1 ⟨hE2, hP2⟩
  · rintro ⟨(hE1 | hE2), (hL1 | hL2)⟩
    · exact hd.2.2.2.1 ⟨hE1, hL1⟩
    · exact hd.2.2.2.2.1 ⟨hE1, hL2⟩
    · exact hd.2.2.2.2.2.2.2.1 ⟨hE2, hL1⟩
    · exact hd.2.2.2.2.2.2.2.2.1 ⟨hE2, hL2⟩
  · rintro ⟨(hP1 | hP2), (hL1 | hL2)⟩
    · exact hd.2.2.2.2.2.2.2.2.2.2.1 ⟨hP1, hL1⟩
    · exact hd.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hP1, hL2⟩
    · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hP2, hL1⟩
    · exact hd.2.2.2.2.2.2.2.2.2.2.2.2.2.1 ⟨hP2, hL2⟩

/-- Explicit non-vacuity witnesses in $U(1,1;\mathbb{H})$ inhabiting all six Cao–Parker–Wang
classes. -/
theorem exists_u11H_witnesses_all_six_cpw_classes :
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsSimpleEllipticCPW T ∧ T 1 0 ≠ 0) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsCompoundEllipticCPW T ∧ T 1 0 ≠ 0) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsSimpleParabolicCPW T) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsCompoundParabolicCPW T) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsSimpleLoxodromicCPW T) ∧
    (∃ T : Matrix (Fin 2) (Fin 2) ℍ[ℝ], IsJUnitaryQuat T ∧ IsCompoundLoxodromicCPW T) := by
  let qi : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  have hnorm_sq : ∀ q : ℍ[ℝ], ‖q‖ ^ 2 = q.re ^ 2 + q.imI ^ 2 + q.imJ ^ 2 + q.imK ^ 2 := fun q ↦ by
    rw [sq, ← Quaternion.normSq_eq_norm_mul_self, Quaternion.normSq_def']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · let a : ℍ[ℝ] := ⟨0, Real.sqrt 2, 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, 1], ![1, -a]]
    have ha2 : ‖a‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [a]
    have had : ‖a‖ = ‖-a‖ := (norm_neg a).symm
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨had, rfl, by simp [T, ha2]; norm_num,
        ?_, ?_⟩ <;> ext <;> simp [T, a]
    exact ⟨T, hJ, Or.inr ⟨by simp [T], by simp [T], by simp [T, a]⟩, by simp [T]⟩
  · let a : ℍ[ℝ] := ⟨-Real.sqrt (3 / 2), Real.sqrt (1 / 2), 0, 0⟩
    let d : ℍ[ℝ] := ⟨Real.sqrt (3 / 2), Real.sqrt (1 / 2), 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, -1], ![1, d]]
    have hsq32 : (Real.sqrt (3 / 2)) ^ 2 = 3 / 2 := Real.sq_sqrt (by norm_num)
    have hsq12 : (Real.sqrt (1 / 2)) ^ 2 = 1 / 2 := Real.sq_sqrt (by norm_num)
    have ha2 : ‖a‖ ^ 2 = 2 := by
      rw [hnorm_sq]; dsimp [a]; linarith [hsq32, hsq12]
    have hd2 : ‖d‖ ^ 2 = 2 := by
      rw [hnorm_sq]; dsimp [d]; linarith [hsq32, hsq12]
    have had : ‖a‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha2.trans hd2.symm)
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨had, by simp [T],
        by simp [T, ha2]; norm_num, ?_, ?_⟩ <;> ext <;> simp [T, a, d]
    have hbc : T 0 1 ≠ star (T 1 0) := by
      intro h
      have hre := congrArg QuaternionAlgebra.re h
      simp [T] at hre; norm_num at hre
    have hdel : cpwDelta T < 0 := by
      have him : ((star (T 1 0))⁻¹ * T 0 1 * star (T 1 1) + T 1 1).im =
          ⟨0, 2 * Real.sqrt (1 / 2), 0, 0⟩ := by
        ext <;> simp [T, d]; ring
      have hden : (star (T 1 0))⁻¹ * T 0 1 - 1 = ((-2 : ℝ) : ℍ[ℝ]) := by
        ext <;> simp [T]; norm_num
      rw [cpwDelta_def, him, hden, hnorm_sq, hnorm_sq]
      simp only [Quaternion.re_coe, Quaternion.imI_coe, Quaternion.imJ_coe, Quaternion.imK_coe]
      nlinarith [hsq12]
    exact ⟨T, hJ, Or.inr ⟨hbc, by simp [T], hdel⟩, by simp [T]⟩
  · let a : ℍ[ℝ] := ⟨1, 1, 0, 0⟩
    let d : ℍ[ℝ] := ⟨1, -1, 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, 1], ![1, d]]
    have ha2 : ‖a‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [a]; norm_num
    have hd2 : ‖d‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [d]; norm_num
    have had : ‖a‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha2.trans hd2.symm)
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨had, rfl, by simp [T, ha2]; norm_num,
        ?_, ?_⟩ <;> ext <;> simp [T, a, d]
    exact ⟨T, hJ, by simp [T], by simp [T], by simp [T, d]⟩
  · let a : ℍ[ℝ] := ⟨-1, -1, 0, 0⟩
    let d : ℍ[ℝ] := ⟨1, -1, 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, -1], ![1, d]]
    have ha2 : ‖a‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [a]; norm_num
    have hd2 : ‖d‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [d]; norm_num
    have had : ‖a‖ = ‖d‖ := (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (ha2.trans hd2.symm)
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨had, by simp [T],
        by simp [T, ha2]; norm_num, ?_, ?_⟩ <;> ext <;> simp [T, a, d]
    have hbc : T 0 1 ≠ star (T 1 0) := by
      intro h
      have hre := congrArg QuaternionAlgebra.re h
      simp [T] at hre; norm_num at hre
    have hdel : cpwDelta T = 0 := by
      rw [cpwDelta_def, hnorm_sq, hnorm_sq]
      simp [T, d]
      norm_num
    exact ⟨T, hJ, hbc, by simp [T], hdel⟩
  · let a : ℍ[ℝ] := ⟨Real.sqrt 2, 0, 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, 1], ![1, a]]
    have ha2 : ‖a‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [a]
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨rfl, rfl, by simp [T, ha2]; norm_num,
        ?_, ?_⟩ <;> ext <;> simp [T, a]
    exact ⟨T, hJ, by simp [T], by simp [T], by simp [T, a]⟩
  · let a : ℍ[ℝ] := ⟨0, Real.sqrt 2, 0, 0⟩
    let T : Matrix (Fin 2) (Fin 2) ℍ[ℝ] := Matrix.of ![![a, qi], ![qi, a]]
    have ha2 : ‖a‖ ^ 2 = 2 := by rw [hnorm_sq]; simp [a]
    have hqi2 : ‖qi‖ ^ 2 = 1 := by rw [hnorm_sq]; simp [qi]
    have hJ : IsJUnitaryQuat T := by
      refine (isJUnitaryQuat_iff_entry_conditions T).mpr ⟨rfl, rfl, ?_, ?_, ?_⟩
      · simp [T, ha2, hqi2]; norm_num
      · ext <;> simp [T, a, qi]
      · ext <;> simp [T, a, qi]
    have hbc : T 0 1 ≠ star (T 1 0) := by
      intro h
      have him := congrArg QuaternionAlgebra.imI h
      simp [T, qi] at him; norm_num at him
    have hqi_ne : T 1 0 ≠ 0 := by
      intro h
      have him := congrArg QuaternionAlgebra.imI h
      simp [T, qi] at him
    have hinv_star_qi : (star qi)⁻¹ = qi := by
      have hmul : star qi * qi = 1 := by ext <;> simp [qi]
      exact inv_eq_of_mul_eq_one_right hmul
    have hdel : 0 < cpwDelta T := by
      rw [cpwDelta_def]
      simp only [T, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, hinv_star_qi]
      have hprod1 : (qi * qi * star a + a).im = ⟨0, 2 * Real.sqrt 2, 0, 0⟩ := by
        ext <;> simp [qi, a]; ring
      have hprod2 : qi * qi - 1 = ((-2 : ℝ) : ℍ[ℝ]) := by
        ext <;> simp [qi]; norm_num
      rw [hprod1, hprod2, hnorm_sq, hnorm_sq]
      simp [mul_pow]
    exact ⟨T, hJ, hbc, hqi_ne, hdel⟩

end MobiusAndClassification

end Papers.arxiv_2306_12052
