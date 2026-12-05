module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Y. F. Adans, Jose F. Gomes, G. V. Lobo, A.
   H. Zimerman, "Comments on the negative grade KdV hierarchy", arXiv:2312.14349 (v1),
   https://arxiv.org/abs/2312.14349, DOI: https://doi.org/10.21468/SciPostPhysProc.14.014.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_14349.KdVHierarchy
public import Papers.arxiv_2312_14349.MkdVHierarchy

/-!
# Miura-Gauge Transformation, Flow Collapse, and Soliton Reduction

This module formalizes Section 4 (lines 381–470, equations (38)–(52)) of Y. F. Adans,
J. F. Gomes, G. V. Lobo, and A. H. Zimerman, *"Comments on the negative grade KdV hierarchy"*
(`arXiv:2312.14349v1`):

1. **Miura-gauge group element $S_1$ and conjugation automorphism** (eq. (38)):
   $S_1 = e^{\phi_x E_{-\alpha}^{(0)}} = 1 + \phi_x E_{-\alpha}^{(0)} =
   \begin{pmatrix} 1 & 0 \\ \phi_x & 1 \end{pmatrix}$, its inverse
   $S_1^{-1} = 1 - \phi_x E_{-\alpha}^{(0)}$, the Lie algebra automorphism
   $\mathrm{Ad}(S_1)(X) = S_1 X S_1^{-1}$ (`miuraConj`), and the local gauge transformation
   $A \mapsto S_1 A S_1^{-1} + S_1 \partial S_1^{-1} = S_1 A S_1^{-1} - (\partial \phi_x)
   E_{-\alpha}^{(0)}$ (`miuraGaugeTransform`).
2. **Spatial Lax mapping and Miura transformation** (eqs. (39)–(40), lines 387–396):
   $S_1 A_x^{\mathrm{mKdV}}(\phi) S_1^{-1} + S_1 \partial_x S_1^{-1} = A_x^{\mathrm{KdV}}(J)$
   with $J = \partial_x \eta = (\phi_x)^2 - \phi_{2x}$ (`miuraFieldJ`,
   `miuraGaugeTransform_mkdvSpatialLax`).
3. **Action of $S_1$ on negative even and odd grades and flow collapse**
   (eqs. (41)–(45), lines 398–429):
   action on $D^{(-2n)} = c_{-n} h^{(-n)} \in \mathcal{G}_{-2n}$ (eq. (41)) and
   $D^{(-2n+1)} = a_{-n} E_\alpha^{(-n)} + b_{-n} E_{-\alpha}^{(-n+1)} \in \mathcal{G}_{-2n+1}$
   (eq. (42)), and the graded collapse theorems showing that both $A_{t_{-2n}}^{\mathrm{mKdV}}$
   and $A_{t_{-2n+1}}^{\mathrm{mKdV}}$ map under `miuraGaugeTransform` into the graded sum
   $\sum_{i=-2n-1}^{-1} \mathcal{D}^{(i)}$ ($\mathcal{D}^{(i)} \in \mathcal{G}_i$) of
   $A_{\tau_{-2n+1}}^{\mathrm{KdV}}$ (`kdvTemporalLax R (2 * n - 1)`):
   $$t_{-2n+1}^{\mathrm{mKdV}}, \, t_{-2n}^{\mathrm{mKdV}} \quad \underset{S_1}{\Longrightarrow}
     \quad \tau_{-2n+1}^{\mathrm{KdV}}.$$
4. **Explicit Miura-gauge reduction of $t_{-1}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$**
   (eqs. (46)–(49), lines 434–453):
   derivation of eq., exact agreement with $A_{\tau_{-1}}^{\mathrm{KdV}}$
   (eq. `\label{tm12}`) under $\eta_{\tau_{-1}} = 2 e^{-2\phi}$ (eq. `\label{mt1}`), and proof
   that any solution of `SinhGordonEq` induces a solution of `KdVNegOneEq`.
5. **Explicit Miura-gauge reduction of $t_{-2}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$
   and Erratum 3** (eqs. (50)–(52), lines 454–470):
   derivation of the repaired eq. with coefficient
   $2(\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi}))$ on $E_{-\alpha}^{(-1)}$, the compiling
   counterexample showing the printed factor $8$ differs whenever
   $\phi_x - \phi_x^2 e^{-2\phi} d^{-1}(e^{2\phi}) \neq 0$, exact agreement with
   $A_{\tau_{-1}}^{\mathrm{KdV}}$ under $\eta_{\tau_{-1}} = 4 e^{-2\phi} d^{-1}(e^{2\phi})$
   (eq. `\label{mt2}`), and proof that any solution of `MkdVNegTwoEq` induces a solution of
   `KdVNegOneEq`.
6. **Explicit verification on the $n = 1$ odd and even 1-soliton solutions** (line 469):
   applying the Miura transformation to the $n = 1$ odd and even mKdV 1-solitons yields
   zero-vacuum and non-zero-vacuum ($\eta_x \to v_0^2 \neq 0$) solutions of `KdVNegOneEq`.

## Main declarations

- `Papers.arxiv_2312_14349.miuraGaugeS1`, `miuraGaugeS1Inv`, `miuraGaugeS1_mul_inv`,
  `miuraGaugeS1Inv_mul`, `evalSpectral_miuraGaugeS1`:
  Miura-gauge matrix $S_1 = e^{\phi_x E_{-\alpha}^{(0)}}$ (eq. (38)).
- `Papers.arxiv_2312_14349.miuraConj`, `miuraConj_hGen`, `miuraConj_ePosGen`,
  `miuraConj_eNegGen`, `miuraConj_lie`, `miuraGaugeTransform`:
  Adjoint action of $S_1$ and local gauge transformation operator.
- `Papers.arxiv_2312_14349.miuraFieldJ`, `miuraGaugeTransform_mkdvSpatialLax`:
  Miura transformation $J = \eta_x = \phi_x^2 - \phi_{2x}$ and mapping of
  $A_x^{\mathrm{mKdV}} \mapsto A_x^{\mathrm{KdV}}$ (eqs. (39)–(40)).
- `Papers.arxiv_2312_14349.miuraGaugeTransform_evenGrade`,
  `miuraGaugeTransform_oddGrade`,
  `miuraGaugeTransform_mkdvTemporalLax_even_eq_kdvTemporalLax`,
  `miuraGaugeTransform_mkdvTemporalLax_odd_eq_kdvTemporalLax`,
  `miuraGaugeTransform_mkdvTemporalLax_collapse`:
  Action on even/odd negative grades and collapse of $t_{-2n+1}^{\mathrm{mKdV}},
  t_{-2n}^{\mathrm{mKdV}} \Longrightarrow \tau_{-2n+1}^{\mathrm{KdV}}$ (eqs. (41)–(45)).
- `Papers.arxiv_2312_14349.miuraGaugeTransform_mkdvNegOneTemporalLax`,
  `miuraGaugeTransform_mkdvNegOne_eq_kdvNegOneTemporalLax`, `kdvNegOneEq_of_sinhGordonEq`:
  Explicit reduction $t_{-1}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$ (eqs. (46)–(49)).
- `Papers.arxiv_2312_14349.miuraGaugeTransform_mkdvNegTwoTemporalLax`,
  `miuraGaugeTransform_mkdvNegTwo_ne_printed`,
  `miuraGaugeTransform_mkdvNegTwo_eq_kdvNegOneTemporalLax`, `kdvNegOneEq_of_mkdvNegTwoEq`:
  Explicit reduction $t_{-2}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$ and Erratum 3
  (eqs. (50)–(52)).
- `Papers.arxiv_2312_14349.kdvNegOneEq_miura_mkdvOddSoliton_one`,
  `kdvNegOneEq_miura_mkdvEvenSoliton_one`:
  Verification on the $n = 1$ odd and even 1-soliton solutions (line 469).

## Source correspondence

- `group34-JFG-2bis.tex`, Section 4, lines 381–470,
  equations (38)–(52).

## Formalization Notes

- **Erratum 3 (Section 4, eq. (51), line 460)**: In eq., the
  coefficient of $E_{-\alpha}^{(-1)}$ is printed with a prefactor $8$, whereas expanding
  $S_1 A_{t_{-2}}^{\mathrm{mKdV}} S_1^{-1} + S_1 \partial_{t_{-2}} S_1^{-1}$ via eqs. (41)–(42)
  and matching $\frac{2\eta_x\eta_{\tau_{-1}} - \eta_{2x,\tau_{-1}}}{4} E_{-\alpha}^{(-1)}$ in
  eq. under eq. ($\eta_{\tau_{-1}} = 4 e^{-2\phi}
  d^{-1}(e^{2\phi})$) both give the prefactor $2$. See `README.md#formalization-notes`
  (Erratum 3).
-/

public section

noncomputable section

namespace Papers.arxiv_2312_14349

open Matrix
open scoped LaurentPolynomial
open LaurentPolynomial (T C T_zero T_add C_eq_algebraMap)

attribute [local instance 100] LieRing.ofAssociativeRing

variable {R : Type*} [CommRing R]

/-! ### 1. Miura-Gauge Transformation $S_1$ and Conjugation Action (eq. (38)) -/

variable (R) in
/-- The Miura-gauge group element
$S_1 = e^{\phi_x E_{-\alpha}^{(0)}} = 1 + v E_{-\alpha}^{(0)} =
\begin{pmatrix} 1 & 0 \\ v & 1 \end{pmatrix}$ where $v = \phi_x$ (eq. (38)). -/
def miuraGaugeS1 (v : R) : LoopMat R :=
  1 + v • eNegGen R 0

variable (R) in
theorem miuraGaugeS1_def (v : R) :
    miuraGaugeS1 R v = 1 + v • eNegGen R 0 := by rfl

variable (R) in
/-- The inverse Miura-gauge group element
$S_1^{-1} = e^{-\phi_x E_{-\alpha}^{(0)}} = 1 - v E_{-\alpha}^{(0)} =
\begin{pmatrix} 1 & 0 \\ -v & 1 \end{pmatrix}$ where $v = \phi_x$ (eq. (38)). -/
def miuraGaugeS1Inv (v : R) : LoopMat R :=
  1 - v • eNegGen R 0

variable (R) in
theorem miuraGaugeS1Inv_def (v : R) :
    miuraGaugeS1Inv R v = 1 - v • eNegGen R 0 := by rfl

theorem miuraGaugeS1_eq_matrixTwo (v : R) :
    miuraGaugeS1 R v = matrixTwo 1 0 (C v) 1 := by
  rw [miuraGaugeS1_def, ← matrixTwo_one, eNegGen_def, matrixTwo_smul, matrixTwo_add,
    matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  rw [zero_add, Algebra.smul_def, ← C_eq_algebraMap, T_zero, mul_one]

theorem miuraGaugeS1Inv_eq_matrixTwo (v : R) :
    miuraGaugeS1Inv R v = matrixTwo 1 0 (-C v) 1 := by
  rw [miuraGaugeS1Inv_def, ← matrixTwo_one, eNegGen_def, matrixTwo_smul, matrixTwo_sub,
    matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  rw [zero_sub, Algebra.smul_def, ← C_eq_algebraMap, T_zero, mul_one]

@[simp]
theorem miuraGaugeS1_mul_inv (v : R) :
    miuraGaugeS1 R v * miuraGaugeS1Inv R v = 1 := by
  rw [miuraGaugeS1_eq_matrixTwo, miuraGaugeS1Inv_eq_matrixTwo, ← matrixTwo_one,
    matrixTwo_mul, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

@[simp]
theorem miuraGaugeS1Inv_mul (v : R) :
    miuraGaugeS1Inv R v * miuraGaugeS1 R v = 1 := by
  rw [miuraGaugeS1_eq_matrixTwo, miuraGaugeS1Inv_eq_matrixTwo, ← matrixTwo_one,
    matrixTwo_mul, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Spectral evaluation of $S_1 = e^{\phi_x E_{-\alpha}^{(0)}}$ produces the $2 \times 2$ lower
triangular matrix $\begin{pmatrix} 1 & 0 \\ \phi_x & 1 \end{pmatrix}$ (eq. (38)). -/
@[simp]
theorem evalSpectral_miuraGaugeS1 (u : Rˣ) (v : R) :
    evalSpectral u (miuraGaugeS1 R v) = matrixTwo 1 0 v 1 := by
  rw [miuraGaugeS1_eq_matrixTwo, evalSpectral_matrixTwo]
  simp

@[simp]
theorem evalSpectral_miuraGaugeS1Inv (u : Rˣ) (v : R) :
    evalSpectral u (miuraGaugeS1Inv R v) = matrixTwo 1 0 (-v) 1 := by
  rw [miuraGaugeS1Inv_eq_matrixTwo, evalSpectral_matrixTwo]
  simp

variable (R) in
/-- Adjoint conjugation action $\mathrm{Ad}(S_1)(X) = S_1 X S_1^{-1}$ of the Miura-gauge matrix
$S_1 = e^{v E_{-\alpha}^{(0)}}$ on `LoopMat R`. -/
def miuraConj (v : R) (X : LoopMat R) : LoopMat R :=
  miuraGaugeS1 R v * X * miuraGaugeS1Inv R v

variable (R) in
theorem miuraConj_def (v : R) (X : LoopMat R) :
    miuraConj R v X = miuraGaugeS1 R v * X * miuraGaugeS1Inv R v := by rfl

@[simp]
theorem miuraConj_zero (v : R) :
    miuraConj R v (0 : LoopMat R) = 0 := by
  simp [miuraConj_def]

@[simp]
theorem miuraConj_add (v : R) (X Y : LoopMat R) :
    miuraConj R v (X + Y) = miuraConj R v X + miuraConj R v Y := by
  simp [miuraConj_def, mul_add, add_mul]

@[simp]
theorem miuraConj_sub (v : R) (X Y : LoopMat R) :
    miuraConj R v (X - Y) = miuraConj R v X - miuraConj R v Y := by
  simp [miuraConj_def, mul_sub, sub_mul]

@[simp]
theorem miuraConj_neg (v : R) (X : LoopMat R) :
    miuraConj R v (-X) = -miuraConj R v X := by
  simp [miuraConj_def]

@[simp]
theorem miuraConj_smul (v c : R) (X : LoopMat R) :
    miuraConj R v (c • X) = c • miuraConj R v X := by
  simp [miuraConj_def]

theorem miuraConj_sum {ι : Type*} (v : R) (s : Finset ι) (f : ι → LoopMat R) :
    miuraConj R v (∑ i ∈ s, f i) = ∑ i ∈ s, miuraConj R v (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, miuraConj_add, ih, Finset.sum_insert ha]

theorem miuraConj_mul (v : R) (X Y : LoopMat R) :
    miuraConj R v (X * Y) = miuraConj R v X * miuraConj R v Y := by
  calc
    miuraConj R v (X * Y)
      = miuraGaugeS1 R v * X * (1 : LoopMat R) * Y * miuraGaugeS1Inv R v := by
        simp only [miuraConj_def, Matrix.mul_assoc, Matrix.one_mul]
    _ = miuraGaugeS1 R v * X * (miuraGaugeS1Inv R v * miuraGaugeS1 R v) * Y *
          miuraGaugeS1Inv R v := by
        rw [miuraGaugeS1Inv_mul]
    _ = miuraConj R v X * miuraConj R v Y := by
        simp only [miuraConj_def, Matrix.mul_assoc]

/-- Conjugation by $S_1$ is a Lie algebra automorphism of `LoopMat R`:
$S_1 [X, Y] S_1^{-1} = [S_1 X S_1^{-1}, S_1 Y S_1^{-1}]$. -/
@[simp]
theorem miuraConj_lie (v : R) (X Y : LoopMat R) :
    miuraConj R v ⁅X, Y⁆ = ⁅miuraConj R v X, miuraConj R v Y⁆ := by
  change miuraConj R v (X * Y - Y * X) =
    miuraConj R v X * miuraConj R v Y - miuraConj R v Y * miuraConj R v X
  rw [miuraConj_sub, miuraConj_mul, miuraConj_mul]

/-- Action of $\mathrm{Ad}(S_1)$ on $h^{(m)}$:
$e^{v E_{-\alpha}^{(0)}} h^{(m)} e^{-v E_{-\alpha}^{(0)}} = h^{(m)} + 2 v E_{-\alpha}^{(m)}$
(eq. (41)). -/
@[simp]
theorem miuraConj_hGen (v : R) (m : ℤ) :
    miuraConj R v (hGen R m) = hGen R m + (2 * v) • eNegGen R m := by
  rw [miuraConj_def, miuraGaugeS1_eq_matrixTwo, miuraGaugeS1Inv_eq_matrixTwo,
    hGen_def, eNegGen_def, matrixTwo_mul, matrixTwo_mul, matrixTwo_smul, matrixTwo_add,
    matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  simp only [Algebra.smul_def, ← C_eq_algebraMap, map_mul, map_ofNat]
  ring

/-- Action of $\mathrm{Ad}(S_1)$ on $E_\alpha^{(m)}$:
$e^{v E_{-\alpha}^{(0)}} E_\alpha^{(m)} e^{-v E_{-\alpha}^{(0)}} =
E_\alpha^{(m)} - v h^{(m)} - v^2 E_{-\alpha}^{(m)}$ (eq. (42)). -/
@[simp]
theorem miuraConj_ePosGen (v : R) (m : ℤ) :
    miuraConj R v (ePosGen R m) =
      ePosGen R m - v • hGen R m - (v ^ 2) • eNegGen R m := by
  rw [miuraConj_def, miuraGaugeS1_eq_matrixTwo, miuraGaugeS1Inv_eq_matrixTwo,
    ePosGen_def, hGen_def, eNegGen_def, matrixTwo_mul, matrixTwo_mul, matrixTwo_smul,
    matrixTwo_smul, matrixTwo_sub, matrixTwo_sub, matrixTwo_inj]
  refine ⟨?_, by simp, ?_, ?_⟩ <;>
    simp [Algebra.smul_def, ← C_eq_algebraMap, sq]; ring

/-- Action of $\mathrm{Ad}(S_1)$ on $E_{-\alpha}^{(m)}$:
$e^{v E_{-\alpha}^{(0)}} E_{-\alpha}^{(m)} e^{-v E_{-\alpha}^{(0)}} = E_{-\alpha}^{(m)}$
(eq. (42)). -/
@[simp]
theorem miuraConj_eNegGen (v : R) (m : ℤ) :
    miuraConj R v (eNegGen R m) = eNegGen R m := by
  rw [miuraConj_def, miuraGaugeS1_eq_matrixTwo, miuraGaugeS1Inv_eq_matrixTwo,
    eNegGen_def, matrixTwo_mul, matrixTwo_mul, matrixTwo_inj]
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Action of $\mathrm{Ad}(S_1)$ on $E^{(1)} = E_\alpha^{(0)} + E_{-\alpha}^{(1)}$:
$S_1 E^{(1)} S_1^{-1} = E^{(1)} - v h^{(0)} - v^2 E_{-\alpha}^{(0)}$. -/
theorem miuraConj_eOne (v : R) :
    miuraConj R v (eOne R) = eOne R - v • hGen R 0 - (v ^ 2) • eNegGen R 0 := by
  rw [eOne_def, miuraConj_add, miuraConj_ePosGen, miuraConj_eNegGen]
  abel

/-- Maurer–Cartan identity $S_1 (\partial S_1^{-1}) = -(\partial v) E_{-\alpha}^{(0)}$ for
$S_1 = 1 + v E_{-\alpha}^{(0)}$ and $\partial S_1^{-1} = -(\partial v) E_{-\alpha}^{(0)}$. -/
theorem miuraGaugeS1_mul_deriv_inv (v dv : R) :
    miuraGaugeS1 R v * (-(dv • eNegGen R 0)) = -(dv • eNegGen R 0) := by
  rw [miuraGaugeS1_eq_matrixTwo, eNegGen_def, matrixTwo_smul, matrixTwo_neg,
    matrixTwo_mul, matrixTwo_inj]
  refine ⟨by simp, by simp, ?_, by simp⟩
  simp only [smul_zero, mul_zero, neg_zero, zero_add, one_mul]

variable (R) in
/-- The local Miura-gauge transformation
$A \mapsto S_1 A S_1^{-1} + S_1 \partial S_1^{-1} = S_1 A S_1^{-1} - (\partial v) E_{-\alpha}^{(0)}$
generated by $S_1 = e^{v E_{-\alpha}^{(0)}}$ (eqs. (39), (41), (42)). -/
def miuraGaugeTransform (v dv : R) (A : LoopMat R) : LoopMat R :=
  miuraConj R v A - dv • eNegGen R 0

variable (R) in
theorem miuraGaugeTransform_def (v dv : R) (A : LoopMat R) :
    miuraGaugeTransform R v dv A = miuraConj R v A - dv • eNegGen R 0 := by rfl

/-! ### 2. Spatial Lax Mapping and Miura Transformation (eqs. (39)–(40), lines 387–396) -/

variable (R) in
/-- The Miura transformation $J = \partial_x \eta = (\phi_x)^2 - \phi_{2x}$ relating the mKdV
field $\phi$ and the KdV potential $J = \eta_x$ (eq. (40)). -/
def miuraFieldJ (φ_x φ_2x : R) : R :=
  φ_x ^ 2 - φ_2x

variable (R) in
theorem miuraFieldJ_def (φ_x φ_2x : R) :
    miuraFieldJ R φ_x φ_2x = φ_x ^ 2 - φ_2x := by rfl

/-- **Miura-gauge mapping of the spatial Lax operators** (eqs. (39)–(40)):
under $S_1 = e^{\phi_x E_{-\alpha}^{(0)}}$, the mKdV spatial Lax operator
$A_x^{\mathrm{mKdV}}(\phi) = E^{(1)} + \phi_x h^{(0)}$ transforms into the KdV spatial Lax
operator $A_x^{\mathrm{KdV}}(J) = E^{(1)} + J E_{-\alpha}^{(0)}$ with
$J = (\phi_x)^2 - \phi_{2x}$. -/
theorem miuraGaugeTransform_mkdvSpatialLax (φ_x φ_2x : R) :
    miuraGaugeTransform R φ_x φ_2x (mkdvSpatialLax R φ_x) =
      kdvSpatialLax R (miuraFieldJ R φ_x φ_2x) := by
  rw [miuraGaugeTransform_def, mkdvSpatialLax_def, mkdvLaxA0_def, kdvSpatialLax_def,
    kdvLaxAm1_def, miuraFieldJ_def, miuraConj_add, miuraConj_eOne, miuraConj_smul,
    miuraConj_hGen, smul_add, smul_smul]
  have hcoeff :
      eOne R - φ_x • hGen R 0 - (φ_x ^ 2) • eNegGen R 0 +
          (φ_x • hGen R 0 + (φ_x * (2 * φ_x)) • eNegGen R 0) -
          φ_2x • eNegGen R 0 =
        eOne R + (-(φ_x ^ 2) + φ_x * (2 * φ_x) - φ_2x) • eNegGen R 0 := by
    simp only [sub_smul, add_smul, neg_smul]
    abel
  rw [hcoeff]
  congr 2
  ring

/-! ### 3. Action on Negative Grades and Flow Collapse (eqs. (41)–(45)) -/

/-- **Miura-gauge action on an even negative grade element**
$D^{(-2n)} = c_{-n} h^{(-n)} \in \mathcal{G}_{-2n}$ (eq. (41)):
$$D^{(-2n)} \mapsto \underbrace{c_{-n} h^{(-n)}}_{\mathcal{G}_{-2n}} +
  \underbrace{2 c_{-n} \phi_x E_{-\alpha}^{(-n)}}_{\mathcal{G}_{-2n-1}} -
  \underbrace{\partial_t \phi_x E_{-\alpha}^{(0)}}_{\mathcal{G}_{-1}}.$$ -/
theorem miuraGaugeTransform_evenGrade (φ_x φ_xt c : R) (n : ℤ) :
    miuraGaugeTransform R φ_x φ_xt (c • hGen R (-n)) =
      c • hGen R (-n) + (2 * c * φ_x) • eNegGen R (-n) - φ_xt • eNegGen R 0 := by
  rw [miuraGaugeTransform_def, miuraConj_smul, miuraConj_hGen, smul_add, smul_smul]
  have hmul : c * (2 * φ_x) = 2 * c * φ_x := by ring
  rw [hmul]

/-- Grade memberships of the three output pieces of `miuraGaugeTransform_evenGrade` (eq. (41)):
they lie in $\mathcal{G}_{-2n}$, $\mathcal{G}_{-2n-1}$, and $\mathcal{G}_{-1}$ respectively. -/
theorem miuraGaugeTransform_evenGrade_mem_grades (φ_x φ_xt c : R) (n : ℤ) :
    c • hGen R (-n) ∈ principalGradeSubmodule R (-2 * n) ∧
      (2 * c * φ_x) • eNegGen R (-n) ∈ principalGradeSubmodule R (-2 * n - 1) ∧
      φ_xt • eNegGen R 0 ∈ principalGradeSubmodule R (-1) := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : -2 * n = 2 * (-n) := by ring
    rw [h1]
    exact Submodule.smul_mem _ c (hGen_mem_principalGradeSubmodule (R := R) (-n))
  · have h2 : -2 * n - 1 = 2 * (-n) - 1 := by ring
    rw [h2]
    exact Submodule.smul_mem _ (2 * c * φ_x) (eNegGen_mem_principalGradeSubmodule (R := R) (-n))
  · rw [← kdvLaxAm1_def]
    exact kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) φ_xt

/-- **Miura-gauge action on an odd negative grade element**
$D^{(-2n+1)} = a_{-n} E_\alpha^{(-n)} + b_{-n} E_{-\alpha}^{(-n+1)} \in \mathcal{G}_{-2n+1}$
(eq. (42)):
$$D^{(-2n+1)} \mapsto -\underbrace{a_{-n} (\phi_x)^2 E_{-\alpha}^{(-n)}}_{\mathcal{G}_{-2n-1}} -
  \underbrace{a_{-n} \phi_x h^{(-n)}}_{\mathcal{G}_{-2n}} +
  \underbrace{a_{-n} E_\alpha^{(-n)} + b_{-n} E_{-\alpha}^{(-n+1)}}_{\mathcal{G}_{-2n+1}} -
  \underbrace{\partial_t \phi_x E_{-\alpha}^{(0)}}_{\mathcal{G}_{-1}}.$$ -/
theorem miuraGaugeTransform_oddGrade (φ_x φ_xt a b : R) (n : ℤ) :
    miuraGaugeTransform R φ_x φ_xt (a • ePosGen R (-n) + b • eNegGen R (-n + 1)) =
      -(a * φ_x ^ 2) • eNegGen R (-n) - (a * φ_x) • hGen R (-n) +
        (a • ePosGen R (-n) + b • eNegGen R (-n + 1)) - φ_xt • eNegGen R 0 := by
  rw [miuraGaugeTransform_def, miuraConj_add, miuraConj_smul, miuraConj_smul,
    miuraConj_ePosGen, miuraConj_eNegGen, smul_sub, smul_sub, smul_smul, smul_smul, neg_smul]
  abel

/-- Grade memberships of the four output pieces of `miuraGaugeTransform_oddGrade` (eq. (42)):
they lie in $\mathcal{G}_{-2n-1}$, $\mathcal{G}_{-2n}$, $\mathcal{G}_{-2n+1}$, and
$\mathcal{G}_{-1}$ respectively. -/
theorem miuraGaugeTransform_oddGrade_mem_grades (φ_x φ_xt a b : R) (n : ℤ) :
    -(a * φ_x ^ 2) • eNegGen R (-n) ∈ principalGradeSubmodule R (-2 * n - 1) ∧
      -(a * φ_x) • hGen R (-n) ∈ principalGradeSubmodule R (-2 * n) ∧
      (a • ePosGen R (-n) + b • eNegGen R (-n + 1)) ∈ principalGradeSubmodule R (-2 * n + 1) ∧
      φ_xt • eNegGen R 0 ∈ principalGradeSubmodule R (-1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : -2 * n - 1 = 2 * (-n) - 1 := by ring
    rw [h1]
    exact Submodule.smul_mem _ (-(a * φ_x ^ 2)) (eNegGen_mem_principalGradeSubmodule (R := R) (-n))
  · have h2 : -2 * n = 2 * (-n) := by ring
    rw [h2]
    exact Submodule.smul_mem _ (-(a * φ_x)) (hGen_mem_principalGradeSubmodule (R := R) (-n))
  · have h3 : -2 * n + 1 = 2 * (-n) + 1 := by ring
    rw [h3, mem_principalGradeSubmodule_two_mul_add_one_iff]
    exact ⟨a, b, rfl⟩
  · rw [← kdvLaxAm1_def]
    exact kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) φ_xt

private lemma sum_gradeProj_eq_self_of_mem_Icc {a b k : ℤ} {Y : LoopMat R}
    (hk : k ∈ Finset.Icc a b) (hY : Y ∈ principalGradeSubmodule R k) :
    ∑ j ∈ Finset.Icc a b, gradeProj R j Y = Y := by
  rw [Finset.sum_eq_single k]
  · exact gradeProj_eq_self_of_mem hY
  · intro j _ hjk
    exact gradeProj_eq_zero_of_mem_of_ne hY hjk
  · intro hnot
    exact (hnot hk).elim

private lemma sum_gradeProj_miuraConj_of_mem {n : ℕ} {i : ℤ} {X : LoopMat R} (v : R)
    (hi : i ∈ Finset.Icc (-2 * (n : ℤ)) (-1)) (hX : X ∈ principalGradeSubmodule R i) :
    ∑ j ∈ Finset.Icc (-2 * (n : ℤ) - 1) (-1), gradeProj R j (miuraConj R v X) =
      miuraConj R v X := by
  rw [Finset.mem_Icc] at hi
  rcases Int.emod_two_eq_zero_or_one i with h_even | h_odd
  · have hi_eq : i = 2 * (i / 2) := by omega
    rw [hi_eq, mem_principalGradeSubmodule_two_mul_iff] at hX
    rcases hX with ⟨c, rfl⟩
    rw [miuraConj_smul, miuraConj_hGen, smul_add, smul_smul]
    simp only [LinearMap.map_add, Finset.sum_add_distrib]
    have h1 : c • hGen R (i / 2) ∈ principalGradeSubmodule R (2 * (i / 2)) :=
      Submodule.smul_mem _ c (hGen_mem_principalGradeSubmodule (R := R) (i / 2))
    have h2 : (c * (2 * v)) • eNegGen R (i / 2) ∈ principalGradeSubmodule R (2 * (i / 2) - 1) :=
      Submodule.smul_mem _ (c * (2 * v)) (eNegGen_mem_principalGradeSubmodule (R := R) (i / 2))
    rw [sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) h1,
      sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) h2]
  · have hi_eq : i = 2 * ((i - 1) / 2) + 1 := by omega
    rw [hi_eq, mem_principalGradeSubmodule_two_mul_add_one_iff] at hX
    rcases hX with ⟨c₁, c₂, rfl⟩
    set m := (i - 1) / 2
    have hconj :
        miuraConj R v (c₁ • ePosGen R m + c₂ • eNegGen R (m + 1)) =
          (c₁ • ePosGen R m + c₂ • eNegGen R (m + 1)) -
            (c₁ * v) • hGen R m - (c₁ * v ^ 2) • eNegGen R m := by
      rw [miuraConj_add, miuraConj_smul, miuraConj_smul, miuraConj_ePosGen, miuraConj_eNegGen,
        smul_sub, smul_sub, smul_smul, smul_smul]
      abel
    rw [hconj]
    simp only [LinearMap.map_sub, Finset.sum_sub_distrib]
    have h1 : c₁ • ePosGen R m + c₂ • eNegGen R (m + 1) ∈
        principalGradeSubmodule R (2 * m + 1) := by
      rw [mem_principalGradeSubmodule_two_mul_add_one_iff]
      exact ⟨c₁, c₂, rfl⟩
    have h2 : (c₁ * v) • hGen R m ∈ principalGradeSubmodule R (2 * m) :=
      Submodule.smul_mem _ (c₁ * v) (hGen_mem_principalGradeSubmodule (R := R) m)
    have h3 : (c₁ * v ^ 2) • eNegGen R m ∈ principalGradeSubmodule R (2 * m - 1) :=
      Submodule.smul_mem _ (c₁ * v ^ 2) (eNegGen_mem_principalGradeSubmodule (R := R) m)
    rw [sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) h1,
      sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) h2,
      sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) h3]

/-- **Graded collapse of an even negative mKdV flow $t_{-2n}^{\mathrm{mKdV}} \Longrightarrow
\tau_{-2n+1}^{\mathrm{KdV}}$** (eq. (43)): for $n \ge 1$ and any even negative mKdV
temporal Lax operator $A_{t_{-2n}}^{\mathrm{mKdV}} = \sum_{i=-2n}^{-1} D^{(i)}$ with
$D^{(i)} \in \mathcal{G}_i$, its Miura-gauge transform decomposes into the KdV temporal Lax form
$A_{\tau_{-2n+1}}^{\mathrm{KdV}} = \sum_{j=-2n-1}^{-1} \mathcal{D}^{(j)}$
(`kdvTemporalLax R (2 * n - 1)`) where each $\mathcal{D}^{(j)} =
\mathrm{gradeProj}\ R\ j\ (\dots) \in \mathcal{G}_j$. -/
theorem miuraGaugeTransform_mkdvTemporalLax_even_eq_kdvTemporalLax
    {n : ℕ} (hn : 1 ≤ n) (φ_x φ_xt : R) {D : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) (-1), D i ∈ principalGradeSubmodule R i) :
    miuraGaugeTransform R φ_x φ_xt (mkdvTemporalLax R (2 * n) D) =
      kdvTemporalLax R (2 * n - 1)
        (fun j ↦ gradeProj R j
          (miuraGaugeTransform R φ_x φ_xt (mkdvTemporalLax R (2 * n) D))) := by
  rw [kdvTemporalLax_def]
  have hIcc_kdv : -((2 * n - 1 : ℕ) : ℤ) - 2 = -2 * (n : ℤ) - 1 := by omega
  have hIcc_mkdv : -((2 * n : ℕ) : ℤ) = -2 * (n : ℤ) := by push_cast; ring
  rw [hIcc_kdv, miuraGaugeTransform_def, mkdvTemporalLax_def, hIcc_mkdv, miuraConj_sum]
  simp only [LinearMap.map_sub, map_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hsum :
      ∑ x ∈ Finset.Icc (-2 * (n : ℤ)) (-1),
          ∑ y ∈ Finset.Icc (-2 * (n : ℤ) - 1) (-1), gradeProj R y (miuraConj R φ_x (D x)) =
        ∑ x ∈ Finset.Icc (-2 * (n : ℤ)) (-1), miuraConj R φ_x (D x) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    exact sum_gradeProj_miuraConj_of_mem φ_x hi (hD i (by simpa [hIcc_mkdv] using hi))
  have hm1_mem : φ_xt • eNegGen R 0 ∈ principalGradeSubmodule R (-1) := by
    rw [← kdvLaxAm1_def]
    exact kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) φ_xt
  have hm1 :
      ∑ x ∈ Finset.Icc (-2 * (n : ℤ) - 1) (-1), gradeProj R x (φ_xt • eNegGen R 0) =
        φ_xt • eNegGen R 0 :=
    sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) hm1_mem
  rw [hsum, hm1]

/-- **Graded collapse of an odd negative mKdV flow $t_{-2n+1}^{\mathrm{mKdV}} \Longrightarrow
\tau_{-2n+1}^{\mathrm{KdV}}$** (eq. (44)): for $n \ge 1$ and any odd negative mKdV
temporal Lax operator $A_{t_{-2n+1}}^{\mathrm{mKdV}} = \sum_{i=-2n+1}^{-1} D^{(i)}$ with
$D^{(i)} \in \mathcal{G}_i$, its Miura-gauge transform decomposes into the same KdV temporal Lax
form $A_{\tau_{-2n+1}}^{\mathrm{KdV}} = \sum_{j=-2n-1}^{-1} \mathcal{D}^{(j)}$
(`kdvTemporalLax R (2 * n - 1)`) where each $\mathcal{D}^{(j)} =
\mathrm{gradeProj}\ R\ j\ (\dots) \in \mathcal{G}_j$. -/
theorem miuraGaugeTransform_mkdvTemporalLax_odd_eq_kdvTemporalLax
    {n : ℕ} (hn : 1 ≤ n) (φ_x φ_xt : R) {D : ℤ → LoopMat R}
    (hD : ∀ i ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ)) (-1), D i ∈ principalGradeSubmodule R i) :
    miuraGaugeTransform R φ_x φ_xt (mkdvTemporalLax R (2 * n - 1) D) =
      kdvTemporalLax R (2 * n - 1)
        (fun j ↦ gradeProj R j
          (miuraGaugeTransform R φ_x φ_xt (mkdvTemporalLax R (2 * n - 1) D))) := by
  rw [kdvTemporalLax_def]
  have hIcc_kdv : -((2 * n - 1 : ℕ) : ℤ) - 2 = -2 * (n : ℤ) - 1 := by omega
  rw [hIcc_kdv, miuraGaugeTransform_def, mkdvTemporalLax_def, miuraConj_sum]
  simp only [LinearMap.map_sub, map_sum, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  have hsum :
      ∑ x ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ)) (-1),
          ∑ y ∈ Finset.Icc (-2 * (n : ℤ) - 1) (-1), gradeProj R y (miuraConj R φ_x (D x)) =
        ∑ x ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ)) (-1), miuraConj R φ_x (D x) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hi' : i ∈ Finset.Icc (-2 * (n : ℤ)) (-1) := by
      rw [Finset.mem_Icc] at hi ⊢
      omega
    exact sum_gradeProj_miuraConj_of_mem φ_x hi' (hD i hi)
  have hm1_mem : φ_xt • eNegGen R 0 ∈ principalGradeSubmodule R (-1) := by
    rw [← kdvLaxAm1_def]
    exact kdvLaxAm1_mem_principalGradeSubmodule_neg_one (R := R) φ_xt
  have hm1 :
      ∑ x ∈ Finset.Icc (-2 * (n : ℤ) - 1) (-1), gradeProj R x (φ_xt • eNegGen R 0) =
        φ_xt • eNegGen R 0 :=
    sum_gradeProj_eq_self_of_mem_Icc (by rw [Finset.mem_Icc]; omega) hm1_mem
  rw [hsum, hm1]

/-- **Unified mKdV-to-KdV flow collapse theorem** (eqs. (43)–(45)):
for every $n \ge 1$, both the even negative mKdV flow $t_{-2n}^{\mathrm{mKdV}}$ and the odd
negative mKdV flow $t_{-2n+1}^{\mathrm{mKdV}}$ collapse under the Miura-gauge transformation $S_1$
into the graded subspace $\bigoplus_{j=-2n-1}^{-1} \mathcal{G}_j$ of the single odd KdV flow
$\tau_{-2n+1}^{\mathrm{KdV}}$. -/
theorem miuraGaugeTransform_mkdvTemporalLax_collapse
    {n : ℕ} (hn : 1 ≤ n) (φ_x φ_xt_even φ_xt_odd : R)
    {D_even D_odd : ℤ → LoopMat R}
    (hD_even : ∀ i ∈ Finset.Icc (-((2 * n : ℕ) : ℤ)) (-1),
      D_even i ∈ principalGradeSubmodule R i)
    (hD_odd : ∀ i ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ)) (-1),
      D_odd i ∈ principalGradeSubmodule R i) :
    (∃ 𝒟_even : ℤ → LoopMat R,
      (∀ j ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ) - 2) (-1),
        𝒟_even j ∈ principalGradeSubmodule R j) ∧
      miuraGaugeTransform R φ_x φ_xt_even (mkdvTemporalLax R (2 * n) D_even) =
        kdvTemporalLax R (2 * n - 1) 𝒟_even) ∧
    (∃ 𝒟_odd : ℤ → LoopMat R,
      (∀ j ∈ Finset.Icc (-((2 * n - 1 : ℕ) : ℤ) - 2) (-1),
        𝒟_odd j ∈ principalGradeSubmodule R j) ∧
      miuraGaugeTransform R φ_x φ_xt_odd (mkdvTemporalLax R (2 * n - 1) D_odd) =
        kdvTemporalLax R (2 * n - 1) 𝒟_odd) := by
  refine ⟨⟨fun j ↦ gradeProj R j
      (miuraGaugeTransform R φ_x φ_xt_even (mkdvTemporalLax R (2 * n) D_even)),
    fun j _ ↦ gradeProj_mem_principalGradeSubmodule j _,
    miuraGaugeTransform_mkdvTemporalLax_even_eq_kdvTemporalLax hn φ_x φ_xt_even hD_even⟩,
    ⟨fun j ↦ gradeProj R j
      (miuraGaugeTransform R φ_x φ_xt_odd (mkdvTemporalLax R (2 * n - 1) D_odd)),
    fun j _ ↦ gradeProj_mem_principalGradeSubmodule j _,
    miuraGaugeTransform_mkdvTemporalLax_odd_eq_kdvTemporalLax hn φ_x φ_xt_odd hD_odd⟩⟩

/-! ### 4. Explicit Mapping of $t_{-1}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$
(eqs. (46)–(49), lines 434–453) -/

/-- Under the sinh-Gordon equation $\phi_{x,t_{-1}} = e^{2\phi} - e^{-2\phi}$ and its spatial
derivative $\phi_{2x,t_{-1}} = 2 \phi_x (e^{2\phi} + e^{-2\phi})$, the time derivative of the Miura
potential $\eta_x = \phi_x^2 - \phi_{2x}$ satisfies
$\eta_{x,t_{-1}} = 2 \phi_x \phi_{x,t_{-1}} - \phi_{2x,t_{-1}} = -4 \phi_x e^{-2\phi}$. -/
theorem miura_eta_xt_of_sinhGordonEq {φ φ_x φ_xt φ_2xt η_xt : ℝ}
    (hsg : SinhGordonEq φ_xt φ)
    (hφ_2xt : φ_2xt = 2 * φ_x * (Real.exp (2 * φ) + Real.exp (-2 * φ)))
    (hη_xt : η_xt = 2 * φ_x * φ_xt - φ_2xt) :
    η_xt = -4 * φ_x * Real.exp (-2 * φ) := by
  rw [sinhGordonEq_iff] at hsg
  rw [hη_xt, hsg, hφ_2xt]
  ring

/-- **Miura-gauge transform of $A_{t_{-1}}^{\mathrm{mKdV}}(\phi)$** (eq. (47)):
when $\phi$ satisfies `SinhGordonEq φ_xt φ` and $\eta_{x,t_{-1}} = -4 \phi_x e^{-2\phi}$,
$$S_1 A_{t_{-1}}^{\mathrm{mKdV}} S_1^{-1} + S_1 \partial_{t_{-1}} S_1^{-1} =
  e^{-2\phi}\left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right) +
  \frac{\eta_{x,t_{-1}}}{4} h^{(-1)} - (\phi_x)^2 e^{-2\phi} E_{-\alpha}^{(-1)}.$$ -/
theorem miuraGaugeTransform_mkdvNegOneTemporalLax {φ φ_x φ_xt η_xt : ℝ}
    (hsg : SinhGordonEq φ_xt φ)
    (hη_xt : η_xt = -4 * φ_x * Real.exp (-2 * φ)) :
    miuraGaugeTransform ℝ φ_x φ_xt (mkdvNegOneTemporalLax φ) =
      Real.exp (-2 * φ) • (ePosGen ℝ (-1) + eNegGen ℝ 0) +
        (η_xt / 4) • hGen ℝ (-1) -
        (φ_x ^ 2 * Real.exp (-2 * φ)) • eNegGen ℝ (-1) := by
  rw [sinhGordonEq_iff] at hsg
  rw [miuraGaugeTransform_def, mkdvNegOneTemporalLax_def, miuraConj_add, miuraConj_smul,
    miuraConj_smul, miuraConj_ePosGen, miuraConj_eNegGen, hsg, hη_xt]
  have h1 : (-4 * φ_x * Real.exp (-2 * φ)) / 4 = -(Real.exp (-2 * φ) * φ_x) := by ring
  have h2 : φ_x ^ 2 * Real.exp (-2 * φ) = Real.exp (-2 * φ) * φ_x ^ 2 := by ring
  rw [h1, h2]
  simp only [smul_add, smul_sub, sub_smul, smul_smul, neg_smul]
  abel

/-- **Agreement of eq. and eq. under eq.**
(lines 440–453): for $\eta_x = \phi_x^2 - \phi_{2x}$ (`miuraFieldJ ℝ φ_x φ_2x`) and
$\eta_{\tau_{-1}} = 2 e^{-2\phi}$ (eq. `\label{mt1}`), with spatial derivatives
$\eta_{x,\tau_{-1}} = -4 \phi_x e^{-2\phi}$ and
$\eta_{2x,\tau_{-1}} = (8 \phi_x^2 - 4 \phi_{2x}) e^{-2\phi}$, the Miura-gauge transform of
$A_{t_{-1}}^{\mathrm{mKdV}}(\phi)$ equals $A_{\tau_{-1}}^{\mathrm{KdV}}$
(`kdvNegOneTemporalLax`). -/
theorem miuraGaugeTransform_mkdvNegOne_eq_kdvNegOneTemporalLax
    {φ φ_x φ_2x φ_xt η_x η_t η_xt η_2xt : ℝ}
    (hsg : SinhGordonEq φ_xt φ)
    (hη_x : η_x = miuraFieldJ ℝ φ_x φ_2x)
    (hη_t : η_t = 2 * Real.exp (-2 * φ))
    (hη_xt : η_xt = -4 * φ_x * Real.exp (-2 * φ))
    (hη_2xt : η_2xt = (8 * φ_x ^ 2 - 4 * φ_2x) * Real.exp (-2 * φ)) :
    miuraGaugeTransform ℝ φ_x φ_xt (mkdvNegOneTemporalLax φ) =
      kdvNegOneTemporalLax η_x η_t η_xt η_2xt := by
  rw [miuraGaugeTransform_mkdvNegOneTemporalLax hsg hη_xt, kdvNegOneTemporalLax_def,
    kdvNegOneD1_def, kdvNegOneD2_def, kdvNegOneD3_def, hη_x, miuraFieldJ_def, hη_t, hη_2xt]
  have hc1 : 2 * Real.exp (-2 * φ) / 2 = Real.exp (-2 * φ) := by ring
  have hc3 :
      (2 * (φ_x ^ 2 - φ_2x) * (2 * Real.exp (-2 * φ)) -
          (8 * φ_x ^ 2 - 4 * φ_2x) * Real.exp (-2 * φ)) / 4 =
        -(φ_x ^ 2 * Real.exp (-2 * φ)) := by
    ring
  rw [hc1, hc3, neg_smul, sub_eq_add_neg]

/-- **Reduction of the sinh-Gordon equation to the $N = 1$ negative KdV equation**
(Section 4, eqs. (46)–(49), `\label{tm11}`–`\label{mt1}`): if $\phi$ satisfies `SinhGordonEq`
(with $\phi_{2x,t_{-1}} = \partial_x(e^{2\phi} - e^{-2\phi}) = 2 \phi_x (e^{2\phi} + e^{-2\phi})$),
then the Miura-transformed potential $\eta_x = \phi_x^2 - \phi_{2x}$ (with spatial derivative
$\eta_{2x} = 2 \phi_x \phi_{2x} - \phi_{3x}$ and time derivative
$\eta_{x,t_{-1}} = 2 \phi_x \phi_{x,t_{-1}} - \phi_{2x,t_{-1}}$) and
$\eta_{\tau_{-1}} = 2 e^{-2\phi}$ (with third spatial derivative
$\eta_{3x,\tau_{-1}} = (-16 \phi_x^3 + 24 \phi_x \phi_{2x} - 4 \phi_{3x}) e^{-2\phi}$)
satisfy the $N = 1$ negative KdV equation `KdVNegOneEq` (eq. (32)). -/
theorem kdvNegOneEq_of_sinhGordonEq
    {φ φ_x φ_2x φ_3x φ_xt φ_2xt η_x η_2x η_t η_xt η_3xt : ℝ}
    (hsg : SinhGordonEq φ_xt φ)
    (hφ_2xt : φ_2xt = 2 * φ_x * (Real.exp (2 * φ) + Real.exp (-2 * φ)))
    (hη_x : η_x = miuraFieldJ ℝ φ_x φ_2x)
    (hη_2x : η_2x = 2 * φ_x * φ_2x - φ_3x)
    (hη_t : η_t = 2 * Real.exp (-2 * φ))
    (hη_xt : η_xt = 2 * φ_x * φ_xt - φ_2xt)
    (hη_3xt : η_3xt = (-16 * φ_x ^ 3 + 24 * φ_x * φ_2x - 4 * φ_3x) * Real.exp (-2 * φ)) :
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt := by
  have hη_xt_eval := miura_eta_xt_of_sinhGordonEq hsg hφ_2xt hη_xt
  rw [kdvNegOneEq_iff, hη_x, miuraFieldJ_def, hη_2x, hη_t, hη_xt_eval, hη_3xt]
  ring

/-! ### 5. Explicit Mapping of $t_{-2}^{\mathrm{mKdV}} \mapsto \tau_{-1}^{\mathrm{KdV}}$ and
Erratum 3 (eqs. (50)–(52), lines 454–470) -/

/-- Under the $N = 2$ negative mKdV equation $\phi_{x,t_{-2}} = -2(e^{-2\phi} I_+ + e^{2\phi} I_-)$
and its spatial derivative $\phi_{2x,t_{-2}} = 4 \phi_x e^{-2\phi} I_+ - 4 \phi_x e^{2\phi} I_- - 4$
(where $\partial_x I_\pm = e^{\pm 2\phi}$), the time derivative of the Miura potential
$\eta_x = \phi_x^2 - \phi_{2x}$ satisfies
$\eta_{x,t_{-2}} = 2 \phi_x \phi_{x,t_{-2}} - \phi_{2x,t_{-2}} = 4 - 8 \phi_x e^{-2\phi} I_+$. -/
theorem miura_eta_xt_of_mkdvNegTwoEq {φ φ_x φ_xt φ_2xt Ipos Ineg η_xt : ℝ}
    (hm2 : MkdVNegTwoEq φ_xt φ Ipos Ineg)
    (hφ_2xt : φ_2xt = 4 * φ_x * Real.exp (-2 * φ) * Ipos - 4 * φ_x * Real.exp (2 * φ) * Ineg - 4)
    (hη_xt : η_xt = 2 * φ_x * φ_xt - φ_2xt) :
    η_xt = 4 - 8 * φ_x * Real.exp (-2 * φ) * Ipos := by
  rw [mkdVNegTwoEq_iff] at hm2
  rw [hη_xt, hm2, hφ_2xt]
  ring

/-- **Repaired Miura-gauge transform of $A_{t_{-2}}^{\mathrm{mKdV}}(\phi)$**
(eq. (51), Erratum 3): when $\phi$ satisfies `MkdVNegTwoEq φ_xt φ Ipos Ineg` and
$\eta_{x,t_{-2}} = 4 - 8 \phi_x e^{-2\phi} I_+$,
$$S_1 A_{t_{-2}}^{\mathrm{mKdV}} S_1^{-1} + S_1 \partial_{t_{-2}} S_1^{-1} =
  2 e^{-2\phi} I_+\left(E_\alpha^{(-1)} + E_{-\alpha}^{(0)}\right) +
  \frac{\eta_{x,t_{-2}}}{4} h^{(-1)} +
  2\left(\phi_x - \phi_x^2 e^{-2\phi} I_+\right) E_{-\alpha}^{(-1)}$$
(with prefactor $2$ rather than $8$ on $E_{-\alpha}^{(-1)}$). -/
theorem miuraGaugeTransform_mkdvNegTwoTemporalLax {φ φ_x φ_xt Ipos Ineg η_xt : ℝ}
    (hm2 : MkdVNegTwoEq φ_xt φ Ipos Ineg)
    (hη_xt : η_xt = 4 - 8 * φ_x * Real.exp (-2 * φ) * Ipos) :
    miuraGaugeTransform ℝ φ_x φ_xt (mkdvNegTwoTemporalLax φ Ipos Ineg) =
      (2 * Real.exp (-2 * φ) * Ipos) • (ePosGen ℝ (-1) + eNegGen ℝ 0) +
        (η_xt / 4) • hGen ℝ (-1) +
        (2 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos)) • eNegGen ℝ (-1) := by
  rw [mkdVNegTwoEq_iff] at hm2
  rw [miuraGaugeTransform_def, mkdvNegTwoTemporalLax_def, mkdvNegTwoD2_def, mkdvNegTwoD1_def,
    miuraConj_add, miuraConj_sub, miuraConj_hGen, miuraConj_smul, miuraConj_smul,
    miuraConj_ePosGen, miuraConj_eNegGen, hm2, hη_xt]
  have h_h : (4 - 8 * φ_x * Real.exp (-2 * φ) * Ipos) / 4 =
      1 - (2 * Real.exp (-2 * φ) * Ipos) * φ_x := by ring
  have h_eNeg : 2 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos) =
      2 * φ_x - (2 * Real.exp (-2 * φ) * Ipos) * φ_x ^ 2 := by ring
  have h_phi : -2 * (Real.exp (-2 * φ) * Ipos + Real.exp (2 * φ) * Ineg) =
      -(2 * Real.exp (-2 * φ) * Ipos) - 2 * Real.exp (2 * φ) * Ineg := by ring
  rw [h_h, h_eNeg, h_phi]
  simp only [smul_add, smul_sub, sub_smul, smul_smul, one_smul, neg_smul]
  abel

/-- **Erratum 3 counterexample (Section 4, eq. (51), line 460)**: the printed
expression in eq. with coefficient $8(\phi_x - \phi_x^2 e^{-2\phi} I_+)$ on
$E_{-\alpha}^{(-1)}$ differs from the true Miura-gauge transform of
$A_{t_{-2}}^{\mathrm{mKdV}}(\phi)$ whenever $\phi_x - \phi_x^2 e^{-2\phi} I_+ \neq 0$. -/
theorem miuraGaugeTransform_mkdvNegTwo_ne_printed {φ φ_x φ_xt Ipos Ineg η_xt : ℝ}
    (hm2 : MkdVNegTwoEq φ_xt φ Ipos Ineg)
    (hη_xt : η_xt = 4 - 8 * φ_x * Real.exp (-2 * φ) * Ipos)
    (hne : φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos ≠ 0) :
    miuraGaugeTransform ℝ φ_x φ_xt (mkdvNegTwoTemporalLax φ Ipos Ineg) ≠
      (2 * Real.exp (-2 * φ) * Ipos) • (ePosGen ℝ (-1) + eNegGen ℝ 0) +
        (η_xt / 4) • hGen ℝ (-1) +
        (8 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos)) • eNegGen ℝ (-1) := by
  rw [miuraGaugeTransform_mkdvNegTwoTemporalLax hm2 hη_xt]
  intro hEq
  have hsub :
      (2 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos) -
        8 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos)) • eNegGen ℝ (-1) = 0 := by
    rw [sub_smul]
    exact sub_eq_zero.mpr (add_left_cancel hEq)
  rw [smul_eNegGen_eq_zero_iff] at hsub
  apply hne
  linarith

/-- **Agreement of repaired eq. and eq. under
eq.** (lines 459–465): for $\eta_x = \phi_x^2 - \phi_{2x}$
(`miuraFieldJ ℝ φ_x φ_2x`) and $\eta_{\tau_{-1}} = 4 e^{-2\phi} I_+$ (eq. `\label{mt2}`), with
spatial derivatives
$\eta_{x,\tau_{-1}} = 4 - 8 \phi_x e^{-2\phi} I_+$ and
$\eta_{2x,\tau_{-1}} = (16 \phi_x^2 - 8 \phi_{2x}) e^{-2\phi} I_+ - 8 \phi_x$ (using
$\partial_x I_+ = e^{2\phi}$), the Miura-gauge transform of $A_{t_{-2}}^{\mathrm{mKdV}}(\phi)$
equals $A_{\tau_{-1}}^{\mathrm{KdV}}$ (`kdvNegOneTemporalLax`). -/
theorem miuraGaugeTransform_mkdvNegTwo_eq_kdvNegOneTemporalLax
    {φ φ_x φ_2x φ_xt Ipos Ineg η_x η_t η_xt η_2xt : ℝ}
    (hm2 : MkdVNegTwoEq φ_xt φ Ipos Ineg)
    (hη_x : η_x = miuraFieldJ ℝ φ_x φ_2x)
    (hη_t : η_t = 4 * Real.exp (-2 * φ) * Ipos)
    (hη_xt : η_xt = 4 - 8 * φ_x * Real.exp (-2 * φ) * Ipos)
    (hη_2xt : η_2xt = (16 * φ_x ^ 2 - 8 * φ_2x) * Real.exp (-2 * φ) * Ipos - 8 * φ_x) :
    miuraGaugeTransform ℝ φ_x φ_xt (mkdvNegTwoTemporalLax φ Ipos Ineg) =
      kdvNegOneTemporalLax η_x η_t η_xt η_2xt := by
  rw [miuraGaugeTransform_mkdvNegTwoTemporalLax hm2 hη_xt, kdvNegOneTemporalLax_def,
    kdvNegOneD1_def, kdvNegOneD2_def, kdvNegOneD3_def, hη_x, miuraFieldJ_def, hη_t, hη_2xt]
  have hc1 : 4 * Real.exp (-2 * φ) * Ipos / 2 = 2 * Real.exp (-2 * φ) * Ipos := by ring
  have hc3 :
      (2 * (φ_x ^ 2 - φ_2x) * (4 * Real.exp (-2 * φ) * Ipos) -
          ((16 * φ_x ^ 2 - 8 * φ_2x) * Real.exp (-2 * φ) * Ipos - 8 * φ_x)) / 4 =
        2 * (φ_x - φ_x ^ 2 * Real.exp (-2 * φ) * Ipos) := by
    ring
  rw [hc1, hc3]

/-- **Reduction of the $N = 2$ negative mKdV equation to the $N = 1$ negative KdV equation**
(Section 4, eqs. (50)–(52), `\label{tm22}`–`\label{mt2}`): if $\phi$ satisfies `MkdVNegTwoEq`
(with $\partial_x I_\pm = e^{\pm 2\phi}$, so
$\phi_{2x,t_{-2}} = 4 \phi_x e^{-2\phi} I_+ - 4 \phi_x e^{2\phi} I_- - 4$), then the
Miura-transformed potential $\eta_x = \phi_x^2 - \phi_{2x}$ (with spatial derivative
$\eta_{2x} = 2 \phi_x \phi_{2x} - \phi_{3x}$ and time derivative
$\eta_{x,t_{-2}} = 2 \phi_x \phi_{x,t_{-2}} - \phi_{2x,t_{-2}}$) and
$\eta_{\tau_{-1}} = 4 e^{-2\phi} I_+$ (with third spatial derivative
$\eta_{3x,\tau_{-1}} = (-32 \phi_x^3 + 48 \phi_x \phi_{2x} - 8 \phi_{3x}) e^{-2\phi} I_+ +
16 \phi_x^2 - 16 \phi_{2x}$) satisfy the $N = 1$ negative KdV equation `KdVNegOneEq`
(eq. (32)). -/
theorem kdvNegOneEq_of_mkdvNegTwoEq
    {φ φ_x φ_2x φ_3x φ_xt φ_2xt Ipos Ineg η_x η_2x η_t η_xt η_3xt : ℝ}
    (hm2 : MkdVNegTwoEq φ_xt φ Ipos Ineg)
    (hφ_2xt : φ_2xt = 4 * φ_x * Real.exp (-2 * φ) * Ipos - 4 * φ_x * Real.exp (2 * φ) * Ineg - 4)
    (hη_x : η_x = miuraFieldJ ℝ φ_x φ_2x)
    (hη_2x : η_2x = 2 * φ_x * φ_2x - φ_3x)
    (hη_t : η_t = 4 * Real.exp (-2 * φ) * Ipos)
    (hη_xt : η_xt = 2 * φ_x * φ_xt - φ_2xt)
    (hη_3xt : η_3xt =
      (-32 * φ_x ^ 3 + 48 * φ_x * φ_2x - 8 * φ_3x) * Real.exp (-2 * φ) * Ipos +
        16 * φ_x ^ 2 - 16 * φ_2x) :
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt := by
  have hη_xt_eval := miura_eta_xt_of_mkdvNegTwoEq hm2 hφ_2xt hη_xt
  rw [kdvNegOneEq_iff, hη_x, miuraFieldJ_def, hη_2x, hη_t, hη_xt_eval, hη_3xt]
  ring

/-! ### 6. Explicit Verification on the $n = 1$ Odd and Even 1-Soliton Solutions (line 469) -/

/-- **Verification that the $n = 1$ odd mKdV 1-soliton maps via Miura to a zero-vacuum solution
of `KdVNegOneEq`** (Section 4, line 469, eqs. (22), (40), (49)): for $k \neq 0$ and $|E(x, t)| <
1$, the $n = 1$ odd 1-soliton
$\phi = \mathrm{mkdvOddSolitonPhi}\ 1\ k\ \beta\ x\ t$ satisfies `SinhGordonEq`, its induced Miura
potential $\eta_x = \phi_x^2 - \phi_{2x}$ and temporal field $\eta_{\tau_{-1}} = 2 e^{-2\phi}$
satisfy `KdVNegOneEq`, and the odd-flow vacuum $v_0 = 0$ maps under `miuraFieldJ` to the zero KdV
vacuum $\eta_0 = 0$. -/
theorem kdvNegOneEq_miura_mkdvOddSoliton_one {k β x t φ_2x φ_3x : ℝ}
    (hk : k ≠ 0) (hE : |mkdvOddSolitonExp 1 k β x t| < 1) :
    let φ := mkdvOddSolitonPhi 1 k β x t
    let φ_x := mkdvOddSolitonV 1 k β x t
    let φ_xt := deriv (fun s ↦ mkdvOddSolitonV 1 k β x s) t
    let φ_2xt := 2 * φ_x * (Real.exp (2 * φ) + Real.exp (-2 * φ))
    let η_x := miuraFieldJ ℝ φ_x φ_2x
    let η_2x := 2 * φ_x * φ_2x - φ_3x
    let η_t := 2 * Real.exp (-2 * φ)
    let η_xt := 2 * φ_x * φ_xt - φ_2xt
    let η_3xt := (-16 * φ_x ^ 3 + 24 * φ_x * φ_2x - 4 * φ_3x) * Real.exp (-2 * φ)
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt ∧
      miuraFieldJ ℝ (0 : ℝ) 0 = 0 := by
  refine ⟨kdvNegOneEq_of_sinhGordonEq
    (sinhGordonEq_mkdvOddSoliton_one hk hE) rfl rfl rfl rfl rfl rfl, ?_⟩
  rw [miuraFieldJ_def]
  ring

/-- **Verification that the $n = 1$ even mKdV 1-soliton maps via Miura to a non-zero-vacuum
solution of `KdVNegOneEq`** (Section 4, line 469, eqs. (23), (40), (52)): for $v_0 \neq 0$ and
$k^2 - v_0^2 \neq 0$, the $n = 1$ even
1-soliton $\phi = \mathrm{mkdvEvenSolitonPhi}\ 1\ v_0\ k\ \beta\ x\ t$ satisfies `MkdVNegTwoEq`,
its induced Miura potential $\eta_x = \phi_x^2 - \phi_{2x}$ and temporal field
$\eta_{\tau_{-1}} = 4 e^{-2\phi} I_+$ satisfy `KdVNegOneEq`, and the even-flow vacuum $v_0 \neq 0$
maps under `miuraFieldJ` to the non-zero KdV vacuum $\eta_0 = v_0^2 \neq 0$. -/
theorem kdvNegOneEq_miura_mkdvEvenSoliton_one {v₀ k β x t φ_2x φ_3x : ℝ}
    (hv₀ : v₀ ≠ 0) (hk_ne : k ^ 2 - v₀ ^ 2 ≠ 0)
    (hminus : 0 < 1 + (v₀ - k) * mkdvEvenSolitonExp 1 v₀ k β x t)
    (hplus : 0 < 1 + (v₀ + k) * mkdvEvenSolitonExp 1 v₀ k β x t) :
    let φ := mkdvEvenSolitonPhi 1 v₀ k β x t
    let φ_x := mkdvEvenSolitonV 1 v₀ k β x t
    let φ_xt := deriv (fun s ↦ mkdvEvenSolitonV 1 v₀ k β x s) t
    let Ipos := mkdvEvenSolitonIpos v₀ k β x t
    let Ineg := mkdvEvenSolitonIneg v₀ k β x t
    let φ_2xt := 4 * φ_x * Real.exp (-2 * φ) * Ipos - 4 * φ_x * Real.exp (2 * φ) * Ineg - 4
    let η_x := miuraFieldJ ℝ φ_x φ_2x
    let η_2x := 2 * φ_x * φ_2x - φ_3x
    let η_t := 4 * Real.exp (-2 * φ) * Ipos
    let η_xt := 2 * φ_x * φ_xt - φ_2xt
    let η_3xt :=
      (-32 * φ_x ^ 3 + 48 * φ_x * φ_2x - 8 * φ_3x) * Real.exp (-2 * φ) * Ipos +
        16 * φ_x ^ 2 - 16 * φ_2x
    KdVNegOneEq η_x η_2x η_t η_xt η_3xt ∧
      miuraFieldJ ℝ v₀ 0 = v₀ ^ 2 ∧
      v₀ ^ 2 ≠ 0 := by
  refine ⟨kdvNegOneEq_of_mkdvNegTwoEq
    (mkdvNegTwoEq_mkdvEvenSoliton_one hv₀ hk_ne hminus hplus) rfl rfl rfl rfl rfl rfl, ?_,
    pow_ne_zero 2 hv₀⟩
  rw [miuraFieldJ_def, sub_zero]

end Papers.arxiv_2312_14349

end
