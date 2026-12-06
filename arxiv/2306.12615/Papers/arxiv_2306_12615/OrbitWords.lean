module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yao Ming Chan, "Wedge product matrices and
   orbits of principal congruence subgroups", arXiv:2306.12615,
   https://arxiv.org/abs/2306.12615, DOI: https://doi.org/10.1016/j.laa.2024.05.008. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12615.Invariants
public import Papers.arxiv_2306_12615.SteinbergReduction

/-!
# Bruhat Words, Modulo-$3\mathfrak{o}$ Inverse Lifting, and Invariant Reconstruction

This module formalizes the Bruhat word calculus and modulo-$3\mathfrak{o}$ unipotent inverse lifting
underlying Subsection 3.2 of Yao Ming Chan, *Wedge product matrices and orbits of principal
congruence subgroups* (`arXiv:2306.12615`, `main.tex`): the
unit-orbit transversal `IsUnitOrbitRep`, entrywise modulo-$3\mathfrak{o}$ matrix reduction
`modThreeMatrix`, the word $W = d\,\varphi_1(y_3)\,\varphi_2(y_2)\,\varphi_1(y_1)$, the unipotent
lift $V = ((W^{-1})_3) \in U(3)$ with $V W \in \Gamma(3)$ and $\mathrm{Inv}(V W) = \mathrm{Inv}(W)$,
and the congruence and invariant identities for $W$.

## Main declarations

* `Papers.arxiv_2306_12615.EisensteinInt.IsUnitOrbitRep`: canonical unit-orbit transversal
  $\mathfrak{o} / \mathfrak{o}^\times$ including $0$.
* `Papers.arxiv_2306_12615.Matrix.modThreeMatrix`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkSL2`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkDiagUnits`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkOrbitWord`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.coe_mkOrbitWord_eq`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.orbitInvariants_mkOrbitWord`:
  entrywise mod-$3\mathfrak{o}$ reduction and explicit $3 \times 3$ entries and invariants of
  $W = d\,\varphi_1(y_3)\,\varphi_2(y_2)\,\varphi_1(y_1)$.
* `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.IsCongrUpperUnipotentModThree`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.modThreeInvSL3`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.modThreeInvSL3_spec`,
  `Papers.arxiv_2306_12615.Matrix.SpecialLinearGroup.mkOrbitWord_congr_and_invariants`:
  lifting $V = ((W^{-1})_3) \in U(3)$ and congruence/invariant verification for $W$.

## Source correspondence

* Subsection 3.2 (Theorem 3.3 setup, Eq. (3.8), and Eqs. (3.16)–(3.20), lines 1495–1731):
  `EisensteinInt.IsUnitOrbitRep`, `Matrix.modThreeMatrix`, `mkSL2`, `mkDiagUnits`, `mkOrbitWord`,
  `coe_mkOrbitWord_eq`, `orbitInvariants_mkOrbitWord`, `IsCongrUpperUnipotentModThree`,
  `modThreeInvSL3`, `modThreeInvSL3_spec`, `B₂_C₂_eq_of_relations`,
  `associated_gcdTwo_and_eq_of_relations`, `mkOrbitWord_congr_and_invariants`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_12615

namespace EisensteinInt
open _root_.EisensteinInt

/-- Canonical unit-orbit transversal $\mathfrak{o} / \mathfrak{o}^\times$, consisting of $0$
together with all sector representatives `IsSectorRep z`. -/
@[nolint defsWithUnderscore] def IsUnitOrbitRep (z : EisensteinInt) : Prop := z = 0 ∨ IsSectorRep z
/-- Definitional equation for `EisensteinInt.IsUnitOrbitRep`. -/
theorem isUnitOrbitRep_def (z : EisensteinInt) : IsUnitOrbitRep z = (z = 0 ∨ IsSectorRep z) :=
  by rfl
/-- Characterization of `EisensteinInt.IsUnitOrbitRep`. -/
@[grind =] theorem isUnitOrbitRep_iff (z : EisensteinInt) :
    IsUnitOrbitRep z ↔ z = 0 ∨ IsSectorRep z := by rfl
/-- $0$ lies in the unit-orbit transversal `EisensteinInt.IsUnitOrbitRep`. -/
theorem isUnitOrbitRep_zero : IsUnitOrbitRep 0 := by rw [isUnitOrbitRep_iff]; exact Or.inl rfl
/-- Every element in `EisensteinInt.IsSectorRep` lies in `EisensteinInt.IsUnitOrbitRep`. -/
theorem IsSectorRep.isUnitOrbitRep {z : EisensteinInt} (hz : IsSectorRep z) : IsUnitOrbitRep z := by
  rw [isUnitOrbitRep_iff]; exact Or.inr hz
/-- Any nonzero element in `EisensteinInt.IsUnitOrbitRep` lies in `EisensteinInt.IsSectorRep`. -/
theorem IsUnitOrbitRep.isSectorRep_of_ne_zero {z : EisensteinInt}
    (hz : IsUnitOrbitRep z) (hne : z ≠ 0) : IsSectorRep z :=
  ((isUnitOrbitRep_iff z).mp hz).resolve_left hne
end EisensteinInt

namespace Matrix
open _root_.Matrix
/-- Entrywise canonical modulo-$3\mathfrak{o}$ reduction of a $3 \times 3$ matrix over
$\mathbb{Z}[\omega]$. -/
@[expose, nolint defsWithUnderscore] def modThreeMatrix (M : Matrix (Fin 3) (Fin 3) EisensteinInt) :
    Matrix (Fin 3) (Fin 3) EisensteinInt :=
  Matrix.of fun i j ↦ EisensteinInt.modThree (M i j)
/-- Definitional equation for `Matrix.modThreeMatrix`. -/
theorem modThreeMatrix_def (M : Matrix (Fin 3) (Fin 3) EisensteinInt) :
    modThreeMatrix M = Matrix.of fun i j ↦ EisensteinInt.modThree (M i j) := rfl
/-- Entry evaluation of `Matrix.modThreeMatrix`. -/
@[simp, grind =] theorem modThreeMatrix_apply (M : Matrix (Fin 3) (Fin 3) EisensteinInt)
    (i j : Fin 3) : modThreeMatrix M i j = EisensteinInt.modThree (M i j) := rfl
/-- Every entry of `M` is congruent modulo $3\mathfrak{o}$ to `modThreeMatrix M`. -/
theorem three_dvd_sub_modThreeMatrix (M : Matrix (Fin 3) (Fin 3) EisensteinInt) (i j : Fin 3) :
    (3 : EisensteinInt) ∣ M i j - modThreeMatrix M i j :=
  EisensteinInt.three_dvd_sub_modThree (M i j)
end Matrix
namespace Matrix.SpecialLinearGroup
open _root_.Matrix _root_.Matrix.SpecialLinearGroup
section MasterWord
variable {R : Type*} [CommRing R]
/-- Explicit constructor for $\begin{pmatrix} p & q \\ r & s \end{pmatrix} \in \mathrm{SL}_2(R)$. -/
@[expose,
  nolint defsWithUnderscore]
def mkSL2 (p q r s : R) (h : p * s - q * r = 1) : SpecialLinearGroup (Fin 2) R :=
  ⟨Matrix.of ![![p, q], ![r, s]], by simp [det_fin_two, h]⟩
/-- Definitional equation for `Matrix.SpecialLinearGroup.mkSL2`. -/
theorem mkSL2_def (p q r s : R) (h : p * s - q * r = 1) :
    (mkSL2 p q r s h : Matrix (Fin 2) (Fin 2) R) = Matrix.of ![![p, q], ![r, s]] := rfl
@[simp, grind =] theorem mkSL2_zero_zero (p q r s : R) (h : p * s - q * r = 1) :
    (mkSL2 p q r s h : Matrix (Fin 2) (Fin 2) R) 0 0 = p := rfl
@[simp, grind =] theorem mkSL2_zero_one (p q r s : R) (h : p * s - q * r = 1) :
    (mkSL2 p q r s h : Matrix (Fin 2) (Fin 2) R) 0 1 = q := rfl
@[simp, grind =] theorem mkSL2_one_zero (p q r s : R) (h : p * s - q * r = 1) :
    (mkSL2 p q r s h : Matrix (Fin 2) (Fin 2) R) 1 0 = r := rfl
@[simp, grind =] theorem mkSL2_one_one (p q r s : R) (h : p * s - q * r = 1) :
    (mkSL2 p q r s h : Matrix (Fin 2) (Fin 2) R) 1 1 = s := rfl
/-- The $3 \times 3$ Bruhat word
$W = d \cdot \varphi_1(y_3) \cdot \varphi_2(y_2) \cdot \varphi_1(y_1) \in \mathrm{SL}_3(R)$. -/
@[expose, nolint defsWithUnderscore] def mkOrbitWord (d : SpecialLinearGroup (Fin 3) R)
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) : SpecialLinearGroup (Fin 3) R :=
  d * phiOne y₃ * phiTwo y₂ * phiOne y₁
/-- Definitional equation for `Matrix.SpecialLinearGroup.mkOrbitWord`. -/
theorem mkOrbitWord_def (d : SpecialLinearGroup (Fin 3) R)
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) :
    mkOrbitWord d y₁ y₂ y₃ = d * phiOne y₃ * phiTwo y₂ * phiOne y₁ := rfl
/-- Explicit $3 \times 3$ entry formula for `mkOrbitWord d y₁ y₂ y₃` whenever
$d = \mathrm{diag}(\gamma, \beta, \alpha)$. -/
theorem coe_mkOrbitWord_eq {d : SpecialLinearGroup (Fin 3) R} {γ β α : R}
    (hd : (d : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal ![γ, β, α])
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) :
    (mkOrbitWord d y₁ y₂ y₃ : Matrix (Fin 3) (Fin 3) R) =
      let M₁ := (y₁ : Matrix (Fin 2) (Fin 2) R); let M₂ := (y₂ : Matrix (Fin 2) (Fin 2) R)
      let M₃ := (y₃ : Matrix (Fin 2) (Fin 2) R)
      Matrix.of
        ![![γ * (M₁ 0 0 * M₃ 0 0 + M₂ 0 0 * M₃ 0 1 * M₁ 1 0),
            γ * (M₂ 0 0 * M₃ 0 1 * M₁ 1 1 + M₃ 0 0 * M₁ 0 1), γ * M₂ 0 1 * M₃ 0 1],
          ![β * (M₁ 0 0 * M₃ 1 0 + M₂ 0 0 * M₁ 1 0 * M₃ 1 1),
            β * (M₂ 0 0 * M₁ 1 1 * M₃ 1 1 + M₁ 0 1 * M₃ 1 0), β * M₂ 0 1 * M₃ 1 1],
          ![α * M₁ 1 0 * M₂ 1 0, α * M₂ 1 0 * M₁ 1 1, α * M₂ 1 1]] := by
  rw [mkOrbitWord_def, coe_mul, coe_mul, coe_mul, hd, coe_phiOne, coe_phiTwo, coe_phiOne]
  ext i j; (fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three]) <;> ring
/-- Closed-form $\Lambda^1$ and $\Lambda^2$ invariants of `mkOrbitWord d y₁ y₂ y₃`. -/
theorem orbitInvariants_mkOrbitWord {d : SpecialLinearGroup (Fin 3) R} {γ β α : R}
    (hd : (d : Matrix (Fin 3) (Fin 3) R) = Matrix.diagonal ![γ, β, α])
    (y₁ y₂ y₃ : SpecialLinearGroup (Fin 2) R) :
    orbitInvariants (mkOrbitWord d y₁ y₂ y₃) =
      let M₁ := (y₁ : Matrix (Fin 2) (Fin 2) R); let M₂ := (y₂ : Matrix (Fin 2) (Fin 2) R)
      let M₃ := (y₃ : Matrix (Fin 2) (Fin 2) R)
      (α * M₁ 1 0 * M₂ 1 0, α * M₂ 1 0 * M₁ 1 1, α * M₂ 1 1, α * β * M₂ 1 0 * M₃ 1 0,
        α * β * (M₁ 0 0 * M₃ 1 0 * M₂ 1 1 + M₁ 1 0 * M₃ 1 1),
        α * β * (M₁ 0 1 * M₃ 1 0 * M₂ 1 1 + M₁ 1 1 * M₃ 1 1)) := by
  have hy₁ : (y₁ : Matrix (Fin 2) (Fin 2) R) 0 0 * (y₁ : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (y₁ : Matrix (Fin 2) (Fin 2) R) 0 1 * (y₁ : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    have h := y₁.det_coe; rwa [det_fin_two] at h
  have hy₂ : (y₂ : Matrix (Fin 2) (Fin 2) R) 0 0 * (y₂ : Matrix (Fin 2) (Fin 2) R) 1 1 -
      (y₂ : Matrix (Fin 2) (Fin 2) R) 0 1 * (y₂ : Matrix (Fin 2) (Fin 2) R) 1 0 = 1 := by
    have h := y₂.det_coe; rwa [det_fin_two] at h
  rw [orbitInvariants_def, Matrix.wedgeInvariants_def, coe_mkOrbitWord_eq hd]; dsimp only
  rw [Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.vecHead, Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one]
  let M₁ := (y₁ : Matrix (Fin 2) (Fin 2) R); let M₂ := (y₂ : Matrix (Fin 2) (Fin 2) R)
  let M₃ := (y₃ : Matrix (Fin 2) (Fin 2) R)
  refine Prod.ext rfl (Prod.ext rfl (Prod.ext rfl (Prod.ext ?_ (Prod.ext ?_ ?_))))
  · linear_combination α * β * M₂ 1 0 * M₃ 1 0 * hy₁
  · linear_combination α * β * M₁ 1 0 * M₃ 1 1 * hy₂
  · linear_combination α * β * M₁ 1 1 * M₃ 1 1 * hy₂
end MasterWord
/-- Membership of `mkSL2 p q r s h` in $Y(\mathfrak{o}) \setminus \{I_2\}$. -/
theorem mem_steinbergY_mkSL2 {p q r s : EisensteinInt} (h : p * s - q * r = 1)
    (hr : EisensteinInt.IsSectorRep r) (hp : EisensteinInt.IsCanonicalResidue r p) :
    mkSL2 p q r s h ∈ steinbergY ∧ mkSL2 p q r s h ≠ 1 :=
  mem_steinbergY_and_ne_one_iff.mpr ⟨hr, hp⟩
/-- Diagonal torus matrix $\mathrm{diag}(\gamma, \beta, \alpha) \in D(3)$ from units
$\alpha \beta \gamma = 1$. -/
@[expose, nolint defsWithUnderscore] def mkDiagUnits (α β γ : EisensteinIntˣ) (h : α * β * γ = 1) :
    SpecialLinearGroup (Fin 3) EisensteinInt :=
  mkDiagonalThree (γ : EisensteinInt) (β : EisensteinInt) (α : EisensteinInt) <| by
    have hval : ((α * β * γ : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [h, Units.val_one]
    push_cast at hval; linear_combination hval
/-- Definitional equation for `Matrix.SpecialLinearGroup.mkDiagUnits`. -/
theorem mkDiagUnits_def (α β γ : EisensteinIntˣ) (h : α * β * γ = 1) :
    (mkDiagUnits α β γ h : Matrix (Fin 3) (Fin 3) EisensteinInt) =
      Matrix.diagonal ![(γ : EisensteinInt), (β : EisensteinInt), (α : EisensteinInt)] := rfl
/-- `mkDiagUnits α β γ h` belongs to `diagonalThree`. -/
theorem mkDiagUnits_mem_diagonalThree (α β γ : EisensteinIntˣ) (h : α * β * γ = 1) :
    mkDiagUnits α β γ h ∈ diagonalThree := mkDiagonalThree_mem_diagonalThree _ _ _ _
/-- Predicate that $W \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ is congruent modulo $3\mathfrak{o}$ to
an upper-triangular unipotent matrix. -/
@[nolint defsWithUnderscore]
def IsCongrUpperUnipotentModThree (W : SpecialLinearGroup (Fin 3) EisensteinInt) : Prop :=
  let M : Matrix (Fin 3) (Fin 3) EisensteinInt := W
  (3 : EisensteinInt) ∣ M 1 0 ∧ (3 : EisensteinInt) ∣ M 2 0 ∧ (3 : EisensteinInt) ∣ M 2 1 ∧
    (3 : EisensteinInt) ∣ M 0 0 - 1 ∧ (3 : EisensteinInt) ∣ M 1 1 - 1 ∧
    (3 : EisensteinInt) ∣ M 2 2 - 1
/-- Definitional equation for `IsCongrUpperUnipotentModThree`. -/
theorem isCongrUpperUnipotentModThree_def (W : SpecialLinearGroup (Fin 3) EisensteinInt) :
    IsCongrUpperUnipotentModThree W = (let M : Matrix (Fin 3) (Fin 3) EisensteinInt := W
      (3 : EisensteinInt) ∣ M 1 0 ∧ (3 : EisensteinInt) ∣ M 2 0 ∧ (3 : EisensteinInt) ∣ M 2 1 ∧
        (3 : EisensteinInt) ∣ M 0 0 - 1 ∧ (3 : EisensteinInt) ∣ M 1 1 - 1 ∧
        (3 : EisensteinInt) ∣ M 2 2 - 1) := by rfl
/-- Characterization of `IsCongrUpperUnipotentModThree`. -/
@[grind =] theorem isCongrUpperUnipotentModThree_iff
    (W : SpecialLinearGroup (Fin 3) EisensteinInt) :
    IsCongrUpperUnipotentModThree W ↔ let M : Matrix (Fin 3) (Fin 3) EisensteinInt := W
      (3 : EisensteinInt) ∣ M 1 0 ∧ (3 : EisensteinInt) ∣ M 2 0 ∧ (3 : EisensteinInt) ∣ M 2 1 ∧
        (3 : EisensteinInt) ∣ M 0 0 - 1 ∧ (3 : EisensteinInt) ∣ M 1 1 - 1 ∧
        (3 : EisensteinInt) ∣ M 2 2 - 1 := by rfl
private lemma three_dvd_minor_sub_one {a b c d : EisensteinInt}
    (ha : (3 : EisensteinInt) ∣ a - 1) (hb : (3 : EisensteinInt) ∣ b - 1)
    (hc : (3 : EisensteinInt) ∣ c) : (3 : EisensteinInt) ∣ a * b - d * c - 1 := by
  rw [show a * b - d * c - 1 = (a - 1) * b + (b - 1) - d * c by ring]
  exact dvd_sub (dvd_add (dvd_mul_of_dvd_left ha _) hb) (dvd_mul_of_dvd_right hc _)
private lemma inv_congr_unipotent_of_congr_unipotent
    {W : SpecialLinearGroup (Fin 3) EisensteinInt} (hW : IsCongrUpperUnipotentModThree W) :
    IsCongrUpperUnipotentModThree W⁻¹ := by
  rw [isCongrUpperUnipotentModThree_iff] at hW ⊢
  rcases hW with ⟨h10, h20, h21, h00, h11, h22⟩
  rw [SpecialLinearGroup.coe_inv, ← Matrix.upsilonOne_wedgeTwo_eq_adjugate]
  simp only [Matrix.upsilonOne_one_zero, Matrix.upsilonOne_two_zero, Matrix.upsilonOne_two_one,
    Matrix.upsilonOne_zero_zero, Matrix.upsilonOne_one_one, Matrix.upsilonOne_two_two,
    Matrix.wedgeTwo_two_one, Matrix.wedgeTwo_two_zero, Matrix.wedgeTwo_one_zero,
    Matrix.wedgeTwo_two_two, Matrix.wedgeTwo_one_one, Matrix.wedgeTwo_zero_zero, dvd_neg]
  exact ⟨dvd_sub (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_right h20 _),
    dvd_sub (dvd_mul_of_dvd_left h10 _) (dvd_mul_of_dvd_right h20 _),
    dvd_sub (dvd_mul_of_dvd_right h21 _) (dvd_mul_of_dvd_right h20 _),
    three_dvd_minor_sub_one h11 h22 h21, three_dvd_minor_sub_one h00 h22 h20,
    three_dvd_minor_sub_one h00 h11 h10⟩
private lemma modThreeMatrix_eq_mkUpperUnipotent_of_congr
    {Z : SpecialLinearGroup (Fin 3) EisensteinInt} (hZ : IsCongrUpperUnipotentModThree Z) :
    let ZM : Matrix (Fin 3) (Fin 3) EisensteinInt := Z
    Matrix.modThreeMatrix ZM =
      (mkUpperUnipotent (EisensteinInt.modThree (ZM 0 1)) (EisensteinInt.modThree (ZM 0 2))
        (EisensteinInt.modThree (ZM 1 2)) : Matrix (Fin 3) (Fin 3) EisensteinInt) := by
  rw [isCongrUpperUnipotentModThree_iff] at hZ
  rcases hZ with ⟨hz10, hz20, hz21, hz00, hz11, hz22⟩
  dsimp only; refine Matrix.ext fun i j ↦ ?_; rw [Matrix.modThreeMatrix_apply]
  fin_cases i <;> fin_cases j <;> simp [EisensteinInt.modThree_eq_zero_iff.mpr,
    EisensteinInt.modThree_eq_one_iff.mpr, hz00, hz10, hz11, hz20, hz21, hz22]
/-- Mod-$3\mathfrak{o}$ inverse reduction $V = ((W^{-1})_3)$ in $\mathrm{SL}_3(\mathfrak{o})$. -/
@[expose,
  nolint defsWithUnderscore] def modThreeInvSL3 (W : SpecialLinearGroup (Fin 3) EisensteinInt)
    (hW : IsCongrUpperUnipotentModThree W) : SpecialLinearGroup (Fin 3) EisensteinInt :=
  ⟨Matrix.modThreeMatrix
      ((W⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) : Matrix (Fin 3) (Fin 3) EisensteinInt), by
    rw [modThreeMatrix_eq_mkUpperUnipotent_of_congr (inv_congr_unipotent_of_congr_unipotent hW)]
    exact (mkUpperUnipotent _ _ _).det_coe⟩
/-- Underlying $3 \times 3$ matrix of `modThreeInvSL3 W hW`. -/
@[simp] theorem coe_modThreeInvSL3 (W : SpecialLinearGroup (Fin 3) EisensteinInt)
    (hW : IsCongrUpperUnipotentModThree W) :
    (modThreeInvSL3 W hW : Matrix (Fin 3) (Fin 3) EisensteinInt) = Matrix.modThreeMatrix
      ((W⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt) : Matrix (Fin 3) (Fin 3) EisensteinInt) :=
  rfl
/-- **Master modulo-$3\mathfrak{o}$ unipotent inverse reduction.** For any
$W \in \mathrm{SL}_3(\mathbb{Z}[\omega])$ satisfying `IsCongrUpperUnipotentModThree W`,
$V = \mathrm{modThreeInvSL3}\,W\,hW$ satisfies $V \in U(3)$, $V W \in \Gamma(3)$, and
$\mathrm{Inv}(V W) = \mathrm{Inv}(W)$. -/
theorem modThreeInvSL3_spec (W : SpecialLinearGroup (Fin 3) EisensteinInt)
    (hW : IsCongrUpperUnipotentModThree W) :
    modThreeInvSL3 W hW ∈ unipotentModThree ∧ modThreeInvSL3 W hW * W ∈ gammaThree ∧
      orbitInvariants (modThreeInvSL3 W hW * W) = orbitInvariants W := by
  let Z : Matrix (Fin 3) (Fin 3) EisensteinInt := (W⁻¹ : SpecialLinearGroup (Fin 3) EisensteinInt)
  have hV_eq : modThreeInvSL3 W hW =
      mkUpperUnipotent (EisensteinInt.modThree (Z 0 1)) (EisensteinInt.modThree (Z 0 2))
        (EisensteinInt.modThree (Z 1 2)) :=
    Subtype.ext (modThreeMatrix_eq_mkUpperUnipotent_of_congr
      (inv_congr_unipotent_of_congr_unipotent hW))
  have hV_mem : modThreeInvSL3 W hW ∈ unipotentModThree := by
    rw [hV_eq, mkUpperUnipotent_mem_unipotentModThree_iff]
    exact ⟨EisensteinInt.isModThreeRep_modThree _, EisensteinInt.isModThreeRep_modThree _,
      EisensteinInt.isModThreeRep_modThree _⟩
  refine ⟨hV_mem, ?_, orbitInvariants_mul_of_mem_unipotentModThree hV_mem W⟩
  rw [mem_gammaThree_iff]; intro i j
  have hZW : Z * (W : Matrix (Fin 3) (Fin 3) EisensteinInt) = 1 := by
    change ((W⁻¹ * W : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) = 1
    rw [inv_mul_cancel, coe_one]
  have hij : ((modThreeInvSL3 W hW * W : SpecialLinearGroup (Fin 3) EisensteinInt) :
      Matrix (Fin 3) (Fin 3) EisensteinInt) i j -
        (1 : Matrix (Fin 3) (Fin 3) EisensteinInt) i j =
      ∑ k : Fin 3, (Matrix.modThreeMatrix Z i k - Z i k) *
        (W : Matrix (Fin 3) (Fin 3) EisensteinInt) k j := by
    rw [coe_mul, coe_modThreeInvSL3, ← hZW, Matrix.mul_apply, Matrix.mul_apply,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hij]; refine Finset.dvd_sum fun k _ ↦ dvd_mul_of_dvd_left ?_ _
  simpa only [neg_sub] using dvd_neg.mpr (Matrix.three_dvd_sub_modThreeMatrix Z i k)
private lemma units_eq_inv_mul_of_mul_eq_one {α β γ : EisensteinIntˣ} (h : α * β * γ = 1) :
    γ = (α * β)⁻¹ := by
  calc γ = (α * β)⁻¹ * (α * β * γ) := by rw [← mul_assoc, inv_mul_cancel, one_mul]
    _ = (α * β)⁻¹ := by rw [h, mul_one]
/-- Algebraic reconstruction of $B_2$ and $C_2$ from the invariant relation `(I4)` and the
Steinberg row parameters. -/
theorem B₂_C₂_eq_of_relations
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ s₂ r₃ s₃ : EisensteinInt} {α β : EisensteinIntˣ}
    (hI4 : A₁ * C₂ - B₁ * B₂ + C₁ * A₂ = 0) (hg_ne : g ≠ 0)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hC₁ : C₁ = (α : EisensteinInt) * s₂) (hA₂ : A₂ = g * (β : EisensteinInt) * r₃)
    (hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂) :
    (α : EisensteinInt) * (β : EisensteinInt) * (p₁ * r₃ * s₂ + r₁ * s₃) = B₂ ∧
      (α : EisensteinInt) * (β : EisensteinInt) * (q₁ * r₃ * s₂ + s₁ * s₃) = C₂ := by
  refine ⟨mul_left_cancel₀ hg_ne ?_, mul_left_cancel₀ hg_ne ?_⟩
  · calc g * ((α : EisensteinInt) * (β : EisensteinInt) * (p₁ * r₃ * s₂ + r₁ * s₃)) =
          p₁ * ((α : EisensteinInt) * s₂) * (g * (β : EisensteinInt) * r₃) +
            (g * r₁) * ((α : EisensteinInt) * (β : EisensteinInt) * s₃) := by ring
      _ = p₁ * C₁ * A₂ + A₁ * (p₁ * C₂ - q₁ * B₂) := by rw [← hC₁, ← hA₂, ← hA₁, hs₃_rel]
      _ = g * B₂ := by linear_combination p₁ * hI4 - p₁ * B₂ * hB₁ - q₁ * B₂ * hA₁ + g * B₂ * hpq₁
  · calc g * ((α : EisensteinInt) * (β : EisensteinInt) * (q₁ * r₃ * s₂ + s₁ * s₃)) =
          q₁ * ((α : EisensteinInt) * s₂) * (g * (β : EisensteinInt) * r₃) +
            (g * s₁) * ((α : EisensteinInt) * (β : EisensteinInt) * s₃) := by ring
      _ = q₁ * C₁ * A₂ + B₁ * (p₁ * C₂ - q₁ * B₂) := by rw [← hC₁, ← hA₂, hB₁, hs₃_rel]
      _ = g * C₂ := by linear_combination q₁ * hI4 - p₁ * C₂ * hB₁ - q₁ * C₂ * hA₁ + g * C₂ * hpq₁
/-- Any $g, r_2 \in \mathbb{Z}[\omega]$ with `IsSectorRep r₂`, $A_1 = g r_1$, $g s_1 = B_1$,
$p_1 s_1 - q_1 r_1 = 1$, and $g = \alpha r_2$ satisfy `Associated g (gcdTwo A₁ B₁)` and
`r₂ = gcdTwo A₁ B₁`. -/
theorem associated_gcdTwo_and_eq_of_relations
    {A₁ B₁ g p₁ q₁ r₁ s₁ r₂ : EisensteinInt} {α : EisensteinIntˣ}
    (hr₂ : EisensteinInt.IsSectorRep r₂) (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁)
    (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1) (hg : g = (α : EisensteinInt) * r₂) :
    Associated g (EisensteinInt.gcdTwo A₁ B₁) ∧ r₂ = EisensteinInt.gcdTwo A₁ B₁ := by
  have hg_eq : g = p₁ * B₁ - q₁ * A₁ := by rw [← hB₁, hA₁]; linear_combination -g * hpq₁
  have hspan_g : Ideal.span {g} = Ideal.span {A₁, B₁} := by
    apply le_antisymm
    · rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_span_pair]
      exact ⟨-q₁, p₁, by linear_combination -hg_eq⟩
    · rw [Ideal.span_le]; rintro t ht; rw [SetLike.mem_coe, Ideal.mem_span_singleton]
      rcases ht with rfl | rfl; exacts [⟨r₁, hA₁⟩, ⟨s₁, hB₁.symm⟩]
  have hassoc : Associated g (EisensteinInt.gcdTwo A₁ B₁) := by
    rw [← Ideal.span_singleton_eq_span_singleton, hspan_g, EisensteinInt.span_singleton_gcdTwo]
  have hgcd_ne : EisensteinInt.gcdTwo A₁ B₁ ≠ 0 := by
    intro h0; exact hr₂.ne_zero (by simpa [show g = 0 by simpa [h0] using hassoc] using hg.symm)
  have hAB_ne : A₁ ≠ 0 ∨ B₁ ≠ 0 := by
    by_contra! h0; rw [h0.1, h0.2, EisensteinInt.gcdTwo_zero_zero] at hgcd_ne; exact hgcd_ne rfl
  exact ⟨hassoc, EisensteinInt.eq_of_isSectorRep_of_associated hr₂
    (EisensteinInt.isSectorRep_gcdTwo hAB_ne) (Associated.trans ⟨α, by rw [hg, mul_comm]⟩ hassoc)⟩
/-- Modulo-$3\mathfrak{o}$ upper-unipotent congruence and exact $\Lambda^1, \Lambda^2$ invariant
evaluation for `mkOrbitWord`. -/
theorem mkOrbitWord_congr_and_invariants
    {A₁ B₁ C₁ A₂ B₂ C₂ g p₁ q₁ r₁ s₁ p₂ q₂ r₂ s₂ p₃ q₃ r₃ s₃ : EisensteinInt}
    {α β γ : EisensteinIntˣ}
    (hInv : EisensteinInt.IsOrbitInvariant (A₁, B₁, C₁, A₂, B₂, C₂)) (hg_ne : g ≠ 0)
    (hA₁ : A₁ = g * r₁) (hB₁ : g * s₁ = B₁) (hpq₁ : p₁ * s₁ - q₁ * r₁ = 1)
    (hg : g = (α : EisensteinInt) * r₂) (hC₁ : C₁ = (α : EisensteinInt) * s₂)
    (hpq₂ : p₂ * s₂ - q₂ * r₂ = 1) (hA₂ : A₂ = g * (β : EisensteinInt) * r₃)
    (hpq₃ : p₃ * s₃ - q₃ * r₃ = 1)
    (hs₃_rel : (α : EisensteinInt) * (β : EisensteinInt) * s₃ = p₁ * C₂ - q₁ * B₂)
    (hαβγ : α * β * γ = 1) :
    let W := mkOrbitWord (mkDiagUnits α β γ hαβγ) (mkSL2 p₁ q₁ r₁ s₁ hpq₁)
      (mkSL2 p₂ q₂ r₂ s₂ hpq₂) (mkSL2 p₃ q₃ r₃ s₃ hpq₃)
    IsCongrUpperUnipotentModThree W ∧ orbitInvariants W = (A₁, B₁, C₁, A₂, B₂, C₂) := by
  obtain ⟨⟨h3A₁, _, h3B₁, h3B₂⟩, ⟨h3C₁, h3C₂⟩, _, hI4⟩ :=
    (EisensteinInt.isOrbitInvariant_mk_iff A₁ B₁ C₁ A₂ B₂ C₂).mp hInv
  have hαβγ_val : (α : EisensteinInt) * (β : EisensteinInt) * (γ : EisensteinInt) = 1 := by
    have hv : ((α * β * γ : EisensteinIntˣ) : EisensteinInt) = 1 := by rw [hαβγ, Units.val_one]
    push_cast at hv; exact hv
  have h3g : (3 : EisensteinInt) ∣ g := by
    rw [show g = p₁ * B₁ - q₁ * A₁ by rw [← hB₁, hA₁]; linear_combination -g * hpq₁]
    exact dvd_sub (dvd_mul_of_dvd_right h3B₁ _) (dvd_mul_of_dvd_right h3A₁ _)
  have h3r₂ : (3 : EisensteinInt) ∣ r₂ := by
    rw [show r₂ = (↑α⁻¹ : EisensteinInt) * g by rw [hg, ← mul_assoc, Units.inv_mul, one_mul]]
    exact dvd_mul_of_dvd_right h3g _
  have h3p₂ : (3 : EisensteinInt) ∣ p₂ - (α : EisensteinInt) := by
    rw [show p₂ - (α : EisensteinInt) = (α : EisensteinInt) * q₂ * r₂ - p₂ * (C₁ - 1) by
      rw [hC₁]; linear_combination (α : EisensteinInt) * hpq₂]
    exact dvd_sub (dvd_mul_of_dvd_right h3r₂ _) (dvd_mul_of_dvd_right h3C₁ _)
  have h3αβs₃ : (3 : EisensteinInt) ∣ (α : EisensteinInt) * (β : EisensteinInt) * s₃ - p₁ := by
    rw [hs₃_rel, show p₁ * C₂ - q₁ * B₂ - p₁ = p₁ * (C₂ - 1) - q₁ * B₂ by ring]
    exact dvd_sub (dvd_mul_of_dvd_right h3C₂ _) (dvd_mul_of_dvd_right h3B₂ _)
  have h3s₃ : (3 : EisensteinInt) ∣ s₃ - (γ : EisensteinInt) * p₁ := by
    rw [show s₃ - (γ : EisensteinInt) * p₁ =
        (γ : EisensteinInt) * ((α : EisensteinInt) * (β : EisensteinInt) * s₃ - p₁) by
      linear_combination -s₃ * hαβγ_val]
    exact dvd_mul_of_dvd_right h3αβs₃ _
  have hI4_red : r₁ * C₂ - s₁ * B₂ + (β : EisensteinInt) * r₃ * C₁ = 0 := mul_left_cancel₀ hg_ne
    (by calc g * (r₁ * C₂ - s₁ * B₂ + (β : EisensteinInt) * r₃ * C₁)
          = (g * r₁) * C₂ - (g * s₁) * B₂ + C₁ * (g * (β : EisensteinInt) * r₃) := by ring
        _ = g * 0 := by rw [← hA₁, hB₁, ← hA₂, hI4, mul_zero])
  have h3r₁r₃ : (3 : EisensteinInt) ∣ r₁ + (β : EisensteinInt) * r₃ := by
    rw [show r₁ + (β : EisensteinInt) * r₃ =
        s₁ * B₂ - r₁ * (C₂ - 1) - (β : EisensteinInt) * r₃ * (C₁ - 1) by
      linear_combination hI4_red]
    exact dvd_sub (dvd_sub (dvd_mul_of_dvd_right h3B₂ _) (dvd_mul_of_dvd_right h3C₂ _))
      (dvd_mul_of_dvd_right h3C₁ _)
  have hW_coe := coe_mkOrbitWord_eq (mkDiagUnits_def α β γ hαβγ)
    (mkSL2 p₁ q₁ r₁ s₁ hpq₁) (mkSL2 p₂ q₂ r₂ s₂ hpq₂) (mkSL2 p₃ q₃ r₃ s₃ hpq₃)
  have hInvW := orbitInvariants_mkOrbitWord (mkDiagUnits_def α β γ hαβγ)
    (mkSL2 p₁ q₁ r₁ s₁ hpq₁) (mkSL2 p₂ q₂ r₂ s₂ hpq₂) (mkSL2 p₃ q₃ r₃ s₃ hpq₃)
  simp only [mkSL2_zero_zero, mkSL2_zero_one, mkSL2_one_zero, mkSL2_one_one] at hW_coe hInvW
  refine ⟨?_, ?_⟩
  · rw [isCongrUpperUnipotentModThree_iff, hW_coe]
    simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [show (β : EisensteinInt) * (p₁ * r₃ + p₂ * r₁ * s₃) = p₁ * (r₁ + (β : EisensteinInt) * r₃)
          + (β : EisensteinInt) * r₁ * s₃ * (p₂ - (α : EisensteinInt)) +
          r₁ * ((α : EisensteinInt) * (β : EisensteinInt) * s₃ - p₁) by ring]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3r₁r₃ _) (dvd_mul_of_dvd_right h3p₂ _))
        (dvd_mul_of_dvd_right h3αβs₃ _)
    · rwa [show (α : EisensteinInt) * r₁ * r₂ = A₁ by rw [hA₁, hg]; ring]
    · rwa [show (α : EisensteinInt) * r₂ * s₁ = B₁ by rw [← hB₁, hg]]
    · rw [show (γ : EisensteinInt) * (p₁ * p₃ + p₂ * q₃ * r₁) - 1 =
          -p₃ * (s₃ - (γ : EisensteinInt) * p₁) + (γ : EisensteinInt) * q₃ * r₁ *
            (p₂ - (α : EisensteinInt)) + (α : EisensteinInt) * (γ : EisensteinInt) * q₃ *
            (r₁ + (β : EisensteinInt) * r₃) by linear_combination hpq₃ - q₃ * r₃ * hαβγ_val]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3s₃ _) (dvd_mul_of_dvd_right h3p₂ _))
        (dvd_mul_of_dvd_right h3r₁r₃ _)
    · rw [show (β : EisensteinInt) * (p₂ * s₁ * s₃ + q₁ * r₃) - 1 =
          q₁ * (r₁ + (β : EisensteinInt) * r₃) + (β : EisensteinInt) * s₁ * s₃ *
            (p₂ - (α : EisensteinInt)) + s₁ * ((α : EisensteinInt) * (β : EisensteinInt) * s₃ -
            p₁) by linear_combination hpq₁]
      exact dvd_add (dvd_add (dvd_mul_of_dvd_right h3r₁r₃ _) (dvd_mul_of_dvd_right h3p₂ _))
        (dvd_mul_of_dvd_right h3αβs₃ _)
    · rwa [← hC₁]
  · rw [hInvW]
    obtain ⟨hB₂_eq, hC₂_eq⟩ := B₂_C₂_eq_of_relations hI4 hg_ne hA₁ hB₁ hpq₁ hC₁ hA₂ hs₃_rel
    exact Prod.ext (by rw [hA₁, hg]; ring) (Prod.ext (by rw [← hB₁, hg])
      (Prod.ext hC₁.symm (Prod.ext (by rw [hA₂, hg]; ring) (Prod.ext hB₂_eq hC₂_eq))))

end Matrix.SpecialLinearGroup

end Papers.arxiv_2306_12615

end
