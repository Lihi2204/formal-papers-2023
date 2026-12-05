module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Seyyed Sadegh Gholami, Yousef Zamani,
   "Cartesian symmetry classes associated with certain subgroups of S_m", arXiv:2304.13990,
   https://arxiv.org/abs/2304.13990. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.GroupTheory.SpecificGroups.Dihedral
public import Papers.arxiv_2304_13990.Basic
public import TauCeti.GroupTheory.SpecificGroups.Dihedral.Basic

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Dihedral Group Action on `ZMod m` and Classification of Irreducible Characters

Develops the permutation representation and complete character classification for the dihedral
group $D_{2m}$ ($m \ge 3$) used in Section 4 of Gholami and Zamani (`arXiv:2304.13990`).

## Main declarations

- `dihedralToPerm`, `dihedralPermSubgroup`, and `dihedralMulEquivSubgroup`: faithful permutation
  representation of `DihedralGroup m` on `ZMod m` for $m \ge 3$, transitivity on `ZMod m`, and
  characterization of the point stabilizer of $0$ as $\{1, s\}$.
- `dihedralLinearChar1`, `dihedralLinearChar2`, `dihedralLinearChar3`, `dihedralLinearChar4`,
  `dihedralTwoDimRep`, `dihedralTwoDimChar`, and `isIrreducibleCharacter_dihedralGroup_iff`:
  complete classification of the complex irreducible characters of `DihedralGroup m` ($m \ge 3$).

## Source correspondence

- Section 4 (`Cartesian_Symmetry_Classes_1402_09_10.tex`, lines 446–475): faithful permutation
  subgroup $D_{2m} \le S_m$, point stabilizer $G_0 = \{1, s\}$, linear characters $\lambda_j$,
  and degree-$2$ irreducible characters $\psi_h$ ($0 < h < m/2$).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_13990

open scoped BigOperators

noncomputable section

/-- Local `Fintype` instance on subgroups of permutations of a finite type. -/
local instance instFintypeSubgroupPermDihedralChars {α : Type*} [Finite α]
    (H : Subgroup (Equiv.Perm α)) : Fintype H :=
  Fintype.ofFinite H

/-! ### Dihedral Group Action on `ZMod m` -/

section DihedralAction

/-- Permutation homomorphism `DihedralGroup m →* Equiv.Perm (ZMod m)` sending the rotation `r i`
to right translation $x \mapsto x + i$ and the reflection `sr i` to $x \mapsto -i - x$. -/
def dihedralToPerm (m : ℕ) : DihedralGroup m →* Equiv.Perm (ZMod m) where
  toFun
    | .r i => Equiv.addRight i
    | .sr i =>
      { toFun := fun x ↦ -i - x
        invFun := fun x ↦ -i - x
        left_inv := fun x ↦ by ring
        right_inv := fun x ↦ by ring }
  map_one' := by ext x; change x + (0 : ZMod m) = x; simp
  map_mul' := by
    rintro (i | i) (j | j) <;> ext x <;> simp [Equiv.Perm.mul_apply] <;> ring

@[simp]
theorem dihedralToPerm_r_apply (m : ℕ) (i x : ZMod m) :
    dihedralToPerm m (.r i) x = x + i :=
  rfl

@[simp]
theorem dihedralToPerm_sr_apply (m : ℕ) (i x : ZMod m) :
    dihedralToPerm m (.sr i) x = -i - x :=
  rfl

/-- For $m \ge 3$, `dihedralToPerm m` embeds `DihedralGroup m` faithfully into
`Equiv.Perm (ZMod m)`. -/
theorem dihedralToPerm_injective {m : ℕ} (hm : 3 ≤ m) :
    Function.Injective (dihedralToPerm m) := by
  rw [injective_iff_map_eq_one]
  rintro (i | i) h
  · have h0 := congrArg (fun σ : Equiv.Perm (ZMod m) ↦ σ 0) h
    simp only [dihedralToPerm_r_apply, zero_add, Equiv.Perm.coe_one, id_eq] at h0
    rw [h0, DihedralGroup.r_zero]
  · exfalso
    have h0 := congrArg (fun σ : Equiv.Perm (ZMod m) ↦ σ 0) h
    simp only [dihedralToPerm_sr_apply, sub_zero, Equiv.Perm.coe_one, id_eq, neg_eq_zero] at h0
    have h1 := congrArg (fun σ : Equiv.Perm (ZMod m) ↦ σ 1) h
    simp only [dihedralToPerm_sr_apply, h0, neg_zero, zero_sub, Equiv.Perm.coe_one, id_eq] at h1
    have htwo : (2 : ZMod m) = 0 := by
      calc (2 : ZMod m) = 1 - (-1) := by ring
        _ = 0 := sub_eq_zero.mpr h1.symm
    rw [← Nat.cast_ofNat, ZMod.natCast_eq_zero_iff] at htwo
    exact Nat.not_dvd_of_pos_of_lt (by omega) (by omega) htwo

/-- The dihedral permutation subgroup $D_{2m} \le \mathrm{Perm}(\mathbb{Z}/m\mathbb{Z})$. -/
def dihedralPermSubgroup (m : ℕ) : Subgroup (Equiv.Perm (ZMod m)) :=
  (dihedralToPerm m).range

/-- Canonical group isomorphism `DihedralGroup m ≃* dihedralPermSubgroup m` for $m \ge 3$. -/
def dihedralMulEquivSubgroup {m : ℕ} (hm : 3 ≤ m) :
    DihedralGroup m ≃* dihedralPermSubgroup m :=
  MonoidHom.ofInjective (dihedralToPerm_injective hm)

@[simp]
theorem coe_dihedralMulEquivSubgroup {m : ℕ} (hm : 3 ≤ m) (g : DihedralGroup m) :
    ((dihedralMulEquivSubgroup hm g : dihedralPermSubgroup m) : Equiv.Perm (ZMod m)) =
      dihedralToPerm m g :=
  rfl

/-- For any modulus $m$, `dihedralPermSubgroup m` acts transitively on `ZMod m`. -/
theorem dihedralPermSubgroup_isPretransitive (m : ℕ) :
    MulAction.IsPretransitive (dihedralPermSubgroup m) (ZMod m) where
  exists_smul_eq x y := by
    refine ⟨⟨dihedralToPerm m (.r (y - x)), ⟨.r (y - x), rfl⟩⟩, ?_⟩
    change dihedralToPerm m (.r (y - x)) x = y
    simp

/-- `ZMod m` consists of a single orbit under `dihedralPermSubgroup m`. -/
@[instance_reducible]
def uniqueOrbitQuotientDihedralPermSubgroup (m : ℕ) :
    Unique (MulAction.orbitRel.Quotient (dihedralPermSubgroup m) (ZMod m)) where
  default := Quotient.mk'' (0 : ZMod m)
  uniq q := by
    obtain ⟨x, rfl⟩ := Quotient.exists_rep q
    obtain ⟨g, rfl⟩ := (dihedralPermSubgroup_isPretransitive m).exists_smul_eq (0 : ZMod m) x
    exact Quotient.eq''.mpr ⟨g, rfl⟩

/-- For $m \ge 3$, the point stabilizer of $0 \in \mathbb{Z}/m\mathbb{Z}$ in
`dihedralPermSubgroup m` consists precisely of the identity (`r 0`) and the reflection `sr 0`. -/
theorem mem_stabilizer_dihedralPermSubgroup_zero_iff {m : ℕ} (hm : 3 ≤ m)
    (g : dihedralPermSubgroup m) :
    g ∈ MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m) ↔
      g = dihedralMulEquivSubgroup hm (.r 0) ∨ g = dihedralMulEquivSubgroup hm (.sr 0) := by
  obtain ⟨d, rfl⟩ := (dihedralMulEquivSubgroup hm).surjective g
  rw [MulAction.mem_stabilizer_iff]
  change dihedralToPerm m d 0 = 0 ↔ _
  cases d with
  | r i =>
    simp only [dihedralToPerm_r_apply, zero_add, EmbeddingLike.apply_eq_iff_eq,
      DihedralGroup.r.injEq, reduceCtorEq, or_false]
  | sr i =>
    simp only [dihedralToPerm_sr_apply, sub_zero, neg_eq_zero, EmbeddingLike.apply_eq_iff_eq,
      reduceCtorEq, DihedralGroup.sr.injEq, false_or]

/-- Two-element equivalence identifying `MulAction.stabilizer (dihedralPermSubgroup m) 0` with
`Bool` (`false ↦ r 0`, `true ↦ sr 0`) for $m \ge 3$. -/
def stabilizerDihedralZeroEquiv {m : ℕ} (hm : 3 ≤ m) :
    MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m) ≃ Bool where
  toFun g := by classical
    exact if g.1 = dihedralMulEquivSubgroup hm (.r 0) then false else true
  invFun
    | false => ⟨dihedralMulEquivSubgroup hm (.r 0),
        (mem_stabilizer_dihedralPermSubgroup_zero_iff hm _).mpr (Or.inl rfl)⟩
    | true => ⟨dihedralMulEquivSubgroup hm (.sr 0),
        (mem_stabilizer_dihedralPermSubgroup_zero_iff hm _).mpr (Or.inr rfl)⟩
  left_inv g := by
    classical
    rcases (mem_stabilizer_dihedralPermSubgroup_zero_iff hm g.1).mp g.2 with h | h
    · ext; simp [h]
    · ext; simp [h]
  right_inv b := by
    classical
    cases b <;> simp

/-- For $m \ge 3$, summing any function over the point stabilizer of $0$ in
`dihedralPermSubgroup m` evaluates at `r 0` and `sr 0`. -/
theorem sum_stabilizerDihedralZero {m : ℕ} (hm : 3 ≤ m)
    [Fintype (MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m))]
    (φ : MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m) → ℂ) :
    ∑ g : MulAction.stabilizer (dihedralPermSubgroup m) (0 : ZMod m), φ g =
      φ ((stabilizerDihedralZeroEquiv hm).symm false) +
        φ ((stabilizerDihedralZeroEquiv hm).symm true) := by
  rw [← Fintype.sum_equiv (stabilizerDihedralZeroEquiv hm).symm
    (fun b : Bool ↦ φ ((stabilizerDihedralZeroEquiv hm).symm b)) φ (fun _ ↦ rfl),
    Fintype.sum_bool, add_comm]

end DihedralAction

/-! ### Irreducible Characters of `DihedralGroup m` -/

section DihedralCharacters

/-- Principal linear character $\lambda_1 : D_{2m} \to \mathbb{C}^\times$ sending every element
to $1$. -/
def dihedralLinearChar1 (m : ℕ) : DihedralGroup m →* ℂ where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := (mul_one 1).symm

@[simp]
theorem dihedralLinearChar1_apply (m : ℕ) (g : DihedralGroup m) :
    dihedralLinearChar1 m g = 1 :=
  rfl

/-- Sign-of-reflection linear character $\lambda_2 : D_{2m} \to \mathbb{C}^\times$ sending
rotations $r^k \mapsto 1$ and reflections $s r^k \mapsto -1$. -/
def dihedralLinearChar2 (m : ℕ) : DihedralGroup m →* ℂ where
  toFun
    | .r _ => 1
    | .sr _ => -1
  map_one' := rfl
  map_mul' := by rintro (i | i) (j | j) <;> simp

@[simp]
theorem dihedralLinearChar2_r (m : ℕ) (k : ZMod m) :
    dihedralLinearChar2 m (.r k) = 1 :=
  rfl

@[simp]
theorem dihedralLinearChar2_sr (m : ℕ) (k : ZMod m) :
    dihedralLinearChar2 m (.sr k) = -1 :=
  rfl

private lemma neg_one_pow_zmod_val_add {m : ℕ} (hm : Even m) (a b : ZMod m) :
    ((-1 : ℂ) ^ (a + b).val) = ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ b.val) := by
  have h2 : 2 ∣ m := even_iff_two_dvd.mp hm
  rcases eq_or_ne m 0 with rfl | hm0
  · change ((-1 : ℂ) ^ (a + b : ℤ).natAbs) =
        ((-1 : ℂ) ^ (a : ℤ).natAbs) * ((-1 : ℂ) ^ (b : ℤ).natAbs)
    rw [← pow_add, neg_one_pow_eq_pow_mod_two, neg_one_pow_eq_pow_mod_two (n := _ + _)]
    congr 1; omega
  · have : NeZero m := ⟨hm0⟩
    rw [← pow_add, ZMod.val_add, neg_one_pow_eq_pow_mod_two,
      neg_one_pow_eq_pow_mod_two (n := a.val + b.val)]
    congr 1; exact Nat.mod_mod_of_dvd (a.val + b.val) h2

private lemma neg_one_pow_zmod_val_sub {m : ℕ} (hm : Even m) (a b : ZMod m) :
    ((-1 : ℂ) ^ (a - b).val) = ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ b.val) := by
  have h1 := neg_one_pow_zmod_val_add hm (a - b) b
  rw [sub_add_cancel] at h1
  have hsq : ((-1 : ℂ) ^ b.val) * ((-1 : ℂ) ^ b.val) = 1 := by
    rw [← pow_add, ← two_mul, pow_mul]; norm_num
  calc ((-1 : ℂ) ^ (a - b).val)
      = (((-1 : ℂ) ^ (a - b).val) * ((-1 : ℂ) ^ b.val)) * ((-1 : ℂ) ^ b.val) := by
          rw [mul_assoc, hsq, mul_one]
    _ = ((-1 : ℂ) ^ a.val) * ((-1 : ℂ) ^ b.val) := by rw [← h1]

/-- For even $m$, the linear character $\lambda_3 : D_{2m} \to \mathbb{C}^\times$ sending
$r^k \mapsto (-1)^k$ and $s r^k \mapsto (-1)^k$. -/
def dihedralLinearChar3 {m : ℕ} (hm : Even m) : DihedralGroup m →* ℂ where
  toFun
    | .r k => (-1 : ℂ) ^ k.val
    | .sr k => (-1 : ℂ) ^ k.val
  map_one' := by rw [DihedralGroup.one_def]; simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact neg_one_pow_zmod_val_add hm i j
    · exact (neg_one_pow_zmod_val_sub hm j i).trans (mul_comm _ _)
    · exact neg_one_pow_zmod_val_add hm i j
    · exact (neg_one_pow_zmod_val_sub hm j i).trans (mul_comm _ _)

@[simp]
theorem dihedralLinearChar3_r {m : ℕ} (hm : Even m) (k : ZMod m) :
    dihedralLinearChar3 hm (.r k) = (-1 : ℂ) ^ k.val :=
  rfl

@[simp]
theorem dihedralLinearChar3_sr {m : ℕ} (hm : Even m) (k : ZMod m) :
    dihedralLinearChar3 hm (.sr k) = (-1 : ℂ) ^ k.val :=
  rfl

/-- For even $m$, the linear character $\lambda_4 : D_{2m} \to \mathbb{C}^\times$ sending
$r^k \mapsto (-1)^k$ and $s r^k \mapsto -(-1)^k$. -/
def dihedralLinearChar4 {m : ℕ} (hm : Even m) : DihedralGroup m →* ℂ where
  toFun
    | .r k => (-1 : ℂ) ^ k.val
    | .sr k => -((-1 : ℂ) ^ k.val)
  map_one' := by rw [DihedralGroup.one_def]; simp
  map_mul' := by
    rintro (i | i) (j | j)
    · exact neg_one_pow_zmod_val_add hm i j
    · simp only [DihedralGroup.r_mul_sr, mul_neg, neg_inj]
      exact (neg_one_pow_zmod_val_sub hm j i).trans (mul_comm _ _)
    · simp only [DihedralGroup.sr_mul_r, neg_mul, neg_inj]
      exact neg_one_pow_zmod_val_add hm i j
    · simp only [DihedralGroup.sr_mul_sr, neg_mul_neg]
      exact (neg_one_pow_zmod_val_sub hm j i).trans (mul_comm _ _)

@[simp]
theorem dihedralLinearChar4_r {m : ℕ} (hm : Even m) (k : ZMod m) :
    dihedralLinearChar4 hm (.r k) = (-1 : ℂ) ^ k.val :=
  rfl

@[simp]
theorem dihedralLinearChar4_sr {m : ℕ} (hm : Even m) (k : ZMod m) :
    dihedralLinearChar4 hm (.sr k) = -((-1 : ℂ) ^ k.val) :=
  rfl

/-- Root-of-unity phase $\exp(2\pi i h z / m)$ for integer exponent $z$. -/
def dihedralPhase (m h : ℕ) (z : ℤ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (h : ℂ) * (z : ℂ) / (m : ℂ))

private lemma dihedralPhase_zero (m h : ℕ) : dihedralPhase m h 0 = 1 := by
  simp [dihedralPhase]

private lemma dihedralPhase_add (m h : ℕ) (z₁ z₂ : ℤ) :
    dihedralPhase m h (z₁ + z₂) = dihedralPhase m h z₁ * dihedralPhase m h z₂ := by
  simp only [dihedralPhase, Int.cast_add, ← Complex.exp_add]; congr 1; ring

private lemma dihedralPhase_cast_add {m : ℕ} (h : ℕ) (a b : ZMod m) :
    dihedralPhase m h (ZMod.cast (a + b) : ℤ) =
      dihedralPhase m h (ZMod.cast a : ℤ) * dihedralPhase m h (ZMod.cast b : ℤ) := by
  rcases eq_or_ne m 0 with rfl | hm0
  · simp [dihedralPhase_add]
  · have : NeZero m := ⟨hm0⟩
    have hdvd : (m : ℤ) ∣ (ZMod.cast (a + b) : ℤ) - ((ZMod.cast a : ℤ) + (ZMod.cast b : ℤ)) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; simp
    obtain ⟨q, hq⟩ := hdvd
    rw [eq_add_of_sub_eq hq, dihedralPhase_add, dihedralPhase_add]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm0
    have hperiod : dihedralPhase m h ((m : ℤ) * q) = 1 := by
      unfold dihedralPhase
      have harg : 2 * Real.pi * Complex.I * (h : ℂ) * (((m : ℤ) * q : ℤ) : ℂ) / (m : ℂ) =
          ((h : ℤ) * q : ℤ) * (2 * Real.pi * Complex.I) := by
        push_cast; field_simp [hm_ne]
      rw [harg, Complex.exp_int_mul_two_pi_mul_I]
    rw [hperiod, one_mul]

private lemma dihedralPhase_cast_sub {m : ℕ} (h : ℕ) (a b : ZMod m) :
    dihedralPhase m h (ZMod.cast (a - b) : ℤ) =
      dihedralPhase m h (ZMod.cast a : ℤ) * (dihedralPhase m h (ZMod.cast b : ℤ))⁻¹ := by
  have h1 := dihedralPhase_cast_add h (a - b) b
  rw [sub_add_cancel] at h1
  have hne : dihedralPhase m h (ZMod.cast b : ℤ) ≠ 0 := Complex.exp_ne_zero _
  exact mul_right_cancel₀ hne (by rw [mul_assoc, inv_mul_cancel₀ hne, mul_one, h1])

/-- Two-dimensional complex representation of `DihedralGroup m` indexed by $h \in \mathbb{N}$
with $\zeta = \exp(2\pi i h / m)$, sending $r^k \mapsto \mathrm{diag}(\zeta^k, \zeta^{-k})$ and
$s r^k \mapsto \mathrm{antidiag}(\zeta^{-k}, \zeta^k)$. -/
def dihedralTwoDimRep (m h : ℕ) : Representation ℂ (DihedralGroup m) (Fin 2 → ℂ) where
  toFun
    | .r k =>
      { toFun := fun v ↦
          ![dihedralPhase m h (ZMod.cast k : ℤ) * v 0,
            (dihedralPhase m h (ZMod.cast k : ℤ))⁻¹ * v 1]
        map_add' := fun u v ↦ by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp <;> ring }
    | .sr k =>
      { toFun := fun v ↦
          ![(dihedralPhase m h (ZMod.cast k : ℤ))⁻¹ * v 1,
            dihedralPhase m h (ZMod.cast k : ℤ) * v 0]
        map_add' := fun u v ↦ by ext j; fin_cases j <;> simp <;> ring
        map_smul' := fun c v ↦ by ext j; fin_cases j <;> simp <;> ring }
  map_one' := by
    rw [DihedralGroup.one_def]; ext v j; fin_cases j <;> simp [dihedralPhase_zero]
  map_mul' := by
    rintro (a | a) (b | b) <;> ext v j <;> fin_cases j <;>
      simp [dihedralPhase_cast_add, dihedralPhase_cast_sub] <;> ring

/-- Degree-2 character $\psi_h$ of `DihedralGroup m` associated with `dihedralTwoDimRep m h`. -/
def dihedralTwoDimChar (m h : ℕ) : DihedralGroup m → ℂ :=
  (dihedralTwoDimRep m h).character

@[simp]
theorem dihedralTwoDimChar_one (m h : ℕ) :
    dihedralTwoDimChar m h 1 = 2 := by
  simp [dihedralTwoDimChar]

@[simp]
theorem dihedralTwoDimChar_r {m : ℕ} [NeZero m] (h : ℕ) (k : ZMod m) :
    dihedralTwoDimChar m h (.r k) =
      2 * Real.cos (2 * Real.pi * (k.val : ℝ) * (h : ℝ) / (m : ℝ)) := by
  rw [dihedralTwoDimChar, Representation.character,
    LinearMap.trace_eq_matrix_trace (b := Pi.basisFun ℂ (Fin 2)), Matrix.trace]
  simp only [Fin.sum_univ_two, Matrix.diag_apply, LinearMap.toMatrix_apply,
    Pi.basisFun_repr, Pi.basisFun_apply, Pi.single_eq_same, dihedralTwoDimRep,
    MonoidHom.coe_mk, OneHom.coe_mk, LinearMap.coe_mk, AddHom.coe_mk,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, ZMod.cast_eq_val]
  have hθ : dihedralPhase m h (k.val : ℤ) =
      Complex.exp ((2 * Real.pi * (k.val : ℝ) * (h : ℝ) / (m : ℝ)) * Complex.I) := by
    unfold dihedralPhase; congr 1; push_cast; ring
  rw [hθ, ← Complex.exp_neg]
  have hcos := Complex.two_cos (2 * Real.pi * (k.val : ℝ) * (h : ℝ) / (m : ℝ))
  rw [Complex.ofReal_cos, ← neg_mul]; push_cast
  linear_combination -hcos

@[simp]
theorem dihedralTwoDimChar_sr (m h : ℕ) (k : ZMod m) :
    dihedralTwoDimChar m h (.sr k) = 0 := by
  rw [dihedralTwoDimChar, Representation.character,
    LinearMap.trace_eq_matrix_trace (b := Pi.basisFun ℂ (Fin 2)), Matrix.trace]
  simp [Fin.sum_univ_two, dihedralTwoDimRep]

private lemma dihedralPhase_one_ne_inv {m h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m) :
    dihedralPhase m h (ZMod.cast (1 : ZMod m) : ℤ) ≠
      (dihedralPhase m h (ZMod.cast (1 : ZMod m) : ℤ))⁻¹ := by
  have : NeZero m := ⟨by omega⟩
  rw [ZMod.cast_eq_val, ZMod.val_one'' (by omega), Nat.cast_one]
  intro heq
  have hsq : dihedralPhase m h 2 = 1 := by
    change dihedralPhase m h (1 + 1) = 1
    rw [dihedralPhase_add]
    conv_lhs => arg 1; rw [heq]
    exact inv_mul_cancel₀ (Complex.exp_ne_zero _)
  unfold dihedralPhase at hsq
  obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp hsq
  have hre_eq : (2 * Real.pi * Complex.I * (h : ℂ) * ((2 : ℤ) : ℂ) / (m : ℂ)) =
      ((2 * Real.pi * (h : ℝ) * 2 / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  have hrhs_eq : (n : ℂ) * (2 * Real.pi * Complex.I) =
      (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
  rw [hre_eq, hrhs_eq] at hn
  have him : 2 * Real.pi * (h : ℝ) * 2 / (m : ℝ) = (n : ℝ) * (2 * Real.pi) := by
    simpa using congrArg Complex.im hn
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hquot : (h : ℝ) * 2 / (m : ℝ) = (n : ℝ) := by
    apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero)
    linear_combination him
  have hlt1 : (n : ℝ) < 1 := by
    rw [← hquot, div_lt_one hm_pos]
    have : ((2 * h : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hhm
    push_cast at this; linarith
  have hgt0 : (0 : ℝ) < (n : ℝ) := by rw [← hquot]; positivity
  have hn_lt : n < 1 := Int.cast_lt.mp (by simpa using hlt1)
  have hn_pos : 0 < n := Int.cast_pos.mp hgt0
  omega

private lemma subrep_dihedralTwoDim_eq_top {m h : ℕ}
    (S : Subrepresentation (dihedralTwoDimRep m h))
    (hor : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule ∨ (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule) :
    S = ⊤ := by
  have hboth : (![1, 0] : Fin 2 → ℂ) ∈ S.toSubmodule ∧ (![0, 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
    rcases hor with h0 | h1
    · refine ⟨h0, ?_⟩
      have hsr := S.apply_mem_toSubmodule (.sr 0) h0
      have hvec : dihedralTwoDimRep m h (.sr 0) ![1, 0] = ![0, 1] := by
        ext j; fin_cases j <;> simp [dihedralTwoDimRep, dihedralPhase_zero]
      rwa [hvec] at hsr
    · refine ⟨?_, h1⟩
      have hsr := S.apply_mem_toSubmodule (.sr 0) h1
      have hvec : dihedralTwoDimRep m h (.sr 0) ![0, 1] = ![1, 0] := by
        ext j; fin_cases j <;> simp [dihedralTwoDimRep, dihedralPhase_zero]
      rwa [hvec] at hsr
  apply Subrepresentation.toSubmodule_injective
  refine eq_top_iff.mpr fun w _ ↦ ?_
  have hw : w = w 0 • (![1, 0] : Fin 2 → ℂ) + w 1 • (![0, 1] : Fin 2 → ℂ) := by
    ext j; fin_cases j <;> simp
  rw [hw]
  exact S.toSubmodule.add_mem (S.toSubmodule.smul_mem _ hboth.1)
    (S.toSubmodule.smul_mem _ hboth.2)

/-- For $0 < h$ and $2h < m$, `dihedralTwoDimRep m h` is irreducible, so `dihedralTwoDimChar m h`
is an irreducible complex character of `DihedralGroup m`. -/
theorem isIrreducibleCharacter_dihedralTwoDimChar {m h : ℕ} (hh0 : 0 < h) (hhm : 2 * h < m) :
    IsIrreducibleCharacter (DihedralGroup m) (dihedralTwoDimChar m h) := by
  let ρ := dihedralTwoDimRep m h
  set ζ := dihedralPhase m h (ZMod.cast (1 : ZMod m) : ℤ)
  have hζ_ne : ζ - ζ⁻¹ ≠ 0 := sub_ne_zero.mpr (dihedralPhase_one_ne_inv hh0 hhm)
  have hnt : Nontrivial (Subrepresentation ρ) := by
    refine ⟨⟨⊥, ⊤, fun heq ↦ ?_⟩⟩
    have hmem : (![1, 0] : Fin 2 → ℂ) ∈ (⊥ : Subrepresentation ρ).toSubmodule :=
      heq.symm ▸ (trivial : (![1, 0] : Fin 2 → ℂ) ∈ (⊤ : Subrepresentation ρ).toSubmodule)
    simpa using congrArg (fun v : Fin 2 → ℂ ↦ v 0) hmem
  refine ⟨Fin 2 → ℂ, inferInstance, inferInstance, inferInstance, ρ, ⟨fun S ↦ ?_⟩, rfl⟩
  by_cases hS : S = ⊥
  · exact Or.inl hS
  · right
    obtain ⟨v, hvS, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
      (fun h_bot ↦ hS (Subrepresentation.toSubmodule_injective h_bot))
    have hrv : ρ (.r 1) v ∈ S.toSubmodule := S.apply_mem_toSubmodule (.r 1) hvS
    apply subrep_dihedralTwoDim_eq_top S
    by_cases hv_zero : v 0 = 0
    · right
      have hv_one : v 1 ≠ 0 := fun hv1 ↦ hv0 (by ext j; fin_cases j <;> simp [hv_zero, hv1])
      have he1_eq : ζ • v - ρ (.r 1) v = ![0, (ζ - ζ⁻¹) * v 1] := by
        ext j; fin_cases j <;> simp [ρ, dihedralTwoDimRep, ζ]; ring
      have hmem1 : (![0, (ζ - ζ⁻¹) * v 1] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        rw [← he1_eq]; exact S.toSubmodule.sub_mem (S.toSubmodule.smul_mem ζ hvS) hrv
      have hsmul := S.toSubmodule.smul_mem ((ζ - ζ⁻¹) * v 1)⁻¹ hmem1
      have hvec : ((ζ - ζ⁻¹) * v 1)⁻¹ • (![0, (ζ - ζ⁻¹) * v 1] : Fin 2 → ℂ) = ![0, 1] := by
        have hc : (ζ - ζ⁻¹) * v 1 ≠ 0 := mul_ne_zero hζ_ne hv_one
        ext j; fin_cases j
        · exact smul_zero (((ζ - ζ⁻¹) * v 1)⁻¹)
        · exact inv_mul_cancel₀ hc
      rwa [hvec] at hsmul
    · left
      have he0_eq : ρ (.r 1) v - ζ⁻¹ • v = ![(ζ - ζ⁻¹) * v 0, 0] := by
        ext j; fin_cases j <;> simp [ρ, dihedralTwoDimRep, ζ]; ring
      have hmem0 : (![(ζ - ζ⁻¹) * v 0, 0] : Fin 2 → ℂ) ∈ S.toSubmodule := by
        rw [← he0_eq]; exact S.toSubmodule.sub_mem hrv (S.toSubmodule.smul_mem ζ⁻¹ hvS)
      have hsmul := S.toSubmodule.smul_mem ((ζ - ζ⁻¹) * v 0)⁻¹ hmem0
      have hvec : ((ζ - ζ⁻¹) * v 0)⁻¹ • (![(ζ - ζ⁻¹) * v 0, 0] : Fin 2 → ℂ) = ![1, 0] := by
        have hc : (ζ - ζ⁻¹) * v 0 ≠ 0 := mul_ne_zero hζ_ne hv_zero
        ext j; fin_cases j
        · exact inv_mul_cancel₀ hc
        · exact smul_zero (((ζ - ζ⁻¹) * v 0)⁻¹)
      rwa [hvec] at hsmul

private theorem sum_char_mul_star_eq_zero_of_ne {G : Type*} [Group G] [Fintype G]
    {ψ χ : G → ℂ} (hψ : IsIrreducibleCharacter G ψ) (hχ : IsIrreducibleCharacter G χ)
    (hne : ψ ≠ χ) :
    ∑ g : G, ψ g * star (χ g) = 0 := by
  obtain ⟨W₁, _, _, _, ρ₁, _, rfl⟩ := hψ
  obtain ⟨W₂, _, _, _, ρ₂, _, rfl⟩ := hχ
  have hnot_equiv : IsEmpty (Representation.Equiv ρ₁ ρ₂) := by
    refine ⟨fun e ↦ hne ?_⟩
    ext g
    simp only [Representation.character]
    let b₁ := Module.finBasis ℂ W₁
    let b₂ := b₁.map e.toLinearEquiv
    rw [LinearMap.trace_eq_matrix_trace (b := b₁), LinearMap.trace_eq_matrix_trace (b := b₂),
      Matrix.trace, Matrix.trace]
    refine Finset.sum_congr rfl fun idx _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply, b₂, Module.Basis.map_apply,
      Module.Basis.map_repr, LinearEquiv.trans_apply]
    have hcomm := LinearMap.congr_fun (e.isIntertwining' g) (b₁ idx)
    change e.toLinearEquiv (ρ₁ g (b₁ idx)) = ρ₂ g (e.toLinearEquiv (b₁ idx)) at hcomm
    rw [← hcomm, LinearEquiv.symm_apply_apply]
  have hnot_equiv21 : IsEmpty (Representation.Equiv ρ₂ ρ₁) :=
    ⟨fun e ↦ hnot_equiv.false e.symm⟩
  have horth := Representation.char_orthonormal ρ₁ ρ₂
  rw [Nat.card_eq_fintype_card, inv_mul_eq_iff_eq_mul₀
    (Nat.cast_ne_zero.mpr Fintype.card_ne_zero),
    ite_eq_right (not_nonempty_iff.mpr hnot_equiv21)] at horth
  simp only [Representation.character] at horth
  have hstar : ∀ g : G, star ((LinearMap.trace ℂ W₂) (ρ₂ g)) =
      (LinearMap.trace ℂ W₂) (ρ₂ g⁻¹) := by
    intro g
    have h := IsIrreducibleCharacter.apply_inv
      ⟨W₂, inferInstance, inferInstance, inferInstance, ρ₂, ‹_›, rfl⟩ g
    exact h.symm
  simp_rw [← hstar] at horth
  rw [mul_zero] at horth
  exact horth

private lemma sum_two_mul_dihedralTwoDimChar_r {m : ℕ} [NeZero m] {k : ZMod m} (hk : k ≠ 0) :
    ∑ j ∈ Finset.range ((m - 1) / 2), 2 * dihedralTwoDimChar m (j + 1) (.r k) =
      if Even m then -2 - 2 * ((-1 : ℂ) ^ k.val) else -2 := by
  let ω : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ))
  have hm_pos : 0 < m := NeZero.pos m
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm_pos.ne'
  have hω_pow_m : ω ^ m = 1 := by
    dsimp [ω]
    rw [← Complex.exp_nat_mul]
    have harg : (m : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) =
        (k.val : ℕ) * (2 * Real.pi * Complex.I) := by field_simp [hm_ne]
    rw [harg, Complex.exp_nat_mul_two_pi_mul_I]
  have hω_ne_one : ω ≠ 1 := by
    intro h1
    dsimp [ω] at h1
    obtain ⟨n, hn⟩ := Complex.exp_eq_one_iff.mp h1
    have hre_eq : (2 * Real.pi * Complex.I * (k.val : ℂ) / (m : ℂ)) =
        ((2 * Real.pi * (k.val : ℝ) / (m : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    have hrhs_eq : (n : ℂ) * (2 * Real.pi * Complex.I) =
        (((n : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [hre_eq, hrhs_eq] at hn
    have him : 2 * Real.pi * (k.val : ℝ) / (m : ℝ) = (n : ℝ) * (2 * Real.pi) := by
      simpa using congrArg Complex.im hn
    have hm_r : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hquot : (k.val : ℝ) / (m : ℝ) = (n : ℝ) := by
      apply mul_left_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero); linear_combination him
    have hlt1 : (n : ℝ) < 1 := by
      rw [← hquot, div_lt_one hm_r]; exact Nat.cast_lt.mpr k.val_lt
    have hk_pos : 0 < k.val := ZMod.val_pos.mpr hk
    have hgt0 : (0 : ℝ) < (n : ℝ) := by rw [← hquot]; positivity
    have hn_lt : n < 1 := Int.cast_lt.mp (by simpa using hlt1)
    have hn_pos : 0 < n := Int.cast_pos.mp hgt0
    omega
  have hgeom : ∑ j ∈ Finset.range m, ω ^ j = 0 := by
    rw [geom_sum_eq hω_ne_one, hω_pow_m, sub_self, zero_div]
  have hterm : ∀ j ∈ Finset.range ((m - 1) / 2),
      2 * dihedralTwoDimChar m (j + 1) (.r k) = 2 * (ω ^ (j + 1) + ω ^ (m - (j + 1))) := by
    intro j hj
    have hh_lt : j + 1 < m := by have := Finset.mem_range.mp hj; omega
    rw [dihedralTwoDimChar_r]
    have hcos := Complex.two_cos
      ((2 * Real.pi * (k.val : ℝ) * ((j + 1 : ℕ) : ℝ) / (m : ℝ) : ℝ) : ℂ)
    rw [← Complex.ofReal_cos] at hcos
    push_cast at hcos
    have hexp1 :
        Complex.exp (2 * Real.pi * (k.val : ℂ) * ((j : ℂ) + 1) / (m : ℂ) * Complex.I) =
        ω ^ (j + 1) := by dsimp [ω]; rw [← Complex.exp_nat_mul]; congr 1; push_cast; ring
    have hexp2 :
        Complex.exp (-(2 * Real.pi * (k.val : ℂ) * ((j : ℂ) + 1) / (m : ℂ)) * Complex.I) =
        ω ^ (m - (j + 1)) := by
      have hsub : ω ^ (m - (j + 1)) * ω ^ (j + 1) = 1 := by
        rw [← pow_add, Nat.sub_add_cancel hh_lt.le, hω_pow_m]
      have hpos_exp :
          Complex.exp (-(2 * Real.pi * (k.val : ℂ) * ((j : ℂ) + 1) / (m : ℂ)) * Complex.I) *
          ω ^ (j + 1) = 1 := by
        rw [← hexp1, ← Complex.exp_add]
        have hzero : -(2 * Real.pi * (k.val : ℂ) * ((j : ℂ) + 1) / (m : ℂ)) * Complex.I +
            2 * Real.pi * (k.val : ℂ) * ((j : ℂ) + 1) / (m : ℂ) * Complex.I = 0 := by ring
        rw [hzero, Complex.exp_zero]
      exact mul_right_cancel₀ (pow_ne_zero (j + 1) (Complex.exp_ne_zero _))
        (hpos_exp.trans hsub.symm)
    rw [Complex.ofReal_cos]; push_cast; rw [hexp1, hexp2] at hcos; linear_combination 2 * hcos
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, Finset.sum_add_distrib]
  have hshift1 : ∀ n : ℕ, ∑ j ∈ Finset.range n, ω ^ (j + 1) = ∑ h ∈ Finset.Ico 1 (n + 1), ω ^ h :=
    fun n ↦ Finset.sum_nbij' (fun j ↦ j + 1) (fun h ↦ h - 1)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
      (fun h hh ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hh ⊢; omega)
      (fun _ _ ↦ by omega)
      (fun h hh ↦ by simp only [Finset.mem_Ico] at hh; omega) (fun _ _ ↦ rfl)
  have hshift2 : ∀ a b : ℕ, a ≤ b →
      ∑ j ∈ Finset.range a, ω ^ (b - (j + 1)) = ∑ h ∈ Finset.Ico (b - a) b, ω ^ h :=
    fun a b hab ↦ Finset.sum_nbij' (fun j ↦ b - (j + 1)) (fun h ↦ b - 1 - h)
      (fun j hj ↦ by simp only [Finset.mem_range, Finset.mem_Ico] at hj ⊢; omega)
      (fun h hh ↦ by simp only [Finset.mem_Ico, Finset.mem_range] at hh ⊢; omega)
      (fun j hj ↦ by simp only [Finset.mem_range] at hj; omega)
      (fun h hh ↦ by simp only [Finset.mem_Ico] at hh; omega) (fun _ _ ↦ rfl)
  rcases Nat.even_or_odd m with hm_even | hm_odd
  · rw [ite_eq_left hm_even]
    obtain ⟨t, rfl⟩ := hm_even
    have ht_pos : 0 < t := by omega
    rw [show (t + t - 1) / 2 = t - 1 by omega]
    have hsplit : ∑ j ∈ Finset.range (t + t), ω ^ j =
        ω ^ 0 + (∑ h ∈ Finset.Ico 1 t, ω ^ h) + ω ^ t +
          ∑ h ∈ Finset.Ico (t + 1) (t + t), ω ^ h := by
      have h01 : ∑ j ∈ Finset.Ico 0 1, ω ^ j = ω ^ 0 := by simp
      have htt1 : ∑ j ∈ Finset.Ico t (t + 1), ω ^ j = ω ^ t := by simp
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (fun j ↦ ω ^ j) (by omega : 0 ≤ t) (by omega : t ≤ t + t),
        ← Finset.sum_Ico_consecutive (fun j ↦ ω ^ j) (by omega : 0 ≤ 1) ht_pos,
        ← Finset.sum_Ico_consecutive (fun j ↦ ω ^ j) (by omega : t ≤ t + 1)
          (by omega : t + 1 ≤ t + t),
        h01, htt1]
      ring
    have hωt : ω ^ t = (-1 : ℂ) ^ k.val := by
      dsimp [ω]
      rw [← Complex.exp_nat_mul]
      have harg : (t : ℂ) * (2 * Real.pi * Complex.I * (k.val : ℂ) / ((t + t : ℕ) : ℂ)) =
          (k.val : ℕ) * (Real.pi * Complex.I) := by
        have ht_ne : (t : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr ht_pos.ne'
        push_cast; field_simp [ht_ne]; ring
      rw [harg, Complex.exp_nat_mul, Complex.exp_pi_mul_I]
    rw [hgeom, pow_zero, hωt] at hsplit
    rw [hshift1, show t - 1 + 1 = t by omega, hshift2 _ _ (by omega),
      show t + t - (t - 1) = t + 1 by omega]
    linear_combination 2 * hsplit.symm
  · rw [ite_eq_right (Nat.not_even_iff_odd.mpr hm_odd)]
    obtain ⟨t, rfl⟩ := hm_odd
    rw [show (2 * t + 1 - 1) / 2 = t by omega]
    have hsplit : ∑ j ∈ Finset.range (2 * t + 1), ω ^ j =
        ω ^ 0 + (∑ h ∈ Finset.Ico 1 (t + 1), ω ^ h) +
          ∑ h ∈ Finset.Ico (t + 1) (2 * t + 1), ω ^ h := by
      have h01 : ∑ j ∈ Finset.Ico 0 1, ω ^ j = ω ^ 0 := by simp
      rw [Finset.range_eq_Ico,
        ← Finset.sum_Ico_consecutive (fun j ↦ ω ^ j) (by omega : 0 ≤ t + 1)
          (by omega : t + 1 ≤ 2 * t + 1),
        ← Finset.sum_Ico_consecutive (fun j ↦ ω ^ j) (by omega : 0 ≤ 1) (by omega : 1 ≤ t + 1),
        h01]
    rw [hgeom, pow_zero] at hsplit
    rw [hshift1, hshift2 _ _ (by omega), show 2 * t + 1 - t = t + 1 by omega]
    linear_combination 2 * hsplit.symm

/-- Complete classification of complex irreducible characters of `DihedralGroup m` ($m \ge 3$):
`χ` is an irreducible character if and only if it is one of the linear characters $\lambda_1$,
$\lambda_2$ (and $\lambda_3, \lambda_4$ when $m$ is even), or one of the degree-$2$ characters
$\psi_h$ ($0 < h$, $2h < m$). -/
theorem isIrreducibleCharacter_dihedralGroup_iff {m : ℕ} (hm : 3 ≤ m)
    (χ : DihedralGroup m → ℂ) :
    IsIrreducibleCharacter (DihedralGroup m) χ ↔
      χ = dihedralLinearChar1 m ∨
      χ = dihedralLinearChar2 m ∨
      (∃ he : Even m, χ = dihedralLinearChar3 he ∨ χ = dihedralLinearChar4 he) ∨
      (∃ h : ℕ, 0 < h ∧ 2 * h < m ∧ χ = dihedralTwoDimChar m h) := by
  have : NeZero m := ⟨by omega⟩
  let base : List (DihedralGroup m → ℂ) :=
    [(dihedralLinearChar1 m : DihedralGroup m → ℂ),
      (dihedralLinearChar2 m : DihedralGroup m → ℂ)] ++
      ((List.range ((m - 1) / 2)).map fun j ↦ dihedralTwoDimChar m (j + 1))
  have hmem_base_iff : ∀ ψ : DihedralGroup m → ℂ, ψ ∈ base ↔
      ψ = dihedralLinearChar1 m ∨ ψ = dihedralLinearChar2 m ∨
      ∃ h : ℕ, 0 < h ∧ 2 * h < m ∧ ψ = dihedralTwoDimChar m h := by
    intro ψ
    simp only [base, List.cons_append, List.nil_append, List.mem_cons, List.mem_map,
      List.mem_range]
    constructor
    · rintro (rfl | rfl | ⟨j, hj, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨j + 1, Nat.succ_pos j, by omega, rfl⟩)
    · rintro (rfl | rfl | ⟨h, hh0, hhm, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr ⟨h - 1, by omega, by rw [Nat.sub_add_cancel hh0]⟩)
  have hbase_sum : ∀ g : DihedralGroup m,
      (base.map fun ψ ↦ ψ 1 * ψ g).sum =
        dihedralLinearChar1 m 1 * dihedralLinearChar1 m g +
        dihedralLinearChar2 m 1 * dihedralLinearChar2 m g +
        ∑ j ∈ Finset.range ((m - 1) / 2),
          dihedralTwoDimChar m (j + 1) 1 * dihedralTwoDimChar m (j + 1) g := by
    intro g
    dsimp [base]
    simp only [List.map_cons, List.sum_cons, List.map_map]
    rw [← add_assoc]
    have hrange_sum : ∀ n : ℕ,
        ((List.range n).map fun j ↦
          dihedralTwoDimChar m (j + 1) 1 * dihedralTwoDimChar m (j + 1) g).sum =
        ∑ j ∈ Finset.range n,
          dihedralTwoDimChar m (j + 1) 1 * dihedralTwoDimChar m (j + 1) g := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        simp only [dihedralTwoDimChar_one] at ih
        simp [List.range_succ, Finset.sum_range_succ, ih]
    exact congrArg _ (hrange_sum _)
  constructor
  · intro hχ
    let listed : List (DihedralGroup m → ℂ) :=
      if he : Even m then dihedralLinearChar3 he :: dihedralLinearChar4 he :: base else base
    have hbase_irr : ∀ ψ ∈ base, IsIrreducibleCharacter (DihedralGroup m) ψ := by
      intro ψ hb
      rcases (hmem_base_iff ψ).mp hb with rfl | rfl | ⟨h, hh0, hhm, rfl⟩
      · exact IsIrreducibleCharacter.of_monoidHom _
      · exact IsIrreducibleCharacter.of_monoidHom _
      · exact isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm
    have hlisted_irr : ∀ ψ ∈ listed, IsIrreducibleCharacter (DihedralGroup m) ψ := by
      intro ψ hψ_mem
      by_cases he : Even m
      · simp only [listed, dite_eq_left he, List.mem_cons] at hψ_mem
        rcases hψ_mem with rfl | rfl | hb
        · exact IsIrreducibleCharacter.of_monoidHom _
        · exact IsIrreducibleCharacter.of_monoidHom _
        · exact hbase_irr ψ hb
      · simp only [listed, dite_eq_right he] at hψ_mem
        exact hbase_irr ψ hψ_mem
    have hlisted_sum : ∀ g : DihedralGroup m,
        (listed.map fun ψ ↦ ψ 1 * ψ g).sum = if g = 1 then (2 * m : ℂ) else 0 := by
      intro g
      cases g with
      | sr k =>
        rw [ite_eq_right (fun h ↦ by rw [DihedralGroup.one_def] at h; cases h)]
        by_cases he : Even m
        · simp only [listed, dite_eq_left he, List.map_cons, List.sum_cons, hbase_sum]
          rw [map_one, map_one, map_one, map_one, one_mul, one_mul, one_mul, one_mul,
            dihedralLinearChar3_sr, dihedralLinearChar4_sr, dihedralLinearChar1_apply,
            dihedralLinearChar2_sr]
          simp [dihedralTwoDimChar_sr]
        · simp only [listed, dite_eq_right he, hbase_sum]
          rw [map_one, map_one, one_mul, one_mul, dihedralLinearChar1_apply,
            dihedralLinearChar2_sr]
          simp [dihedralTwoDimChar_sr]
      | r k =>
        by_cases hk : k = 0
        · subst hk
          rw [ite_eq_left (DihedralGroup.r_zero : (DihedralGroup.r 0 : DihedralGroup m) = 1)]
          by_cases he : Even m
          · simp only [listed, dite_eq_left he, List.map_cons, List.sum_cons, hbase_sum,
              DihedralGroup.r_zero, map_one, mul_one, dihedralTwoDimChar_one, Finset.sum_const,
              Finset.card_range, nsmul_eq_mul]
            obtain ⟨t, rfl⟩ := he
            rw [show (t + t - 1) / 2 = t - 1 by omega, Nat.cast_sub (by omega : 1 ≤ t)]
            push_cast; ring
          · simp only [listed, dite_eq_right he, hbase_sum, DihedralGroup.r_zero, map_one,
              mul_one, dihedralTwoDimChar_one, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
            obtain ⟨t, rfl⟩ := Nat.not_even_iff_odd.mp he
            rw [show (2 * t + 1 - 1) / 2 = t by omega]
            push_cast; ring
        · have hrk_ne : (DihedralGroup.r k : DihedralGroup m) ≠ 1 := fun h ↦ hk (by cases h; rfl)
          rw [ite_eq_right hrk_ne]
          by_cases he : Even m
          · simp only [listed, dite_eq_left he, List.map_cons, List.sum_cons, hbase_sum,
              dihedralTwoDimChar_one]
            rw [map_one, map_one, map_one, map_one, one_mul, one_mul, one_mul, one_mul,
              dihedralLinearChar3_r, dihedralLinearChar4_r, dihedralLinearChar1_apply,
              dihedralLinearChar2_r, sum_two_mul_dihedralTwoDimChar_r hk, ite_eq_left he]
            ring
          · simp only [listed, dite_eq_right he, hbase_sum, dihedralTwoDimChar_one]
            rw [map_one, map_one, one_mul, one_mul, dihedralLinearChar1_apply,
              dihedralLinearChar2_r, sum_two_mul_dihedralTwoDimChar_r hk, ite_eq_right he]
            ring
    have hmem_listed : χ ∈ listed := by
      by_contra hnot
      have hzero_lhs :
          (listed.map fun ψ ↦ ψ 1 * ∑ g : DihedralGroup m, ψ g * star (χ g)).sum = 0 := by
        apply List.sum_eq_zero
        intro z hz
        obtain ⟨ψ, hψ_mem, rfl⟩ := List.mem_map.mp hz
        rw [sum_char_mul_star_eq_zero_of_ne (hlisted_irr ψ hψ_mem) hχ
          (fun h ↦ hnot (h ▸ hψ_mem)), mul_zero]
      have hswap :
          (listed.map fun ψ ↦ ψ 1 * ∑ g : DihedralGroup m, ψ g * star (χ g)).sum =
          ∑ g : DihedralGroup m, (listed.map fun ψ ↦ ψ 1 * ψ g).sum * star (χ g) := by
        induction listed with
        | nil => simp
        | cons a l ih =>
          simp only [List.map_cons, List.sum_cons]
          rw [ih, Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun g _ ↦ by ring
      rw [hswap] at hzero_lhs
      simp_rw [hlisted_sum] at hzero_lhs
      simp only [ite_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte] at hzero_lhs
      obtain ⟨d, hd, hχ1⟩ := hχ.exists_nat_degree
      rw [hχ1] at hzero_lhs
      have hzero_nat : 2 * m * d = 0 := by exact_mod_cast hzero_lhs
      rcases mul_eq_zero.mp hzero_nat with hm2 | rfl
      · omega
      · exact hd.ne' rfl
    have hfrom_base : χ ∈ base →
        χ = dihedralLinearChar1 m ∨ χ = dihedralLinearChar2 m ∨
        (∃ he : Even m, χ = dihedralLinearChar3 he ∨ χ = dihedralLinearChar4 he) ∨
        ∃ h : ℕ, 0 < h ∧ 2 * h < m ∧ χ = dihedralTwoDimChar m h := by
      intro hb
      rcases (hmem_base_iff χ).mp hb with rfl | rfl | h2
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr h2))
    by_cases he : Even m
    · simp only [listed, dite_eq_left he, List.mem_cons] at hmem_listed
      rcases hmem_listed with rfl | rfl | hb
      · exact Or.inr (Or.inr (Or.inl ⟨he, Or.inl rfl⟩))
      · exact Or.inr (Or.inr (Or.inl ⟨he, Or.inr rfl⟩))
      · exact hfrom_base hb
    · simp only [listed, dite_eq_right he] at hmem_listed
      exact hfrom_base hmem_listed
  · rintro (rfl | rfl | ⟨he, rfl | rfl⟩ | ⟨h, hh0, hhm, rfl⟩)
    · exact IsIrreducibleCharacter.of_monoidHom _
    · exact IsIrreducibleCharacter.of_monoidHom _
    · exact IsIrreducibleCharacter.of_monoidHom _
    · exact IsIrreducibleCharacter.of_monoidHom _
    · exact isIrreducibleCharacter_dihedralTwoDimChar hh0 hhm

end DihedralCharacters

end

end Papers.arxiv_2304_13990
