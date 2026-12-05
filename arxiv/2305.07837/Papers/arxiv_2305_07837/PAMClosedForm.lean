module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liqun Qi, Rui Yan, Ziyan Luo, Hong Yan,
   Gaohang Yu, "Variable T-Product and Zero-Padding Tensor Completion with Applications",
   arXiv:2305.07837, https://arxiv.org/abs/2305.07837. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_07837.OptimizationModel

/-!
# Tensor Transpose, Adjoints, and PAM Closed-Form Updates

Formalization of the third-order tensor transpose, adjoint identities, and exact closed-form
normal-equation analysis for the PAM `X`- and `Y`-subproblems in Section 3.4 of Qi, Yan, Luo,
Yan, and Yu (`arXiv:2305.07837`), together with explicit counterexamples when `v > p`.

## Main declarations

* `tensor3Transpose`, `tensor3Id`, `varTProd_tensor3Id`, `tensor3Id_varTProd`.
* `tensor3Inner_tProd_left`, `tensor3Inner_tProd_right`, `bijective_tProd_gramRight`,
  `bijective_tProd_gramLeft`.
* `isMin_pamXSubObj_iff_tProd_eq`, `isMin_pamYSubObj_iff_tProd_eq`,
  `erratum_pamX_eq3_false`, `erratum_pamY_eq4_false`.

## Formalization Notes

* PAM `X`/`Y` updates `(3)` and `(4)` hold at `v = p` (`isMin_pamXSubObj_iff_tProd_eq`,
  `isMin_pamYSubObj_iff_tProd_eq`) but fail for `v > p` (`erratum_pamX_eq3_false`,
  `erratum_pamY_eq4_false`).
-/

@[expose] public section

open scoped BigOperators Matrix

namespace Papers.arxiv_2305_07837

/-! ### Section 3.4d: Tensor Transpose, Adjoints, and PAM Closed-Form Updates -/

section PAMClosedForm

/-- Conjugate/tubal transpose `A*` of a real third-order tensor `A`. -/
def tensor3Transpose {m n p : ℕ} (A : RealTensor3 m n p) : RealTensor3 n m p :=
  fun i j ↦ tubalTranspose (tubalScalar A j i)

/-- Definitional formula for `tensor3Transpose`. -/
theorem tensor3Transpose_def {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3Transpose A = fun i j ↦ tubalTranspose (tubalScalar A j i) := rfl

/-- Pointwise entry evaluation of `tensor3Transpose`. -/
@[simp, grind =] theorem tensor3Transpose_apply {m n p : ℕ} (A : RealTensor3 m n p) (i : Fin n)
    (j : Fin m) (k : Fin p) : tensor3Transpose A i j k = tubalTranspose (tubalScalar A j i) k := rfl

/-- Involution `(A*)* = A` for `tensor3Transpose`. -/
@[simp] theorem tensor3Transpose_tensor3Transpose {m n p : ℕ} (A : RealTensor3 m n p) :
    tensor3Transpose (tensor3Transpose A) = A := by
  ext i j k; rw [tensor3Transpose_apply]
  have h : tubalScalar (tensor3Transpose A) j i = tubalTranspose (tubalScalar A i j) := rfl
  rw [h, tubalTranspose_tubalTranspose, tubalScalar_apply]

/-- Zero preservation for `tensor3Transpose`. -/
@[simp] theorem tensor3Transpose_zero (m n p : ℕ) :
    tensor3Transpose (0 : RealTensor3 m n p) = 0 := by
  ext i j k; simp [tensor3Transpose_apply, tubalTranspose_def]

/-- Third-order identity tensor `I_{q,p}` with diagonal tubal entries `tubalId p`. -/
def tensor3Id (q p : ℕ) [NeZero p] : RealTensor3 q q p :=
  fun i j ↦ if i = j then tubalId p else 0

/-- Definitional formula for `tensor3Id`. -/
theorem tensor3Id_def (q p : ℕ) [NeZero p] :
    tensor3Id q p = fun i j ↦ if i = j then tubalId p else 0 := rfl

/-- Pointwise entry evaluation of `tensor3Id`. -/
@[simp, grind =] theorem tensor3Id_apply (q p : ℕ) [NeZero p] (i j : Fin q) (k : Fin p) :
    tensor3Id q p i j k = if i = j then tubalId p k else 0 := by
  by_cases h : i = j <;> simp [tensor3Id_def, h]

/-- Right unit law `A *_v tensor3Id n p = A` when `p ≤ v`. -/
theorem varTProd_tensor3Id {v m n p : ℕ} [NeZero p] (hpv : p ≤ v)
    (A : RealTensor3 m n p) : varTProd v A (tensor3Id n p) = A := by
  ext i j k; rw [varTProd_apply, Finset.sum_eq_single j]
  · have hj : tubalScalar (tensor3Id n p) j j = tubalId p := by ext t; simp
    rw [hj, varVecProd_tubalId hpv, tubalScalar_apply]
  · intro l _ hl
    have h0 : tubalScalar (tensor3Id n p) l j = 0 := by ext t; simp [hl]
    rw [h0, varVecProd_zero_right, Pi.zero_apply]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- Left unit law `tensor3Id m p *_v A = A` when `p ≤ v`. -/
theorem tensor3Id_varTProd {v m n p : ℕ} [NeZero p] (hpv : p ≤ v)
    (A : RealTensor3 m n p) : varTProd v (tensor3Id m p) A = A := by
  ext i j k; rw [varTProd_apply, Finset.sum_eq_single i]
  · have hi : tubalScalar (tensor3Id m p) i i = tubalId p := by ext t; simp
    rw [hi, tubalId_varVecProd hpv, tubalScalar_apply]
  · intro l _ hl
    have h0 : tubalScalar (tensor3Id m p) i l = 0 := by ext t; simp [hl.symm]
    rw [h0, varVecProd_zero_left, Pi.zero_apply]
  · intro h; exact absurd (Finset.mem_univ i) h

/-- Tubal index reversal involution on `Fin p`. -/
def tubalRevOp (p : ℕ) (k : Fin p) : Fin p :=
  if _ : k.1 = 0 then ⟨0, Nat.zero_lt_of_lt k.isLt⟩ else ⟨p - k.1, by omega⟩

private lemma tubalRevOp_involutive {p : ℕ} (k : Fin p) :
    tubalRevOp p (tubalRevOp p k) = k := by
  by_cases hk : k.1 = 0
  · simp [tubalRevOp, hk, Fin.ext_iff]
  · have hne : (⟨p - k.1, by omega⟩ : Fin p).1 ≠ 0 := by dsimp; have := k.isLt; omega
    simp [tubalRevOp, hk, hne, Fin.ext_iff]; have := k.isLt; omega

private def tubalRevEquivOp (p : ℕ) : Fin p ≃ Fin p :=
  ⟨tubalRevOp p, tubalRevOp p, tubalRevOp_involutive, tubalRevOp_involutive⟩

/-- Pointwise formula for `tubalTranspose` via `tubalRevOp`. -/
theorem tubalTranspose_eq_revOp {p : ℕ} (a : Fin p → ℝ) (k : Fin p) :
    tubalTranspose a k = a (tubalRevOp p k) := by
  by_cases hk : k.1 = 0
  · have hk0 : k = ⟨0, Nat.zero_lt_of_lt k.isLt⟩ := Fin.ext hk
    rw [hk0, tubalTranspose_zero]; simp [tubalRevOp]
  · rw [tubalTranspose_apply_ne_zero _ hk]; simp [tubalRevOp, hk]

private lemma mod_add_iff_revOp {p : ℕ} (x y k : Fin p) :
    (x.1 + y.1) % p = k.1 ↔ (k.1 + (tubalRevOp p y).1) % p = x.1 := by
  have hx : x.1 % p = x.1 := Nat.mod_eq_of_lt x.isLt
  have hk : k.1 % p = k.1 := Nat.mod_eq_of_lt k.isLt
  by_cases hy : y.1 = 0
  · simp [tubalRevOp, hy, hx, hk, eq_comm]
  · have hrev : (tubalRevOp p y).1 = p - y.1 := by simp [tubalRevOp, hy]
    rw [hrev]; have hy_lt := y.isLt; have hx_lt := x.isLt; have hk_lt := k.isLt
    constructor <;> intro h
    · have hsum : (k.1 + (p - y.1)) % p = ((x.1 + y.1) % p + (p - y.1)) % p := by rw [h]
      rw [hsum, Nat.mod_add_mod, show x.1 + y.1 + (p - y.1) = x.1 + p by omega,
        Nat.add_mod_right, hx]
    · have hsum : (x.1 + y.1) % p = ((k.1 + (p - y.1)) % p + y.1) % p := by rw [h]
      rw [hsum, Nat.mod_add_mod, show k.1 + (p - y.1) + y.1 = k.1 + p by omega,
        Nat.add_mod_right, hk]

private lemma tubal_conv_sum_ite_eq_rev {p : ℕ} (f : Fin p → Fin p → ℝ → ℝ) (b : Fin p → ℝ) :
    ∑ k : Fin p, ∑ x : Fin p, ∑ y : Fin p,
        (if (x.1 + y.1) % p = k.1 then f x k (b y) else 0) =
      ∑ x : Fin p, ∑ k : Fin p, ∑ z : Fin p,
        (if (k.1 + z.1) % p = x.1 then f x k (tubalTranspose b z) else 0) := by
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
  refine Fintype.sum_equiv (tubalRevEquivOp p) _
    (fun z ↦ if (k.1 + z.1) % p = x.1 then f x k (tubalTranspose b z) else 0) fun y ↦ ?_
  have hr := mod_add_iff_revOp x y k
  dsimp [tubalRevEquivOp]; rw [tubalTranspose_eq_revOp, tubalRevOp_involutive]
  by_cases hc : (x.1 + y.1) % p = k.1
  · simp [hc, hr.mp hc]
  · simp [hc, mt hr.mpr hc]

/-- Left adjoint identity for the classical T-product: `⟨A * B, C⟩ = ⟨A, C * B*⟩`. -/
theorem tensor3Inner_tProd_left {m q n p : ℕ} (A : RealTensor3 m q p) (B : RealTensor3 q n p)
    (C : RealTensor3 m n p) :
    tensor3Inner (tProd A B) C = tensor3Inner A (tProd C (tensor3Transpose B)) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · simp [tensor3Inner_def]
  · simp only [tensor3Inner_def, tProd_def, varTProd_apply, varVecProd_apply_of_le hp le_rfl,
      tubalScalar_apply, tensor3Transpose_apply]
    simp_rw [Finset.sum_mul, Finset.mul_sum, ite_mul, mul_ite, zero_mul, mul_zero]
    calc ∑ i : Fin m, ∑ j : Fin n, ∑ k : Fin p, ∑ l : Fin q, ∑ x : Fin p, ∑ y : Fin p,
            (if (x.1 + y.1) % p = k.1 then (A i l x * B l j y) * C i j k else 0)
        = ∑ i : Fin m, ∑ l : Fin q, ∑ j : Fin n, ∑ k : Fin p, ∑ x : Fin p, ∑ y : Fin p,
            (if (x.1 + y.1) % p = k.1 then A i l x * (C i j k * B l j y) else 0) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [show (∑ j : Fin n, ∑ k : Fin p, ∑ l : Fin q, ∑ x : Fin p, ∑ y : Fin p,
                if (x.1 + y.1) % p = k.1 then (A i l x * B l j y) * C i j k else 0) =
                ∑ j : Fin n, ∑ l : Fin q, ∑ k : Fin p, ∑ x : Fin p, ∑ y : Fin p,
                if (x.1 + y.1) % p = k.1 then (A i l x * B l j y) * C i j k else 0 from
              Finset.sum_congr rfl fun j _ ↦ Finset.sum_comm, Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun j _ ↦
              Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun x _ ↦
              Finset.sum_congr rfl fun y _ ↦ ?_; split_ifs <;> ring
      _ = ∑ i : Fin m, ∑ l : Fin q, ∑ j : Fin n, ∑ x : Fin p, ∑ k : Fin p, ∑ z : Fin p,
            (if (k.1 + z.1) % p = x.1 then
              A i l x * (C i j k * tubalTranspose (tubalScalar B l j) z) else 0) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦
              Finset.sum_congr rfl fun j _ ↦
              tubal_conv_sum_ite_eq_rev (fun x k r ↦ A i l x * (C i j k * r)) _
      _ = _ := Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun l _ ↦ Finset.sum_comm

private lemma tensor3Inner_tensor3Transpose {m n p : ℕ} (X Y : RealTensor3 m n p) :
    tensor3Inner (tensor3Transpose X) (tensor3Transpose Y) = tensor3Inner X Y := by
  simp only [tensor3Inner_def, tensor3Transpose_apply, tubalTranspose_eq_revOp, tubalScalar_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦
    Fintype.sum_equiv (tubalRevEquivOp p) _ _ fun _ ↦ rfl

private lemma tensor3Transpose_tProd {m q n p : ℕ} (A : RealTensor3 m q p)
    (B : RealTensor3 q n p) :
    tensor3Transpose (tProd A B) = tProd (tensor3Transpose B) (tensor3Transpose A) := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · ext i j k; exact k.elim0
  · ext j i k
    simp only [tensor3Transpose_apply, tubalTranspose_eq_revOp, tubalScalar_apply, tProd_def,
      varTProd_apply, varVecProd_apply_of_le hp le_rfl]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [Finset.sum_comm]
    refine Fintype.sum_equiv (tubalRevEquivOp p) _ _ fun y ↦ ?_
    refine Fintype.sum_equiv (tubalRevEquivOp p) _ _ fun x ↦ ?_
    dsimp [tubalRevEquivOp]
    have h1 : (x.1 + y.1) % p = (tubalRevOp p k).1 ↔
        ((tubalRevOp p y).1 + (tubalRevOp p x).1) % p = k.1 := by
      rw [add_comm x.1 y.1, mod_add_iff_revOp y x (tubalRevOp p k), add_comm,
        ← mod_add_iff_revOp y k (tubalRevOp p x), add_comm,
        mod_add_iff_revOp k y (tubalRevOp p x), add_comm]
    by_cases hc : (x.1 + y.1) % p = (tubalRevOp p k).1
    · simp [hc, h1.mp hc, tubalRevOp_involutive, mul_comm]
    · simp [hc, mt h1.mpr hc]

/-- Right adjoint identity for the classical T-product: `⟨A * B, C⟩ = ⟨B, A* * C⟩`. -/
theorem tensor3Inner_tProd_right {m q n p : ℕ} (A : RealTensor3 m q p) (B : RealTensor3 q n p)
    (C : RealTensor3 m n p) :
    tensor3Inner (tProd A B) C = tensor3Inner B (tProd (tensor3Transpose A) C) := by
  rw [← tensor3Inner_tensor3Transpose (tProd A B) C, tensor3Transpose_tProd,
    tensor3Inner_tProd_left, ← tensor3Transpose_tProd, tensor3Inner_tensor3Transpose]

/-- Left additivity of `tensor3Inner`. -/
theorem tensor3Inner_add_left {m n p : ℕ} (A B C : RealTensor3 m n p) :
    tensor3Inner (A + B) C = tensor3Inner A C + tensor3Inner B C := by
  simp only [tensor3Inner_def, Pi.add_apply, add_mul, Finset.sum_add_distrib]

/-- Left scalar homogeneity of `tensor3Inner`. -/
theorem tensor3Inner_smul_left {m n p : ℕ} (s : ℝ) (A B : RealTensor3 m n p) :
    tensor3Inner (s • A) B = s * tensor3Inner A B := by
  simp only [tensor3Inner_def, Pi.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]

/-- Polarization expansion of `tensor3FrobSq (A + B)`. -/
theorem tensor3FrobSq_add_eq {m n p : ℕ} (A B : RealTensor3 m n p) :
    tensor3FrobSq (A + B) = tensor3FrobSq A + 2 * tensor3Inner A B + tensor3FrobSq B := by
  rw [tensor3FrobSq_eq_tensorInner_self, tensor3Inner_add_left, tensor3Inner_comm A,
    tensor3Inner_comm B, tensor3Inner_add_left, tensor3Inner_add_left, tensor3Inner_comm B A,
    ← tensor3FrobSq_eq_tensorInner_self, ← tensor3FrobSq_eq_tensorInner_self]; ring

private lemma tProd_add_left {m q n p : ℕ} (A₁ A₂ : RealTensor3 m q p) (B : RealTensor3 q n p) :
    tProd (A₁ + A₂) B = tProd A₁ B + tProd A₂ B := by
  rw [tProd_def, varTProd_add_left, ← tProd_def, ← tProd_def]

private lemma tProd_add_right {m q n p : ℕ} (A : RealTensor3 m q p) (B₁ B₂ : RealTensor3 q n p) :
    tProd A (B₁ + B₂) = tProd A B₁ + tProd A B₂ := by
  rw [tProd_def, varTProd_add_right, ← tProd_def, ← tProd_def]

private lemma tProd_smul_left {m q n p : ℕ} (s : ℝ) (A : RealTensor3 m q p)
    (B : RealTensor3 q n p) : tProd (s • A) B = s • tProd A B := by
  rw [tProd_def, varTProd_smul_left, ← tProd_def]

private lemma tProd_smul_right {m q n p : ℕ} (s : ℝ) (A : RealTensor3 m q p)
    (B : RealTensor3 q n p) : tProd A (s • B) = s • tProd A B := by
  rw [tProd_def, varTProd_smul_right, ← tProd_def]

private lemma tProd_sub_left {m q n p : ℕ} (A₁ A₂ : RealTensor3 m q p) (B : RealTensor3 q n p) :
    tProd (A₁ - A₂) B = tProd A₁ B - tProd A₂ B := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ A₂, tProd_add_left, tProd_smul_left, neg_one_smul,
    ← sub_eq_add_neg]

private lemma tProd_sub_right {m q n p : ℕ} (A : RealTensor3 m q p) (B₁ B₂ : RealTensor3 q n p) :
    tProd A (B₁ - B₂) = tProd A B₁ - tProd A B₂ := by
  rw [sub_eq_add_neg, ← neg_one_smul ℝ B₂, tProd_add_right, tProd_smul_right, neg_one_smul,
    ← sub_eq_add_neg]

private lemma tProd_tensor3Id {m n p : ℕ} [NeZero p] (A : RealTensor3 m n p) :
    tProd A (tensor3Id n p) = A := by rw [tProd_def, varTProd_tensor3Id le_rfl]

private lemma tensor3Id_tProd {m n p : ℕ} [NeZero p] (A : RealTensor3 m n p) :
    tProd (tensor3Id m p) A = A := by rw [tProd_def, tensor3Id_varTProd le_rfl]

private lemma tProd_assoc {m q r n p : ℕ} [NeZero p] (A : RealTensor3 m q p)
    (B : RealTensor3 q r p) (C : RealTensor3 r n p) :
    tProd (tProd A B) C = tProd A (tProd B C) := by
  simpa only [tProd_def] using varTProd_assoc (NeZero.pos p) (Or.inl rfl) A B C

private lemma bijective_of_inner_pos {a b c : ℕ} (T : RealTensor3 a b c →ₗ[ℝ] RealTensor3 a b c)
    (hpos : ∀ X : RealTensor3 a b c, X ≠ 0 → 0 < tensor3Inner (T X) X) :
    Function.Bijective T := by
  have hinj : Function.Injective T := by
    rw [injective_iff_map_eq_zero]; intro X hX; by_contra hne
    have hp := hpos X hne; rw [hX] at hp; simp [tensor3Inner_def] at hp
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Positive-definiteness identity for the normal operator of the PAM `X`-subproblem at `v = p`. -/
theorem tensor3Inner_tProd_gramRight {m q n p : ℕ} [NeZero p] (ρ₁ : ℝ)
    (X : RealTensor3 m q p) (Y : RealTensor3 q n p) :
    tensor3Inner (tProd X (tProd Y (tensor3Transpose Y) + ρ₁ • tensor3Id q p)) X =
      tensor3FrobSq (tProd X Y) + ρ₁ * tensor3FrobSq X := by
  rw [tProd_add_right, tProd_smul_right, tProd_tensor3Id, tensor3Inner_add_left,
    tensor3Inner_smul_left, ← tensor3FrobSq_eq_tensorInner_self, ← tProd_assoc,
    tensor3Inner_tProd_left, tensor3Transpose_tensor3Transpose, ← tensor3FrobSq_eq_tensorInner_self]

/-- Positive-definiteness of the PAM `X`-normal operator when `0 < ρ₁`. -/
theorem tensor3Inner_tProd_gramRight_pos {m q n p : ℕ} [NeZero p] {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    {X : RealTensor3 m q p} (hX : X ≠ 0) (Y : RealTensor3 q n p) :
    0 < tensor3Inner (tProd X (tProd Y (tensor3Transpose Y) + ρ₁ • tensor3Id q p)) X := by
  rw [tensor3Inner_tProd_gramRight]
  have h2 : 0 < tensor3FrobSq X :=
    lt_of_le_of_ne (tensor3FrobSq_nonneg X) (Ne.symm (mt (tensor3FrobSq_eq_zero_iff X).mp hX))
  nlinarith [tensor3FrobSq_nonneg (tProd X Y)]

/-- Bijectivity of `X ↦ X * (Y * Y* + ρ₁ I)` for `0 < ρ₁` and `0 < p`. -/
theorem bijective_tProd_gramRight {m q n p : ℕ} [NeZero p] {ρ₁ : ℝ} (hρ₁ : 0 < ρ₁)
    (Y : RealTensor3 q n p) :
    Function.Bijective (fun X : RealTensor3 m q p ↦
      tProd X (tProd Y (tensor3Transpose Y) + ρ₁ • tensor3Id q p)) :=
  bijective_of_inner_pos
    { toFun := fun X ↦ tProd X (tProd Y (tensor3Transpose Y) + ρ₁ • tensor3Id q p)
      map_add' := fun X₁ X₂ ↦ tProd_add_left X₁ X₂ _
      map_smul' := fun s X ↦ tProd_smul_left s X _ }
    fun _ hX ↦ tensor3Inner_tProd_gramRight_pos hρ₁ hX Y

/-- Positive-definiteness identity for the normal operator of the PAM `Y`-subproblem at `v = p`. -/
theorem tensor3Inner_tProd_gramLeft {m q n p : ℕ} [NeZero p] (ρ₂ : ℝ)
    (X : RealTensor3 m q p) (Y : RealTensor3 q n p) :
    tensor3Inner (tProd (tProd (tensor3Transpose X) X + ρ₂ • tensor3Id q p) Y) Y =
      tensor3FrobSq (tProd X Y) + ρ₂ * tensor3FrobSq Y := by
  rw [tProd_add_left, tProd_smul_left, tensor3Id_tProd, tensor3Inner_add_left,
    tensor3Inner_smul_left, ← tensor3FrobSq_eq_tensorInner_self, tProd_assoc,
    tensor3Inner_tProd_right, tensor3Transpose_tensor3Transpose,
    ← tensor3FrobSq_eq_tensorInner_self]

/-- Positive-definiteness of the PAM `Y`-normal operator when `0 < ρ₂`. -/
theorem tensor3Inner_tProd_gramLeft_pos {m q n p : ℕ} [NeZero p] {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (X : RealTensor3 m q p) {Y : RealTensor3 q n p} (hY : Y ≠ 0) :
    0 < tensor3Inner (tProd (tProd (tensor3Transpose X) X + ρ₂ • tensor3Id q p) Y) Y := by
  rw [tensor3Inner_tProd_gramLeft]
  have h2 : 0 < tensor3FrobSq Y :=
    lt_of_le_of_ne (tensor3FrobSq_nonneg Y) (Ne.symm (mt (tensor3FrobSq_eq_zero_iff Y).mp hY))
  nlinarith [tensor3FrobSq_nonneg (tProd X Y)]

/-- Bijectivity of `Y ↦ (X* * X + ρ₂ I) * Y` for `0 < ρ₂` and `0 < p`. -/
theorem bijective_tProd_gramLeft {m q n p : ℕ} [NeZero p] {ρ₂ : ℝ} (hρ₂ : 0 < ρ₂)
    (X : RealTensor3 m q p) :
    Function.Bijective (fun Y : RealTensor3 q n p ↦
      tProd (tProd (tensor3Transpose X) X + ρ₂ • tensor3Id q p) Y) :=
  bijective_of_inner_pos
    { toFun := fun Y ↦ tProd (tProd (tensor3Transpose X) X + ρ₂ • tensor3Id q p) Y
      map_add' := fun Y₁ Y₂ ↦ tProd_add_right _ Y₁ Y₂
      map_smul' := fun s Y ↦ tProd_smul_right s _ Y }
    fun _ hY ↦ tensor3Inner_tProd_gramLeft_pos hρ₂ X hY

/-- First-order optimality equivalence for strictly convex quadratic functionals. -/
theorem isMin_quad_pos_iff {a b c : ℕ} (F : RealTensor3 a b c → ℝ)
    (q : RealTensor3 a b c → ℝ) {ρ : ℝ} (hρ : 0 < ρ) (U E : RealTensor3 a b c)
    (hq_nn : ∀ H, 0 ≤ q H) (hq_smul : ∀ t : ℝ, q (t • E) = t ^ 2 * q E)
    (hdiff : ∀ H, F (U + H) - F U =
      tensor3Inner E H + q H + (ρ / 2 : ℝ) * tensor3FrobSq H) :
    (∀ Z, F U ≤ F Z) ↔ E = 0 := by
  constructor
  · intro hmin; by_contra hE
    have hEsq : 0 < tensor3FrobSq E :=
      lt_of_le_of_ne (tensor3FrobSq_nonneg E) (Ne.symm (mt (tensor3FrobSq_eq_zero_iff E).mp hE))
    let D : ℝ := q E + (ρ / 2 : ℝ) * tensor3FrobSq E
    have hD : 0 < D := by dsimp [D]; nlinarith [hq_nn E]
    let t : ℝ := - tensor3FrobSq E / (2 * D)
    have hle : 0 ≤ F (U + t • E) - F U := sub_nonneg.mpr (hmin _)
    have hsq : tensor3FrobSq (t • E) = t ^ 2 * tensor3FrobSq E := by
      simp only [tensor3FrobSq_def, Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
    rw [hdiff (t • E), tensor3Inner_comm, tensor3Inner_smul_left,
      ← tensor3FrobSq_eq_tensorInner_self, hq_smul, hsq] at hle
    have hcalc : t * tensor3FrobSq E + t ^ 2 * q E + (ρ / 2 : ℝ) * (t ^ 2 * tensor3FrobSq E) =
        -(tensor3FrobSq E) ^ 2 / (4 * D) := by dsimp [t]; field_simp [hD.ne']; dsimp [D]; ring
    have hneg : -(tensor3FrobSq E) ^ 2 / (4 * D) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_of_pos hEsq)) (by positivity)
    linarith
  · rintro rfl Z
    have hsub := hdiff (Z - U); rw [add_sub_cancel] at hsub
    have h0 : tensor3Inner (0 : RealTensor3 a b c) (Z - U) = 0 := by simp [tensor3Inner_def]
    rw [h0, zero_add] at hsub
    linarith [hq_nn (Z - U), mul_nonneg (by positivity : (0 : ℝ) ≤ ρ / 2)
      (tensor3FrobSq_nonneg (Z - U))]

/-- Exact normal-equation characterization of the PAM `X`-subproblem minimizer at `v = p`. -/
theorem isMin_pamXSubObj_iff_tProd_eq {m q n p : ℕ} [NeZero p] (α₁ α₂ : ℝ) {ρ₁ : ℝ}
    (hρ₁ : 0 < ρ₁) (Xk : RealTensor3 m q p) (Yk : RealTensor3 q n p)
    (Ck : RealTensor3 m n p) (Xstar : RealTensor3 m q p) :
    (∀ X : RealTensor3 m q p,
        pamXSubObj p α₁ α₂ ρ₁ Xk Yk Ck Xstar ≤ pamXSubObj p α₁ α₂ ρ₁ Xk Yk Ck X) ↔
      tProd Xstar (tProd Yk (tensor3Transpose Yk) + ρ₁ • tensor3Id q p) =
        ρ₁ • Xk + tProd Ck (tensor3Transpose Yk) := by
  let E := tProd Xstar (tProd Yk (tensor3Transpose Yk) + ρ₁ • tensor3Id q p) -
    (ρ₁ • Xk + tProd Ck (tensor3Transpose Yk))
  refine (isMin_quad_pos_iff (pamXSubObj p α₁ α₂ ρ₁ Xk Yk Ck)
    (fun H ↦ (1 / 2 : ℝ) * tensor3FrobSq (tProd H Yk)) hρ₁ Xstar E
    (fun H ↦ mul_nonneg (by positivity) (tensor3FrobSq_nonneg _))
    (fun t ↦ by rw [tProd_smul_left]; simp only [tensor3FrobSq_def, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring) fun H ↦ ?_).trans sub_eq_zero
  have hL : tProd (Xstar + H) Yk - Ck = (tProd Xstar Yk - Ck) + tProd H Yk := by
    rw [tProd_add_left]; abel
  have hR : (Xstar + H) - Xk = (Xstar - Xk) + H := by abel
  have hlin : tProd (tProd Xstar Yk - Ck) (tensor3Transpose Yk) + ρ₁ • (Xstar - Xk) = E := by
    dsimp [E]; rw [tProd_sub_left, smul_sub, tProd_add_right, tProd_smul_right, tProd_assoc,
      tProd_tensor3Id]; abel
  have hadj : tensor3Inner (tProd Xstar Yk - Ck) (tProd H Yk) +
      ρ₁ * tensor3Inner (Xstar - Xk) H = tensor3Inner E H := by
    rw [tensor3Inner_comm (tProd Xstar Yk - Ck) (tProd H Yk), tensor3Inner_tProd_left,
      tensor3Inner_comm H, ← hlin, tensor3Inner_add_left, tensor3Inner_smul_left]
  simp only [pamXSubObj_def, vtctfTVSmooth_def, ← tProd_def, hL, hR, tensor3FrobSq_add_eq]
  linarith [hadj]

/-- Exact normal-equation characterization of the PAM `Y`-subproblem minimizer at `v = p`. -/
theorem isMin_pamYSubObj_iff_tProd_eq {m q n p : ℕ} [NeZero p] (α₁ α₂ : ℝ) {ρ₂ : ℝ}
    (hρ₂ : 0 < ρ₂) (Xk1 : RealTensor3 m q p) (Yk : RealTensor3 q n p)
    (Ck : RealTensor3 m n p) (Ystar : RealTensor3 q n p) :
    (∀ Y : RealTensor3 q n p,
        pamYSubObj p α₁ α₂ ρ₂ Xk1 Yk Ck Ystar ≤ pamYSubObj p α₁ α₂ ρ₂ Xk1 Yk Ck Y) ↔
      tProd (tProd (tensor3Transpose Xk1) Xk1 + ρ₂ • tensor3Id q p) Ystar =
        tProd (tensor3Transpose Xk1) Ck + ρ₂ • Yk := by
  let E := tProd (tProd (tensor3Transpose Xk1) Xk1 + ρ₂ • tensor3Id q p) Ystar -
    (tProd (tensor3Transpose Xk1) Ck + ρ₂ • Yk)
  refine (isMin_quad_pos_iff (pamYSubObj p α₁ α₂ ρ₂ Xk1 Yk Ck)
    (fun H ↦ (1 / 2 : ℝ) * tensor3FrobSq (tProd Xk1 H)) hρ₂ Ystar E
    (fun H ↦ mul_nonneg (by positivity) (tensor3FrobSq_nonneg _))
    (fun t ↦ by rw [tProd_smul_right]; simp only [tensor3FrobSq_def, Pi.smul_apply,
      smul_eq_mul, mul_pow, ← Finset.mul_sum]; ring) fun H ↦ ?_).trans sub_eq_zero
  have hL : tProd Xk1 (Ystar + H) - Ck = (tProd Xk1 Ystar - Ck) + tProd Xk1 H := by
    rw [tProd_add_right]; abel
  have hR : (Ystar + H) - Yk = (Ystar - Yk) + H := by abel
  have hlin : tProd (tensor3Transpose Xk1) (tProd Xk1 Ystar - Ck) + ρ₂ • (Ystar - Yk) = E := by
    dsimp [E]; rw [tProd_sub_right, smul_sub, tProd_add_left, tProd_smul_left, ← tProd_assoc,
      tensor3Id_tProd]; abel
  have hadj : tensor3Inner (tProd Xk1 Ystar - Ck) (tProd Xk1 H) +
      ρ₂ * tensor3Inner (Ystar - Yk) H = tensor3Inner E H := by
    rw [tensor3Inner_comm (tProd Xk1 Ystar - Ck) (tProd Xk1 H), tensor3Inner_tProd_right,
      tensor3Inner_comm H, ← hlin, tensor3Inner_add_left, tensor3Inner_smul_left]
  simp only [pamYSubObj_def, vtctfTVSmooth_def, ← tProd_def, hL, hR, tensor3FrobSq_add_eq]
  linarith [hadj]

/-- Erratum counterexample showing that the PAM `X`-update formula fails for `v > p`. -/
theorem erratum_pamX_eq3_false :
    let Xk : RealTensor3 1 1 2 := 0
    let Yk : RealTensor3 1 1 2 := fun _ _ ↦ ![0, 1]
    let Ck : RealTensor3 1 1 2 := fun _ _ ↦ ![0, 1]
    let Xstar : RealTensor3 1 1 2 := fun _ _ ↦ ![1 / 2, 0]
    (∀ X : RealTensor3 1 1 2,
        pamXSubObj 3 0 0 1 Xk Yk Ck Xstar ≤ pamXSubObj 3 0 0 1 Xk Yk Ck X) ∧
      ((1 : ℝ) • Xk + varTProd 3 Ck (tensor3Transpose Yk) = 0) ∧
      varTProd 3 Xstar (varTProd 3 Yk (tensor3Transpose Yk) + (1 : ℝ) • tensor3Id 1 2) ≠
        (1 : ℝ) • Xk + varTProd 3 Ck (tensor3Transpose Yk) ∧
      (0 : RealTensor3 1 1 2) ≠ Xstar := by
  intro Xk Yk Ck Xstar
  have hprod (A : RealTensor3 1 1 2) :
      varTProd 3 A Yk = fun _ _ k ↦ if k.1 = 0 then 0 else A 0 0 0 := by
    ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [varTProd_apply, varVecProd_apply, Yk, Fin.sum_univ_two]
  have hobj (A : RealTensor3 1 1 2) : pamXSubObj 3 0 0 1 Xk Yk Ck A =
      (A 0 0 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * (A 0 0 1) ^ 2 + 1 / 4 := by
    rw [pamXSubObj_def, vtctfTVSmooth_def, hprod A]
    simp [tensor3FrobSq_def, Fin.sum_univ_two, Xk, Ck]; ring
  have hty : tensor3Transpose Yk = Yk := by
    ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [tensor3Transpose_apply, tubalTranspose_def, Yk]
  have hrhs : (1 : ℝ) • Xk + varTProd 3 Ck (tensor3Transpose Yk) = 0 := by
    rw [hty]; ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [Xk, Ck, Yk, varTProd_apply, varVecProd_apply, Fin.sum_univ_two]
  have hyy : varTProd 3 Yk (tensor3Transpose Yk) = 0 := by
    rw [hty]; ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [Yk, varTProd_apply, varVecProd_apply, Fin.sum_univ_two]
  have hne : Xstar ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrFun h0 0) 0) 0; simp [Xstar] at h
  refine ⟨fun X ↦ by
    rw [hobj Xstar, hobj X, show Xstar 0 0 0 = 1 / 2 from rfl, show Xstar 0 0 1 = 0 from rfl]
    nlinarith [sq_nonneg (X 0 0 0 - 1 / 2), sq_nonneg (X 0 0 1)], hrhs, ?_, hne.symm⟩
  rw [hyy, zero_add, one_smul, varTProd_tensor3Id (by decide), one_smul, zero_add]; exact hne

/-- Erratum counterexample showing that the PAM `Y`-update formula fails for `v > p`. -/
theorem erratum_pamY_eq4_false :
    let Xk1 : RealTensor3 1 1 2 := fun _ _ ↦ ![0, 1]
    let Yk : RealTensor3 1 1 2 := 0
    let Ck : RealTensor3 1 1 2 := fun _ _ ↦ ![0, 1]
    let Ystar : RealTensor3 1 1 2 := fun _ _ ↦ ![1 / 2, 0]
    (∀ Y : RealTensor3 1 1 2,
        pamYSubObj 3 0 0 1 Xk1 Yk Ck Ystar ≤ pamYSubObj 3 0 0 1 Xk1 Yk Ck Y) ∧
      (varTProd 3 (tensor3Transpose Xk1) Ck + (1 : ℝ) • Yk = 0) ∧
      varTProd 3 (varTProd 3 (tensor3Transpose Xk1) Xk1 + (1 : ℝ) • tensor3Id 1 2) Ystar ≠
        varTProd 3 (tensor3Transpose Xk1) Ck + (1 : ℝ) • Yk ∧
      (0 : RealTensor3 1 1 2) ≠ Ystar := by
  intro Xk1 Yk Ck Ystar
  have hprod (A : RealTensor3 1 1 2) :
      varTProd 3 Xk1 A = fun _ _ k ↦ if k.1 = 0 then 0 else A 0 0 0 := by
    ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [varTProd_apply, varVecProd_apply, Xk1, Fin.sum_univ_two]
  have hobj (A : RealTensor3 1 1 2) : pamYSubObj 3 0 0 1 Xk1 Yk Ck A =
      (A 0 0 0 - 1 / 2) ^ 2 + (1 / 2 : ℝ) * (A 0 0 1) ^ 2 + 1 / 4 := by
    rw [pamYSubObj_def, vtctfTVSmooth_def, hprod A]
    simp [tensor3FrobSq_def, Fin.sum_univ_two, Yk, Ck]; ring
  have htx : tensor3Transpose Xk1 = Xk1 := by
    ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [tensor3Transpose_apply, tubalTranspose_def, Xk1]
  have hrhs : varTProd 3 (tensor3Transpose Xk1) Ck + (1 : ℝ) • Yk = 0 := by
    rw [htx]; ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [Xk1, Ck, Yk, varTProd_apply, varVecProd_apply, Fin.sum_univ_two]
  have hxx : varTProd 3 (tensor3Transpose Xk1) Xk1 = 0 := by
    rw [htx]; ext i j k; fin_cases i; fin_cases j; fin_cases k <;>
      simp [Xk1, varTProd_apply, varVecProd_apply, Fin.sum_univ_two]
  have hne : Ystar ≠ 0 := fun h0 ↦ by
    have h := congrFun (congrFun (congrFun h0 0) 0) 0; simp [Ystar] at h
  refine ⟨fun Y ↦ by
    rw [hobj Ystar, hobj Y, show Ystar 0 0 0 = 1 / 2 from rfl, show Ystar 0 0 1 = 0 from rfl]
    nlinarith [sq_nonneg (Y 0 0 0 - 1 / 2), sq_nonneg (Y 0 0 1)], hrhs, ?_, hne.symm⟩
  rw [hxx, zero_add, one_smul, tensor3Id_varTProd (by decide), zero_add, one_smul]; exact hne

end PAMClosedForm


end Papers.arxiv_2305_07837
