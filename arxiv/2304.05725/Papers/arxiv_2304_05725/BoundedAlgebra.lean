module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2304_05725.BoundedElements

/-!
# Section 4.4: Normed *-Algebra Structure on `A^ℳ_b` (Theorem 4.16)

This module proves Theorem 4.16 (`thm: normed *-algebra`, `main.tex:709-724`) of Bellomonte and
Trapani (`arXiv:2304.05725`): when `(A, A₀)` is a quasi \*-algebra with a sufficient family
`ℳ ⊆ ℐ_{A₀}(A)` satisfying condition `(C)`, the space `A^ℳ_b` of `ℳ`-bounded elements is a normed
\*-algebra (satisfying the C\*-identity) under the weak multiplication `◇` and the norm
`‖·‖^ℳ_b`.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-- The `ℂ`-submodule `A^ℳ_b` of `ℳ`-bounded elements of `A` (`main.tex:645, 711`). -/
def bddsSubmodule [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) : Submodule ℂ A where
  carrier := bdds (A₀ := A₀) M
  add_mem' ha hb := isMBounded_add ha hb
  zero_mem' := isMBounded_zero M
  smul_mem' c _ ha := isMBounded_smul ha c

@[simp]
theorem mem_bddsSubmodule_iff [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} {a : A} :
    a ∈ bddsSubmodule (A₀ := A₀) M ↔ IsMBounded (A₀ := A₀) M a := by rfl

/-- Involution on `A^ℳ_b` when `ℳ ⊆ 𝒬_{A₀}(A)` (Lemma 4.3(i), `main.tex:560`). -/
def bddsStar [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a : bddsSubmodule (A₀ := A₀) M) :
    bddsSubmodule (A₀ := A₀) M :=
  ⟨star (a : A), isMBounded_star hM a.2⟩

@[simp]
theorem coe_bddsStar [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a : bddsSubmodule (A₀ := A₀) M) :
    ((bddsStar hM a : bddsSubmodule (A₀ := A₀) M) : A) = star (a : A) := by rfl

@[simp]
theorem bddsStar_bddsStar [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a : bddsSubmodule (A₀ := A₀) M) :
    bddsStar hM (bddsStar hM a) = a := by
  ext
  simp

theorem bddsStar_add [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (a b : bddsSubmodule (A₀ := A₀) M) :
    bddsStar hM (a + b) = bddsStar hM a + bddsStar hM b := by
  ext
  simp

theorem bddsStar_smul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (c : ℂ) (a : bddsSubmodule (A₀ := A₀) M) :
    bddsStar hM (c • a) = star c • bddsStar hM a := by
  ext
  simp

/-- The norm `‖·‖^ℳ_b` on `A^ℳ_b` (`main.tex:711`). -/
noncomputable def bddsNorm [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (a : bddsSubmodule (A₀ := A₀) M) : ℝ :=
  mBoundNorm (A₀ := A₀) M (a : A)

@[simp]
theorem bddsNorm_coe [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (a : bddsSubmodule (A₀ := A₀) M) :
    bddsNorm a = mBoundNorm (A₀ := A₀) M (a : A) := by rfl

/-- Total weak multiplication `a ◇ b` on `A^ℳ_b` under `ℳ ⊆ ℐ_{A₀}(A)` and condition `(C)`
(Theorem 4.16, `main.tex:706-724`). -/
noncomputable def bddsWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b : bddsSubmodule (A₀ := A₀) M) : bddsSubmodule (A₀ := A₀) M :=
  ⟨(hC a.1 a.2 b.1 b.2).choose,
    isMBounded_of_isWeakMul hM a.2 b.2 (hC a.1 a.2 b.1 b.2).choose_spec.1⟩

/-- `bddsWeakMul` satisfies the weak multiplication relation `IsWeakMul M a b (a ◇ b)`. -/
theorem isWeakMul_bddsWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b : bddsSubmodule (A₀ := A₀) M) :
    IsWeakMul (A₀ := A₀) M (a : A) (b : A) (bddsWeakMul hM hC a b : A) :=
  (hC a.1 a.2 b.1 b.2).choose_spec.1

/-- Uniqueness characterization of `bddsWeakMul`: any `c ∈ A^ℳ_b` satisfying `IsWeakMul M a b c`
is equal to `bddsWeakMul hM hC a b`. -/
theorem bddsWeakMul_eq_of_isWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    {a b c : bddsSubmodule (A₀ := A₀) M}
    (hc : IsWeakMul (A₀ := A₀) M (a : A) (b : A) (c : A)) :
    bddsWeakMul hM hC a b = c := by
  ext
  exact ((hC a.1 a.2 b.1 b.2).choose_spec.2 c.1 hc).symm

@[simp]
theorem bddsWeakMul_zero_left [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (b : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC 0 b = 0 := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ _ x y
  simp

@[simp]
theorem bddsWeakMul_zero_right [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC a 0 = 0 := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ _ x y
  simp

/-- Left distributivity `(a₁ + a₂) ◇ b = a₁ ◇ b + a₂ ◇ b` on `A^ℳ_b`. -/
theorem bddsWeakMul_add_left [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a₁ a₂ b : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC (a₁ + a₂) b =
      bddsWeakMul hM hC a₁ b + bddsWeakMul hM hC a₂ b := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  simp only [Submodule.coe_add, star_add, qrmul_add_left, map_add, LinearMap.add_apply,
    isWeakMul_bddsWeakMul hM hC a₁ b φ hφ x y,
    isWeakMul_bddsWeakMul hM hC a₂ b φ hφ x y]

/-- Right distributivity `a ◇ (b₁ + b₂) = a ◇ b₁ + a ◇ b₂` on `A^ℳ_b`. -/
theorem bddsWeakMul_add_right [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b₁ b₂ : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC a (b₁ + b₂) =
      bddsWeakMul hM hC a b₁ + bddsWeakMul hM hC a b₂ := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  simp only [Submodule.coe_add, qrmul_add_left, map_add, LinearMap.add_apply,
    isWeakMul_bddsWeakMul hM hC a b₁ φ hφ x y,
    isWeakMul_bddsWeakMul hM hC a b₂ φ hφ x y]

/-- Left scalar compatibility `(c • a) ◇ b = c • (a ◇ b)` on `A^ℳ_b`. -/
theorem bddsWeakMul_smul_left [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (c : ℂ) (a b : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC (c • a) b = c • bddsWeakMul hM hC a b := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  simp only [Submodule.coe_smul_of_tower, star_smul, qrmul_smul_left,
    sesquilinear_smul_right, Complex.star_def, RingHomCompTriple.comp_apply,
    RingHom.id_apply, map_smul, LinearMap.smul_apply, smul_eq_mul,
    isWeakMul_bddsWeakMul hM hC a b φ hφ x y]

/-- Right scalar compatibility `a ◇ (c • b) = c • (a ◇ b)` on `A^ℳ_b`. -/
theorem bddsWeakMul_smul_right [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (c : ℂ) (a b : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC a (c • b) = c • bddsWeakMul hM hC a b := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  simp only [Submodule.coe_smul_of_tower, qrmul_smul_left, map_smul, LinearMap.smul_apply,
    smul_eq_mul, isWeakMul_bddsWeakMul hM hC a b φ hφ x y]

/-- Involution anti-multiplicativity `(a ◇ b)* = b* ◇ a*` on `A^ℳ_b`. -/
theorem bddsStar_bddsWeakMul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b : bddsSubmodule (A₀ := A₀) M) :
    bddsStar (hM.trans IA_subset_QA) (bddsWeakMul hM hC a b) =
      bddsWeakMul hM hC (bddsStar (hM.trans IA_subset_QA) b)
        (bddsStar (hM.trans IA_subset_QA) a) := by
  symm
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  have hφQA := (hM hφ).1
  simp only [coe_bddsStar, star_star]
  calc
    φ (qrmul (star (a : A)) x) (qrmul (b : A) y)
        = star (φ (qrmul (b : A) y) (qrmul (star (a : A)) x)) :=
          QA_conj_symm hφQA _ _
    _ = star (φ (qrmul (bddsWeakMul hM hC a b : A) y) (x : A)) := by
          rw [isWeakMul_bddsWeakMul hM hC a b φ hφ y x]
    _ = φ (x : A) (qrmul (bddsWeakMul hM hC a b : A) y) :=
          (QA_conj_symm hφQA _ _).symm
    _ = φ (qrmul (star (bddsWeakMul hM hC a b : A)) x) (y : A) := by
          have h := hφQA.2 (star (bddsWeakMul hM hC a b : A)) x y
          rw [star_star] at h
          exact h.symm

/-- Associativity `(a ◇ b) ◇ d = a ◇ (b ◇ d)` of weak multiplication on `A^ℳ_b`
(Theorem 4.16, `main.tex:711-724`). -/
theorem bddsWeakMul_assoc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b d : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC (bddsWeakMul hM hC a b) d =
      bddsWeakMul hM hC a (bddsWeakMul hM hC b d) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.trans IA_subset_QA
  let ab := bddsWeakMul hM hC a b
  let bd := bddsWeakMul hM hC b d
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  have hφIA := hM hφ
  have hφQA := hφIA.1
  let p := formSeminorm φ hφQA
  let u : A := qrmul (d : A) x
  let v : A := qrmul (star (a : A)) y
  rw [← isWeakMul_bddsWeakMul hM hC a bd φ hφ x y]
  change φ u (qrmul (star (ab : A)) y) = φ (qrmul (bd : A) x) v
  have hstar_ab : bddsStar hM_QA ab =
      bddsWeakMul hM hC (bddsStar hM_QA b) (bddsStar hM_QA a) :=
    bddsStar_bddsWeakMul hM hC a b
  have hab_z : ∀ z : A₀, φ (z : A) (qrmul (star (ab : A)) y) = φ (qrmul (b : A) z) v := by
    intro z
    have h1 := isWeakMul_bddsWeakMul hM hC (bddsStar hM_QA b) (bddsStar hM_QA a) φ hφ y z
    rw [← hstar_ab] at h1
    simp only [coe_bddsStar, star_star] at h1
    calc
      φ (z : A) (qrmul (star (ab : A)) y)
          = star (φ (qrmul (star (ab : A)) y) (z : A)) := QA_conj_symm hφQA _ _
      _ = star (φ (qrmul (star (a : A)) y) (qrmul (b : A) z)) := by rw [h1]
      _ = φ (qrmul (b : A) z) v := (QA_conj_symm hφQA _ _).symm
  have hbd_w : ∀ w : A₀, φ (qrmul (bd : A) x) (w : A) = φ u (qrmul (star (b : A)) w) := by
    intro w
    exact (isWeakMul_bddsWeakMul hM hC b d φ hφ x w).symm
  rw [← sub_eq_zero, ← norm_le_zero_iff]
  apply le_of_forall_pos_lt_add
  intro ε hε
  rw [zero_add]
  let C₁ : ℝ := p (qrmul (bd : A) x) + mBoundNorm (A₀ := A₀) M (b : A) * (p u + 1) + 1
  have hC₁_pos : 0 < C₁ := by
    dsimp [C₁]
    have h1 : 0 ≤ p (qrmul (bd : A) x) := apply_nonneg p _
    have h2 : 0 ≤ mBoundNorm (A₀ := A₀) M (b : A) * (p u + 1) :=
      mul_nonneg (mBoundNorm_nonneg M _) (by linarith [apply_nonneg p u])
    linarith
  rcases hφIA.2 v (div_pos hε (mul_pos two_pos hC₁_pos)) with ⟨w, hw⟩
  have hw' : p (v - (w : A)) < ε / (2 * C₁) := by simpa [p] using hw
  let C₂ : ℝ := p (qrmul (star (ab : A)) y) + p (qrmul (star (b : A)) w) + 1
  have hC₂_pos : 0 < C₂ := by
    dsimp [C₂]
    linarith [apply_nonneg p (qrmul (star (ab : A)) y), apply_nonneg p (qrmul (star (b : A)) w)]
  rcases hφIA.2 u (lt_min one_pos (div_pos hε (mul_pos two_pos hC₂_pos))) with ⟨z, hz⟩
  have hz' : p (u - (z : A)) < min 1 (ε / (2 * C₂)) := by simpa [p] using hz
  have hz1 : p (u - (z : A)) < 1 := lt_of_lt_of_le hz' (min_le_left _ _)
  have hz2 : p (u - (z : A)) < ε / (2 * C₂) := lt_of_lt_of_le hz' (min_le_right _ _)
  have hsplit : φ u (qrmul (star (ab : A)) y) - φ (qrmul (bd : A) x) v =
      (φ (u - (z : A)) (qrmul (star (ab : A)) y) - φ (u - (z : A)) (qrmul (star (b : A)) w)) +
      (φ (qrmul (b : A) z) (v - (w : A)) - φ (qrmul (bd : A) x) (v - (w : A))) := by
    have hzw : φ (qrmul (b : A) z) (w : A) = φ (z : A) (qrmul (star (b : A)) w) :=
      hφQA.2 (b : A) z w
    simp only [map_sub, LinearMap.sub_apply, hab_z z, hbd_w w, hzw]
    ring
  have hpz : p (z : A) ≤ p u + 1 := by
    have htri : p (z : A) ≤ p u + p (u - (z : A)) := by
      simpa [sub_sub_cancel] using map_sub_le_add p u (u - (z : A))
    linarith
  have hpbz : p (qrmul (b : A) z) ≤ mBoundNorm (A₀ := A₀) M (b : A) * (p u + 1) := by
    have h1 : p (qrmul (b : A) z) ≤ mBoundNorm (A₀ := A₀) M (b : A) * p (z : A) := by
      simpa [p] using sqrt_form_qrmul_self_le_mBoundNorm hM b.2 hφ z
    exact h1.trans (mul_le_mul_of_nonneg_left hpz (mBoundNorm_nonneg M _))
  have hterm1 : ‖φ (u - (z : A)) (qrmul (star (ab : A)) y) -
      φ (u - (z : A)) (qrmul (star (b : A)) w)‖ < ε / 2 := by
    calc
      ‖φ (u - (z : A)) (qrmul (star (ab : A)) y) -
          φ (u - (z : A)) (qrmul (star (b : A)) w)‖
          ≤ ‖φ (u - (z : A)) (qrmul (star (ab : A)) y)‖ +
              ‖φ (u - (z : A)) (qrmul (star (b : A)) w)‖ := norm_sub_le _ _
      _ ≤ p (u - (z : A)) * p (qrmul (star (ab : A)) y) +
            p (u - (z : A)) * p (qrmul (star (b : A)) w) :=
          add_le_add (by simpa [p] using QA_cauchy_schwarz hφQA (u - (z : A)) _)
            (by simpa [p] using QA_cauchy_schwarz hφQA (u - (z : A)) _)
      _ ≤ p (u - (z : A)) * C₂ := by
          dsimp [C₂]
          linarith [apply_nonneg p (u - (z : A))]
      _ < (ε / (2 * C₂)) * C₂ := mul_lt_mul_of_pos_right hz2 hC₂_pos
      _ = ε / 2 := by
          have hC₂_ne : C₂ ≠ 0 := ne_of_gt hC₂_pos
          field_simp
  have hterm2 : ‖φ (qrmul (b : A) z) (v - (w : A)) -
      φ (qrmul (bd : A) x) (v - (w : A))‖ < ε / 2 := by
    calc
      ‖φ (qrmul (b : A) z) (v - (w : A)) - φ (qrmul (bd : A) x) (v - (w : A))‖
          ≤ ‖φ (qrmul (b : A) z) (v - (w : A))‖ +
              ‖φ (qrmul (bd : A) x) (v - (w : A))‖ := norm_sub_le _ _
      _ ≤ p (qrmul (b : A) z) * p (v - (w : A)) +
            p (qrmul (bd : A) x) * p (v - (w : A)) :=
          add_le_add (by simpa [p] using QA_cauchy_schwarz hφQA _ (v - (w : A)))
            (by simpa [p] using QA_cauchy_schwarz hφQA _ (v - (w : A)))
      _ ≤ C₁ * p (v - (w : A)) := by
          dsimp [C₁]
          nlinarith [apply_nonneg p (v - (w : A))]
      _ < C₁ * (ε / (2 * C₁)) := mul_lt_mul_of_pos_left hw' hC₁_pos
      _ = ε / 2 := by
          have hC₁_ne : C₁ ≠ 0 := ne_of_gt hC₁_pos
          field_simp
  rw [hsplit]
  calc
    ‖(φ (u - (z : A)) (qrmul (star (ab : A)) y) -
        φ (u - (z : A)) (qrmul (star (b : A)) w)) +
      (φ (qrmul (b : A) z) (v - (w : A)) - φ (qrmul (bd : A) x) (v - (w : A)))‖
        ≤ ‖φ (u - (z : A)) (qrmul (star (ab : A)) y) -
            φ (u - (z : A)) (qrmul (star (b : A)) w)‖ +
          ‖φ (qrmul (b : A) z) (v - (w : A)) - φ (qrmul (bd : A) x) (v - (w : A))‖ :=
        norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hterm1 hterm2
    _ = ε := add_halves ε

/-- Submultiplicativity `‖a ◇ b‖^ℳ_b ≤ ‖a‖^ℳ_b ‖b‖^ℳ_b` on `A^ℳ_b`
(Theorem 4.16, `main.tex:711-714`). -/
theorem bddsNorm_bddsWeakMul_le [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a b : bddsSubmodule (A₀ := A₀) M) :
    bddsNorm (bddsWeakMul hM hC a b) ≤ bddsNorm a * bddsNorm b :=
  (mBoundNorm_le_mul_of_isWeakMul hM a.2 b.2 (isWeakMul_bddsWeakMul hM hC a b)).2

/-- C\*-identity `‖a* ◇ a‖^ℳ_b = (‖a‖^ℳ_b)²` on `A^ℳ_b`
(Remark 4.5 & Theorem 4.16, `main.tex:575-576, 711`). -/
theorem bddsNorm_bddsStar_bddsWeakMul_self [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a : bddsSubmodule (A₀ := A₀) M) :
    bddsNorm (bddsWeakMul hM hC (bddsStar (hM.trans IA_subset_QA) a) a) =
      (bddsNorm a) ^ 2 :=
  mBoundNorm_star_weakMul_self hM a.2
    (isWeakMul_bddsWeakMul hM hC (bddsStar (hM.trans IA_subset_QA) a) a)

/-- Theorem 4.16 (`thm: normed *-algebra`, `main.tex:709-724`): If `(A, A₀)` is a quasi
\*-algebra, `ℳ ⊆ ℐ_{A₀}(A)` is sufficient, and condition `(C)` holds, then `A^ℳ_b` is a normed
\*-algebra (satisfying the C\*-norm identity) with the weak multiplication `◇` and the norm
`‖·‖^ℳ_b`. -/
theorem thm_normed_star_algebra [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) (hC : ConditionC (A₀ := A₀) M) :
    (∀ a : bddsSubmodule (A₀ := A₀) M, 0 ≤ bddsNorm a) ∧
    (∀ a : bddsSubmodule (A₀ := A₀) M, bddsNorm a = 0 ↔ a = 0) ∧
    (∀ a b : bddsSubmodule (A₀ := A₀) M, bddsNorm (a + b) ≤ bddsNorm a + bddsNorm b) ∧
    (∀ (c : ℂ) (a : bddsSubmodule (A₀ := A₀) M), bddsNorm (c • a) = ‖c‖ * bddsNorm a) ∧
    (∀ a b d : bddsSubmodule (A₀ := A₀) M,
      bddsWeakMul hM.1.1 hC (bddsWeakMul hM.1.1 hC a b) d =
        bddsWeakMul hM.1.1 hC a (bddsWeakMul hM.1.1 hC b d)) ∧
    (∀ a₁ a₂ b : bddsSubmodule (A₀ := A₀) M,
      bddsWeakMul hM.1.1 hC (a₁ + a₂) b =
        bddsWeakMul hM.1.1 hC a₁ b + bddsWeakMul hM.1.1 hC a₂ b) ∧
    (∀ a b₁ b₂ : bddsSubmodule (A₀ := A₀) M,
      bddsWeakMul hM.1.1 hC a (b₁ + b₂) =
        bddsWeakMul hM.1.1 hC a b₁ + bddsWeakMul hM.1.1 hC a b₂) ∧
    (∀ (c : ℂ) (a b : bddsSubmodule (A₀ := A₀) M),
      bddsWeakMul hM.1.1 hC (c • a) b = c • bddsWeakMul hM.1.1 hC a b ∧
      bddsWeakMul hM.1.1 hC a (c • b) = c • bddsWeakMul hM.1.1 hC a b) ∧
    (∀ a b : bddsSubmodule (A₀ := A₀) M,
      bddsStar (hM.1.1.trans IA_subset_QA) (bddsWeakMul hM.1.1 hC a b) =
        bddsWeakMul hM.1.1 hC (bddsStar (hM.1.1.trans IA_subset_QA) b)
          (bddsStar (hM.1.1.trans IA_subset_QA) a)) ∧
    (∀ a : bddsSubmodule (A₀ := A₀) M,
      bddsNorm (bddsStar (hM.1.1.trans IA_subset_QA) a) = bddsNorm a) ∧
    (∀ a b : bddsSubmodule (A₀ := A₀) M,
      bddsNorm (bddsWeakMul hM.1.1 hC a b) ≤ bddsNorm a * bddsNorm b) ∧
    (∀ a : bddsSubmodule (A₀ := A₀) M,
      bddsNorm (bddsWeakMul hM.1.1 hC (bddsStar (hM.1.1.trans IA_subset_QA) a) a) =
        (bddsNorm a) ^ 2) :=
  ⟨fun a ↦ mBoundNorm_nonneg M a.1,
    fun a ↦ (mBoundNorm_eq_zero_iff hM a.2).trans (by simp),
    fun a b ↦ mBoundNorm_add_le a.2 b.2,
    fun c a ↦ mBoundNorm_smul a.2 c,
    bddsWeakMul_assoc hM.1.1 hC,
    bddsWeakMul_add_left hM.1.1 hC,
    bddsWeakMul_add_right hM.1.1 hC,
    fun c a b ↦ ⟨bddsWeakMul_smul_left hM.1.1 hC c a b,
      bddsWeakMul_smul_right hM.1.1 hC c a b⟩,
    bddsStar_bddsWeakMul hM.1.1 hC,
    fun a ↦ mBoundNorm_star (hM.1.1.trans IA_subset_QA) a.1,
    bddsNorm_bddsWeakMul_le hM.1.1 hC,
    bddsNorm_bddsStar_bddsWeakMul_self hM.1.1 hC⟩

end Papers.arxiv_2304_05725
