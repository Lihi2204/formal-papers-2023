module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Erik Christensen, "Bilinear forms, Schur
   multipliers, complete boundedness and duality", arXiv:2301.05005,
   https://arxiv.org/abs/2301.05005, DOI: https://doi.org/10.7146/math.scand.a-140205. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_05005.GrothendieckConstants
public import Papers.arxiv_2301_05005.SchurFactorization

import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Six Canonical Matrix Unit Balls, Schur Factorization, Polarity, and Theorem `GrT`

Formalizes the six canonical unit balls of `m × n` complex matrices from Section 3 of Erik
Christensen's paper *Bilinear forms, Schur multipliers, complete boundedness and duality*
(`arXiv:2301.05005`, `main.tex`), establishes their convexity,
absolute convexity, compactness, and bipolar equalities, proves the Schur unit-ball
factorizations, derives the polar duality between `unitBallB` and `unitBallS`, and deduces the
Grothendieck inclusion and Theorem `GrT`, strictly under standard Lean axioms.

## Main declarations

- **Six canonical unit balls**: `unitBallB`, `torusRankOneSet`, `unitBallS`,
  `unitBallCB`, `unitBallCS`, `unitBallCF`, `unitBallCT`, with `_def` and `mem_*_iff` lemmas.
- **Convexity, compactness, and bipolars**: `zero_mem_*`, `nonempty_*`, `balanced_*`, `convex_*`,
  `absConvex_*`, `isClosed_*`, `isCompact_*`, and `bipolar_*` for `unitBallB`, `unitBallS`,
  `unitBallCB`, `unitBallCS`, and `unitBallCF`.
- **Schur factorizations** ( + remark): `unitBallCS_eq_factorization`,
  `unitBallCS_eq_factorization_unbounded`.
- **Polarity** (`(\ref{PolB})`): `unitBallB_eq_polarSet_unitBallS`,
  `polarSet_unitBallB_eq_unitBallS`.
- **Grothendieck inclusion and Theorem **: `unitBallCS_subset_smul_unitBallS`,
  `mem_closedConvexHull_rankOne_grothendieck`.

## Source correspondence

- `main.tex`:
  - Section 1, Theorem : `unitBallCS_subset_smul_unitBallS`,
    `mem_closedConvexHull_rankOne_grothendieck`.
  - Section 3, Eq. : `unitBallB`, `torusRankOneSet`, `unitBallS`, `unitBallCB`,
    `unitBallCS`, `unitBallCF`, `unitBallCT`, and their convexity/compactness/bipolar lemmas.
  - Section 3, Proposition  and following Remark:
    `unitBallCS_eq_factorization`, `unitBallCS_eq_factorization_unbounded`.
  - Section 3, Theorem , Eq. :
    `unitBallB_eq_polarSet_unitBallS`, `polarSet_unitBallB_eq_unitBallS`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_05005

open ContinuousMultilinearMap (BilinDom)
open scoped InnerProductSpace Matrix ComplexOrder Pointwise

noncomputable section

/-! ### The Six Canonical Unit Balls -/

section UnitBallDefs

/-- The bilinear-norm unit ball `B_(m,n) = { X ∈ M_{m,n}(ℂ) | ‖B_X‖ ≤ 1 }`. -/
def unitBallB (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) := { X | ‖formB X‖ ≤ 1 }
/-- Definitional unfolding of `unitBallB`. -/
lemma unitBallB_def (m n : ℕ) : unitBallB m n = { X | ‖formB X‖ ≤ 1 } := by ext X; rfl
/-- Membership characterization for `unitBallB`. -/
@[simp] lemma mem_unitBallB_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallB m n ↔ ‖formB X‖ ≤ 1 := Iff.rfl

/-- Torus rank-one matrices `X i j = star (l i) * r j` with `‖l i‖ = 1` and `‖r j‖ = 1`. -/
def torusRankOneSet (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  { X | ∃ (l : Fin m → ℂ) (r : Fin n → ℂ),
    (∀ i, ‖l i‖ = 1) ∧ (∀ j, ‖r j‖ = 1) ∧ X = Matrix.of fun i j ↦ star (l i) * r j }
/-- Definitional unfolding of `torusRankOneSet`. -/
lemma torusRankOneSet_def (m n : ℕ) :
    torusRankOneSet m n = { X | ∃ (l : Fin m → ℂ) (r : Fin n → ℂ),
      (∀ i, ‖l i‖ = 1) ∧ (∀ j, ‖r j‖ = 1) ∧ X = Matrix.of fun i j ↦ star (l i) * r j } := by
  ext X; rfl
/-- Membership characterization for `torusRankOneSet`. -/
@[simp] lemma mem_torusRankOneSet_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ torusRankOneSet m n ↔ ∃ (l : Fin m → ℂ) (r : Fin n → ℂ),
      (∀ i, ‖l i‖ = 1) ∧ (∀ j, ‖r j‖ = 1) ∧ X = Matrix.of fun i j ↦ star (l i) * r j :=
  Iff.rfl

/-- The closed convex hull `S_(m,n)` of `torusRankOneSet m n` in `M_{m,n}(ℂ)`. -/
def unitBallS (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  closure (convexHull ℝ (torusRankOneSet m n))
/-- Definitional unfolding of `unitBallS`. -/
lemma unitBallS_def (m n : ℕ) :
    unitBallS m n = closure (convexHull ℝ (torusRankOneSet m n)) := by ext X; rfl
/-- Membership characterization for `unitBallS`. -/
@[simp] lemma mem_unitBallS_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallS m n ↔ X ∈ closure (convexHull ℝ (torusRankOneSet m n)) := Iff.rfl

/-- The completely bounded bilinear-form unit ball `CB_(m,n) = { X | ‖B_X‖_cb ≤ 1 }`. -/
def unitBallCB (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) := { X | (formB X).cbNorm ≤ 1 }
/-- Definitional unfolding of `unitBallCB`. -/
lemma unitBallCB_def (m n : ℕ) : unitBallCB m n = { X | (formB X).cbNorm ≤ 1 } := by ext X; rfl
/-- Membership characterization for `unitBallCB`. -/
@[simp] lemma mem_unitBallCB_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallCB m n ↔ (formB X).cbNorm ≤ 1 := Iff.rfl

/-- The completely bounded Schur-multiplier unit ball `CS_(m,n) = { X | ‖S_X‖_cb ≤ 1 }`. -/
def unitBallCS (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) := { X | (schurS X).cbNorm ≤ 1 }
/-- Definitional unfolding of `unitBallCS`. -/
lemma unitBallCS_def (m n : ℕ) : unitBallCS m n = { X | (schurS X).cbNorm ≤ 1 } := by ext X; rfl
/-- Membership characterization for `unitBallCS`. -/
@[simp] lemma mem_unitBallCS_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallCS m n ↔ (schurS X).cbNorm ≤ 1 := Iff.rfl

/-- The completely bounded linear-operator unit ball `CF_(m,n) = { X | ‖F_X‖_cb ≤ 1 }`. -/
def unitBallCF (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) := { X | (opF X).cbNorm ≤ 1 }
/-- Definitional unfolding of `unitBallCF`. -/
lemma unitBallCF_def (m n : ℕ) : unitBallCF m n = { X | (opF X).cbNorm ≤ 1 } := by ext X; rfl
/-- Membership characterization for `unitBallCF`. -/
@[simp] lemma mem_unitBallCF_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallCF m n ↔ (opF X).cbNorm ≤ 1 := Iff.rfl

/-- The completely bounded bilinear-Schur unit ball `CT_(m,n) = { X | ‖T_X‖_cb ≤ 1 }`. -/
def unitBallCT (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) := { X | (bilinT X).opCbNorm ≤ 1 }
/-- Definitional unfolding of `unitBallCT`. -/
lemma unitBallCT_def (m n : ℕ) :
    unitBallCT m n = { X | (bilinT X).opCbNorm ≤ 1 } := by ext X; rfl
/-- Membership characterization for `unitBallCT`. -/
@[simp] lemma mem_unitBallCT_iff {m n : ℕ} {X : Matrix (Fin m) (Fin n) ℂ} :
    X ∈ unitBallCT m n ↔ (bilinT X).opCbNorm ≤ 1 := Iff.rfl

/-- Every torus rank-one matrix lies in `unitBallS`. -/
lemma torusRankOneSet_subset_unitBallS (m n : ℕ) : torusRankOneSet m n ⊆ unitBallS m n :=
  (subset_convexHull ℝ (torusRankOneSet m n)).trans subset_closure

/-- Every matrix in `unitBallCB m n` lies in `unitBallB m n`. -/
lemma unitBallCB_subset_unitBallB (m n : ℕ) : unitBallCB m n ⊆ unitBallB m n := fun X hX ↦
  (ContinuousMultilinearMap.norm_le_cbNorm (isCompletelyBounded_formB X)).trans hX

end UnitBallDefs

/-! ### Convexity, Absolute Convexity, Compactness, and Bipolar Equalities -/

section GeometryAndBipolars

private lemma exists_unit_polar (z : ℂ) : ∃ u : ℂ, ‖u‖ = 1 ∧ (‖z‖ : ℂ) * u = z := by
  refine ⟨if z = 0 then 1 else z / (‖z‖ : ℂ),
    by by_cases hz : z = 0 <;> simp [hz, Complex.norm_real], ?_⟩
  by_cases hz : z = 0
  · simp [hz]
  · simp [hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz))]

private lemma absConvex_of_balanced_convex {m n : ℕ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    (hbal : Balanced ℂ D) (hconv : Convex ℝ D) : AbsConvex ℂ D := by
  refine ⟨hbal, fun X hX Y hY a b ha hb hab ↦ ?_⟩
  have ha_eq : a = (a.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp ha).2.symm
  have hb_eq : b = (b.re : ℂ) := Complex.ext rfl (Complex.nonneg_iff.mp hb).2.symm
  rw [ha_eq, hb_eq]
  exact hconv hX hY (Complex.nonneg_iff.mp ha).1 (Complex.nonneg_iff.mp hb).1
    (by simpa using congrArg Complex.re hab)

private lemma convex_real_of_absConvex {m n : ℕ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    (hD : AbsConvex ℂ D) : Convex ℝ D := fun X hX Y hY a b ha hb hab ↦ by
  change (a : ℂ) • X + (b : ℂ) • Y ∈ D
  exact hD.2 hX hY (Complex.nonneg_iff.mpr ⟨by simpa using ha, rfl⟩)
    (Complex.nonneg_iff.mpr ⟨by simpa using hb, rfl⟩) (by exact_mod_cast hab)

private lemma absConvex_sublevel {m n : ℕ} {f : Matrix (Fin m) (Fin n) ℂ → ℝ}
    (hf0 : ∀ X, 0 ≤ f X) (hf_smul : ∀ (c : ℂ) (X), f (c • X) = ‖c‖ * f X)
    (hf_add : ∀ X Y, f (X + Y) ≤ f X + f Y) :
    AbsConvex ℂ { X : Matrix (Fin m) (Fin n) ℂ | f X ≤ 1 } :=
  absConvex_of_balanced_convex
    (by
      rintro c hc _ ⟨X, hX, rfl⟩; change f (c • X) ≤ 1; rw [hf_smul]
      exact (mul_le_mul hc hX (hf0 X) zero_le_one).trans_eq (one_mul 1))
    (fun X hX Y hY a b ha hb hab ↦ by
      change f ((a : ℂ) • X + (b : ℂ) • Y) ≤ 1
      calc
        f ((a : ℂ) • X + (b : ℂ) • Y) ≤ f ((a : ℂ) • X) + f ((b : ℂ) • Y) := hf_add _ _
        _ = a * f X + b * f Y := by
          rw [hf_smul, hf_smul, Complex.norm_real, Complex.norm_real,
            Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := add_le_add (mul_le_mul_of_nonneg_left hX ha)
          (mul_le_mul_of_nonneg_left hY hb)
        _ = 1 := by linarith)

private lemma isClosed_sublevel_linear {m n : ℕ} {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℂ E] (L : Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ] E) :
    IsClosed { X : Matrix (Fin m) (Fin n) ℂ | ‖L X‖ ≤ 1 } :=
  isClosed_le (continuous_norm.comp (LinearMap.continuous_of_finiteDimensional L))
    continuous_const

private lemma bipolar_of_closed {m n : ℕ} {D : Set (Matrix (Fin m) (Fin n) ℂ)}
    (hD : AbsConvex ℂ D) (h0 : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ D) (hc : IsClosed D) :
    polarSet (polarSet D) = D := by
  rw [bipolar_polarSet_eq_closure hD ⟨0, h0⟩, hc.closure_eq]

private def entrywiseUnitBox (m n : ℕ) : Set (Matrix (Fin m) (Fin n) ℂ) :=
  { X | ∀ i j, ‖X i j‖ ≤ 1 }

private lemma entrywiseUnitBox_eq_pi (m n : ℕ) :
    entrywiseUnitBox m n =
      Set.pi Set.univ fun _ : Fin m ↦ Set.pi Set.univ fun _ : Fin n ↦
        Metric.closedBall (0 : ℂ) 1 := by
  ext X
  exact ⟨fun h i _ j _ ↦ by simpa [mem_closedBall_zero_iff] using h i j,
    fun h i j ↦ by simpa [mem_closedBall_zero_iff] using h i trivial j trivial⟩

private lemma isCompact_entrywiseUnitBox (m n : ℕ) : IsCompact (entrywiseUnitBox m n) := by
  rw [entrywiseUnitBox_eq_pi]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_closedBall (0 : ℂ) 1

private lemma convex_entrywiseUnitBox (m n : ℕ) : Convex ℝ (entrywiseUnitBox m n) := by
  rw [entrywiseUnitBox_eq_pi]
  exact convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_closedBall (0 : ℂ) 1

private lemma opF_add {m n : ℕ} (X Y : Matrix (Fin m) (Fin n) ℂ) :
    opF (X + Y) = opF X + opF Y := by
  ext a ξ i; simp [add_mul, Finset.sum_add_distrib, Finset.sum_mul]

private lemma opF_smul {m n : ℕ} (c : ℂ) (X : Matrix (Fin m) (Fin n) ℂ) :
    opF (c • X) = c • opF X := by
  ext a ξ i
  simp only [opF_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, rectCLM_apply,
    Matrix.of_apply, Matrix.smul_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma norm_pi_single_one_le {k : ℕ} (i : Fin k) :
    ‖(Pi.single i (1 : ℂ) : Fin k → ℂ)‖ ≤ 1 :=
  (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun r ↦ by by_cases hr : r = i <;> simp [hr]

private lemma norm_entry_le_norm_formB {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : ‖X i j‖ ≤ ‖formB X‖ := by
  let a : Fin m → ℂ := Pi.single i 1
  let b : Fin n → ℂ := Pi.single j 1
  have heval : formB X (BilinDom.pair a b) = X i j := by
    rw [formB_pair,
      Fintype.sum_eq_single i (fun r hr ↦ Finset.sum_eq_zero fun _ _ ↦ by simp [a, hr]),
      Fintype.sum_eq_single j (fun s hs ↦ by simp [b, hs])]
    simp [a, b]
  have hle := (formB X).le_opNorm (BilinDom.pair a b)
  rw [heval, Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at hle
  exact hle.trans (mul_le_of_le_one_right (norm_nonneg _)
    ((mul_le_mul (norm_pi_single_one_le i) (norm_pi_single_one_le j)
      (norm_nonneg _) zero_le_one).trans_eq (one_mul 1)))

private lemma norm_entry_le_norm_opF {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (i : Fin m) (j : Fin n) : ‖X i j‖ ≤ ‖opF X‖ := by
  let a : Fin n → ℂ := Pi.single j 1
  have hsum : ∑ s : Fin n, X i s * a s = X i j := by
    rw [Fintype.sum_eq_single j (fun s hs ↦ by simp [a, hs])]; simp [a]
  calc
    ‖X i j‖ = Real.sqrt (‖∑ s : Fin n, X i s * a s‖ ^ 2) := by
      rw [hsum, Real.sqrt_sq (norm_nonneg _)]
    _ ≤ Real.sqrt (∑ r : Fin m, ‖∑ s : Fin n, X r s * a s‖ ^ 2) := Real.sqrt_le_sqrt
      (Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖∑ s : Fin n, X r s * a s‖) (Finset.mem_univ i))
    _ = ‖opF X a‖ := (norm_opF_apply X a).symm
    _ ≤ ‖opF X‖ * ‖a‖ := (opF X).le_opNorm a
    _ ≤ ‖opF X‖ := (mul_le_mul_of_nonneg_left (norm_pi_single_one_le j)
      (norm_nonneg _)).trans_eq (mul_one _)

/-! #### Properties of `unitBallB` and `unitBallS` -/

/-- `unitBallB m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallB (m n : ℕ) : AbsConvex ℂ (unitBallB m n) :=
  absConvex_sublevel (fun X ↦ norm_nonneg (formB X))
    (fun c X ↦ by rw [formB_smul, norm_smul])
    (fun X Y ↦ by rw [formB_add]; exact norm_add_le _ _)
/-- The zero matrix belongs to `unitBallB m n`. -/
lemma zero_mem_unitBallB (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallB m n := by
  simp [(norm_formB_eq_zero_iff (0 : Matrix (Fin m) (Fin n) ℂ)).mpr rfl]
/-- `unitBallB m n` is nonempty. -/
lemma nonempty_unitBallB (m n : ℕ) : (unitBallB m n).Nonempty := ⟨0, zero_mem_unitBallB m n⟩
/-- `unitBallB m n` is balanced over `ℂ`. -/
lemma balanced_unitBallB (m n : ℕ) : Balanced ℂ (unitBallB m n) := (absConvex_unitBallB m n).1
/-- `unitBallB m n` is convex over `ℝ`. -/
lemma convex_unitBallB (m n : ℕ) : Convex ℝ (unitBallB m n) :=
  convex_real_of_absConvex (absConvex_unitBallB m n)
/-- `unitBallB m n` is closed. -/
lemma isClosed_unitBallB (m n : ℕ) : IsClosed (unitBallB m n) :=
  isClosed_sublevel_linear
    ({ toFun := formB, map_add' := formB_add, map_smul' := formB_smul } :
      Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
        ContinuousMultilinearMap ℂ (BilinDom (Fin m → ℂ) (Fin n → ℂ)) ℂ)
/-- `unitBallB m n` is compact. -/
lemma isCompact_unitBallB (m n : ℕ) : IsCompact (unitBallB m n) :=
  (isCompact_entrywiseUnitBox m n).of_isClosed_subset (isClosed_unitBallB m n)
    fun X hX i j ↦ (norm_entry_le_norm_formB X i j).trans hX
/-- Bipolar equality for `unitBallB m n`. -/
lemma bipolar_unitBallB (m n : ℕ) : polarSet (polarSet (unitBallB m n)) = unitBallB m n :=
  bipolar_of_closed (absConvex_unitBallB m n) (zero_mem_unitBallB m n) (isClosed_unitBallB m n)

private lemma smul_mem_torusRankOneSet {m n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {X : Matrix (Fin m) (Fin n) ℂ} (hX : X ∈ torusRankOneSet m n) :
    u • X ∈ torusRankOneSet m n := by
  obtain ⟨l, r, hl, hr, rfl⟩ := hX
  refine ⟨l, fun j ↦ u * r j, hl, fun j ↦ by rw [norm_mul, hu, hr j, one_mul], ?_⟩
  ext i j; simp only [Matrix.smul_apply, Matrix.of_apply, smul_eq_mul]; ring

private lemma smul_mem_convexHull_torusRankOneSet {m n : ℕ} {u : ℂ} (hu : ‖u‖ = 1)
    {Z : Matrix (Fin m) (Fin n) ℂ} (hZ : Z ∈ convexHull ℝ (torusRankOneSet m n)) :
    u • Z ∈ convexHull ℝ (torusRankOneSet m n) := by
  let f : Matrix (Fin m) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℂ :=
    { toFun := fun W ↦ u • W, map_add' := smul_add u
      map_smul' := fun r W ↦ by
        change u • ((r : ℂ) • W) = (r : ℂ) • (u • W); rw [smul_comm] }
  have hsub : convexHull ℝ (torusRankOneSet m n) ⊆ f ⁻¹' convexHull ℝ (torusRankOneSet m n) :=
    convexHull_min (fun W hW ↦ subset_convexHull ℝ _ (smul_mem_torusRankOneSet hu hW))
      ((convex_convexHull ℝ (torusRankOneSet m n)).linear_preimage f)
  exact hsub hZ

/-- The zero matrix belongs to `unitBallS m n`. -/
lemma zero_mem_unitBallS (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallS m n := by
  let X₀ : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun _ _ ↦ 1
  have hX₀ : X₀ ∈ torusRankOneSet m n :=
    ⟨fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ norm_one, fun _ ↦ norm_one, by ext i j; simp [X₀]⟩
  have hcomb : (1 / 2 : ℝ) • X₀ + (1 / 2 : ℝ) • ((-1 : ℂ) • X₀) = 0 := by
    ext i j; simp [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul]
  exact subset_closure (hcomb ▸ (convex_convexHull ℝ (torusRankOneSet m n))
    (subset_convexHull ℝ _ hX₀)
    (subset_convexHull ℝ _ (smul_mem_torusRankOneSet (by simp) hX₀))
    (by norm_num) (by norm_num) (by norm_num))
/-- `unitBallS m n` is nonempty. -/
lemma nonempty_unitBallS (m n : ℕ) : (unitBallS m n).Nonempty := ⟨0, zero_mem_unitBallS m n⟩
/-- `unitBallS m n` is balanced over `ℂ`. -/
lemma balanced_unitBallS (m n : ℕ) : Balanced ℂ (unitBallS m n) := by
  refine Balanced.closure ?_
  rintro c hc _ ⟨Z, hZ, rfl⟩
  obtain ⟨u, hu, hcu⟩ := exists_unit_polar c
  have hc_eq : ((1 + ‖c‖) / 2 : ℝ) • u + ((1 - ‖c‖) / 2 : ℝ) • (-u) = c := calc
    _ = (‖c‖ : ℂ) * u := by
      simp only [Complex.real_smul, Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub,
        Complex.ofReal_one, Complex.ofReal_ofNat]
      ring
    _ = c := hcu
  have hZ_eq : c • Z =
      ((1 + ‖c‖) / 2 : ℝ) • (u • Z) + ((1 - ‖c‖) / 2 : ℝ) • ((-u) • Z) := by
    conv_lhs => rw [← hc_eq]
    rw [add_smul]; simp only [smul_assoc]
  change c • Z ∈ convexHull ℝ (torusRankOneSet m n)
  rw [hZ_eq]
  exact (convex_convexHull ℝ (torusRankOneSet m n))
    (smul_mem_convexHull_torusRankOneSet hu hZ)
    (smul_mem_convexHull_torusRankOneSet (by rwa [norm_neg]) hZ)
    (by linarith [norm_nonneg c]) (by linarith) (by ring)
/-- `unitBallS m n` is convex over `ℝ`. -/
lemma convex_unitBallS (m n : ℕ) : Convex ℝ (unitBallS m n) :=
  (convex_convexHull ℝ (torusRankOneSet m n)).closure
/-- `unitBallS m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallS (m n : ℕ) : AbsConvex ℂ (unitBallS m n) :=
  absConvex_of_balanced_convex (balanced_unitBallS m n) (convex_unitBallS m n)
/-- `unitBallS m n` is closed. -/
lemma isClosed_unitBallS (m n : ℕ) : IsClosed (unitBallS m n) := isClosed_closure
/-- `unitBallS m n` is compact. -/
lemma isCompact_unitBallS (m n : ℕ) : IsCompact (unitBallS m n) :=
  (isCompact_entrywiseUnitBox m n).of_isClosed_subset (isClosed_unitBallS m n)
    (closure_minimal
      (convexHull_min (by rintro X ⟨l, r, hl, hr, rfl⟩ i j; simp [hl i, hr j])
        (convex_entrywiseUnitBox m n))
      (isCompact_entrywiseUnitBox m n).isClosed)
/-- Bipolar equality for `unitBallS m n`. -/
lemma bipolar_unitBallS (m n : ℕ) : polarSet (polarSet (unitBallS m n)) = unitBallS m n :=
  bipolar_of_closed (absConvex_unitBallS m n) (zero_mem_unitBallS m n) (isClosed_unitBallS m n)

/-! #### Properties of `unitBallCB`, `unitBallCS`, and `unitBallCF` -/

/-- `unitBallCB m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallCB (m n : ℕ) : AbsConvex ℂ (unitBallCB m n) :=
  absConvex_sublevel (fun X ↦ (formB X).cbNorm_nonneg)
    (fun c X ↦ by rw [formB_smul, ContinuousMultilinearMap.cbNorm_smul])
    (fun X Y ↦ by
      rw [formB_add]
      exact ContinuousMultilinearMap.cbNorm_add_le
        (isCompletelyBounded_formB X) (isCompletelyBounded_formB Y))
/-- The zero matrix belongs to `unitBallCB m n`. -/
lemma zero_mem_unitBallCB (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallCB m n := by
  have h0 : formB (0 : Matrix (Fin m) (Fin n) ℂ) = 0 :=
    norm_eq_zero.mp ((norm_formB_eq_zero_iff 0).mpr rfl)
  simp [h0, ContinuousMultilinearMap.cbNorm_zero]
/-- `unitBallCB m n` is nonempty. -/
lemma nonempty_unitBallCB (m n : ℕ) : (unitBallCB m n).Nonempty := ⟨0, zero_mem_unitBallCB m n⟩
/-- `unitBallCB m n` is balanced over `ℂ`. -/
lemma balanced_unitBallCB (m n : ℕ) : Balanced ℂ (unitBallCB m n) := (absConvex_unitBallCB m n).1
/-- `unitBallCB m n` is convex over `ℝ`. -/
lemma convex_unitBallCB (m n : ℕ) : Convex ℝ (unitBallCB m n) :=
  convex_real_of_absConvex (absConvex_unitBallCB m n)
/-- `unitBallCB m n` is closed. -/
lemma isClosed_unitBallCB (m n : ℕ) : IsClosed (unitBallCB m n) := by
  have heq : unitBallCB m n = ⋂ k : ℕ, { X | ‖(formB X).matrixAmplify k‖ ≤ 1 } := by
    ext X
    simp only [mem_unitBallCB_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ContinuousMultilinearMap.cbNorm_le_iff (isCompletelyBounded_formB X) zero_le_one
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_sublevel_linear
    ({ toFun := fun X ↦ (formB X).matrixAmplify k
       map_add' := fun X Y ↦ by rw [formB_add, ContinuousMultilinearMap.matrixAmplify_add]
       map_smul' := fun c X ↦ by
         rw [formB_smul, ContinuousMultilinearMap.matrixAmplify_smul]; rfl } :
      Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
        ContinuousMultilinearMap ℂ
          (fun r ↦ OpMatrix ℂ k k (BilinDom (Fin m → ℂ) (Fin n → ℂ) r))
          (OpMatrix ℂ k k ℂ))
/-- `unitBallCB m n` is compact. -/
lemma isCompact_unitBallCB (m n : ℕ) : IsCompact (unitBallCB m n) :=
  (isCompact_unitBallB m n).of_isClosed_subset (isClosed_unitBallCB m n)
    (unitBallCB_subset_unitBallB m n)
/-- Bipolar equality for `unitBallCB m n`. -/
lemma bipolar_unitBallCB (m n : ℕ) : polarSet (polarSet (unitBallCB m n)) = unitBallCB m n :=
  bipolar_of_closed (absConvex_unitBallCB m n) (zero_mem_unitBallCB m n) (isClosed_unitBallCB m n)

/-- `unitBallCS m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallCS (m n : ℕ) : AbsConvex ℂ (unitBallCS m n) :=
  absConvex_sublevel (fun X ↦ by rw [cbNorm_schurS_eq]; exact X.schurMultiplierNorm_nonneg)
    (fun c X ↦ by rw [cbNorm_schurS_eq, cbNorm_schurS_eq, Matrix.schurMultiplierNorm_smul])
    (fun X Y ↦ by
      rw [cbNorm_schurS_eq, cbNorm_schurS_eq, cbNorm_schurS_eq]
      exact Matrix.schurMultiplierNorm_add_le X Y)
/-- The zero matrix belongs to `unitBallCS m n`. -/
lemma zero_mem_unitBallCS (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallCS m n := by
  simp [cbNorm_schurS_eq]
/-- `unitBallCS m n` is nonempty. -/
lemma nonempty_unitBallCS (m n : ℕ) : (unitBallCS m n).Nonempty := ⟨0, zero_mem_unitBallCS m n⟩
/-- `unitBallCS m n` is balanced over `ℂ`. -/
lemma balanced_unitBallCS (m n : ℕ) : Balanced ℂ (unitBallCS m n) := (absConvex_unitBallCS m n).1
/-- `unitBallCS m n` is convex over `ℝ`. -/
lemma convex_unitBallCS (m n : ℕ) : Convex ℝ (unitBallCS m n) :=
  convex_real_of_absConvex (absConvex_unitBallCS m n)
/-- `unitBallCS m n` is closed. -/
lemma isClosed_unitBallCS (m n : ℕ) : IsClosed (unitBallCS m n) := by
  have heq : unitBallCS m n = { X | ‖schurS X‖ ≤ 1 } := by ext X; simp
  rw [heq]
  exact isClosed_sublevel_linear
    ({ toFun := schurS
       map_add' := fun X Y ↦ by ext T ξ i; simp [add_mul, Finset.sum_add_distrib]
       map_smul' := fun c X ↦ by
         ext T ξ i
         simp only [schurS_apply, smul_apply, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply,
           rectCLM_apply, Matrix.hadamard_apply, Matrix.smul_apply, Finset.mul_sum]
         exact Finset.sum_congr rfl fun _ _ ↦ by ring } :
      Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
        ((EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m)) →L[ℂ]
          (EuclideanSpace ℂ (Fin n) →L[ℂ] EuclideanSpace ℂ (Fin m))))
/-- `unitBallCS m n` is compact. -/
lemma isCompact_unitBallCS (m n : ℕ) : IsCompact (unitBallCS m n) :=
  (isCompact_entrywiseUnitBox m n).of_isClosed_subset (isClosed_unitBallCS m n) fun X hX i j ↦ by
    rw [mem_unitBallCS_iff, cbNorm_schurS_eq] at hX
    exact (Matrix.norm_entry_le_schurMultiplierNorm X i j).trans hX
/-- Bipolar equality for `unitBallCS m n`. -/
lemma bipolar_unitBallCS (m n : ℕ) : polarSet (polarSet (unitBallCS m n)) = unitBallCS m n :=
  bipolar_of_closed (absConvex_unitBallCS m n) (zero_mem_unitBallCS m n) (isClosed_unitBallCS m n)

/-- `unitBallCF m n` is absolutely convex over `ℂ`. -/
lemma absConvex_unitBallCF (m n : ℕ) : AbsConvex ℂ (unitBallCF m n) :=
  absConvex_sublevel (fun X ↦ (opF X).cbNorm_nonneg)
    (fun c X ↦ by rw [opF_smul, ContinuousLinearMap.cbNorm_smul])
    (fun X Y ↦ by
      rw [opF_add]
      exact ContinuousLinearMap.cbNorm_add_le
        (isCompletelyBounded_opF X) (isCompletelyBounded_opF Y))
/-- The zero matrix belongs to `unitBallCF m n`. -/
lemma zero_mem_unitBallCF (m n : ℕ) : (0 : Matrix (Fin m) (Fin n) ℂ) ∈ unitBallCF m n := by
  have h0 : opF (0 : Matrix (Fin m) (Fin n) ℂ) = 0 :=
    norm_eq_zero.mp ((norm_opF_eq_zero_iff 0).mpr rfl)
  simp [h0, ContinuousLinearMap.cbNorm_zero]
/-- `unitBallCF m n` is nonempty. -/
lemma nonempty_unitBallCF (m n : ℕ) : (unitBallCF m n).Nonempty := ⟨0, zero_mem_unitBallCF m n⟩
/-- `unitBallCF m n` is balanced over `ℂ`. -/
lemma balanced_unitBallCF (m n : ℕ) : Balanced ℂ (unitBallCF m n) := (absConvex_unitBallCF m n).1
/-- `unitBallCF m n` is convex over `ℝ`. -/
lemma convex_unitBallCF (m n : ℕ) : Convex ℝ (unitBallCF m n) :=
  convex_real_of_absConvex (absConvex_unitBallCF m n)
/-- `unitBallCF m n` is closed. -/
lemma isClosed_unitBallCF (m n : ℕ) : IsClosed (unitBallCF m n) := by
  have heq : unitBallCF m n = ⋂ k : ℕ, { X | ‖(opF X).opAmplify k k‖ ≤ 1 } := by
    ext X
    simp only [mem_unitBallCF_iff, Set.mem_iInter, Set.mem_ofPred_eq]
    exact ContinuousLinearMap.cbNorm_le_iff (isCompletelyBounded_opF X) zero_le_one
  rw [heq]
  exact isClosed_iInter fun k ↦ isClosed_sublevel_linear
    ({ toFun := fun X ↦ (opF X).opAmplify k k
       map_add' := fun X Y ↦ by rw [opF_add, ContinuousLinearMap.opAmplify_add]
       map_smul' := fun c X ↦ by
         rw [opF_smul, ContinuousLinearMap.opAmplify_smul]; rfl } :
      Matrix (Fin m) (Fin n) ℂ →ₗ[ℂ]
        (OpMatrix ℂ k k (Fin n → ℂ) →L[ℂ]
          OpMatrix ℂ k k (EuclideanSpace ℂ (Fin 1) →L[ℂ] EuclideanSpace ℂ (Fin m))))
/-- `unitBallCF m n` is compact. -/
lemma isCompact_unitBallCF (m n : ℕ) : IsCompact (unitBallCF m n) :=
  (isCompact_entrywiseUnitBox m n).of_isClosed_subset (isClosed_unitBallCF m n) fun X hX i j ↦
    (norm_entry_le_norm_opF X i j).trans
      ((ContinuousLinearMap.norm_le_cbNorm (isCompletelyBounded_opF X)).trans hX)
/-- Bipolar equality for `unitBallCF m n`. -/
lemma bipolar_unitBallCF (m n : ℕ) : polarSet (polarSet (unitBallCF m n)) = unitBallCF m n :=
  bipolar_of_closed (absConvex_unitBallCF m n) (zero_mem_unitBallCF m n) (isClosed_unitBallCF m n)

end GeometryAndBipolars

/-! ### Schur Unit-Ball Factorizations -/

section SchurUnitBallFactorization

/-- Factorization characterization of `unitBallCS m n` with inner dimension `min m n`. -/
theorem unitBallCS_eq_factorization (m n : ℕ) :
    unitBallCS m n =
      { X | ∃ (L : Matrix (Fin (min m n)) (Fin m) ℂ) (R : Matrix (Fin (min m n)) (Fin n) ℂ),
        Lᴴ * R = X ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 } := by
  ext X; exact cbNorm_schurS_le_one_iff_exists_conjTranspose_mul X

/-- Unbounded-inner-dimension factorization characterization of `unitBallCS m n`. -/
theorem unitBallCS_eq_factorization_unbounded (m n : ℕ) :
    unitBallCS m n =
      { X | ∃ (k : ℕ) (L : Matrix (Fin k) (Fin m) ℂ) (R : Matrix (Fin k) (Fin n) ℂ),
        Lᴴ * R = X ∧ L.maxColEuclideanNorm ≤ 1 ∧ R.maxColEuclideanNorm ≤ 1 } := by
  ext X
  refine ⟨fun hX ↦ ?_, fun ⟨_, L, R, hmul, hL, hR⟩ ↦ ?_⟩
  · obtain ⟨L, R, hmul, hL, hR⟩ := (cbNorm_schurS_le_one_iff_exists_conjTranspose_mul X).mp hX
    exact ⟨min m n, L, R, hmul, hL, hR⟩
  · rw [mem_unitBallCS_iff, ← hmul]
    exact (cbNorm_schurS_conjTranspose_mul_le L R).trans
      ((mul_le_mul hL hR R.maxColEuclideanNorm_nonneg zero_le_one).trans_eq (one_mul 1))

end SchurUnitBallFactorization

/-! ### Polarity Between `unitBallB` and `unitBallS` -/

section BilinearPolarity

private lemma exists_unit_modulus_midpoint {z : ℂ} (hz : ‖z‖ ≤ 1) :
    ∃ w₁ w₂ : ℂ, ‖w₁‖ = 1 ∧ ‖w₂‖ = 1 ∧ w₁ + w₂ = 2 * z := by
  let t : ℝ := Real.sqrt (1 - ‖z‖ ^ 2)
  have h1 : 0 ≤ 1 - ‖z‖ ^ 2 := by nlinarith [norm_nonneg z]
  obtain ⟨u, hu, hzu⟩ := exists_unit_polar z
  have hpm (s : ℝ) (hs : s ^ 2 = 1 - ‖z‖ ^ 2) : ‖(‖z‖ : ℂ) + (s : ℂ) * Complex.I‖ = 1 := by
    have hsq : ‖(‖z‖ : ℂ) + (s : ℂ) * Complex.I‖ ^ 2 = 1 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add_mul_I]
      nlinarith
    nlinarith [norm_nonneg ((‖z‖ : ℂ) + (s : ℂ) * Complex.I)]
  refine ⟨((‖z‖ : ℂ) + (t : ℂ) * Complex.I) * u,
    ((‖z‖ : ℂ) + ((-t : ℝ) : ℂ) * Complex.I) * u,
    by rw [norm_mul, hpm t (Real.sq_sqrt h1), hu, mul_one],
    by rw [norm_mul, hpm (-t) (by rw [neg_sq, Real.sq_sqrt h1]), hu, mul_one], ?_⟩
  simp only [Complex.ofReal_neg]
  calc
    ((‖z‖ : ℂ) + (t : ℂ) * Complex.I) * u + ((‖z‖ : ℂ) + -(t : ℂ) * Complex.I) * u
        = 2 * ((‖z‖ : ℂ) * u) := by ring
    _ = 2 * z := by rw [hzu]

private lemma norm_linearMap_le_of_forall_unit_modulus {k : ℕ}
    (f : (Fin k → ℂ) →ₗ[ℂ] ℂ) {C : ℝ}
    (hf : ∀ u : Fin k → ℂ, (∀ i, ‖u i‖ = 1) → ‖f u‖ ≤ C) :
    ∀ a : Fin k → ℂ, (∀ i, ‖a i‖ ≤ 1) → ‖f a‖ ≤ C := by
  classical
  suffices h : ∀ d : ℕ, ∀ a : Fin k → ℂ, (∀ i, ‖a i‖ ≤ 1) →
      (Finset.univ.filter fun i : Fin k ↦ ‖a i‖ ≠ 1).card = d → ‖f a‖ ≤ C from
    fun a ha ↦ h _ a ha rfl
  intro d; induction d with
  | zero =>
    intro a _ hcard
    refine hf a fun i ↦ by_contra fun hi ↦ Finset.notMem_empty i
      (Finset.card_eq_zero.mp hcard ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ i, hi⟩)
  | succ d ih =>
    intro a ha hcard
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < (Finset.univ.filter
      fun i : Fin k ↦ ‖a i‖ ≠ 1).card)
    obtain ⟨w₁, w₂, hw₁, hw₂, hwsum⟩ := exists_unit_modulus_midpoint (ha i₀)
    have hupd (w : ℂ) (hw : ‖w‖ = 1) : ‖f (Function.update a i₀ w)‖ ≤ C := by
      refine ih _ (fun i ↦ by by_cases hi : i = i₀ <;> simp [hi, hw, ha i]) ?_
      have hfilt : (Finset.univ.filter fun i : Fin k ↦ ‖Function.update a i₀ w i‖ ≠ 1) =
          (Finset.univ.filter fun i : Fin k ↦ ‖a i‖ ≠ 1).erase i₀ := by
        ext i; by_cases hi : i = i₀ <;> simp [hi, hw]
      rw [hfilt, Finset.card_erase_of_mem hi₀, hcard]; omega
    have hsum_vec : Function.update a i₀ w₁ + Function.update a i₀ w₂ = (2 : ℂ) • a := by
      ext i; by_cases hi : i = i₀
      · subst hi; simp [hwsum]
      · simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Function.update_of_ne hi]; ring
    have hfa : (2 : ℂ) * f a = f (Function.update a i₀ w₁) + f (Function.update a i₀ w₂) := by
      rw [← smul_eq_mul, ← map_smul, ← hsum_vec, map_add]
    have htwo : 2 * ‖f a‖ ≤ 2 * C := calc
      2 * ‖f a‖ = ‖(2 : ℂ) * f a‖ := by rw [norm_mul, Complex.norm_ofNat]
      _ = ‖f (Function.update a i₀ w₁) + f (Function.update a i₀ w₂)‖ := by rw [hfa]
      _ ≤ ‖f (Function.update a i₀ w₁)‖ + ‖f (Function.update a i₀ w₂)‖ := norm_add_le _ _
      _ ≤ C + C := add_le_add (hupd w₁ hw₁) (hupd w₂ hw₂)
      _ = 2 * C := by ring
    linarith

private lemma traceInner_torusRankOne {m n : ℕ} (X : Matrix (Fin m) (Fin n) ℂ)
    (l : Fin m → ℂ) (r : Fin n → ℂ) :
    traceInner X (Matrix.of fun i j ↦ star (l i) * r j) =
      formB X (BilinDom.pair l (star r)) := by
  rw [traceInner_eq_sum, formB_pair]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [Matrix.of_apply, star_mul, star_star, Pi.star_apply]; ring

/-- Polar duality between the bilinear unit ball and the closed convex hull of torus rank-one
matrices: `unitBallB m n = polarSet (unitBallS m n)`. -/
theorem unitBallB_eq_polarSet_unitBallS (m n : ℕ) :
    unitBallB m n = polarSet (unitBallS m n) := by
  ext X
  refine ⟨fun hX ↦ ?_, fun hX ↦ ?_⟩
  · have hsub_gen : torusRankOneSet m n ⊆ polarSet {X} := by
      rintro Y ⟨l, r, hl, hr, rfl⟩ Z hZ
      rw [Set.mem_singleton_iff.mp hZ, ← traceInner_conj_symm, norm_star,
        traceInner_torusRankOne]
      have hl' : ‖l‖ ≤ 1 := (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun i ↦ (hl i).le
      have hr' : ‖star r‖ ≤ 1 :=
        (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun j ↦ by simp [hr j]
      have hle := (formB X).le_opNorm (BilinDom.pair l (star r))
      rw [Fin.prod_univ_two, BilinDom.pair_zero, BilinDom.pair_one] at hle
      exact hle.trans ((mul_le_of_le_one_right (norm_nonneg _)
        ((mul_le_mul hl' hr' (norm_nonneg _) zero_le_one).trans_eq (one_mul 1))).trans hX)
    have hsub : unitBallS m n ⊆ polarSet {X} :=
      closure_minimal (convexHull_min hsub_gen (convex_polarSet {X})) (isClosed_polarSet {X})
    intro Y hY
    have hYX : ‖traceInner Y X‖ ≤ 1 := hsub hY X rfl
    rwa [← traceInner_conj_symm, norm_star] at hYX
  · have hunit (l : Fin m → ℂ) (r : Fin n → ℂ) (hl : ∀ i, ‖l i‖ = 1) (hr : ∀ j, ‖r j‖ = 1) :
        ‖formB X (BilinDom.pair l r)‖ ≤ 1 := by
      let Y : Matrix (Fin m) (Fin n) ℂ := Matrix.of fun i j ↦ star (l i) * star (r j)
      have htr : traceInner X Y = formB X (BilinDom.pair l r) := by
        simpa [Y, star_star] using traceInner_torusRankOne X l (star r)
      rw [← htr]
      exact hX Y (torusRankOneSet_subset_unitBallS m n
        ⟨l, star r, hl, fun j ↦ by simp [hr j], rfl⟩)
    have hleft (a : Fin m → ℂ) (r : Fin n → ℂ) (ha : ∀ i, ‖a i‖ ≤ 1) (hr : ∀ j, ‖r j‖ = 1) :
        ‖formB X (BilinDom.pair a r)‖ ≤ 1 :=
      norm_linearMap_le_of_forall_unit_modulus
        ({ toFun := fun u ↦ formB X (BilinDom.pair u r)
           map_add' := fun _ _ ↦ by simp [formB_pair, mul_add, add_mul, Finset.sum_add_distrib]
           map_smul' := fun c u ↦ by
             simp only [formB_pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
             exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring })
        (fun l hl ↦ hunit l r hl hr) a ha
    have hboth (a : Fin m → ℂ) (b : Fin n → ℂ) (ha : ‖a‖ ≤ 1) (hb : ‖b‖ ≤ 1) :
        ‖formB X (BilinDom.pair a b)‖ ≤ 1 :=
      norm_linearMap_le_of_forall_unit_modulus
        ({ toFun := fun v ↦ formB X (BilinDom.pair a v)
           map_add' := fun _ _ ↦ by simp [formB_pair, mul_add, Finset.sum_add_distrib]
           map_smul' := fun c v ↦ by
             simp only [formB_pair, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
             exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring })
        (fun r hr ↦ hleft a r (fun i ↦ (norm_le_pi_norm a i).trans ha) hr)
        b (fun j ↦ (norm_le_pi_norm b j).trans hb)
    rw [mem_unitBallB_iff]
    refine (formB X).opNorm_le_bound zero_le_one fun v ↦ ?_
    obtain ⟨a, b, rfl⟩ : ∃ (a : Fin m → ℂ) (b : Fin n → ℂ), v = BilinDom.pair a b :=
      ⟨v 0, v 1, (BilinDom.pair_eta v).symm⟩
    have hprod : ∏ r : Fin 2, ‖BilinDom.pair a b r‖ = ‖a‖ * ‖b‖ := by
      rw [Fin.prod_univ_two]; rfl
    rw [one_mul, hprod]
    by_cases ha0 : ‖a‖ = 0
    · have h0 : ∀ i, a i = 0 := fun i ↦ congrFun (norm_eq_zero.mp ha0) i
      rw [formB_pair, ha0, zero_mul]; simp [h0]
    · by_cases hb0 : ‖b‖ = 0
      · have h0 : ∀ j, b j = 0 := fun j ↦ congrFun (norm_eq_zero.mp hb0) j
        rw [formB_pair, hb0, mul_zero]; simp [h0]
      · have ha_pos : 0 < ‖a‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm ha0)
        have hb_pos : 0 < ‖b‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hb0)
        let a' : Fin m → ℂ := ((‖a‖⁻¹ : ℝ) : ℂ) • a
        let b' : Fin n → ℂ := ((‖b‖⁻¹ : ℝ) : ℂ) • b
        have hunit_norm {k : ℕ} (w : Fin k → ℂ) (hw : 0 < ‖w‖) :
            ‖(((‖w‖⁻¹ : ℝ) : ℂ) • w)‖ ≤ 1 := by
          rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_pos.mpr hw).le,
            inv_mul_cancel₀ hw.ne']
        have hscale : formB X (BilinDom.pair a b) =
            (‖a‖ : ℂ) * (‖b‖ : ℂ) * formB X (BilinDom.pair a' b') := by
          have hinv {k : ℕ} (w : Fin k → ℂ) (hw : 0 < ‖w‖) :
              ((‖w‖ : ℝ) : ℂ) • (((‖w‖⁻¹ : ℝ) : ℂ) • w) = w := by
            simp only [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ hw.ne',
              Complex.ofReal_one, one_smul]
          conv_lhs => rw [← hinv a ha_pos, ← hinv b hb_pos]
          simp only [formB_pair, a', b', Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by
            change X i j * (((‖a‖ : ℂ) * (((‖a‖⁻¹ : ℝ) : ℂ) * a i))) *
                (((‖b‖ : ℂ) * (((‖b‖⁻¹ : ℝ) : ℂ) * b j))) =
              (‖a‖ : ℂ) * (‖b‖ : ℂ) *
                (X i j * (((‖a‖⁻¹ : ℝ) : ℂ) * a i) * (((‖b‖⁻¹ : ℝ) : ℂ) * b j))
            ring
        rw [hscale, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real,
          Real.norm_of_nonneg ha_pos.le, Real.norm_of_nonneg hb_pos.le]
        exact mul_le_of_le_one_right (mul_nonneg ha_pos.le hb_pos.le)
          (hboth a' b' (hunit_norm a ha_pos) (hunit_norm b hb_pos))

/-- Dual form of polar duality: `polarSet (unitBallB m n) = unitBallS m n`. -/
theorem polarSet_unitBallB_eq_unitBallS (m n : ℕ) :
    polarSet (unitBallB m n) = unitBallS m n := by
  rw [unitBallB_eq_polarSet_unitBallS, bipolar_unitBallS]

end BilinearPolarity

/-! ### Grothendieck Inclusion and Rank-One Closed Convex Hull -/

section GrothendieckInclusion

/-- Grothendieck inclusion between the Schur unit ball and the torus rank-one closed convex hull:
`unitBallCS m n ⊆ K_G^ℂ • unitBallS m n`. -/
theorem unitBallCS_subset_smul_unitBallS (m n : ℕ) :
    unitBallCS m n ⊆ (complexGrothendieckConst : ℝ) • unitBallS m n := by
  intro Y hY
  have hK_pos : 0 < complexGrothendieckConst := complexGrothendieckConst_pos
  have hscaled : (complexGrothendieckConst⁻¹ : ℝ) • Y ∈ unitBallS m n := by
    rw [← polarSet_unitBallB_eq_unitBallS]
    intro X hX
    obtain ⟨L, R, hmul, hL, hR⟩ := (cbNorm_schurS_le_one_iff_exists_conjTranspose_mul Y).mp hY
    let d : ℕ := min m n
    let u : Fin m → EuclideanSpace ℂ (Fin d) := fun i ↦ WithLp.toLp 2 fun k ↦ star (L k i)
    let v : Fin n → EuclideanSpace ℂ (Fin d) := fun j ↦ WithLp.toLp 2 fun k ↦ star (R k j)
    have hu : ∀ i, ‖u i‖ ≤ 1 := fun i ↦ by
      rw [EuclideanSpace.norm_eq]
      simpa [u] using (Matrix.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm L i).trans hL
    have hv : ∀ j, ‖v j‖ ≤ 1 := fun j ↦ by
      rw [EuclideanSpace.norm_eq]
      simpa [v] using (Matrix.sqrt_sum_norm_sq_col_le_maxColEuclideanNorm R j).trans hR
    have htr : traceInner X Y = ∑ i : Fin m, ∑ j : Fin n, X i j * ⟪u i, v j⟫_ℂ := by
      rw [traceInner_eq_sum]
      refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← hmul, Matrix.mul_apply, PiLp.inner_apply, star_sum, mul_comm]
      congr 1; refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [u, v, Matrix.conjTranspose_apply, RCLike.inner_apply, RCLike.star_def, star_mul]
    have hbound : ‖traceInner X Y‖ ≤ complexGrothendieckConst := by
      rw [htr]
      exact (norm_sum_sum_mul_inner_le_complexGrothendieckConst X u v hu hv).trans
        ((mul_le_mul_of_nonneg_left hX hK_pos.le).trans_eq (mul_one _))
    change ‖traceInner (((complexGrothendieckConst⁻¹ : ℝ) : ℂ) • Y) X‖ ≤ 1
    rw [traceInner_smul_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg (inv_pos.mpr hK_pos).le, ← traceInner_conj_symm X Y, norm_star]
    exact (mul_le_mul_of_nonneg_left hbound (inv_pos.mpr hK_pos).le).trans_eq
      (inv_mul_cancel₀ hK_pos.ne')
  exact Set.mem_smul_set.mpr ⟨(complexGrothendieckConst⁻¹ : ℝ) • Y, hscaled, by
    rw [smul_smul, mul_inv_cancel₀ hK_pos.ne', one_smul]⟩

/-- Every complex `m × n` matrix `X` lies in the closed convex hull of rank-one matrices
`Y i j = star (l i) * r j` with `‖l i‖, ‖r j‖ ≤ √(K_G^ℂ) · √‖S_X‖`. -/
theorem mem_closedConvexHull_rankOne_grothendieck {m n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℂ) :
    X ∈ closure (convexHull ℝ
      { Y : Matrix (Fin m) (Fin n) ℂ |
        ∃ (l : Fin m → ℂ) (r : Fin n → ℂ),
          (∀ i, ‖l i‖ ≤ Real.sqrt complexGrothendieckConst * Real.sqrt ‖schurS X‖) ∧
          (∀ j, ‖r j‖ ≤ Real.sqrt complexGrothendieckConst * Real.sqrt ‖schurS X‖) ∧
          Y = Matrix.of fun i j ↦ star (l i) * r j }) := by
  let ρ : ℝ := Real.sqrt complexGrothendieckConst * Real.sqrt ‖schurS X‖
  let G : Set (Matrix (Fin m) (Fin n) ℂ) :=
    { Y | ∃ (l : Fin m → ℂ) (r : Fin n → ℂ),
        (∀ i, ‖l i‖ ≤ ρ) ∧ (∀ j, ‖r j‖ ≤ ρ) ∧ Y = Matrix.of fun i j ↦ star (l i) * r j }
  change X ∈ closure (convexHull ℝ G)
  have hρ_nonneg : 0 ≤ ρ := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  by_cases hnorm : ‖schurS X‖ = 0
  · have hX0 : X = 0 := (Matrix.schurMultiplierNorm_eq_zero_iff X).mp (norm_schurS_eq X ▸ hnorm)
    exact subset_closure (subset_convexHull ℝ G
      ⟨0, 0, fun _ ↦ by simpa using hρ_nonneg, fun _ ↦ by simpa using hρ_nonneg,
        by ext i j; simp [hX0]⟩)
  · have ha_pos : 0 < ‖schurS X‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hnorm)
    have hK_pos : 0 < complexGrothendieckConst := complexGrothendieckConst_pos
    have hscaled_mem : (‖schurS X‖⁻¹ : ℝ) • X ∈ unitBallCS m n := by
      rw [mem_unitBallCS_iff, cbNorm_schurS_eq]
      change (((‖schurS X‖⁻¹ : ℝ) : ℂ) • X).schurMultiplierNorm ≤ 1
      rw [Matrix.schurMultiplierNorm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_pos.mpr ha_pos).le, ← norm_schurS_eq, inv_mul_cancel₀ ha_pos.ne']
    obtain ⟨Z, hZ, hKZ⟩ := Set.mem_smul_set.mp (unitBallCS_subset_smul_unitBallS m n hscaled_mem)
    let s : ℝ := complexGrothendieckConst * ‖schurS X‖
    have hX_eq : X = s • Z := calc
      X = (‖schurS X‖ : ℝ) • ((‖schurS X‖⁻¹ : ℝ) • X) := by
        rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
      _ = (‖schurS X‖ : ℝ) • (complexGrothendieckConst • Z) := by rw [← hKZ]
      _ = s • Z := by rw [smul_smul, mul_comm]
    have hρ_sq : ρ * ρ = s := calc
      ρ * ρ = (Real.sqrt complexGrothendieckConst) ^ 2 * (Real.sqrt ‖schurS X‖) ^ 2 := by
        dsimp [ρ]; ring
      _ = s := by rw [Real.sq_sqrt hK_pos.le, Real.sq_sqrt ha_pos.le]
    let f : Matrix (Fin m) (Fin n) ℂ →ₗ[ℝ] Matrix (Fin m) (Fin n) ℂ :=
      LinearMap.lsmul ℝ (Matrix (Fin m) (Fin n) ℂ) s
    have hgen : torusRankOneSet m n ⊆ f ⁻¹' convexHull ℝ G := by
      rintro W ⟨l, r, hl, hr, rfl⟩
      refine subset_convexHull ℝ G ⟨fun i ↦ (ρ : ℂ) * l i, fun j ↦ (ρ : ℂ) * r j,
        fun i ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nonneg, hl i, mul_one],
        fun j ↦ by rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg hρ_nonneg, hr j, mul_one],
        ?_⟩
      ext i j
      change (s : ℂ) * (star (l i) * r j) = star ((ρ : ℂ) * l i) * ((ρ : ℂ) * r j)
      rw [star_mul, Complex.star_def, Complex.conj_ofReal, ← hρ_sq, Complex.ofReal_mul]; ring
    have hhull : (fun W ↦ s • W) '' convexHull ℝ (torusRankOneSet m n) ⊆ convexHull ℝ G := by
      rintro _ ⟨W, hW, rfl⟩
      exact convexHull_min hgen ((convex_convexHull ℝ G).linear_preimage f) hW
    rw [hX_eq]
    exact closure_mono hhull
      (image_closure_subset_closure_image (continuous_const_smul s) ⟨Z, hZ, rfl⟩)

end GrothendieckInclusion

end

end Papers.arxiv_2301_05005
