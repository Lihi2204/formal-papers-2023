module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alon Agin, "Constructing Displacement
   Vectors", arXiv:2308.03049, https://arxiv.org/abs/2308.03049, DOI:
   https://doi.org/10.2140/cnt.2024.13.239. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_03049.RectangleSelection

/-!
# Finite-Stage Approximation Cylinders, Convergence, and Congruence Recurrence

Formalizes the finite-stage rational approximation vectors $\vec{v}_n$, displacement vectors
$\vec{\psi}_{n,j}$, radii $R_{n,j}$, and approximation cylinders $\Pi_{n,j}$, the lattice
embedding and recurrence-admissible residue predicate `IsCongrRecurrence`, the full inductive
target predicate `IsTheoremTwoSeq` for `(2.1)`–`(2.7)` and $\mathbb{Z}^3$-bases, and the
geometric cylinder/limit/volume-identity lemmas needed for the inductive construction.

## Main declarations

- **Sequence, cylinder, and congruence definitions**: `approxVec`, `stepDisp`, `stepRadius`,
  `stepCylinder`, `approxLatVec`, `intVecToCyl`, `intVecToCyl_injective`, `range_intVecToCyl`,
  `congrTargetExt`, `IsCongrRecurrence`, `IsTheoremTwoSeq`, together with `_def` / `_apply` /
  `_iff` / `@[simp]` lemmas.
- **Step geometry & convergence**: `tendsto_vCand_of_rectK`, `cyl_self_eq_of_b2Set`,
  `eventually_cyl_outside_finite_target`, `three_mem_cyl_prev_of_le`, `qCand_mul_diagQuad_sq_eq`.
- **Concrete witness**: `stepCylinder_concrete_witness`.

## Source correspondence

- `main.tex`, lines 178, 350–440: $\vec{v}_n$ (`approxVec`),
  $\vec{\psi}_{n,j}$ (`stepDisp`), $R_{n,j}$ (`stepRadius`), $\Pi_{n,j}$ (`stepCylinder`),
  residue recurrence (`IsCongrRecurrence`), and Theorem 2 predicate (`IsTheoremTwoSeq`).
- `main.tex`, lines 1297–1383, 1414–1514: $\vec{v}_n$ limit,
  radius-denominator identity, and finite-stage cylinder characterization.

-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2308_03049

/-! ### Section 1: Sequences, Cylinders, and Congruence Extensions -/

section Definitions

/-- Rational approximation vector $\vec{v}_n := q_n^{-1} \vec{p}_n$ in $\mathbb{R}^2$. -/
noncomputable def approxVec (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n : ℕ) : Fin 2 → ℝ :=
  ((q n : ℝ)⁻¹) • fun i : Fin 2 ↦ (p n i : ℝ)

/-- Definitional unfolding of `approxVec`. -/
theorem approxVec_def (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n : ℕ) :
    approxVec q p n = ((q n : ℝ)⁻¹) • fun i : Fin 2 ↦ (p n i : ℝ) := rfl

/-- Coordinatewise evaluation of `approxVec`. -/
@[simp, grind =]
theorem approxVec_apply (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n : ℕ) (i : Fin 2) :
    approxVec q p n i = (q n : ℝ)⁻¹ * (p n i : ℝ) := rfl

/-- Finite-stage displacement vector $\vec{\psi}_{n,j} := q_{j-1} \vec{v}_n - \vec{p}_{j-1}$
(`1 ≤ j ≤ n`). -/
noncomputable def stepDisp (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n j : ℕ) : Fin 2 → ℝ :=
  (q (j - 1) : ℝ) • approxVec q p n - fun i : Fin 2 ↦ (p (j - 1) i : ℝ)

/-- Definitional unfolding of `stepDisp`. -/
theorem stepDisp_def (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n j : ℕ) :
    stepDisp q p n j = (q (j - 1) : ℝ) • approxVec q p n - fun i : Fin 2 ↦ (p (j - 1) i : ℝ) :=
  rfl

/-- Coordinatewise evaluation of `stepDisp`. -/
@[simp, grind =]
theorem stepDisp_apply (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) (n j : ℕ) (i : Fin 2) :
    stepDisp q p n j i = (q (j - 1) : ℝ) * approxVec q p n i - (p (j - 1) i : ℝ) := rfl

/-- Finite-stage approximation radius $R_{n,j} := N(\vec{\psi}_{n,j})$. -/
noncomputable def stepRadius (N : Seminorm ℝ (Fin 2 → ℝ)) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (n j : ℕ) : ℝ :=
  N (stepDisp q p n j)

/-- Definitional unfolding of `stepRadius`. -/
theorem stepRadius_def (N : Seminorm ℝ (Fin 2 → ℝ)) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (n j : ℕ) : stepRadius N q p n j = N (stepDisp q p n j) := rfl

/-- Finite-stage approximation cylinder $\Pi_{n,j} := \Pi(\vec{v}_n, q_j, R_{n,j})$. -/
noncomputable def stepCylinder (N : Seminorm ℝ (Fin 2 → ℝ)) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (n j : ℕ) : Set (ℝ × (Fin 2 → ℝ)) :=
  TauCeti.bestApproxCylinder N (approxVec q p n) q p j

/-- Definitional unfolding of `stepCylinder`. -/
theorem stepCylinder_def (N : Seminorm ℝ (Fin 2 → ℝ)) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (n j : ℕ) : stepCylinder N q p n j = TauCeti.bestApproxCylinder N (approxVec q p n) q p j :=
  rfl

/-- Membership characterization for `stepCylinder`. -/
@[simp, grind =]
theorem mem_stepCylinder_iff (N : Seminorm ℝ (Fin 2 → ℝ)) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ)
    (n j : ℕ) (z : ℝ × (Fin 2 → ℝ)) :
    z ∈ stepCylinder N q p n j ↔
      0 ≤ z.1 ∧ z.1 ≤ (q j : ℝ) ∧ N (z.1 • approxVec q p n - z.2) ≤ stepRadius N q p n j :=
  Iff.rfl

/-- Embeds a pair `(q, p) ∈ ℕ × ℤ²` into `Fin 3 → ℤ` as `![(q : ℤ), p 0, p 1]`. -/
def approxLatVec (q : ℕ) (p : Fin 2 → ℤ) : Fin 3 → ℤ :=
  ![(q : ℤ), p 0, p 1]

/-- Definitional unfolding of `approxLatVec`. -/
theorem approxLatVec_def (q : ℕ) (p : Fin 2 → ℤ) :
    approxLatVec q p = ![(q : ℤ), p 0, p 1] := rfl

@[simp, grind =]
theorem approxLatVec_zero (q : ℕ) (p : Fin 2 → ℤ) : approxLatVec q p 0 = (q : ℤ) := rfl

@[simp, grind =]
theorem approxLatVec_one (q : ℕ) (p : Fin 2 → ℤ) : approxLatVec q p 1 = p 0 := rfl

@[simp, grind =]
theorem approxLatVec_two (q : ℕ) (p : Fin 2 → ℤ) : approxLatVec q p 2 = p 1 := rfl

/-- Embeds `w : Fin 3 → ℤ` into cylinder space `ℝ × (Fin 2 → ℝ)`. -/
def intVecToCyl (w : Fin 3 → ℤ) : ℝ × (Fin 2 → ℝ) :=
  ((w 0 : ℝ), fun i : Fin 2 ↦ (w i.succ : ℝ))

/-- Definitional unfolding of `intVecToCyl`. -/
theorem intVecToCyl_def (w : Fin 3 → ℤ) :
    intVecToCyl w = ((w 0 : ℝ), fun i : Fin 2 ↦ (w i.succ : ℝ)) := rfl

/-- Injectivity of `intVecToCyl`. -/
theorem intVecToCyl_injective : Function.Injective intVecToCyl := by
  intro u w h
  have h0 : u 0 = w 0 := Int.cast_injective (congrArg Prod.fst h)
  have h12 (i : Fin 2) : u i.succ = w i.succ :=
    Int.cast_injective (congrFun (congrArg Prod.snd h) i)
  ext j
  fin_cases j
  · exact h0
  · exact h12 0
  · exact h12 1

/-- Range identification between `intVecToCyl` and `ℤ × (Fin 2 → ℤ)` casts. -/
theorem range_intVecToCyl :
    Set.range intVecToCyl =
      Set.range fun z : ℤ × (Fin 2 → ℤ) ↦ ((z.1 : ℝ), fun i : Fin 2 ↦ (z.2 i : ℝ)) := by
  ext p
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨(w 0, ![w 1, w 2]), Prod.ext rfl (by ext i; fin_cases i <;> rfl)⟩
  · rintro ⟨⟨a, b⟩, rfl⟩
    exact ⟨![a, b 0, b 1], Prod.ext rfl (by ext i; fin_cases i <;> rfl)⟩

/-- Extended residue target sequence with `z₀ = 1` and `z₋₁ = z₋₂ = 0`. -/
def congrTargetExt (z : ℕ → ℕ) (k : ℤ) : ℤ :=
  if 1 ≤ k then (z k.toNat : ℤ) else if k = 0 then 1 else 0

/-- Definitional unfolding of `congrTargetExt`. -/
theorem congrTargetExt_def (z : ℕ → ℕ) (k : ℤ) :
    congrTargetExt z k = if 1 ≤ k then (z k.toNat : ℤ) else if k = 0 then 1 else 0 := rfl

@[simp]
theorem congrTargetExt_zero (z : ℕ → ℕ) : congrTargetExt z 0 = 1 := rfl

@[simp]
theorem congrTargetExt_neg_one (z : ℕ → ℕ) : congrTargetExt z (-1) = 0 := rfl

@[simp]
theorem congrTargetExt_neg_two (z : ℕ → ℕ) : congrTargetExt z (-2) = 0 := rfl

@[simp]
theorem congrTargetExt_natCast_succ (z : ℕ → ℕ) (n : ℕ) :
    congrTargetExt z ((n : ℤ) + 1) = (z (n + 1) : ℤ) := by
  have h1 : (1 : ℤ) ≤ (n : ℤ) + 1 := by omega
  have h2 : ((n : ℤ) + 1).toNat = n + 1 := by omega
  simp [congrTargetExt_def, h1, h2]

/-- Evaluation of `congrTargetExt z (n : ℤ)` for `1 ≤ n`. -/
theorem congrTargetExt_of_one_le (z : ℕ → ℕ) {n : ℕ} (hn : 1 ≤ n) :
    congrTargetExt z (n : ℤ) = (z n : ℤ) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp [Nat.cast_add]

/-- Admissibility recurrence $z_n \equiv s z_{n-1} + i z_{n-2} \pm z_{n-3} \pmod m$ for
`n ≥ 1`, with `z₀ = 1`, `z₋₁ = z₋₂ = 0`. -/
def IsCongrRecurrence (m : ℕ) (z : ℕ → ℕ) : Prop :=
  ∀ n : ℕ, 1 ≤ n → ∃ s i σ : ℤ, (σ = 1 ∨ σ = -1) ∧
    (z n : ℤ) ≡ s * congrTargetExt z ((n : ℤ) - 1) + i * congrTargetExt z ((n : ℤ) - 2) +
      σ * congrTargetExt z ((n : ℤ) - 3) [ZMOD m]

/-- Definitional unfolding of `IsCongrRecurrence`. -/
theorem isCongrRecurrence_def (m : ℕ) (z : ℕ → ℕ) :
    IsCongrRecurrence m z =
      (∀ n : ℕ, 1 ≤ n → ∃ s i σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (z n : ℤ) ≡ s * congrTargetExt z ((n : ℤ) - 1) + i * congrTargetExt z ((n : ℤ) - 2) +
          σ * congrTargetExt z ((n : ℤ) - 3) [ZMOD m]) := rfl

/-- Characterization of `IsCongrRecurrence`. -/
@[simp, grind =]
theorem isCongrRecurrence_iff (m : ℕ) (z : ℕ → ℕ) :
    IsCongrRecurrence m z ↔
      ∀ n : ℕ, 1 ≤ n → ∃ s i σ : ℤ, (σ = 1 ∨ σ = -1) ∧
        (z n : ℤ) ≡ s * congrTargetExt z ((n : ℤ) - 1) + i * congrTargetExt z ((n : ℤ) - 2) +
          σ * congrTargetExt z ((n : ℤ) - 3) [ZMOD m] := Iff.rfl

/-- Complete inductive predicate on finite-stage approximation sequences `(q, p)` capturing
cylinder minimality and interior disjointness, superlinear denominator growth `n * q (n - 1) < q n`,
geometric radius decay `2 * R_{n,j} < R_{n,j-1}`, normalized radius containment in
`interior (I (j - 1))`, dyadic Cauchy bounds `2 ^ (-n)`, cone-interior and alternating
opposite-quadrant directions, residue congruences `q n ≡ z n [MOD m]`, and the
$\mathbb{Z}^3$-basis property for `n ≥ 2`. -/
def IsTheoremTwoSeq (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ) (m : ℕ)
    (z : ℕ → ℕ) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) : Prop :=
  ((∀ n : ℕ, 1 ≤ n →
      stepCylinder N q p n n ∩ Set.range intVecToCyl =
        intVecToCyl '' {approxLatVec (q n) (p n), approxLatVec (q (n - 1)) (p (n - 1)),
          approxLatVec (q n) (p n) - approxLatVec (q (n - 1)) (p (n - 1)), 0}) ∧
    (∀ n j : ℕ, 1 ≤ j → j ≤ n - 1 →
      stepCylinder N q p n j ∩ Set.range intVecToCyl ⊆
        intVecToCyl '' {approxLatVec (q j) (p j), approxLatVec (q (j - 1)) (p (j - 1)),
          approxLatVec (q j) (p j) - approxLatVec (q (j - 1)) (p (j - 1)), 0}) ∧
    (∀ n j : ℕ, 1 ≤ j → j ≤ n →
      Disjoint (interior (stepCylinder N q p n j)) (Set.range intVecToCyl))) ∧
  (q 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n * q (n - 1) < q n) ∧
  (∀ n j : ℕ, 2 ≤ j → j ≤ n → 2 * stepRadius N q p n j < stepRadius N q p n (j - 1)) ∧
  (∀ n j : ℕ, 1 ≤ j → j ≤ n →
    Real.sqrt (q j : ℝ) * stepRadius N q p n j ∈ interior (I (j - 1))) ∧
  (∀ n : ℕ, 1 ≤ n → N (approxVec q p n - approxVec q p (n - 1)) < (2 : ℝ) ^ (-(n : ℤ))) ∧
  ((∀ n j : ℕ, 1 ≤ j → j ≤ n → stepDisp q p n j ∈ interior (coneRegion θ δ)) ∧
    (∀ n j : ℕ, 1 ≤ j → j + 1 ≤ n →
      InOppositeQuadrants (stepDisp q p n j) (stepDisp q p n (j + 1)))) ∧
  (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
  (∀ n : ℕ, 2 ≤ n →
    IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
      (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n)))

/-- Definitional unfolding of `IsTheoremTwoSeq`. -/
theorem isTheoremTwoSeq_def (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ) (m : ℕ)
    (z : ℕ → ℕ) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) :
    IsTheoremTwoSeq N θ δ I m z q p =
      (((∀ n : ℕ, 1 ≤ n →
          stepCylinder N q p n n ∩ Set.range intVecToCyl =
            intVecToCyl '' {approxLatVec (q n) (p n), approxLatVec (q (n - 1)) (p (n - 1)),
              approxLatVec (q n) (p n) - approxLatVec (q (n - 1)) (p (n - 1)), 0}) ∧
        (∀ n j : ℕ, 1 ≤ j → j ≤ n - 1 →
          stepCylinder N q p n j ∩ Set.range intVecToCyl ⊆
            intVecToCyl '' {approxLatVec (q j) (p j), approxLatVec (q (j - 1)) (p (j - 1)),
              approxLatVec (q j) (p j) - approxLatVec (q (j - 1)) (p (j - 1)), 0}) ∧
        (∀ n j : ℕ, 1 ≤ j → j ≤ n →
          Disjoint (interior (stepCylinder N q p n j)) (Set.range intVecToCyl))) ∧
      (q 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n * q (n - 1) < q n) ∧
      (∀ n j : ℕ, 2 ≤ j → j ≤ n → 2 * stepRadius N q p n j < stepRadius N q p n (j - 1)) ∧
      (∀ n j : ℕ, 1 ≤ j → j ≤ n →
        Real.sqrt (q j : ℝ) * stepRadius N q p n j ∈ interior (I (j - 1))) ∧
      (∀ n : ℕ, 1 ≤ n → N (approxVec q p n - approxVec q p (n - 1)) < (2 : ℝ) ^ (-(n : ℤ))) ∧
      ((∀ n j : ℕ, 1 ≤ j → j ≤ n → stepDisp q p n j ∈ interior (coneRegion θ δ)) ∧
        (∀ n j : ℕ, 1 ≤ j → j + 1 ≤ n →
          InOppositeQuadrants (stepDisp q p n j) (stepDisp q p n (j + 1)))) ∧
      (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
      (∀ n : ℕ, 2 ≤ n →
        IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
          (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n)))) := rfl

/-- Characterization of `IsTheoremTwoSeq`. -/
theorem isTheoremTwoSeq_iff (N : Seminorm ℝ (Fin 2 → ℝ)) (θ δ : ℝ) (I : ℕ → Set ℝ) (m : ℕ)
    (z : ℕ → ℕ) (q : ℕ → ℕ) (p : ℕ → Fin 2 → ℤ) :
    IsTheoremTwoSeq N θ δ I m z q p ↔
      ((∀ n : ℕ, 1 ≤ n →
          stepCylinder N q p n n ∩ Set.range intVecToCyl =
            intVecToCyl '' {approxLatVec (q n) (p n), approxLatVec (q (n - 1)) (p (n - 1)),
              approxLatVec (q n) (p n) - approxLatVec (q (n - 1)) (p (n - 1)), 0}) ∧
        (∀ n j : ℕ, 1 ≤ j → j ≤ n - 1 →
          stepCylinder N q p n j ∩ Set.range intVecToCyl ⊆
            intVecToCyl '' {approxLatVec (q j) (p j), approxLatVec (q (j - 1)) (p (j - 1)),
              approxLatVec (q j) (p j) - approxLatVec (q (j - 1)) (p (j - 1)), 0}) ∧
        (∀ n j : ℕ, 1 ≤ j → j ≤ n →
          Disjoint (interior (stepCylinder N q p n j)) (Set.range intVecToCyl))) ∧
      (q 0 = 1 ∧ ∀ n : ℕ, 1 ≤ n → n * q (n - 1) < q n) ∧
      (∀ n j : ℕ, 2 ≤ j → j ≤ n → 2 * stepRadius N q p n j < stepRadius N q p n (j - 1)) ∧
      (∀ n j : ℕ, 1 ≤ j → j ≤ n →
        Real.sqrt (q j : ℝ) * stepRadius N q p n j ∈ interior (I (j - 1))) ∧
      (∀ n : ℕ, 1 ≤ n → N (approxVec q p n - approxVec q p (n - 1)) < (2 : ℝ) ^ (-(n : ℤ))) ∧
      ((∀ n j : ℕ, 1 ≤ j → j ≤ n → stepDisp q p n j ∈ interior (coneRegion θ δ)) ∧
        (∀ n j : ℕ, 1 ≤ j → j + 1 ≤ n →
          InOppositeQuadrants (stepDisp q p n j) (stepDisp q p n (j + 1)))) ∧
      (∀ n : ℕ, 1 ≤ n → q n ≡ z n [MOD m]) ∧
      (∀ n : ℕ, 2 ≤ n →
        IsIntLatticeBasis3 (approxLatVec (q (n - 2)) (p (n - 2)))
          (approxLatVec (q (n - 1)) (p (n - 1))) (approxLatVec (q n) (p n))) := Iff.rfl

end Definitions

/-! ### Section 2: Step Cylinder Geometry, Convergence, and Radius Identity -/

section StepGeometry

private lemma seminorm_continuous_local {d : ℕ} (N : Seminorm ℝ (Fin d → ℝ)) : Continuous N := by
  let C : ℝ := ∑ i : Fin d, N (Pi.single i (1 : ℝ))
  have hC : 0 ≤ C := Finset.sum_nonneg fun _ _ ↦ apply_nonneg N _
  refine (LipschitzWith.of_dist_le_mul (K := C.toNNReal) fun x y ↦ ?_).continuous
  rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal C hC]
  have htri (a b : Fin d → ℝ) : N a - N b ≤ N (a - b) := by
    have h := map_add_le_add N (a - b) b; rw [sub_add_cancel] at h; linarith
  have habs : |N x - N y| ≤ N (x - y) :=
    abs_sub_le_iff.mpr ⟨htri x y, by rw [map_sub_rev N x y]; exact htri y x⟩
  refine habs.trans ?_
  have hx : x - y = ∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc N (x - y) = N (∑ i : Fin d, (x - y) i • Pi.single i (1 : ℝ)) := by conv_lhs => rw [hx]
    _ ≤ ∑ i : Fin d, N ((x - y) i • Pi.single i (1 : ℝ)) :=
        Finset.le_sum_of_subadditive N (map_zero N).le (map_add_le_add N) _ _
    _ = ∑ i : Fin d, |(x - y) i| * N (Pi.single i (1 : ℝ)) :=
        Finset.sum_congr rfl fun i _ ↦ by rw [map_smul_eq_mul, Real.norm_eq_abs]
    _ ≤ ∑ i : Fin d, ‖x - y‖ * N (Pi.single i (1 : ℝ)) := Finset.sum_le_sum fun i _ ↦
        mul_le_mul_of_nonneg_right (norm_le_pi_norm (x - y) i) (apply_nonneg N _)
    _ = C * ‖x - y‖ := by rw [← Finset.mul_sum, mul_comm]

private lemma intVecToCyl_mem_approxCylinder_zero_iff (N : Seminorm ℝ (Fin 2 → ℝ))
    (v ψ : Fin 2 → ℝ) {E : ℝ} (hE : 0 ≤ E) :
    intVecToCyl 0 ∈ TauCeti.approxCylinder N v E (N ψ) := by
  simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Pi.zero_apply, Int.cast_zero,
    le_refl, true_and, hE, zero_smul]
  have h0 : (0 : Fin 2 → ℝ) - (fun _ : Fin 2 ↦ (0 : ℝ)) = 0 := by ext i; simp
  rw [h0, map_zero]
  exact apply_nonneg N ψ

private lemma pi1Cylinder_symm_mem {c D q : ℝ} (hc : 0 ≤ c) (z w : ℝ × (Fin 2 → ℝ))
    (hz : 0 < z.1) (hw : w ∈ pi1Cylinder c D q hc z) :
    (z.1 - w.1, z.2 - w.2) ∈ pi1Cylinder c D q hc z := by
  rw [mem_pi1Cylinder_iff] at hw ⊢
  rw [abs_of_pos hz] at hw ⊢
  refine ⟨by linarith [hw.2.1], by linarith [hw.1], ?_⟩
  have hvec : (z.1 - w.1) • (z.1⁻¹ • z.2) - (z.2 - w.2) = -(w.1 • (z.1⁻¹ • z.2) - w.2) := by
    ext i; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
    have hmul : z.1 * (z.1⁻¹ * z.2 i) = z.2 i := mul_inv_cancel_left₀ hz.ne' _
    ring_nf
    simp [hz.ne']
  rw [hvec, map_neg_eq_map]
  exact hw.2.2

private lemma gl_mulVec_int_eq_of_eq {G : GL (Fin 3) ℝ} {u w : Fin 3 → ℤ}
    (h : G.1.mulVec (fun j ↦ (u j : ℝ)) = G.1.mulVec (fun j ↦ (w j : ℝ))) : u = w := by
  have hinv := congrArg (G⁻¹.1.mulVec) h
  have h1 : G⁻¹.1 * G.1 = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel, Matrix.GeneralLinearGroup.coe_one]
  simp only [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] at hinv
  ext j; exact Int.cast_injective (congr_fun hinv j)

/-- Convergence of candidate approximation vectors $\vec{v}_{\mathrm{cand}}(k)$ selected from
`f2Map '' rectK ... (κ k)` to $\vec{v}_{\mathrm{prev}}$, and of normalized shear projections
`![yPrime k / qCand k, H / qCand k]` to `0`. -/
theorem tendsto_vCand_of_rectK {c D : ℝ}
    (hc : 0 < c) (hD : 1 ≤ D)
    {G : GL (Fin 3) ℝ}
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ : Fin 3 → ℤ} (hq1 : 0 < w₁ 0)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    {q₂ L t₀ ε H : ℝ} (hq₂ : 0 ≤ q₂) (hL : 0 < L) (ht₀ : 0 < t₀) (hH : 0 < H)
    (hε : 0 < ε) (hεX : ε < rectX c D (w₁ 0 : ℝ) q₂ L t₀ 0)
    {κ : ℕ → ℕ} (hκ : Tendsto κ atTop atTop)
    {qCand : ℕ → ℤ} {pCand : ℕ → Fin 2 → ℤ} {yPrime : ℕ → ℝ}
    (hq_tend : Tendsto (fun k : ℕ ↦ (qCand k : ℝ)) atTop atTop)
    (hrect : ∀ k : ℕ, ((qCand k : ℝ), ![yPrime k, H]) ∈
      f2Map c (w₁ 0 : ℝ) H hc.le '' rectK c D (w₁ 0 : ℝ) q₂ L t₀ ε (κ k))
    (hG_wCand : ∀ k : ℕ, 0 < qCand k →
      G.1.mulVec (fun j ↦ (approxLatVec (qCand k).toNat (pCand k) j : ℝ)) =
        ![(qCand k : ℝ), yPrime k, H]) :
    let vPrev : Fin 2 → ℝ := ((w₁ 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    let vCand : ℕ → Fin 2 → ℝ := fun k ↦ ((qCand k : ℝ)⁻¹) • fun i : Fin 2 ↦ (pCand k i : ℝ)
    Tendsto vCand atTop (𝓝 vPrev) ∧
      Tendsto (fun k ↦ ![(yPrime k) / (qCand k : ℝ), H / (qCand k : ℝ)])
        atTop (𝓝 (0 : Fin 2 → ℝ)) := by
  intro vPrev vCand
  let q₁ : ℝ := (w₁ 0 : ℝ)
  have hq₁_pos : 0 < q₁ := Int.cast_pos.mpr hq1
  have hY_pos : 0 < rectY c D L t₀ := rectY_pos hc hD hL ht₀
  have hq_pos_ev : ∀ᶠ k : ℕ in atTop, 0 < qCand k := by
    refine (hq_tend.eventually (eventually_gt_atTop (0 : ℝ))).mono fun k hk ↦ ?_
    exact_mod_cast hk
  have hratio_tend : Tendsto (fun k : ℕ ↦ yPrime k / (qCand k : ℝ)) atTop (𝓝 0) := by
    have hX_tend : Tendsto (fun k : ℕ ↦ rectX c D q₁ q₂ L t₀ (κ k)) atTop atTop :=
      (tendsto_rectX_atTop hc hD hq₁_pos hL ht₀).comp hκ
    have hbound_tend : Tendsto (fun k : ℕ ↦
        (H * rectX c D q₁ q₂ L t₀ (κ k) / q₁) /
          (H * ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) / (q₁ * rectY c D L t₀)))
        atTop (𝓝 0) := by
      have hsimp : ∀ᶠ k : ℕ in atTop,
          (H * rectX c D q₁ q₂ L t₀ (κ k) / q₁) /
            (H * ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) / (q₁ * rectY c D L t₀)) =
            rectY c D L t₀ * rectX c D q₁ q₂ L t₀ (κ k) /
              ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) := by
        filter_upwards with k
        have hsum_pos : 0 < (rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2 := by positivity
        field_simp [hq₁_pos.ne', hH.ne', hY_pos.ne', hsum_pos.ne']
      have h0 : Tendsto (fun z : ℝ ↦ rectY c D L t₀ * z / ((z - ε) ^ 2 + c * q₁ ^ 2))
          atTop (𝓝 0) := by
        have hev : ∀ᶠ z : ℝ in atTop,
            rectY c D L t₀ * z / ((z - ε) ^ 2 + c * q₁ ^ 2) ≤ (4 * rectY c D L t₀) / z := by
          filter_upwards [eventually_gt_atTop (max 1 (2 * ε))] with z hz
          have hz1 : 1 < z := (le_max_left _ _).trans_lt hz
          have hzε : 2 * ε < z := (le_max_right _ _).trans_lt hz
          have hz_pos : 0 < z := zero_lt_one.trans hz1
          have hden_ge : z ^ 2 / 4 ≤ (z - ε) ^ 2 + c * q₁ ^ 2 := by
            have hc_nn : 0 ≤ c * q₁ ^ 2 := by positivity
            have hsq : (z / 2) ^ 2 ≤ (z - ε) ^ 2 := pow_le_pow_left₀ (by linarith) (by linarith) 2
            linarith [show (z / 2) ^ 2 = z ^ 2 / 4 by ring]
          have hden_pos : 0 < (z - ε) ^ 2 + c * q₁ ^ 2 := by positivity
          calc rectY c D L t₀ * z / ((z - ε) ^ 2 + c * q₁ ^ 2)
              ≤ rectY c D L t₀ * z / (z ^ 2 / 4) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) hden_ge
            _ = (4 * rectY c D L t₀) / z := by field_simp [hz_pos.ne']
        have h4 : Tendsto (fun z : ℝ ↦ (4 * rectY c D L t₀) / z) atTop (𝓝 0) :=
          tendsto_const_nhds.div_atTop tendsto_id
        refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h4 ?_ hev
        filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
        positivity
      exact (h0.comp hX_tend).congr' (hsimp.mono fun _ h ↦ h.symm)
    have hle_ev : ∀ᶠ k : ℕ in atTop, |yPrime k / (qCand k : ℝ)| ≤
        (H * rectX c D q₁ q₂ L t₀ (κ k) / q₁) /
          (H * ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) / (q₁ * rectY c D L t₀)) := by
      filter_upwards [hq_pos_ev] with k hqk
      have hm := (mem_f2Map_image_rectK_iff hc hD hq₁_pos hq₂ hL ht₀ hH hε (κ k)
        (qCand k : ℝ) (yPrime k) H).mp (hrect k)
      rcases hm with ⟨_, hy_lo, hy_hi, hx_lo, _⟩
      have hX_ge : rectX c D q₁ q₂ L t₀ 0 ≤ rectX c D q₁ q₂ L t₀ (κ k) :=
        rectX_mono (q₂ := q₂) hc hD hq₁_pos hL ht₀ (Nat.zero_le _)
      have hy_nn : 0 ≤ yPrime k := le_trans (by
        have : 0 ≤ rectX c D q₁ q₂ L t₀ (κ k) - ε := by linarith
        positivity) hy_lo
      have hqR_pos : (0 : ℝ) < (qCand k : ℝ) := Int.cast_pos.mpr hqk
      have hX_pos : 0 < rectX c D q₁ q₂ L t₀ (κ k) :=
        rectX_pos hc hD hq₁_pos hq₂ hL ht₀ (κ k)
      have hnum_le : yPrime k ≤ H * rectX c D q₁ q₂ L t₀ (κ k) / q₁ := hy_hi
      have hden_ge : H * ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) /
          (q₁ * rectY c D L t₀) ≤ (qCand k : ℝ) := by
        have hmin_sq : (rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 ≤ (q₁ * yPrime k / H) ^ 2 := by
          have h1 : rectX c D q₁ q₂ L t₀ (κ k) - ε ≤ q₁ * yPrime k / H := by
            have := (div_le_iff₀ hq₁_pos).mp hy_lo
            rw [le_div_iff₀ hH]; linarith
          exact pow_le_pow_left₀ (by linarith) h1 2
        refine le_trans ?_ hx_lo
        gcongr
      have hden_pos : 0 < H * ((rectX c D q₁ q₂ L t₀ (κ k) - ε) ^ 2 + c * q₁ ^ 2) /
          (q₁ * rectY c D L t₀) := by positivity
      rw [abs_of_nonneg (div_nonneg hy_nn hqR_pos.le)]
      exact div_le_div₀ (by positivity) hnum_le hden_pos hden_ge
    exact tendsto_zero_iff_norm_tendsto_zero.mpr
      (tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hbound_tend
        (Eventually.of_forall fun _ ↦ norm_nonneg _) hle_ev)
  have h2nd_tend : Tendsto (fun k : ℕ ↦ H / (qCand k : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hq_tend
  have hvtilde_tend : Tendsto (fun k : ℕ ↦ ![yPrime k / (qCand k : ℝ), H / (qCand k : ℝ)])
      atTop (𝓝 (0 : Fin 2 → ℝ)) := by
    rw [tendsto_pi_nhds]; intro i; fin_cases i
    · simpa using hratio_tend
    · simpa using h2nd_tend
  have hdiag_tend : Tendsto (fun k : ℕ ↦ diagQuadEllipsoid c hc.le (vCand k - vPrev))
      atTop (𝓝 0) := by
    have heq : ∀ᶠ k : ℕ in atTop,
        diagQuadEllipsoid c hc.le (vCand k - vPrev) =
          diagQuadEllipsoid c hc.le ![yPrime k / (qCand k : ℝ), H / (qCand k : ℝ)] := by
      filter_upwards [hq_pos_ev] with k hqk
      have hqR_ne : (qCand k : ℝ) ≠ 0 := (Int.cast_pos.mpr hqk).ne'
      have hsub : proj23Linear (G.1.mulVec (toCyl.symm (1, vCand k))) -
          proj23Linear (G.1.mulVec (toCyl.symm (1, vPrev))) =
          ![yPrime k / (qCand k : ℝ), H / (qCand k : ℝ)] := by
        have hwC_eq : toCyl.symm (1, vCand k) =
            (qCand k : ℝ)⁻¹ • fun j ↦ (approxLatVec (qCand k).toNat (pCand k) j : ℝ) := by
          ext j; fin_cases j <;> simp [vCand, Int.toNat_of_nonneg hqk.le, hqR_ne]
        have hwP_eq : toCyl.symm (1, vPrev) = q₁⁻¹ • fun j ↦ (w₁ j : ℝ) := by
          ext j; fin_cases j <;> simp [vPrev, q₁, hq₁_pos.ne']
        rw [hwC_eq, hwP_eq, Matrix.mulVec_smul, Matrix.mulVec_smul, map_smul, map_smul,
          hG_wCand k hqk, hG_w₁]
        ext i; fin_cases i <;> simp [div_eq_inv_mul, mul_comm]
      rw [← hsub]
      exact (diagQuad_proj23_map_sub hc.le hG2 1 (vCand k) vPrev).symm
    have hcont : Tendsto
        ((fun u : Fin 2 → ℝ ↦ diagQuadEllipsoid c hc.le u) ∘
          fun k : ℕ ↦ ![yPrime k / (qCand k : ℝ), H / (qCand k : ℝ)])
        atTop (𝓝 (diagQuadEllipsoid c hc.le 0)) :=
      (seminorm_continuous_local (diagQuadEllipsoid c hc.le)).continuousAt.tendsto.comp
        hvtilde_tend
    rw [map_zero] at hcont
    exact hcont.congr' (heq.mono fun _ h ↦ h.symm)
  have hv_tend : Tendsto vCand atTop (𝓝 vPrev) := by
    obtain ⟨c₀, _, hc₀, _, hle⟩ := Seminorm.exists_pos_le_le
      (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)) (isDefinite_diagQuadEllipsoid hc)
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hdiv : Tendsto (fun k : ℕ ↦ diagQuadEllipsoid c hc.le (vCand k - vPrev) / c₀)
        atTop (𝓝 0) := by
      simpa using hdiag_tend.div_const c₀
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hdiv
      (fun _ ↦ norm_nonneg _)
      (fun k ↦ (le_div_iff₀ hc₀).mpr (by simpa [mul_comm] using (hle (vCand k - vPrev)).1))
  exact ⟨hv_tend, hvtilde_tend⟩

private lemma cyl_self_four_mem {N : Seminorm ℝ (Fin 2 → ℝ)} {w₁ wCand : Fin 3 → ℤ}
    (hq₁_pos : 0 < (w₁ 0 : ℝ)) (hq₁_le : w₁ 0 ≤ wCand 0) :
    let v : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
    let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • v - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    ∀ z ∈ ({wCand, w₁, wCand - w₁, 0} : Set (Fin 3 → ℤ)),
      intVecToCyl z ∈ TauCeti.approxCylinder N v (wCand 0 : ℝ) (N ψ) := by
  intro v ψ z hz
  have hqC_pos : 0 < (wCand 0 : ℝ) := hq₁_pos.trans_le (Int.cast_le.mpr hq₁_le)
  rcases hz with hz | rfl | rfl | rfl
  · rw [hz]
    simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff]
    refine ⟨hqC_pos.le, le_rfl, ?_⟩
    have h0 : (wCand 0 : ℝ) • v - (fun i : Fin 2 ↦ (wCand i.succ : ℝ)) = 0 := by
      ext i; simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      rw [mul_inv_cancel_left₀ hqC_pos.ne', sub_self]
    rw [h0, map_zero]; exact apply_nonneg N ψ
  · simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff]
    exact ⟨hq₁_pos.le, Int.cast_le.mpr hq₁_le, le_rfl⟩
  · simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Pi.sub_apply, Int.cast_sub]
    refine ⟨by linarith [Int.cast_le (R := ℝ).mpr hq₁_le], by linarith, ?_⟩
    have hsub : ((wCand 0 : ℝ) - (w₁ 0 : ℝ)) • v -
        (fun i : Fin 2 ↦ (wCand i.succ : ℝ) - (w₁ i.succ : ℝ)) = -ψ := by
      ext i
      simp only [ψ, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
      have hmul : (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
          (wCand i.succ : ℝ) := mul_inv_cancel_left₀ hqC_pos.ne' _
      linarith [show ((wCand 0 : ℝ) - (w₁ 0 : ℝ)) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
        (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) -
          (w₁ 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) by ring]
    rw [hsub, map_neg_eq_map]
  · exact intVecToCyl_mem_approxCylinder_zero_iff N v ψ hqC_pos.le

private lemma cyl_self_pi1_eq {c D y' H : ℝ} (hc : 0 < c) {G : GL (Fin 3) ℝ}
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ wCand : Fin 3 → ℤ} (hq₁_pos : 0 < (w₁ 0 : ℝ)) (hqC_pos : 0 < (wCand 0 : ℝ))
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG_wCand : G.1.mulVec (fun j ↦ (wCand j : ℝ)) = ![(wCand 0 : ℝ), y', H]) :
    let v : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
    let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • v - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    (diagQuadEllipsoid c hc.le ψ =
      (w₁ 0 : ℝ) * diagQuadEllipsoid c hc.le ![y', H] / (wCand 0 : ℝ)) ∧
    (TauCeti.approxCylinder (diagQuadEllipsoid c hc.le)
        (proj23Linear (G.1.mulVec (toCyl.symm (1, v)))) (wCand 0 : ℝ)
        (D * diagQuadEllipsoid c hc.le ψ) =
      pi1Cylinder c D (w₁ 0 : ℝ) hc.le ((wCand 0 : ℝ), ![y', H])) := by
  intro v ψ
  have hsmul_1v : toCyl.symm (1, v) = (wCand 0 : ℝ)⁻¹ • fun j ↦ (wCand j : ℝ) := by
    ext j; fin_cases j <;> simp [v, hqC_pos.ne']
  have hdir : proj23Linear (G.1.mulVec (toCyl.symm (1, v))) =
      (wCand 0 : ℝ)⁻¹ • (![y', H] : Fin 2 → ℝ) := by
    rw [hsmul_1v, Matrix.mulVec_smul, map_smul, hG_wCand]
    ext i; fin_cases i <;> rfl
  have hw1_symm : toCyl.symm ((w₁ 0 : ℝ), fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) =
      fun j ↦ (w₁ j : ℝ) := by
    ext j; fin_cases j <;> rfl
  have hw1_proj : proj23Linear (G.1.mulVec (fun j ↦ (w₁ j : ℝ))) = 0 := by
    rw [hG_w₁]; ext i; fin_cases i <;> rfl
  have hψ_norm : diagQuadEllipsoid c hc.le ψ =
      (w₁ 0 : ℝ) * diagQuadEllipsoid c hc.le ![y', H] / (wCand 0 : ℝ) := by
    rw [← diagQuad_scaled_sub_shearGL hc.le hG2 (w₁ 0 : ℝ) v (fun i ↦ (w₁ i.succ : ℝ)),
      hw1_symm, hw1_proj, sub_zero, hdir, smul_smul, map_smul_eq_mul,
      Real.norm_of_nonneg (mul_nonneg hq₁_pos.le (inv_nonneg.mpr hqC_pos.le))]
    ring
  refine ⟨hψ_norm, ?_⟩
  rw [pi1Cylinder_def, hdir, abs_of_pos hqC_pos, hψ_norm]
  congr 1; ring

private lemma cyl_self_of_pi1_zero {c D L y' H : ℝ} (hc : 0 < c) (hH : 0 < H)
    {G : GL (Fin 3) ℝ} {w₁ w₂ wCand : Fin 3 → ℤ} {q₂ : ℝ} (hq₂ : (w₂ 0 : ℝ) = q₂)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG4 : G.1.mulVec '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) =
      {u : Fin 3 → ℝ | u 2 = 0})
    (hGamma : G.1.mulVec '' ((Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]})
    {xy : ℝ × ℝ} (hxy_b2 : xy ∈ b2Set c D (w₁ 0 : ℝ) q₂ L hc.le) (hy_pos : 0 < xy.2)
    (hq₁_pos : 0 < (w₁ 0 : ℝ)) (hf2 : f2Map c (w₁ 0 : ℝ) H hc.le xy = ((wCand 0 : ℝ), ![y', H]))
    {w : Fin 3 → ℤ} (hw2 : (G.1.mulVec (fun j ↦ (w j : ℝ))) 2 = 0)
    (hw_pi1 : toCyl (G.1.mulVec (fun j ↦ (w j : ℝ))) ∈
      pi1Cylinder c D (w₁ 0 : ℝ) hc.le ((wCand 0 : ℝ), ![y', H])) :
    ∃ s : ℤ, w = s • w₁ := by
  have hpi1_sub_pi2Inf : pi1Cylinder c D (w₁ 0 : ℝ) hc.le ((wCand 0 : ℝ), ![y', H]) ⊆
      pi2InfCylinder c D (w₁ 0 : ℝ) hc.le xy := by
    rw [← hf2, pi1Cylinder_f2Map_eq hy_pos.ne' hc hq₁_pos hH]
    intro z hz
    rw [mem_pi2Cylinder_iff] at hz
    rw [mem_pi2InfCylinder_iff]
    exact hz.2.2
  have hw_V : G.1.mulVec (fun j ↦ (w j : ℝ)) ∈
      G.1.mulVec '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) := by
    rw [hG4]; exact hw2
  rcases hw_V with ⟨vR, hvR, hvR_eq⟩
  have hvR_int : vR ∈ Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ)) := by
    have hw_eq : vR = fun j ↦ (w j : ℝ) := by
      have hinv := congrArg (G⁻¹.1.mulVec) hvR_eq
      have h1 : G⁻¹.1 * G.1 = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      simpa [Matrix.mulVec_mulVec, h1, Matrix.one_mulVec] using hinv
    exact hw_eq ▸ ⟨w, rfl⟩
  have hu_mem : G.1.mulVec (fun j ↦ (w j : ℝ)) ∈
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]} := by
    rw [← hGamma]
    exact ⟨vR, ⟨hvR, hvR_int⟩, hvR_eq⟩
  rcases hu_mem with ⟨s, i, hu_eq⟩
  have hcyl_mem : ((s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * q₂, ![(i : ℝ) * L, 0]) ∈
      pi2InfCylinder c D (w₁ 0 : ℝ) hc.le xy := by
    have hmem := hpi1_sub_pi2Inf hw_pi1
    rwa [hu_eq, toCyl_apply, hq₂] at hmem
  obtain ⟨s', hs'⟩ := hxy_b2 s i hcyl_mem
  refine ⟨s', gl_mulVec_int_eq_of_eq (G := G) ?_⟩
  rw [hu_eq]
  have hsmul : (fun j : Fin 3 ↦ ((s' • w₁) j : ℝ)) = (s' : ℝ) • fun j ↦ (w₁ j : ℝ) := by
    ext j; simp
  rw [hsmul, Matrix.mulVec_smul, hG_w₁]
  have h1 := congrArg Prod.fst hs'
  have h2 := congr_fun (congrArg Prod.snd hs') 0
  dsimp only at h1 h2
  simp only [Matrix.cons_val_zero, Pi.zero_apply] at h1 h2
  ext j; fin_cases j <;> simp [hq₂, h1, h2]

private lemma cyl_self_of_smul_w1_mem {N : Seminorm ℝ (Fin 2 → ℝ)} {w₁ wCand : Fin 3 → ℤ}
    (hq₁_pos : 0 < (w₁ 0 : ℝ))
    (hR_pos : 0 < N ((w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
      fun i : Fin 2 ↦ (w₁ i.succ : ℝ)))
    {s : ℤ}
    (hs : intVecToCyl (s • w₁) ∈ TauCeti.approxCylinder N
      (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) (wCand 0 : ℝ)
      (N ((w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
        fun i : Fin 2 ↦ (w₁ i.succ : ℝ)))) :
    s = 0 ∨ s = 1 := by
  let v : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
  let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • v - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
  simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Pi.smul_apply, smul_eq_mul,
    Int.cast_mul] at hs
  have hs_nn : 0 ≤ s := by
    exact_mod_cast (mul_nonneg_iff_of_pos_right hq₁_pos).mp hs.1
  have hnorm_s : |(s : ℝ)| * N ψ ≤ N ψ := by
    have hvec : ((s : ℝ) * (w₁ 0 : ℝ)) • v - (fun i : Fin 2 ↦ (s : ℝ) * (w₁ i.succ : ℝ)) =
        (s : ℝ) • ψ := by
      ext i; simp only [ψ, Pi.smul_apply, smul_eq_mul, Pi.sub_apply]; ring
    have h22 := hs.2.2
    rw [hvec, map_smul_eq_mul, Real.norm_eq_abs] at h22
    exact h22
  have habs_s : s ≤ 1 := by
    have h1 : ((|s| : ℤ) : ℝ) ≤ (1 : ℤ) := by
      simpa [Int.cast_abs] using le_of_mul_le_mul_right (by simpa using hnorm_s) hR_pos
    have h2 : |s| ≤ 1 := Int.cast_le.mp h1
    rwa [abs_of_nonneg hs_nn] at h2
  omega

private lemma cyl_self_mem_imp_four {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {c D : ℝ} (hc : 0 < c)
    (h_lower : ∀ u, diagQuadEllipsoid c hc.le u ≤ N u)
    (h_upper : ∀ u, N u ≤ D * diagQuadEllipsoid c hc.le u)
    {G : GL (Fin 3) ℝ} {H L y' : ℝ} (hH : 0 < H)
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ w₂ wCand : Fin 3 → ℤ} {q₂ : ℝ} (hq1 : 0 < w₁ 0) (hq₂ : (w₂ 0 : ℝ) = q₂)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG4 : G.1.mulVec '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) =
      {u : Fin 3 → ℝ | u 2 = 0})
    (hG7a : ∀ z : Fin 3 → ℤ, ∃ k : ℤ, G.1.mulVec (fun j ↦ (z j : ℝ)) 2 = (k : ℝ) * H)
    (hGamma : G.1.mulVec '' ((Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]})
    (hq₁_le : w₁ 0 ≤ wCand 0) {xy : ℝ × ℝ}
    (hxy_b2 : xy ∈ b2Set c D (w₁ 0 : ℝ) q₂ L hc.le) (hy_pos : 0 < xy.2)
    (hf2 : f2Map c (w₁ 0 : ℝ) H hc.le xy = ((wCand 0 : ℝ), ![y', H]))
    (hG_wCand : G.1.mulVec (fun j ↦ (wCand j : ℝ)) = ![(wCand 0 : ℝ), y', H])
    (hsmall : D * diagQuadEllipsoid c hc.le
      ((w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
        (fun i : Fin 2 ↦ (w₁ i.succ : ℝ))) / Real.sqrt c < H)
    (hdisp_ne : (w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
      (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) ≠ 0) :
    let v : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
    let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • v - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    ∀ z : Fin 3 → ℤ, intVecToCyl z ∈ TauCeti.approxCylinder N v (wCand 0 : ℝ) (N ψ) →
      z ∈ ({wCand, w₁, wCand - w₁, 0} : Set (Fin 3 → ℤ)) := by
  intro v ψ z hz
  have hq₁_pos : 0 < (w₁ 0 : ℝ) := Int.cast_pos.mpr hq1
  have hqC_pos : 0 < (wCand 0 : ℝ) := hq₁_pos.trans_le (Int.cast_le.mpr hq₁_le)
  have hR_pos : 0 < N ψ := hN.pos_of_ne_zero hdisp_ne
  obtain ⟨hrad_eq, hpi1_eq⟩ := cyl_self_pi1_eq hc hG2 hq₁_pos hqC_pos hG_w₁ hG_wCand
  let u : Fin 3 → ℝ := G.1.mulVec (fun j ↦ (z j : ℝ))
  have hz_diag := approxCylinder_subset_diagQuad hc.le h_lower h_upper v ψ (wCand 0 : ℝ) hz
  rw [approxCylinder_diagQuad_eq_preimage_shearGL hc.le hG1 hG2] at hz_diag
  have hto : toCyl u ∈ pi1Cylinder c D (w₁ 0 : ℝ) hc.le ((wCand 0 : ℝ), ![y', H]) := by
    have hsymm : toCyl.symm (intVecToCyl z) = fun j ↦ (z j : ℝ) := by
      ext j; fin_cases j <;> rfl
    rw [Set.mem_preimage, hsymm] at hz_diag
    rwa [← hpi1_eq]
  have hto' := hto
  rw [mem_pi1Cylinder_iff, toCyl_apply, abs_of_pos hqC_pos] at hto'
  rcases hto' with ⟨hu0_nn, hu0_le, hnorm_u⟩
  let diffVec : Fin 2 → ℝ := u 0 • ((wCand 0 : ℝ)⁻¹ • ![y', H]) - ![u 1, u 2]
  have hsq_le : Real.sqrt c * |u 0 / (wCand 0 : ℝ) * H - u 2| ≤
      diagQuadEllipsoid c hc.le diffVec := by
    have hcoord1 : diffVec 1 = (u 0 / (wCand 0 : ℝ)) * H - u 2 := by
      simp [diffVec, div_eq_mul_inv, mul_comm, mul_assoc]
    rw [← hcoord1, diagQuadEllipsoid_apply, ← Real.sqrt_sq (abs_nonneg _),
      ← Real.sqrt_mul hc.le, sq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (diffVec 0)])
  have hnorm_rad : diagQuadEllipsoid c hc.le diffVec ≤ D * diagQuadEllipsoid c hc.le ψ := by
    refine hnorm_u.trans_eq ?_
    rw [hrad_eq]; ring
  have hu2_bnd : |((G.1.mulVec (fun j ↦ (z j : ℝ))) 0 / (wCand 0 : ℝ)) * H -
      (G.1.mulVec (fun j ↦ (z j : ℝ))) 2| < H :=
    ((le_div_iff₀' (Real.sqrt_pos.mpr hc)).mpr (hsq_le.trans hnorm_rad)).trans_lt hsmall
  obtain ⟨m_z, hm_z⟩ := hG7a z
  have hfrac_lo : 0 ≤ ((G.1.mulVec (fun j ↦ (z j : ℝ))) 0 / (wCand 0 : ℝ)) * H := by positivity
  have hfrac_hi : ((G.1.mulVec (fun j ↦ (z j : ℝ))) 0 / (wCand 0 : ℝ)) * H ≤ H :=
    mul_le_of_le_one_left hH.le ((div_le_one hqC_pos).mpr hu0_le)
  have hu2_range := abs_lt.mp hu2_bnd
  have hm_01 : m_z = 0 ∨ m_z = 1 := by
    have hm_gt : (-1 : ℝ) < m_z := by nlinarith [hm_z, hH, hu2_range.1, hu2_range.2]
    have hm_lt : (m_z : ℝ) < 2 := by nlinarith [hm_z, hH, hu2_range.1, hu2_range.2]
    have h1 : -1 < m_z := Int.cast_lt.mp (by simpa using hm_gt)
    have h2 : m_z < 2 := Int.cast_lt.mp (by simpa using hm_lt)
    omega
  rcases hm_01 with rfl | rfl
  · obtain ⟨s, rfl⟩ := cyl_self_of_pi1_zero hc hH hq₂ hG_w₁ hG4 hGamma hxy_b2 hy_pos hq₁_pos hf2
      (by simpa using hm_z) hto
    rcases cyl_self_of_smul_w1_mem hq₁_pos hR_pos hz with rfl | rfl <;> simp
  · have hz2 : (G.1.mulVec (fun j ↦ (z j : ℝ))) 2 = H := by simpa using hm_z
    have hsubR : (fun j ↦ ((wCand - z) j : ℝ)) =
        (fun j ↦ (wCand j : ℝ)) - (fun j ↦ (z j : ℝ)) := by ext j; simp
    have hsub_z2 : (G.1.mulVec (fun j ↦ ((wCand - z) j : ℝ))) 2 = 0 := by
      rw [hsubR, Matrix.mulVec_sub, Pi.sub_apply, hG_wCand, hz2]; simp
    have hcyl_eq : toCyl (G.1.mulVec (fun j ↦ ((wCand - z) j : ℝ))) =
        ((wCand 0 : ℝ) - (toCyl (G.1.mulVec (fun j ↦ (z j : ℝ)))).1,
          ![y', H] - (toCyl (G.1.mulVec (fun j ↦ (z j : ℝ)))).2) := by
      rw [hsubR, Matrix.mulVec_sub, map_sub, hG_wCand]
      exact Prod.ext rfl (by ext j; fin_cases j <;> simp)
    have hsub_pi1 : toCyl (G.1.mulVec (fun j ↦ ((wCand - z) j : ℝ))) ∈
        pi1Cylinder c D (w₁ 0 : ℝ) hc.le ((wCand 0 : ℝ), ![y', H]) := by
      rw [hcyl_eq]
      exact pi1Cylinder_symm_mem hc.le ((wCand 0 : ℝ), ![y', H]) _ hqC_pos hto
    obtain ⟨s, hs⟩ := cyl_self_of_pi1_zero hc hH hq₂ hG_w₁ hG4 hGamma hxy_b2 hy_pos hq₁_pos hf2
      hsub_z2 hsub_pi1
    have hsymm_cyl : intVecToCyl (wCand - z) ∈ TauCeti.approxCylinder N v (wCand 0 : ℝ) (N ψ) := by
      simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Pi.sub_apply, Int.cast_sub]
      simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff] at hz
      refine ⟨by linarith [hz.2.1], by linarith [hz.1], ?_⟩
      have hvec : ((wCand 0 : ℝ) - (z 0 : ℝ)) • v -
          (fun i : Fin 2 ↦ (wCand i.succ : ℝ) - (z i.succ : ℝ)) =
          -((z 0 : ℝ) • v - fun i : Fin 2 ↦ (z i.succ : ℝ)) := by
        ext i; simp only [v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.neg_apply]
        have h0 : (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
            (wCand i.succ : ℝ) := mul_inv_cancel_left₀ hqC_pos.ne' _
        linarith [show ((wCand 0 : ℝ) - (z 0 : ℝ)) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
          (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) -
            (z 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) by ring]
      rw [hvec, map_neg_eq_map]; exact hz.2.2
    rw [hs] at hsymm_cyl
    rcases cyl_self_of_smul_w1_mem hq₁_pos hR_pos hsymm_cyl with rfl | rfl
    · have : z = wCand := (sub_eq_zero.mp (by simpa using hs)).symm
      simp [this]
    · rw [one_smul] at hs
      have : z = wCand - w₁ := (sub_eq_of_eq_add' (sub_eq_iff_eq_add.mp hs)).symm
      simp [this]

/-- Exact characterization of integer points in the step cylinder `Pi_{n,n}` and interior
disjointness from `Set.range intVecToCyl` whenever `wCand` comes from `f2Map '' b2Set` with
sufficiently small transverse radius relative to the plane spacing `H`. -/
theorem cyl_self_eq_of_b2Set {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    {c D : ℝ} (hc : 0 < c)
    (h_lower : ∀ u, diagQuadEllipsoid c hc.le u ≤ N u)
    (h_upper : ∀ u, N u ≤ D * diagQuadEllipsoid c hc.le u)
    {G : GL (Fin 3) ℝ} {H L y' : ℝ} (hH : 0 < H)
    (hG1 : G.1 0 = ![1, 0, 0])
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ w₂ wCand : Fin 3 → ℤ} {q₂ : ℝ} (hq1 : 0 < w₁ 0) (hq₂ : (w₂ 0 : ℝ) = q₂)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hG4 : G.1.mulVec '' (Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) =
      {u : Fin 3 → ℝ | u 2 = 0})
    (hG7a : ∀ z : Fin 3 → ℤ, ∃ k : ℤ, G.1.mulVec (fun j ↦ (z j : ℝ)) 2 = (k : ℝ) * H)
    (hGamma : G.1.mulVec '' ((Submodule.span ℝ
        ({fun j ↦ (w₁ j : ℝ), fun j ↦ (w₂ j : ℝ)} : Set (Fin 3 → ℝ)) : Set (Fin 3 → ℝ)) ∩
        Set.range (fun z : Fin 3 → ℤ ↦ fun j ↦ (z j : ℝ))) =
      {u : Fin 3 → ℝ | ∃ s i : ℤ,
        u = ![(s : ℝ) * (w₁ 0 : ℝ) + (i : ℝ) * (w₂ 0 : ℝ), (i : ℝ) * L, 0]})
    (hq₁_le : w₁ 0 ≤ wCand 0) {xy : ℝ × ℝ}
    (hxy_b2 : xy ∈ b2Set c D (w₁ 0 : ℝ) q₂ L hc.le) (hy_pos : 0 < xy.2)
    (hf2 : f2Map c (w₁ 0 : ℝ) H hc.le xy = ((wCand 0 : ℝ), ![y', H]))
    (hG_wCand : G.1.mulVec (fun j ↦ (wCand j : ℝ)) = ![(wCand 0 : ℝ), y', H])
    (hsmall : D * diagQuadEllipsoid c hc.le
      ((w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
        (fun i : Fin 2 ↦ (w₁ i.succ : ℝ))) / Real.sqrt c < H)
    (hdisp_ne : (w₁ 0 : ℝ) • (((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)) -
      (fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) ≠ 0) :
    let v : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
    let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • v - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    TauCeti.approxCylinder N v (wCand 0 : ℝ) (N ψ) ∩ Set.range intVecToCyl =
        intVecToCyl '' {wCand, w₁, wCand - w₁, 0} ∧
      Disjoint (interior (TauCeti.approxCylinder N v (wCand 0 : ℝ) (N ψ)))
        (Set.range intVecToCyl) := by
  intro v ψ
  have hq₁_pos : 0 < (w₁ 0 : ℝ) := Int.cast_pos.mpr hq1
  have hqC_pos : 0 < (wCand 0 : ℝ) := hq₁_pos.trans_le (Int.cast_le.mpr hq₁_le)
  have hmem_four := cyl_self_four_mem (N := N) hq₁_pos hq₁_le
  have hsub_four := cyl_self_mem_imp_four hN hc h_lower h_upper hH hG1 hG2 hq1 hq₂ hG_w₁ hG4
    hG7a hGamma hq₁_le hxy_b2 hy_pos hf2 hG_wCand hsmall hdisp_ne
  refine ⟨Set.Subset.antisymm ?_ ?_, ?_⟩
  · rintro _ ⟨hz_cyl, z, rfl⟩
    exact ⟨z, hsub_four z hz_cyl, rfl⟩
  · rintro _ ⟨z, hz, rfl⟩
    exact ⟨hmem_four z hz, z, rfl⟩
  · rw [Set.disjoint_left]
    rintro p hp_int ⟨z, rfl⟩
    have hz_four := hsub_four z (interior_subset hp_int)
    rw [TauCeti.interior_approxCylinder_eq hN] at hp_int
    rcases hz_four with rfl | rfl | rfl | rfl
    · exact absurd hp_int.2.1 (by simp [intVecToCyl_def])
    · exact absurd hp_int.2.2 (by simp [intVecToCyl_def, ψ])
    · have hvec : ((wCand 0 - w₁ 0 : ℤ) : ℝ) • v -
          (fun i : Fin 2 ↦ ((wCand - w₁) i.succ : ℝ)) = -ψ := by
        ext i; simp only [ψ, v, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Int.cast_sub,
          Pi.neg_apply]
        have h0 : (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
            (wCand i.succ : ℝ) := mul_inv_cancel_left₀ hqC_pos.ne' _
        linarith [show ((wCand 0 : ℝ) - (w₁ 0 : ℝ)) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) =
          (wCand 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) -
            (w₁ 0 : ℝ) * ((wCand 0 : ℝ)⁻¹ * (wCand i.succ : ℝ)) by ring]
      have hlt : N (((wCand 0 - w₁ 0 : ℤ) : ℝ) • v -
          fun i : Fin 2 ↦ ((wCand - w₁) i.succ : ℝ)) < N ψ := hp_int.2.2
      rw [hvec, map_neg_eq_map] at hlt
      exact lt_irrefl _ hlt
    · exact absurd hp_int.1 (by simp [intVecToCyl_def])

/-- Box stability under `vCand k → vPrev`: integer vectors outside a finite target set `T`
eventually exit the perturbed cylinder. -/
theorem eventually_cyl_outside_finite_target {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    (qJ : ℕ) (wPrev : Fin 3 → ℤ) (vPrev : Fin 2 → ℝ) (vCand : ℕ → Fin 2 → ℝ)
    (hv : Tendsto vCand atTop (𝓝 vPrev)) (T : Finset (Fin 3 → ℤ))
    (hprev_cyl : TauCeti.approxCylinder N vPrev (qJ : ℝ)
        (N ((wPrev 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (wPrev i.succ : ℝ))) ∩ Set.range intVecToCyl ⊆
      intVecToCyl '' (T : Set (Fin 3 → ℤ))) :
    ∀ᶠ k : ℕ in atTop, ∀ z : Fin 3 → ℤ, z ∉ T →
      intVecToCyl z ∉ TauCeti.approxCylinder N (vCand k) (qJ : ℝ)
        (N ((wPrev 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (wPrev i.succ : ℝ))) := by
  let pPrev : Fin 2 → ℝ := fun i ↦ (wPrev i.succ : ℝ)
  let RPrev : ℝ := N ((wPrev 0 : ℝ) • vPrev - pPrev)
  let RCand : ℕ → ℝ := fun k ↦ N ((wPrev 0 : ℝ) • vCand k - pPrev)
  have hRCand_tend : Tendsto RCand atTop (𝓝 RPrev) :=
    (seminorm_continuous_local N).continuousAt.tendsto.comp
      ((tendsto_const_nhds.smul hv).sub tendsto_const_nhds)
  have hdiff_tend : Tendsto (fun k : ℕ ↦ N (vCand k - vPrev)) atTop (𝓝 0) := by
    have hcomp : Tendsto (fun k : ℕ ↦ N (vCand k - vPrev)) atTop (𝓝 (N (vPrev - vPrev))) :=
      (seminorm_continuous_local N).continuousAt.tendsto.comp
        (hv.sub (tendsto_const_nhds (x := vPrev)))
    rwa [sub_self, map_zero] at hcomp
  obtain ⟨c₀, _, hc₀, _, hle⟩ := Seminorm.exists_pos_le_le
    (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ)) hN
  let M : ℝ := (qJ : ℝ) * ‖vPrev‖ + ((qJ : ℝ) + (RPrev + 1)) / c₀
  let B : ℤ := ⌈M⌉ + 1
  let box : Finset (Fin 3 → ℤ) :=
    (Finset.Icc (0 : ℤ) (qJ : ℤ) ×ˢ (Finset.Icc (-B) B ×ˢ Finset.Icc (-B) B)).image
      fun t : ℤ × ℤ × ℤ ↦ ![t.1, t.2.1, t.2.2]
  have hbox_ev : ∀ᶠ k : ℕ in atTop, ∀ z : Fin 3 → ℤ,
      intVecToCyl z ∈ TauCeti.approxCylinder N (vCand k) (qJ : ℝ) (RCand k) → z ∈ box := by
    have h1 : ∀ᶠ k : ℕ in atTop, N (vCand k - vPrev) ≤ 1 :=
      hdiff_tend.eventually (ge_mem_nhds (by norm_num : (0 : ℝ) < 1))
    have h2 : ∀ᶠ k : ℕ in atTop, RCand k ≤ RPrev + 1 :=
      hRCand_tend.eventually (ge_mem_nhds (by linarith : RPrev < RPrev + 1))
    filter_upwards [h1, h2] with k hk1 hk2 z hz
    simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff] at hz
    have hz0_nn : 0 ≤ z 0 := by exact_mod_cast hz.1
    have hz0_le : z 0 ≤ qJ := Int.cast_le.mp hz.2.1
    have hN_sub : N ((z 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (z i.succ : ℝ)) ≤
        (qJ : ℝ) + (RPrev + 1) := by
      have hsplit : (z 0 : ℝ) • vPrev - (fun i : Fin 2 ↦ (z i.succ : ℝ)) =
          ((z 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (z i.succ : ℝ)) +
            (-(z 0 : ℝ)) • (vCand k - vPrev) := by
        ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring
      calc N ((z 0 : ℝ) • vPrev - fun i : Fin 2 ↦ (z i.succ : ℝ))
          ≤ N ((z 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (z i.succ : ℝ)) +
              N ((-(z 0 : ℝ)) • (vCand k - vPrev)) := hsplit ▸ map_add_le_add N _ _
        _ ≤ RCand k + (z 0 : ℝ) * N (vCand k - vPrev) := by
            rw [map_smul_eq_mul, Real.norm_eq_abs, abs_neg, abs_of_nonneg hz.1]
            exact add_le_add hz.2.2 le_rfl
        _ ≤ (RPrev + 1) + (qJ : ℝ) * 1 := by gcongr; exact hz.2.1
        _ = (qJ : ℝ) + (RPrev + 1) := by ring
    have hz_coord (i : Fin 2) : |z i.succ| ≤ B := by
      have hpi := (norm_le_pi_norm ((z 0 : ℝ) • vPrev - fun j : Fin 2 ↦ (z j.succ : ℝ)) i).trans
        ((le_div_iff₀' hc₀).mpr ((hle _).1.trans hN_sub))
      have hvi : |vPrev i| ≤ ‖vPrev‖ := by simpa [Real.norm_eq_abs] using norm_le_pi_norm vPrev i
      have htri := abs_sub_abs_le_abs_sub (z i.succ : ℝ) ((z 0 : ℝ) * vPrev i)
      rw [abs_sub_comm] at htri
      have hz0v : |(z 0 : ℝ) * vPrev i| ≤ (qJ : ℝ) * ‖vPrev‖ := by
        rw [abs_mul, abs_of_nonneg hz.1]
        exact mul_le_mul hz.2.1 hvi (abs_nonneg _) (Nat.cast_nonneg _)
      have hpi' : |(z 0 : ℝ) * vPrev i - (z i.succ : ℝ)| ≤ ((qJ : ℝ) + (RPrev + 1)) / c₀ := by
        simpa [Real.norm_eq_abs] using hpi
      have hlt_B : |(z i.succ : ℝ)| < (B : ℝ) := by
        have hM_le : |(z i.succ : ℝ)| ≤ M := by dsimp [M]; linarith
        have hceil : M < (B : ℝ) := by dsimp [B]; push_cast; linarith [Int.le_ceil M]
        exact hM_le.trans_lt hceil
      have hlt_B' : |z i.succ| < B :=
        Int.cast_lt.mp (by simpa only [Int.cast_abs] using hlt_B : ((|z i.succ| : ℤ) : ℝ) < B)
      exact hlt_B'.le
    rw [Finset.mem_image]
    refine ⟨(z 0, z 1, z 2), Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hz0_nn, hz0_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp (hz_coord 0)),
        Finset.mem_Icc.mpr (abs_le.mp (hz_coord 1))⟩⟩, ?_⟩
    ext j; fin_cases j <;> rfl
  let bad := box.filter (· ∉ T)
  have hbad_ev : ∀ z ∈ bad, ∀ᶠ k : ℕ in atTop,
      RCand k < N ((z 0 : ℝ) • vCand k - fun i : Fin 2 ↦ (z i.succ : ℝ)) := by
    intro z hz
    rw [Finset.mem_filter] at hz
    have hz_mem_box := hz.1
    rw [Finset.mem_image] at hz_mem_box
    rcases hz_mem_box with ⟨⟨a, b, d⟩, habd, rfl⟩
    have ha_bounds := Finset.mem_Icc.mp (Finset.mem_product.mp habd).1
    have hnot_cyl : intVecToCyl ![a, b, d] ∉ TauCeti.approxCylinder N vPrev (qJ : ℝ) RPrev := by
      intro hmem
      have himg : intVecToCyl ![a, b, d] ∈ intVecToCyl '' (T : Set (Fin 3 → ℤ)) :=
        hprev_cyl ⟨hmem, ![a, b, d], rfl⟩
      rcases himg with ⟨t, ht, hteq⟩
      exact hz.2 (intVecToCyl_injective hteq ▸ ht)
    simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff, Matrix.cons_val_zero,
      (by exact_mod_cast ha_bounds.1 : (0 : ℝ) ≤ a),
      (by exact_mod_cast ha_bounds.2 : (a : ℝ) ≤ qJ), true_and, not_le] at hnot_cyl
    have hz_tend : Tendsto (fun k : ℕ ↦
        N (((![a, b, d] 0 : ℤ) : ℝ) • vCand k - fun i : Fin 2 ↦ ((![a, b, d] i.succ : ℤ) : ℝ)))
        atTop (𝓝 (N ((a : ℝ) • vPrev - fun i : Fin 2 ↦ ((![a, b, d] i.succ : ℤ) : ℝ)))) :=
      (seminorm_continuous_local N).continuousAt.tendsto.comp
        ((tendsto_const_nhds.smul hv).sub tendsto_const_nhds)
    exact ((hz_tend.sub hRCand_tend).eventually (lt_mem_nhds (sub_pos.mpr hnot_cyl))).mono
      fun k hk ↦ by linarith
  have hall_bad := (Finset.eventually_all bad).mpr hbad_ev
  filter_upwards [hbox_ev, hall_bad] with k hk_box hk_bad z hzT hcyl
  have hz_box := hk_box z hcyl
  have hlt := hk_bad z (Finset.mem_filter.mpr ⟨hz_box, hzT⟩)
  simp only [intVecToCyl_def, TauCeti.mem_approxCylinder_iff] at hcyl
  linarith

/-- Membership of the three boundary points `{wJ, wPrev, 0}` in the closed cylinder of radius
`N (wPrev 0 • v - wPrev₁₂)` and their exclusion from its topological interior under strict
radius decrease. -/
theorem three_mem_cyl_prev_of_le {N : Seminorm ℝ (Fin 2 → ℝ)} (hN : N.IsDefinite)
    (wJ wPrev : Fin 3 → ℤ) (v : Fin 2 → ℝ) (hqPrev : 0 ≤ wPrev 0) (hqPrev_le : wPrev 0 ≤ wJ 0)
    (hdec : N ((wJ 0 : ℝ) • v - fun i : Fin 2 ↦ (wJ i.succ : ℝ)) <
      N ((wPrev 0 : ℝ) • v - fun i : Fin 2 ↦ (wPrev i.succ : ℝ))) :
    (∀ z ∈ ({wJ, wPrev, 0} : Set (Fin 3 → ℤ)),
      intVecToCyl z ∈ TauCeti.approxCylinder N v (wJ 0 : ℝ)
        (N ((wPrev 0 : ℝ) • v - fun i : Fin 2 ↦ (wPrev i.succ : ℝ)))) ∧
    (∀ z ∈ ({wJ, wPrev, 0} : Set (Fin 3 → ℤ)),
      intVecToCyl z ∉ interior (TauCeti.approxCylinder N v (wJ 0 : ℝ)
        (N ((wPrev 0 : ℝ) • v - fun i : Fin 2 ↦ (wPrev i.succ : ℝ))))) := by
  let R : ℝ := N ((wPrev 0 : ℝ) • v - fun i : Fin 2 ↦ (wPrev i.succ : ℝ))
  have hqJ_nn : (0 : ℝ) ≤ (wJ 0 : ℝ) := by exact_mod_cast hqPrev.trans hqPrev_le
  have hqPrev_nn : (0 : ℝ) ≤ (wPrev 0 : ℝ) := by exact_mod_cast hqPrev
  refine ⟨fun z hz ↦ ?_, fun z hz ↦ ?_⟩
  · rcases hz with rfl | rfl | rfl
    · exact ⟨hqJ_nn, le_rfl, hdec.le⟩
    · exact ⟨hqPrev_nn, Int.cast_le.mpr hqPrev_le, le_rfl⟩
    · exact intVecToCyl_mem_approxCylinder_zero_iff N v _ hqJ_nn
  · rw [TauCeti.interior_approxCylinder_eq hN]
    rintro ⟨h1, h2, h3⟩
    rcases hz with rfl | rfl | rfl
    · exact absurd h2 (by simp [intVecToCyl_def])
    · exact absurd h3 (by simp [intVecToCyl_def])
    · exact absurd h1 (by simp [intVecToCyl_def])

/-- Exact squared ellipsoid radius identity $q_{\mathrm{cand}} \|q_1 \vec{v}_{\mathrm{cand}} -
\vec{p}_1\|_@^2 = y / L$ for points selected via `f2Map`. -/
theorem qCand_mul_diagQuad_sq_eq {c : ℝ} (hc : 0 < c) {G : GL (Fin 3) ℝ} {H L x y y' : ℝ}
    (hH : 0 < H) (hy : y ≠ 0)
    (hG2 : ∀ u, diagQuadEllipsoid c hc.le ((lowerRightBlock G.1).mulVec u) =
      diagQuadEllipsoid c hc.le u)
    {w₁ wCand : Fin 3 → ℤ} (hq1 : 0 < w₁ 0) (hqC : 0 < wCand 0)
    (hLH : (w₁ 0 : ℝ) * L * H = 1)
    (hG_w₁ : G.1.mulVec (fun j ↦ (w₁ j : ℝ)) = ![(w₁ 0 : ℝ), 0, 0])
    (hf2 : f2Map c (w₁ 0 : ℝ) H hc.le (x, y) = ((wCand 0 : ℝ), ![y', H]))
    (hG_wCand : G.1.mulVec (fun j ↦ (wCand j : ℝ)) = ![(wCand 0 : ℝ), y', H]) :
    let vC : Fin 2 → ℝ := ((wCand 0 : ℝ)⁻¹) • fun i : Fin 2 ↦ (wCand i.succ : ℝ)
    let ψ : Fin 2 → ℝ := (w₁ 0 : ℝ) • vC - fun i : Fin 2 ↦ (w₁ i.succ : ℝ)
    (wCand 0 : ℝ) * diagQuadEllipsoid c hc.le ψ ^ 2 = y / L := by
  intro vC ψ
  let q₁ : ℝ := (w₁ 0 : ℝ)
  let qC : ℝ := (wCand 0 : ℝ)
  have hq₁_pos : 0 < q₁ := Int.cast_pos.mpr hq1
  have hqC_pos : 0 < qC := Int.cast_pos.mpr hqC
  have hL_ne : L ≠ 0 := fun h0 ↦ by simp [h0] at hLH
  have hf2_1 : (f2Map c q₁ H hc.le (x, y)).1 = qC := congrArg Prod.fst hf2
  have hf2_2 : (f2Map c q₁ H hc.le (x, y)).2 = ![y', H] := congrArg Prod.snd hf2
  have hqC_eq : qC = q₁ * diagQuadEllipsoid c hc.le ![y', H] ^ 2 / (y * H) := by
    have h := f2Map_fst_eq (c := c) (q := q₁) (H := H) (x := x) (y := y) hc.le hy hq₁_pos hH
    rwa [hf2_1, hf2_2] at h
  have hsmul_1v : toCyl.symm (1, vC) = qC⁻¹ • fun j ↦ (wCand j : ℝ) := by
    ext j; fin_cases j <;> simp [vC, qC, hqC_pos.ne']
  have hdir : proj23Linear (G.1.mulVec (toCyl.symm (1, vC))) =
      qC⁻¹ • (![y', H] : Fin 2 → ℝ) := by
    rw [hsmul_1v, Matrix.mulVec_smul, map_smul, hG_wCand]
    ext i; fin_cases i <;> rfl
  have hw1_symm : toCyl.symm (q₁, fun i : Fin 2 ↦ (w₁ i.succ : ℝ)) = fun j ↦ (w₁ j : ℝ) := by
    ext j; fin_cases j <;> rfl
  have hw1_proj : proj23Linear (G.1.mulVec (fun j ↦ (w₁ j : ℝ))) = 0 := by
    rw [hG_w₁]; ext i; fin_cases i <;> rfl
  have hψ_norm : diagQuadEllipsoid c hc.le ψ =
      q₁ * diagQuadEllipsoid c hc.le ![y', H] / qC := by
    rw [← diagQuad_scaled_sub_shearGL hc.le hG2 q₁ vC (fun i ↦ (w₁ i.succ : ℝ)), hw1_symm,
      hw1_proj, sub_zero, hdir, smul_smul, map_smul_eq_mul, Real.norm_of_nonneg (by positivity)]
    ring
  have hD_pos : 0 < diagQuadEllipsoid c hc.le ![y', H] := by
    rw [diagQuadEllipsoid_apply]
    exact Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hc (sq_pos_of_pos hH)))
  rw [hψ_norm]
  calc qC * (q₁ * diagQuadEllipsoid c hc.le ![y', H] / qC) ^ 2
      = q₁ ^ 2 * diagQuadEllipsoid c hc.le ![y', H] ^ 2 / qC := by
        field_simp [hqC_pos.ne']
    _ = q₁ ^ 2 * diagQuadEllipsoid c hc.le ![y', H] ^ 2 /
          (q₁ * diagQuadEllipsoid c hc.le ![y', H] ^ 2 / (y * H)) := by rw [hqC_eq]
    _ = y * (q₁ * H) := by field_simp [hq₁_pos.ne', hD_pos.ne', hy, hH.ne']
    _ = y / L := by
        have h1 : q₁ * H = 1 / L := eq_div_of_mul_eq hL_ne (by linarith [hLH])
        rw [h1]; ring

/-- Concrete positive and negative witnesses for `IsCongrRecurrence` and `stepCylinder`:
the constant residue sequence `1 mod 3` satisfies `IsCongrRecurrence 3`, the zero residue sequence
`0 mod 3` fails `IsCongrRecurrence 3` at `n = 3`, and `intVecToCyl (approxLatVec 2 ![1, 1])` lies
on the boundary of `stepCylinder` (`normSeminorm`) without belonging to its interior. -/
theorem stepCylinder_concrete_witness :
    IsCongrRecurrence 3 (fun _ ↦ 1) ∧
      ¬ IsCongrRecurrence 3 (fun _ ↦ 0) ∧
      let q : ℕ → ℕ := fun n ↦ if n = 0 then 1 else 2
      let p : ℕ → Fin 2 → ℤ := fun n ↦ if n = 0 then ![0, 0] else ![1, 1]
      intVecToCyl (approxLatVec (q 1) (p 1)) ∈ stepCylinder (normSeminorm ℝ (Fin 2 → ℝ)) q p 1 1 ∧
        intVecToCyl (approxLatVec (q 1) (p 1)) ∉
          interior (stepCylinder (normSeminorm ℝ (Fin 2 → ℝ)) q p 1 1) := by
  refine ⟨fun n hn ↦ ?_, fun hbad ↦ ?_, ?_⟩
  · rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ 4 ≤ n) with rfl | rfl | rfl | hn4
    · exact ⟨1, 0, 1, Or.inl rfl, by norm_num [congrTargetExt, Int.ModEq]⟩
    · exact ⟨1, 0, 1, Or.inl rfl, by norm_num [congrTargetExt, Int.ModEq]⟩
    · exact ⟨0, 0, 1, Or.inl rfl, by norm_num [congrTargetExt, Int.ModEq]⟩
    · refine ⟨0, 0, 1, Or.inl rfl, ?_⟩
      have hn3' : (1 : ℤ) ≤ (n : ℤ) - 3 := by zify at hn4; linarith
      simp [congrTargetExt, hn3']
  · obtain ⟨s, i, σ, hσ, hmod⟩ := hbad 3 (by norm_num)
    simp [congrTargetExt, Int.ModEq] at hmod
    rcases hσ with rfl | rfl <;> norm_num at hmod
  · intro q p
    have hq1 : (q 1 : ℝ) = 2 := by simp [q]
    have hR : 0 ≤ stepRadius (normSeminorm ℝ (Fin 2 → ℝ)) q p 1 1 := apply_nonneg _ _
    constructor
    · simp only [mem_stepCylinder_iff, intVecToCyl_def, approxLatVec_zero, Int.cast_natCast, hq1]
      refine ⟨by norm_num, le_rfl, ?_⟩
      have h0 : (2 : ℝ) • approxVec q p 1 -
          (fun i : Fin 2 ↦ (approxLatVec (q 1) (p 1) i.succ : ℝ)) = 0 := by
        ext i; fin_cases i <;> simp [approxVec_apply, q, p, approxLatVec_def]
      rw [h0, map_zero]
      exact hR
    · rw [stepCylinder_def, TauCeti.bestApproxCylinder_def,
        TauCeti.interior_approxCylinder_eq (Seminorm.isDefinite_normSeminorm ℝ (Fin 2 → ℝ))]
      intro hmem
      simp [intVecToCyl_def, hq1] at hmem

end StepGeometry

end Papers.arxiv_2308_03049
