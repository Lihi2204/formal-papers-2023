module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Ryu Sasaki,
"Multivariate Hahn polynomials and difference equations", arXiv:2305.09170 (v3),
https://arxiv.org/abs/2305.09170. Original paper copyright (c) 2023-2025 Ryu Sasaki,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode, Sec. 5).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2305_09170.OrthogonalityMeasure

/-!
# Real Symmetric Positive Semi-Definite Operators `H_T` and `H_i`

This module formalizes Section 2.3 of Ryu Sasaki, "Multivariate Hahn
polynomials and difference equations" (`arXiv:2305.09170v3`) under standard Lean axioms:

1. **Factor operators and adjoints**: birth-death factors `hahnBDOpA` (`\mathcal{A}_j`),
pairwise exchange factors `hahnExchOpB` (`\mathcal{B}_{j,k}`), their Hilbert-space adjoints on
`EuclideanSpace ℝ (SimplexLattice n N)`,
   and ground-state annihilation `hahnBDOpA_groundState`, `hahnExchOpB_groundState`.
2. **Symmetric positive semi-definite operators `H_T` and `H_i`**: `hahnSymTotalOp` and
`hahnSymMinorOp`, symmetry and positive
   semi-definiteness, gauge intertwining
   `hahnSymTotalOp_mul_groundState` and `hahnSymMinorOp_mul_groundState`, and
   uniqueness of the zero mode `hahnSymTotalOp_eq_zero_iff`.

## Main declarations

* Factor operators: `Papers.arxiv_2305_09170.hahnBDOpA`,
  `Papers.arxiv_2305_09170.hahnBDOpA_apply`,
  `Papers.arxiv_2305_09170.adjoint_hahnBDOpA_apply`,
  `Papers.arxiv_2305_09170.hahnExchOpB`,
  `Papers.arxiv_2305_09170.hahnExchOpB_apply`,
  `Papers.arxiv_2305_09170.adjoint_hahnExchOpB_apply`,
  `Papers.arxiv_2305_09170.hahnBDOpA_groundState`,
  `Papers.arxiv_2305_09170.hahnExchOpB_groundState`.
* Symmetric operators: `Papers.arxiv_2305_09170.hahnSymMinorOp`,
  `Papers.arxiv_2305_09170.hahnSymMinorOp_def`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp_def`,
  `Papers.arxiv_2305_09170.hahnSymMinorOp_isSymmetric`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp_isSymmetric`,
  `Papers.arxiv_2305_09170.inner_self_hahnSymMinorOp_nonneg`,
  `Papers.arxiv_2305_09170.inner_self_hahnSymTotalOp_nonneg`,
  `Papers.arxiv_2305_09170.hahnSymMinorOp_mul_groundState`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp_mul_groundState`,
  `Papers.arxiv_2305_09170.hahnSymTotalOp_eq_zero_iff`.
-/

@[expose] public section

namespace Papers.arxiv_2305_09170

open MvPolynomial Finset

section Helpers

/-- Forward unit step `x ↦ x + e_j` inside `SimplexLattice n N` when `∑ i, x i < N`. -/
def stepPosLat {n N : ℕ} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N) (j : Fin n) :
    SimplexLattice n N :=
  ⟨x.1 + Pi.single (M := fun _ ↦ ℕ) j 1, by
    rw [mem_simplexLattice]
    simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte]
    omega⟩

/-- Backward unit step `x ↦ x - e_j` inside `SimplexLattice n N` when `0 < x j`. -/
def stepNegLat {n N : ℕ} (x : SimplexLattice n N) {j : Fin n} (_hj : 0 < x.1 j) :
    SimplexLattice n N :=
  ⟨x.1 - Pi.single (M := fun _ ↦ ℕ) j 1, by
    rw [mem_simplexLattice]
    have hle :
        ∑ i : Fin n, (x.1 - Pi.single (M := fun _ ↦ ℕ) j 1) i ≤ ∑ i : Fin n, x.1 i :=
      sum_le_sum fun i _ ↦ Nat.sub_le _ _
    exact hle.trans (mem_simplexLattice.mp x.2)⟩

private lemma stepPosLat_cast {n N : ℕ} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N)
    (j : Fin n) :
    (fun r : Fin n ↦ ((stepPosLat x hx j).1 r : ℝ)) =
      (fun r : Fin n ↦ (x.1 r : ℝ)) + Pi.single j 1 := by
  ext r
  by_cases hr : r = j
  · subst hr; simp [stepPosLat]
  · simp [stepPosLat, hr]

private lemma stepNegLat_cast {n N : ℕ} (x : SimplexLattice n N) {j : Fin n} (hj : 0 < x.1 j) :
    (fun r : Fin n ↦ ((stepNegLat x hj).1 r : ℝ)) =
      (fun r : Fin n ↦ (x.1 r : ℝ)) - Pi.single j 1 := by
  ext r
  by_cases hr : r = j
  · subst hr
    simp [stepNegLat, Nat.cast_sub (Nat.succ_le_of_lt hj)]
  · simp [stepNegLat, hr]

end Helpers

/-! ### Section 2.3: Real Symmetric Positive Semi-Definite Operators `H_T` and `H_i` -/

section SymmetricOperators

/-- The `j`-th birth-death factor operator `A_j = √(B_j(x)) - e^{∂_j} √(D_j(x))` on
`EuclideanSpace ℝ (SimplexLattice n N)`. -/
noncomputable def hahnBDOpA {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (j : Fin n) :
    EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) where
  toFun f := WithLp.toLp 2 fun x : SimplexLattice n N ↦
    if hx : ∑ i, x.1 i < N then
      Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * f x -
        Real.sqrt (((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
          f (stepPosLat x hx j)
    else 0
  map_add' f g := by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r f := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem hahnBDOpA_apply {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (j : Fin n)
    (f : EuclideanSpace ℝ (SimplexLattice n N)) (x : SimplexLattice n N) :
    hahnBDOpA a b N j f x =
      if hx : ∑ i, x.1 i < N then
        Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * f x -
          Real.sqrt (((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
            f (stepPosLat x hx j)
      else 0 := rfl

/-- Explicit coordinate formula for the Hilbert-space adjoint `A_jᵀ`. -/
theorem adjoint_hahnBDOpA_apply {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) (j : Fin n)
    (g : EuclideanSpace ℝ (SimplexLattice n N)) (x : SimplexLattice n N) :
    LinearMap.adjoint (hahnBDOpA a b N j) g x =
      (if _ : ∑ i, x.1 i < N then
        Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g x
      else 0) -
        (if hj : 0 < x.1 j then
          Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) * g (stepNegLat x hj)
        else 0) := by
  let B : EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) :=
    { toFun := fun g' ↦ WithLp.toLp 2 fun x' : SimplexLattice n N ↦
        (if _ : ∑ i, x'.1 i < N then
          Real.sqrt (((N : ℝ) - ∑ i, (x'.1 i : ℝ)) * ((x'.1 j : ℝ) + a j)) * g' x'
        else 0) -
          (if hj : 0 < x'.1 j then
            Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) * g' (stepNegLat x' hj)
          else 0)
      map_add' := fun g₁ g₂ ↦ by ext x'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r g' ↦ by
        ext x'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hadj : B = LinearMap.adjoint (hahnBDOpA a b N j) := by
    rw [LinearMap.eq_adjoint_iff]
    intro g' f
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    let S_lt := univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N)
    let S_pos := univ.filter (fun x : SimplexLattice n N ↦ 0 < x.1 j)
    have hL :
        ∑ x : SimplexLattice n N, f x * B g' x =
          (∑ x ∈ S_lt,
              Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x * f x) -
            ∑ x' ∈ S_pos.attach,
              Real.sqrt ((x'.1.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1.1 i : ℝ) + b)) *
                g' (stepNegLat x'.1 (mem_filter.mp x'.2).2) * f x'.1 := by
      have hsub :
          ∑ x : SimplexLattice n N, f x * B g' x =
            (∑ x : SimplexLattice n N,
                (if _ : ∑ i, x.1 i < N then
                  Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x
                else 0) * f x) -
              ∑ x' : SimplexLattice n N,
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) *
                    g' (stepNegLat x' hj)
                else 0) * f x' := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        change f x * ((if _ : ∑ i, x.1 i < N then _ else 0) -
          (if hj : 0 < x.1 j then _ else 0)) = _
        ring
      have hsplit1 :
          (∑ x : SimplexLattice n N,
              (if _ : ∑ i, x.1 i < N then
                Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x
              else 0) * f x) =
            (∑ x ∈ S_lt,
                (if _ : ∑ i, x.1 i < N then
                  Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x
                else 0) * f x) +
              ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
                (if _ : ∑ i, x.1 i < N then
                  Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x
                else 0) * f x :=
        (sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N) _).symm
      have hsplit2 :
          (∑ x' : SimplexLattice n N,
              (if hj : 0 < x'.1 j then
                Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) *
                  g' (stepNegLat x' hj)
              else 0) * f x') =
            (∑ x' ∈ S_pos,
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) *
                    g' (stepNegLat x' hj)
                else 0) * f x') +
              ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) *
                    g' (stepNegLat x' hj)
                else 0) * f x' :=
        (sum_filter_add_sum_filter_not univ (fun x' : SimplexLattice n N ↦ 0 < x'.1 j) _).symm
      have hz1 :
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
              (if _ : ∑ i, x.1 i < N then
                Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x
              else 0) * f x = 0 :=
        sum_eq_zero fun x hx ↦ by
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx).2, zero_mul]
      have hz2 :
          ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
              (if hj : 0 < x'.1 j then
                Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) *
                  g' (stepNegLat x' hj)
              else 0) * f x' = 0 :=
        sum_eq_zero fun x' hx' ↦ by
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx').2, zero_mul]
      rw [hsub, hsplit1, hsplit2, hz1, hz2, add_zero, add_zero]
      congr 1
      · refine sum_congr rfl fun x hx ↦ ?_
        split_ifs with h
        · rfl
        · exact absurd (mem_filter.mp hx).2 h
      · rw [← sum_attach S_pos fun x' ↦
          (if hj : 0 < x'.1 j then
            Real.sqrt ((x'.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1 i : ℝ) + b)) * g' (stepNegLat x' hj)
          else 0) * f x']
        refine sum_congr rfl fun x' _ ↦ ?_
        split_ifs with h
        · rfl
        · exact absurd (mem_filter.mp x'.2).2 h
    have hbij :
        ∑ x' ∈ S_pos.attach,
            Real.sqrt ((x'.1.1 j : ℝ) * ((N : ℝ) - ∑ i, (x'.1.1 i : ℝ) + b)) *
              g' (stepNegLat x'.1 (mem_filter.mp x'.2).2) * f x'.1 =
          ∑ x ∈ S_lt.attach,
            Real.sqrt (((x.1.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1.1 i : ℝ)) + 1) + b)) *
              g' x.1 * f (stepPosLat x.1 (mem_filter.mp x.2).2 j) := by
      refine sum_bij
        (fun x' _ ↦
          (⟨stepNegLat x'.1 (mem_filter.mp x'.2).2, by
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            have hpos : 0 < x'.1.1 j := (mem_filter.mp x'.2).2
            have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x'.1 hpos)
            simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
            have hle : (∑ r : Fin n, (x'.1.1 r : ℝ)) ≤ (N : ℝ) := by
              exact_mod_cast mem_simplexLattice.mp x'.1.2
            exact_mod_cast
              (show (∑ r : Fin n, ((stepNegLat x'.1 hpos).1 r : ℝ)) < (N : ℝ) by linarith)⟩ :
            {x // x ∈ S_lt}))
        ?_ ?_ ?_ ?_
      · intro x' _; exact mem_attach _ _
      · intro x₁ _ x₂ _ heq
        ext r
        have h1 := (mem_filter.mp x₁.2).2
        have h2 := (mem_filter.mp x₂.2).2
        have hr := congrArg (fun y : {x // x ∈ S_lt} ↦ y.1.1 r) heq
        by_cases hrj : r = j
        · subst hrj; simp [stepNegLat] at hr; omega
        · simpa [stepNegLat, hrj] using hr
      · intro x _
        have hlt : ∑ i, x.1.1 i < N := (mem_filter.mp x.2).2
        let y : {x' // x' ∈ S_pos} :=
          ⟨stepPosLat x.1 hlt j, mem_filter.mpr ⟨mem_univ _, by simp [stepPosLat]⟩⟩
        refine ⟨y, mem_attach _ _, Subtype.ext ?_⟩
        ext r
        by_cases hr : r = j
        · subst hr; simp [y, stepPosLat, stepNegLat]
        · simp [y, stepPosLat, stepNegLat, hr]
      · intro x' _
        have hpos : 0 < x'.1.1 j := (mem_filter.mp x'.2).2
        set x := stepNegLat x'.1 hpos
        have hlt : ∑ i, x.1 i < N := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x'.1 hpos)
          simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          have hle : (∑ r : Fin n, (x'.1.1 r : ℝ)) ≤ (N : ℝ) := by
            exact_mod_cast mem_simplexLattice.mp x'.1.2
          exact_mod_cast (show (∑ r : Fin n, (x.1 r : ℝ)) < (N : ℝ) by linarith)
        have hx'_eq : x'.1 = stepPosLat x hlt j := by
          ext r
          by_cases hr : r = j
          · subst hr; simp [x, stepPosLat, stepNegLat]; omega
          · simp [x, stepPosLat, stepNegLat, hr]
        have hx'j : (x'.1.1 j : ℝ) = (x.1 j : ℝ) + 1 := by
          rw [hx'_eq]; simp [stepPosLat]
        have hsum' : ∑ i : Fin n, (x'.1.1 i : ℝ) = (∑ i : Fin n, (x.1 i : ℝ)) + 1 := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ i, h i) (stepPosLat_cast x hlt j)
          simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          rw [hx'_eq]; exact hc
        rw [hx'j]
        change Real.sqrt (((x.1 j : ℝ) + 1) * ((N : ℝ) - ∑ i, (x'.1.1 i : ℝ) + b)) *
              g' x * f x'.1 =
            Real.sqrt (((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              g' x * f (stepPosLat x hlt j)
        rw [hsum', hx'_eq]
    have hR :
        ∑ x : SimplexLattice n N, g' x * hahnBDOpA a b N j f x =
          ∑ x ∈ S_lt.attach,
            g' x.1 *
              (Real.sqrt (((N : ℝ) - ∑ i, (x.1.1 i : ℝ)) * ((x.1.1 j : ℝ) + a j)) * f x.1 -
                Real.sqrt (((x.1.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1.1 i : ℝ)) + 1) + b)) *
                  f (stepPosLat x.1 (mem_filter.mp x.2).2 j)) := by
      rw [← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N)]
      have hz :
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
              g' x * hahnBDOpA a b N j f x = 0 :=
        sum_eq_zero fun x hx ↦ by
          rw [hahnBDOpA_apply, dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx).2,
            mul_zero]
      rw [hz, add_zero, ← sum_attach S_lt fun x ↦ g' x * hahnBDOpA a b N j f x]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hahnBDOpA_apply]
      split_ifs with h
      · rfl
      · exact absurd (mem_filter.mp x.2).2 h
    simp_rw [mul_comm (hahnBDOpA a b N j f _) (g' _)]
    rw [hL, hbij, hR, ← sum_attach S_lt fun x ↦
      Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * g' x * f x,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [← hadj]; rfl

/-- The `(j, k)` pairwise exchange factor operator
`B_{j,k} = e^{∂_j} √(x_j(x_k + a_k)) - e^{∂_k} √(x_k(x_j + a_j))` on
`EuclideanSpace ℝ (SimplexLattice n N)`. -/
noncomputable def hahnExchOpB {n : ℕ} (a : Fin n → ℝ) (N : ℕ) (j k : Fin n) :
    EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) where
  toFun f := WithLp.toLp 2 fun x : SimplexLattice n N ↦
    if hx : ∑ i, x.1 i < N then
      Real.sqrt (((x.1 j : ℝ) + 1) * ((x.1 k : ℝ) + a k)) * f (stepPosLat x hx j) -
        Real.sqrt (((x.1 k : ℝ) + 1) * ((x.1 j : ℝ) + a j)) * f (stepPosLat x hx k)
    else 0
  map_add' f g := by ext x; simp only [PiLp.add_apply]; split_ifs <;> ring
  map_smul' r f := by
    ext x; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring

theorem hahnExchOpB_apply {n : ℕ} (a : Fin n → ℝ) (N : ℕ) (j k : Fin n)
    (f : EuclideanSpace ℝ (SimplexLattice n N)) (x : SimplexLattice n N) :
    hahnExchOpB a N j k f x =
      if hx : ∑ i, x.1 i < N then
        Real.sqrt (((x.1 j : ℝ) + 1) * ((x.1 k : ℝ) + a k)) * f (stepPosLat x hx j) -
          Real.sqrt (((x.1 k : ℝ) + 1) * ((x.1 j : ℝ) + a j)) * f (stepPosLat x hx k)
      else 0 := rfl

/-- Explicit coordinate formula for the Hilbert-space adjoint `B_{j,k}ᵀ` for `j ≠ k`. -/
theorem adjoint_hahnExchOpB_apply {n : ℕ} (a : Fin n → ℝ) (N : ℕ) {j k : Fin n} (hjk : j ≠ k)
    (g : EuclideanSpace ℝ (SimplexLattice n N)) (x : SimplexLattice n N) :
    LinearMap.adjoint (hahnExchOpB a N j k) g x =
      (if hj : 0 < x.1 j then
        Real.sqrt ((x.1 j : ℝ) * ((x.1 k : ℝ) + a k)) * g (stepNegLat x hj)
      else 0) -
        (if hk : 0 < x.1 k then
          Real.sqrt ((x.1 k : ℝ) * ((x.1 j : ℝ) + a j)) * g (stepNegLat x hk)
        else 0) := by
  let B : EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) :=
    { toFun := fun g' ↦ WithLp.toLp 2 fun x' : SimplexLattice n N ↦
        (if hj : 0 < x'.1 j then
          Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
        else 0) -
          (if hk : 0 < x'.1 k then
            Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
          else 0)
      map_add' := fun g₁ g₂ ↦ by ext x'; simp only [PiLp.add_apply]; split_ifs <;> ring
      map_smul' := fun r g' ↦ by
        ext x'; simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring }
  have hadj : B = LinearMap.adjoint (hahnExchOpB a N j k) := by
    rw [LinearMap.eq_adjoint_iff]
    intro g' f
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    let S_lt := univ.filter (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N)
    have hshift :
        ∀ (m l : Fin n) (hml : m ≠ l),
          (∑ x' ∈ (univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 m)).attach,
              Real.sqrt ((x'.1.1 m : ℝ) * ((x'.1.1 l : ℝ) + a l)) *
                g' (stepNegLat x'.1 (mem_filter.mp x'.2).2) * f x'.1) =
            ∑ x ∈ S_lt.attach,
              Real.sqrt (((x.1.1 m : ℝ) + 1) * ((x.1.1 l : ℝ) + a l)) *
                g' x.1 * f (stepPosLat x.1 (mem_filter.mp x.2).2 m) := by
      intro m l hml
      let S_m := univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 m)
      refine sum_bij
        (fun x' _ ↦
          (⟨stepNegLat x'.1 (mem_filter.mp x'.2).2, by
            rw [mem_filter]
            refine ⟨mem_univ _, ?_⟩
            have hpos : 0 < x'.1.1 m := (mem_filter.mp x'.2).2
            have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x'.1 hpos)
            simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
            have hle : (∑ r : Fin n, (x'.1.1 r : ℝ)) ≤ (N : ℝ) := by
              exact_mod_cast mem_simplexLattice.mp x'.1.2
            exact_mod_cast
              (show (∑ r : Fin n, ((stepNegLat x'.1 hpos).1 r : ℝ)) < (N : ℝ) by linarith)⟩ :
            {x // x ∈ S_lt}))
        ?_ ?_ ?_ ?_
      · intro x' _; exact mem_attach _ _
      · intro x₁ _ x₂ _ heq
        ext r
        have h1 := (mem_filter.mp x₁.2).2
        have h2 := (mem_filter.mp x₂.2).2
        have hr := congrArg (fun y : {x // x ∈ S_lt} ↦ y.1.1 r) heq
        by_cases hrm : r = m
        · subst hrm; simp [stepNegLat] at hr; omega
        · simpa [stepNegLat, hrm] using hr
      · intro x _
        have hlt : ∑ i, x.1.1 i < N := (mem_filter.mp x.2).2
        let y : {x' // x' ∈ S_m} :=
          ⟨stepPosLat x.1 hlt m, mem_filter.mpr ⟨mem_univ _, by simp [stepPosLat]⟩⟩
        refine ⟨y, mem_attach _ _, Subtype.ext ?_⟩
        ext r
        by_cases hr : r = m
        · subst hr; simp [y, stepPosLat, stepNegLat]
        · simp [y, stepPosLat, stepNegLat, hr]
      · intro x' _
        have hpos : 0 < x'.1.1 m := (mem_filter.mp x'.2).2
        set x := stepNegLat x'.1 hpos
        have hlt : ∑ i, x.1 i < N := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x'.1 hpos)
          simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          have hle : (∑ r : Fin n, (x'.1.1 r : ℝ)) ≤ (N : ℝ) := by
            exact_mod_cast mem_simplexLattice.mp x'.1.2
          exact_mod_cast (show (∑ r : Fin n, (x.1 r : ℝ)) < (N : ℝ) by linarith)
        have hx'_eq : x'.1 = stepPosLat x hlt m := by
          ext r
          by_cases hr : r = m
          · subst hr; simp [x, stepPosLat, stepNegLat]; omega
          · simp [x, stepPosLat, stepNegLat, hr]
        have hx'm : (x'.1.1 m : ℝ) = (x.1 m : ℝ) + 1 := by
          rw [hx'_eq]; simp [stepPosLat]
        have hx'l : (x'.1.1 l : ℝ) = (x.1 l : ℝ) := by
          rw [hx'_eq]; simp [stepPosLat, Ne.symm hml]
        rw [hx'm, hx'l]
        change Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) * g' x * f x'.1 =
            Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) * g' x * f (stepPosLat x hlt m)
        exact congrArg
          (fun z ↦ Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) * g' x * f z) hx'_eq
    have hL :
        ∑ x : SimplexLattice n N, f x * B g' x =
          (∑ x' ∈ (univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j)).attach,
              Real.sqrt ((x'.1.1 j : ℝ) * ((x'.1.1 k : ℝ) + a k)) *
                g' (stepNegLat x'.1 (mem_filter.mp x'.2).2) * f x'.1) -
            ∑ x' ∈ (univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 k)).attach,
              Real.sqrt ((x'.1.1 k : ℝ) * ((x'.1.1 j : ℝ) + a j)) *
                g' (stepNegLat x'.1 (mem_filter.mp x'.2).2) * f x'.1 := by
      have hsub :
          ∑ x : SimplexLattice n N, f x * B g' x =
            (∑ x' : SimplexLattice n N,
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
                else 0) * f x') -
              ∑ x' : SimplexLattice n N,
                (if hk : 0 < x'.1 k then
                  Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
                else 0) * f x' := by
        rw [← sum_sub_distrib]
        refine sum_congr rfl fun x _ ↦ ?_
        change f x * ((if hj : 0 < x.1 j then _ else 0) -
          (if hk : 0 < x.1 k then _ else 0)) = _
        ring
      have hsplit_j :
          (∑ x' : SimplexLattice n N,
              (if hj : 0 < x'.1 j then
                Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
              else 0) * f x') =
            (∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 j),
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
                else 0) * f x') +
              ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
                (if hj : 0 < x'.1 j then
                  Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
                else 0) * f x' :=
        (sum_filter_add_sum_filter_not univ (fun x' : SimplexLattice n N ↦ 0 < x'.1 j) _).symm
      have hsplit_k :
          (∑ x' : SimplexLattice n N,
              (if hk : 0 < x'.1 k then
                Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
              else 0) * f x') =
            (∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ 0 < x'.1 k),
                (if hk : 0 < x'.1 k then
                  Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
                else 0) * f x') +
              ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 k),
                (if hk : 0 < x'.1 k then
                  Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
                else 0) * f x' :=
        (sum_filter_add_sum_filter_not univ (fun x' : SimplexLattice n N ↦ 0 < x'.1 k) _).symm
      have hz1 :
          ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 j),
              (if hj : 0 < x'.1 j then
                Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
              else 0) * f x' = 0 :=
        sum_eq_zero fun x' hx' ↦ by
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx').2, zero_mul]
      have hz2 :
          ∑ x' ∈ univ.filter (fun x' : SimplexLattice n N ↦ ¬ 0 < x'.1 k),
              (if hk : 0 < x'.1 k then
                Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
              else 0) * f x' = 0 :=
        sum_eq_zero fun x' hx' ↦ by
          rw [dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx').2, zero_mul]
      rw [hsub, hsplit_j, hsplit_k, hz1, hz2, add_zero, add_zero]
      congr 1
      · rw [← sum_attach (univ.filter _) fun x' ↦
          (if hj : 0 < x'.1 j then
            Real.sqrt ((x'.1 j : ℝ) * ((x'.1 k : ℝ) + a k)) * g' (stepNegLat x' hj)
          else 0) * f x']
        refine sum_congr rfl fun x' _ ↦ ?_
        split_ifs with h
        · rfl
        · exact absurd (mem_filter.mp x'.2).2 h
      · rw [← sum_attach (univ.filter _) fun x' ↦
          (if hk : 0 < x'.1 k then
            Real.sqrt ((x'.1 k : ℝ) * ((x'.1 j : ℝ) + a j)) * g' (stepNegLat x' hk)
          else 0) * f x']
        refine sum_congr rfl fun x' _ ↦ ?_
        split_ifs with h
        · rfl
        · exact absurd (mem_filter.mp x'.2).2 h
    have hR :
        ∑ x : SimplexLattice n N, g' x * hahnExchOpB a N j k f x =
          ∑ x ∈ S_lt.attach,
            g' x.1 *
              (Real.sqrt (((x.1.1 j : ℝ) + 1) * ((x.1.1 k : ℝ) + a k)) *
                  f (stepPosLat x.1 (mem_filter.mp x.2).2 j) -
                Real.sqrt (((x.1.1 k : ℝ) + 1) * ((x.1.1 j : ℝ) + a j)) *
                  f (stepPosLat x.1 (mem_filter.mp x.2).2 k)) := by
      rw [← sum_filter_add_sum_filter_not univ (fun x : SimplexLattice n N ↦ ∑ i, x.1 i < N)]
      have hz :
          ∑ x ∈ univ.filter (fun x : SimplexLattice n N ↦ ¬ ∑ i, x.1 i < N),
              g' x * hahnExchOpB a N j k f x = 0 :=
        sum_eq_zero fun x hx ↦ by
          rw [hahnExchOpB_apply, dite_eq_right_iff.mpr fun h ↦ absurd h (mem_filter.mp hx).2,
            mul_zero]
      rw [hz, add_zero, ← sum_attach S_lt fun x ↦ g' x * hahnExchOpB a N j k f x]
      refine sum_congr rfl fun x _ ↦ ?_
      rw [hahnExchOpB_apply]
      split_ifs with h
      · rfl
      · exact absurd (mem_filter.mp x.2).2 h
    simp_rw [mul_comm (hahnExchOpB a N j k f _) (g' _)]
    rw [hL, hshift j k hjk, hshift k j hjk.symm, hR, ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ by ring
  rw [← hadj]; rfl

/-- Ground-state annihilation `A_j φ₀ = 0` for `a i > 0` and `b > 0`. -/
theorem hahnBDOpA_groundState {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (j : Fin n) :
    hahnBDOpA a b N j (hahnMultivariateGroundState a b N) = 0 := by
  ext x
  simp only [hahnBDOpA_apply, PiLp.zero_apply]
  split_ifs with hx
  · have hB_nn : 0 ≤ ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) := by
      have hN : ∑ i : Fin n, (x.1 i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.le
      exact mul_nonneg (by linarith) (by linarith [ha j, (Nat.cast_nonneg (x.1 j) : (0 : ℝ) ≤ _)])
    have hD_nn : 0 ≤ ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) := by
      have hN : ∑ i : Fin n, (x.1 i : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (show ∑ i, x.1 i + 1 ≤ N by omega)
      exact mul_nonneg (by positivity) (by linarith)
    have hdb := hypergeomMultinomialWeight_detailed_balance_bd a b hx j
    change ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) * hypergeomMultinomialWeight a b N x =
        ((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) *
          hypergeomMultinomialWeight a b N (stepPosLat x hx j) at hdb
    simp only [hahnMultivariateGroundState_apply]
    rw [← Real.sqrt_mul hB_nn, ← Real.sqrt_mul hD_nn, hdb, sub_self]
  · rfl

/-- Ground-state annihilation `B_{j,k} φ₀ = 0` for `a i > 0` and `b > 0`. -/
theorem hahnExchOpB_groundState {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (j k : Fin n) :
    hahnExchOpB a N j k (hahnMultivariateGroundState a b N) = 0 := by
  ext x
  simp only [hahnExchOpB_apply, PiLp.zero_apply]
  split_ifs with hx
  · have hstep :
        ∀ m l : Fin n,
          Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) *
              hahnMultivariateGroundState a b N (stepPosLat x hx m) =
            Real.sqrt
                (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m) * ((x.1 l : ℝ) + a l) /
                  ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              hahnMultivariateGroundState a b N x := by
      intro m l
      have hN : ∑ i : Fin n, (x.1 i : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast (show ∑ i, x.1 i + 1 ≤ N by omega)
      have hrem_pos : 0 < (N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b := by linarith
      have hm_pos : 0 < (x.1 m : ℝ) + a m := by
        linarith [ha m, (Nat.cast_nonneg (x.1 m) : (0 : ℝ) ≤ _)]
      have hl_pos : 0 < (x.1 l : ℝ) + a l := by
        linarith [ha l, (Nat.cast_nonneg (x.1 l) : (0 : ℝ) ≤ _)]
      have hB_nn : 0 ≤ ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m) :=
        mul_nonneg (by linarith) hm_pos.le
      have hD_pos : 0 < ((x.1 m : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) :=
        mul_pos (by positivity) hrem_pos
      have hdb := hypergeomMultinomialWeight_detailed_balance_bd a b hx m
      have hsqrt_db :
          Real.sqrt (((x.1 m : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              hahnMultivariateGroundState a b N (stepPosLat x hx m) =
            Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m)) *
              hahnMultivariateGroundState a b N x := by
        simp only [hahnMultivariateGroundState_apply]
        rw [← Real.sqrt_mul hD_pos.le, ← Real.sqrt_mul hB_nn]
        exact congrArg Real.sqrt hdb.symm
      have hcoef :
          Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) *
              Real.sqrt ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) =
            Real.sqrt (((x.1 m : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              Real.sqrt ((x.1 l : ℝ) + a l) := by
        rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul hD_pos.le]
        congr 1; ring
      have hcoef2 :
          Real.sqrt ((x.1 l : ℝ) + a l) *
              Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m)) =
            Real.sqrt
                (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m) * ((x.1 l : ℝ) + a l) /
                  ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              Real.sqrt ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) := by
        have hq_nn :
            0 ≤ ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m) * ((x.1 l : ℝ) + a l) /
              ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) :=
          div_nonneg (mul_nonneg hB_nn hl_pos.le) hrem_pos.le
        rw [← Real.sqrt_mul hl_pos.le, ← Real.sqrt_mul hq_nn, div_mul_cancel₀ _ hrem_pos.ne']
        congr 1; ring
      apply mul_right_cancel₀ (Real.sqrt_ne_zero'.mpr hrem_pos)
      calc
        Real.sqrt (((x.1 m : ℝ) + 1) * ((x.1 l : ℝ) + a l)) *
              hahnMultivariateGroundState a b N (stepPosLat x hx m) *
              Real.sqrt ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)
            = Real.sqrt (((x.1 m : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
                hahnMultivariateGroundState a b N (stepPosLat x hx m) *
                Real.sqrt ((x.1 l : ℝ) + a l) := by
              linear_combination hahnMultivariateGroundState a b N (stepPosLat x hx m) * hcoef
        _ = Real.sqrt ((x.1 l : ℝ) + a l) *
              Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m)) *
              hahnMultivariateGroundState a b N x := by
              rw [hsqrt_db]; ring
        _ = Real.sqrt
                (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 m : ℝ) + a m) * ((x.1 l : ℝ) + a l) /
                  ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
              hahnMultivariateGroundState a b N x *
              Real.sqrt ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) := by
              linear_combination hahnMultivariateGroundState a b N x * hcoef2
    rw [hstep j k, hstep k j]
    have hsym :
        ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) * ((x.1 k : ℝ) + a k) /
            ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) =
          ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 k : ℝ) + a k) * ((x.1 j : ℝ) + a j) /
            ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b) := by ring
    rw [hsym, sub_self]
  · rfl

/-- The symmetric minor operator
`H_i = (1/2) ∑_{j ≠ k ≥ r} B_{j,k}ᵀ B_{j,k}` on `EuclideanSpace ℝ (SimplexLattice n N)`. -/
noncomputable def hahnSymMinorOp {n : ℕ} (a : Fin n → ℝ) (N r : ℕ) :
    EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) :=
  ((1 / 2 : ℝ)) •
    ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
      ∑ k ∈ (univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ))).erase j,
        LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k

theorem hahnSymMinorOp_def {n : ℕ} (a : Fin n → ℝ) (N r : ℕ) :
    hahnSymMinorOp a N r =
      ((1 / 2 : ℝ)) •
        ∑ j ∈ univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ)),
          ∑ k ∈ (univ.filter (fun k : Fin n ↦ r ≤ (k : ℕ))).erase j,
            LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k := rfl

/-- The total real symmetric operator
`H_T = ∑_j A_jᵀ A_j + (1/2) ∑_{j ≠ k} B_{j,k}ᵀ B_{j,k}` on
`EuclideanSpace ℝ (SimplexLattice n N)`. -/
noncomputable def hahnSymTotalOp {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    EuclideanSpace ℝ (SimplexLattice n N) →ₗ[ℝ] EuclideanSpace ℝ (SimplexLattice n N) :=
  (∑ j : Fin n, LinearMap.adjoint (hahnBDOpA a b N j) ∘ₗ hahnBDOpA a b N j) +
    ((1 / 2 : ℝ)) •
      ∑ j : Fin n, ∑ k ∈ univ.erase j,
        LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k

theorem hahnSymTotalOp_def {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    hahnSymTotalOp a b N =
      (∑ j : Fin n, LinearMap.adjoint (hahnBDOpA a b N j) ∘ₗ hahnBDOpA a b N j) +
        ((1 / 2 : ℝ)) •
          ∑ j : Fin n, ∑ k ∈ univ.erase j,
            LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k := rfl

theorem hahnSymMinorOp_isSymmetric {n : ℕ} (a : Fin n → ℝ) (N r : ℕ) :
    (hahnSymMinorOp a N r).IsSymmetric := by
  intro f g
  rw [hahnSymMinorOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    inner_smul_left, inner_smul_right, conj_trivial, sum_inner, inner_sum]
  congr 1
  refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
  rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

theorem hahnSymTotalOp_isSymmetric {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ) :
    (hahnSymTotalOp a b N).IsSymmetric := by
  intro f g
  rw [hahnSymTotalOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, conj_trivial,
    sum_inner, inner_sum]
  congr 1
  · refine sum_congr rfl fun j _ ↦ ?_
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]
  · congr 1
    refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
    rw [LinearMap.adjoint_inner_left, LinearMap.adjoint_inner_right]

theorem inner_self_hahnSymMinorOp_nonneg {n : ℕ} (a : Fin n → ℝ) (N r : ℕ)
    (f : EuclideanSpace ℝ (SimplexLattice n N)) :
    0 ≤ inner ℝ f (hahnSymMinorOp a N r f) := by
  rw [hahnSymMinorOp_def]
  simp only [LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    inner_smul_right, inner_sum, LinearMap.adjoint_inner_right]
  refine mul_nonneg (by norm_num) (sum_nonneg fun j _ ↦ sum_nonneg fun k _ ↦ ?_)
  exact real_inner_self_nonneg

theorem inner_self_hahnSymTotalOp_nonneg {n : ℕ} (a : Fin n → ℝ) (b : ℝ) (N : ℕ)
    (f : EuclideanSpace ℝ (SimplexLattice n N)) :
    0 ≤ inner ℝ f (hahnSymTotalOp a b N f) := by
  rw [hahnSymTotalOp_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
    inner_add_right, inner_smul_right, inner_sum, LinearMap.adjoint_inner_right]
  refine add_nonneg (sum_nonneg fun _ _ ↦ real_inner_self_nonneg) ?_
  refine mul_nonneg (by norm_num) (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ ?_)
  exact real_inner_self_nonneg

/-- Gauge intertwining `H_i (p φ₀) = (H̃_i p) φ₀` for the minor operators. -/
theorem hahnSymMinorOp_mul_groundState {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N r : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (p : MvPolynomial (Fin n) ℝ) :
    hahnSymMinorOp a N r
        (WithLp.toLp 2 fun x ↦
          eval (fun r' ↦ (x.1 r' : ℝ)) p * hahnMultivariateGroundState a b N x) =
      WithLp.toLp 2 fun x ↦
        eval (fun r' ↦ (x.1 r' : ℝ)) (hahnMinorDiffOp a r p) *
          hahnMultivariateGroundState a b N x := by
  let S : Finset (Fin n) := univ.filter (fun j : Fin n ↦ r ≤ (j : ℕ))
  let f : EuclideanSpace ℝ (SimplexLattice n N) :=
    WithLp.toLp 2 fun x ↦ eval (fun r' ↦ (x.1 r' : ℝ)) p * hahnMultivariateGroundState a b N x
  have hB_f :
      ∀ {j k : Fin n} (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N),
        hahnExchOpB a N j k f x =
          Real.sqrt (((x.1 j : ℝ) + 1) * ((x.1 k : ℝ) + a k)) *
            hahnMultivariateGroundState a b N (stepPosLat x hx j) *
            (eval ((fun r' ↦ (x.1 r' : ℝ)) + Pi.single j 1) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) + Pi.single k 1) p) := by
    intro j k x hx
    rw [hahnExchOpB_apply]
    split_ifs
    have hgs := congrArg (fun v : EuclideanSpace ℝ (SimplexLattice n N) ↦ v x)
      (hahnExchOpB_groundState N ha hb j k)
    rw [hahnExchOpB_apply] at hgs
    split_ifs at hgs
    rw [PiLp.zero_apply] at hgs
    change Real.sqrt (((x.1 j : ℝ) + 1) * ((x.1 k : ℝ) + a k)) *
        (eval (fun r' ↦ ((stepPosLat x hx j).1 r' : ℝ)) p *
          hahnMultivariateGroundState a b N (stepPosLat x hx j)) -
      Real.sqrt (((x.1 k : ℝ) + 1) * ((x.1 j : ℝ) + a j)) *
        (eval (fun r' ↦ ((stepPosLat x hx k).1 r' : ℝ)) p *
          hahnMultivariateGroundState a b N (stepPosLat x hx k)) = _
    rw [stepPosLat_cast x hx j, stepPosLat_cast x hx k]
    linear_combination eval ((fun r' ↦ (x.1 r' : ℝ)) + Pi.single k 1) p * hgs
  have hBB_f :
      ∀ {j k : Fin n} (hjk : j ≠ k) (x : SimplexLattice n N),
        (LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f x =
          (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
            (eval (fun r' ↦ (x.1 r' : ℝ)) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
            hahnMultivariateGroundState a b N x +
          (x.1 k : ℝ) * ((x.1 j : ℝ) + a j) *
            (eval (fun r' ↦ (x.1 r' : ℝ)) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single k 1 + Pi.single j 1) p) *
            hahnMultivariateGroundState a b N x := by
    intro j k hjk x
    rw [LinearMap.comp_apply, adjoint_hahnExchOpB_apply a N hjk]
    have hstep :
        ∀ (m l : Fin n) (hml : m ≠ l),
          (if hm : 0 < x.1 m then
            Real.sqrt ((x.1 m : ℝ) * ((x.1 l : ℝ) + a l)) *
              hahnExchOpB a N m l f (stepNegLat x hm)
          else 0) =
            (x.1 m : ℝ) * ((x.1 l : ℝ) + a l) *
              (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single m 1 + Pi.single l 1) p) *
              hahnMultivariateGroundState a b N x := by
      intro m l hml
      split_ifs with hm
      · set y := stepNegLat x hm
        have hlt : ∑ i, y.1 i < N := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r', h r') (stepNegLat_cast x hm)
          simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          have hle : (∑ r' : Fin n, (x.1 r' : ℝ)) ≤ (N : ℝ) := by
            exact_mod_cast mem_simplexLattice.mp x.2
          exact_mod_cast (show (∑ r' : Fin n, (y.1 r' : ℝ)) < (N : ℝ) by linarith)
        have hx_eq : stepPosLat y hlt m = x := by
          ext r'
          by_cases hr : r' = m
          · subst hr; simp [y, stepPosLat, stepNegLat]; omega
          · simp [y, stepPosLat, stepNegLat, hr]
        have hym : (y.1 m : ℝ) + 1 = (x.1 m : ℝ) := by
          have := congrArg (fun z : SimplexLattice n N ↦ (z.1 m : ℝ)) hx_eq
          simpa [stepPosLat] using this
        have hyl : (y.1 l : ℝ) = (x.1 l : ℝ) := by
          simp [y, stepNegLat, hml.symm]
        have hcast_y :
            (fun r' : Fin n ↦ (y.1 r' : ℝ)) + Pi.single m 1 = (fun r' : Fin n ↦ (x.1 r' : ℝ)) := by
          rw [← hx_eq]; exact (stepPosLat_cast y hlt m).symm
        have hcast_yl :
            (fun r' : Fin n ↦ (y.1 r' : ℝ)) + Pi.single l 1 =
              (fun r' : Fin n ↦ (x.1 r' : ℝ)) - Pi.single m 1 + Pi.single l 1 := by
          rw [stepNegLat_cast x hm]
        rw [hB_f y hlt, hym, hyl, hx_eq, hcast_y, hcast_yl]
        have hnn : 0 ≤ (x.1 m : ℝ) * ((x.1 l : ℝ) + a l) :=
          mul_nonneg (Nat.cast_nonneg _)
            (by linarith [ha l, (Nat.cast_nonneg (x.1 l) : (0 : ℝ) ≤ _)])
        calc
          Real.sqrt ((x.1 m : ℝ) * ((x.1 l : ℝ) + a l)) *
                (Real.sqrt ((x.1 m : ℝ) * ((x.1 l : ℝ) + a l)) *
                  hahnMultivariateGroundState a b N x *
                  (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                    eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single m 1 + Pi.single l 1) p))
              = (Real.sqrt ((x.1 m : ℝ) * ((x.1 l : ℝ) + a l)) *
                  Real.sqrt ((x.1 m : ℝ) * ((x.1 l : ℝ) + a l))) *
                  (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                    eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single m 1 + Pi.single l 1) p) *
                  hahnMultivariateGroundState a b N x := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnn]
      · have hx0 : x.1 m = 0 := Nat.eq_zero_of_not_pos hm
        simp [hx0]
    have hanti : hahnExchOpB a N j k f = -hahnExchOpB a N k j f := by
      ext y
      simp only [hahnExchOpB_apply, PiLp.neg_apply]
      split_ifs <;> ring
    have h2 :
        (if hk : 0 < x.1 k then
          Real.sqrt ((x.1 k : ℝ) * ((x.1 j : ℝ) + a j)) *
            hahnExchOpB a N j k f (stepNegLat x hk)
        else 0) =
          -((x.1 k : ℝ) * ((x.1 j : ℝ) + a j) *
            (eval (fun r' ↦ (x.1 r' : ℝ)) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single k 1 + Pi.single j 1) p) *
            hahnMultivariateGroundState a b N x) := by
      rw [← hstep k j hjk.symm]
      split_ifs with hk
      · rw [hanti, PiLp.neg_apply]; ring
      · ring
    rw [hstep j k hjk, h2, sub_neg_eq_add]
  ext x
  change hahnSymMinorOp a N r f x =
    eval (fun r' ↦ (x.1 r' : ℝ)) (hahnMinorDiffOp a r p) * hahnMultivariateGroundState a b N x
  rw [hahnSymMinorOp_def, hahnMinorDiffOp_def, eval_subsetExchangeOp]
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  change (1 / 2 : ℝ) *
      ∑ j ∈ S, ∑ k ∈ S.erase j,
        (LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f x =
    (∑ j ∈ S, ∑ k ∈ S.erase j,
      (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
        (eval (fun r' ↦ (x.1 r' : ℝ)) p -
          eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p)) *
      hahnMultivariateGroundState a b N x
  have hsum_eq :
      ∑ j ∈ S, ∑ k ∈ S.erase j,
          (LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f x =
        2 * (∑ j ∈ S, ∑ k ∈ S.erase j,
          (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
            (eval (fun r' ↦ (x.1 r' : ℝ)) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
            hahnMultivariateGroundState a b N x) := by
    have h1 :
        ∑ j ∈ S, ∑ k ∈ S.erase j,
            (LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f x =
          (∑ j ∈ S, ∑ k ∈ S.erase j,
              (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
                (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                  eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
                hahnMultivariateGroundState a b N x) +
            ∑ j ∈ S, ∑ k ∈ S.erase j,
              (x.1 k : ℝ) * ((x.1 j : ℝ) + a j) *
                (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                  eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single k 1 + Pi.single j 1) p) *
                hahnMultivariateGroundState a b N x := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun j _ ↦ ?_
      rw [← sum_add_distrib]
      refine sum_congr rfl fun k hk ↦ ?_
      exact hBB_f (mem_erase.mp hk).1.symm x
    have herase : ∀ j : Fin n, S.erase j = S.filter (fun k ↦ k ≠ j) := by
      intro j; ext k; simp [mem_erase, and_comm]
    have hswap :
        (∑ j ∈ S, ∑ k ∈ S.erase j,
            (x.1 k : ℝ) * ((x.1 j : ℝ) + a j) *
              (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single k 1 + Pi.single j 1) p) *
              hahnMultivariateGroundState a b N x) =
          ∑ j ∈ S, ∑ k ∈ S.erase j,
            (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
              (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
              hahnMultivariateGroundState a b N x := by
      simp_rw [herase, sum_filter]
      rw [sum_comm]
      refine sum_congr rfl fun j _ ↦ sum_congr rfl fun k _ ↦ ?_
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    linarith
  rw [hsum_eq, sum_mul]
  have hmul :
      (1 / 2 : ℝ) *
          (2 * ∑ j ∈ S, ∑ k ∈ S.erase j,
            (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
              (eval (fun r' ↦ (x.1 r' : ℝ)) p -
                eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
              hahnMultivariateGroundState a b N x) =
        ∑ j ∈ S, ∑ k ∈ S.erase j,
          (x.1 j : ℝ) * ((x.1 k : ℝ) + a k) *
            (eval (fun r' ↦ (x.1 r' : ℝ)) p -
              eval ((fun r' ↦ (x.1 r' : ℝ)) - Pi.single j 1 + Pi.single k 1) p) *
            hahnMultivariateGroundState a b N x := by ring
  rw [hmul]
  exact sum_congr rfl fun _ _ ↦ (sum_mul _ _ _).symm

/-- Gauge intertwining `H_T (p φ₀) = (H̃_T p) φ₀` for the total symmetric operator. -/
theorem hahnSymTotalOp_mul_groundState {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (p : MvPolynomial (Fin n) ℝ) :
    hahnSymTotalOp a b N
        (WithLp.toLp 2 fun x ↦
          eval (fun r ↦ (x.1 r : ℝ)) p * hahnMultivariateGroundState a b N x) =
      WithLp.toLp 2 fun x ↦
        eval (fun r ↦ (x.1 r : ℝ)) (hahnTotalDiffOp a b (N : ℝ) p) *
          hahnMultivariateGroundState a b N x := by
  let f : EuclideanSpace ℝ (SimplexLattice n N) :=
    WithLp.toLp 2 fun x ↦ eval (fun r ↦ (x.1 r : ℝ)) p * hahnMultivariateGroundState a b N x
  have hA_f :
      ∀ (j : Fin n) (x : SimplexLattice n N) (hx : ∑ i, x.1 i < N),
        hahnBDOpA a b N j f x =
          Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) *
            hahnMultivariateGroundState a b N x *
            (eval (fun r ↦ (x.1 r : ℝ)) p -
              eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p) := by
    intro j x hx
    rw [hahnBDOpA_apply]
    split_ifs
    have hgs := congrArg (fun v : EuclideanSpace ℝ (SimplexLattice n N) ↦ v x)
      (hahnBDOpA_groundState N ha hb j)
    rw [hahnBDOpA_apply] at hgs
    split_ifs at hgs
    rw [PiLp.zero_apply] at hgs
    change Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) *
        (eval (fun r ↦ (x.1 r : ℝ)) p * hahnMultivariateGroundState a b N x) -
      Real.sqrt (((x.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (x.1 i : ℝ)) + 1) + b)) *
        (eval (fun r ↦ ((stepPosLat x hx j).1 r : ℝ)) p *
          hahnMultivariateGroundState a b N (stepPosLat x hx j)) = _
    rw [stepPosLat_cast x hx j]
    linear_combination eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p * hgs
  have hBD :
      (∑ j : Fin n, LinearMap.adjoint (hahnBDOpA a b N j) ∘ₗ hahnBDOpA a b N j) f =
        WithLp.toLp 2 fun x ↦
          eval (fun r ↦ (x.1 r : ℝ)) (hahnBirthDeathDiffOp a b (N : ℝ) p) *
            hahnMultivariateGroundState a b N x := by
    ext x
    simp only [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, LinearMap.comp_apply,
      eval_hahnBirthDeathDiffOp, sum_mul]
    refine sum_congr rfl fun j _ ↦ ?_
    rw [adjoint_hahnBDOpA_apply]
    have ht1 :
        (if _ : ∑ i, x.1 i < N then
          Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) * hahnBDOpA a b N j f x
        else 0) =
          ((N : ℝ) - ∑ r, (x.1 r : ℝ)) * ((x.1 j : ℝ) + a j) *
            (eval (fun r ↦ (x.1 r : ℝ)) p -
              eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p) *
            hahnMultivariateGroundState a b N x := by
      split_ifs with hx
      · rw [hA_f j x hx]
        have hnn : 0 ≤ ((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j) := by
          have hN : ∑ i : Fin n, (x.1 i : ℝ) ≤ (N : ℝ) := by exact_mod_cast hx.le
          exact mul_nonneg (by linarith)
            (by linarith [ha j, (Nat.cast_nonneg (x.1 j) : (0 : ℝ) ≤ _)])
        calc
          Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) *
                (Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) *
                  hahnMultivariateGroundState a b N x *
                  (eval (fun r ↦ (x.1 r : ℝ)) p -
                    eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p))
              = (Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j)) *
                  Real.sqrt (((N : ℝ) - ∑ i, (x.1 i : ℝ)) * ((x.1 j : ℝ) + a j))) *
                  (eval (fun r ↦ (x.1 r : ℝ)) p -
                    eval ((fun r ↦ (x.1 r : ℝ)) + Pi.single j 1) p) *
                  hahnMultivariateGroundState a b N x := by ring
          _ = _ := by rw [Real.mul_self_sqrt hnn]
      · have hge : N ≤ ∑ i, x.1 i := Nat.not_lt.mp hx
        have hle : ∑ i, x.1 i ≤ N := mem_simplexLattice.mp x.2
        have heq : ∑ r : Fin n, (x.1 r : ℝ) = (N : ℝ) := by exact_mod_cast le_antisymm hle hge
        simp [heq]
    have ht2 :
        (if hj : 0 < x.1 j then
          Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) *
            hahnBDOpA a b N j f (stepNegLat x hj)
        else 0) =
          -((x.1 j : ℝ) * ((N : ℝ) - ∑ r, (x.1 r : ℝ) + b) *
            (eval (fun r ↦ (x.1 r : ℝ)) p -
              eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p) *
            hahnMultivariateGroundState a b N x) := by
      split_ifs with hj
      · set y := stepNegLat x hj
        have hlt : ∑ i, y.1 i < N := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x hj)
          simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          have hle : (∑ r : Fin n, (x.1 r : ℝ)) ≤ (N : ℝ) := by
            exact_mod_cast mem_simplexLattice.mp x.2
          exact_mod_cast (show (∑ r : Fin n, (y.1 r : ℝ)) < (N : ℝ) by linarith)
        have hx_eq : stepPosLat y hlt j = x := by
          ext r
          by_cases hr : r = j
          · subst hr; simp [y, stepPosLat, stepNegLat]; omega
          · simp [y, stepPosLat, stepNegLat, hr]
        have hyj : (y.1 j : ℝ) + 1 = (x.1 j : ℝ) := by
          have := congrArg (fun z : SimplexLattice n N ↦ (z.1 j : ℝ)) hx_eq
          simpa [stepPosLat] using this
        have hsum_y : (∑ i, (y.1 i : ℝ)) + 1 = ∑ i, (x.1 i : ℝ) := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ i, h i) (stepPosLat_cast y hlt j)
          simp only [Pi.add_apply, sum_add_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          rw [hx_eq] at hc; exact hc.symm
        have hsum_y' : ∑ i, (y.1 i : ℝ) = (∑ i, (x.1 i : ℝ)) - 1 := by linarith
        have hcast_y :
            (fun r : Fin n ↦ (y.1 r : ℝ)) + Pi.single j 1 = (fun r : Fin n ↦ (x.1 r : ℝ)) := by
          rw [← hx_eq]; exact (stepPosLat_cast y hlt j).symm
        have hcast_x :
            (fun r : Fin n ↦ (y.1 r : ℝ)) = (fun r : Fin n ↦ (x.1 r : ℝ)) - Pi.single j 1 :=
          stepNegLat_cast x hj
        rw [hA_f j y hlt, hsum_y', hcast_y, hcast_x]
        have hgs := congrArg (fun v : EuclideanSpace ℝ (SimplexLattice n N) ↦ v y)
          (hahnBDOpA_groundState N ha hb j)
        rw [hahnBDOpA_apply] at hgs
        split_ifs at hgs
        rw [PiLp.zero_apply, hx_eq, hyj, hsum_y] at hgs
        have hD_nn : 0 ≤ (x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b) := by
          have hN : ∑ i : Fin n, (x.1 i : ℝ) ≤ (N : ℝ) := by
            exact_mod_cast mem_simplexLattice.mp x.2
          exact mul_nonneg (Nat.cast_nonneg _) (by linarith)
        have hsqrt_eq :
            Real.sqrt (((N : ℝ) - ∑ i, (y.1 i : ℝ)) * ((y.1 j : ℝ) + a j)) *
                hahnMultivariateGroundState a b N y =
              Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) *
                hahnMultivariateGroundState a b N x := by
          linarith
        calc
          Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) *
                (Real.sqrt (((N : ℝ) - ((∑ i, (x.1 i : ℝ)) - 1)) * ((y.1 j : ℝ) + a j)) *
                  hahnMultivariateGroundState a b N y *
                  (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p -
                    eval (fun r ↦ (x.1 r : ℝ)) p))
              = (Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) *
                  (Real.sqrt (((N : ℝ) - ∑ i, (y.1 i : ℝ)) * ((y.1 j : ℝ) + a j)) *
                    hahnMultivariateGroundState a b N y)) *
                  (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p -
                    eval (fun r ↦ (x.1 r : ℝ)) p) := by rw [← hsum_y']; ring
          _ = (Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b)) *
                  Real.sqrt ((x.1 j : ℝ) * ((N : ℝ) - ∑ i, (x.1 i : ℝ) + b))) *
                  hahnMultivariateGroundState a b N x *
                  (eval ((fun r ↦ (x.1 r : ℝ)) - Pi.single j 1) p -
                    eval (fun r ↦ (x.1 r : ℝ)) p) := by rw [hsqrt_eq]; ring
          _ = _ := by rw [Real.mul_self_sqrt hD_nn]; ring
      · have hx0 : x.1 j = 0 := Nat.eq_zero_of_not_pos hj
        simp [hx0]
    rw [ht1, ht2]
    ring
  have hExch :
      (((1 / 2 : ℝ)) •
        ∑ j : Fin n, ∑ k ∈ univ.erase j,
          LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f =
        WithLp.toLp 2 fun x ↦
          eval (fun r ↦ (x.1 r : ℝ)) (hahnMinorDiffOp a 0 p) *
            hahnMultivariateGroundState a b N x := by
    have hm := hahnSymMinorOp_mul_groundState N 0 ha hb p
    rw [hahnSymMinorOp_def] at hm
    have hfilt : (univ.filter fun j : Fin n ↦ 0 ≤ (j : ℕ)) = univ := by ext; simp
    simpa only [hfilt] using hm
  change (∑ j : Fin n, LinearMap.adjoint (hahnBDOpA a b N j) ∘ₗ hahnBDOpA a b N j) f +
      (((1 / 2 : ℝ)) •
        ∑ j : Fin n, ∑ k ∈ univ.erase j,
          LinearMap.adjoint (hahnExchOpB a N j k) ∘ₗ hahnExchOpB a N j k) f = _
  rw [hBD, hExch]
  ext x
  simp [hahnTotalDiffOp_apply, add_mul]

/-- Uniqueness of the ground state: `H_T f = 0 ↔ ∃ c : ℝ, f = c • φ₀`
for `a i > 0` and `b > 0`. -/
theorem hahnSymTotalOp_eq_zero_iff {n : ℕ} {a : Fin n → ℝ} {b : ℝ} (N : ℕ)
    (ha : ∀ i, 0 < a i) (hb : 0 < b) (f : EuclideanSpace ℝ (SimplexLattice n N)) :
    hahnSymTotalOp a b N f = 0 ↔ ∃ c : ℝ, f = c • hahnMultivariateGroundState a b N := by
  constructor
  · intro hf
    have hinner : inner ℝ f (hahnSymTotalOp a b N f) = 0 := by rw [hf, inner_zero_right]
    rw [hahnSymTotalOp_def] at hinner
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      inner_add_right, inner_smul_right, inner_sum, LinearMap.adjoint_inner_right] at hinner
    have hbd_zero : ∀ j : Fin n, hahnBDOpA a b N j f = 0 := by
      have hsum_zero :
          ∑ j : Fin n, inner ℝ (hahnBDOpA a b N j f) (hahnBDOpA a b N j f) = 0 := by
        have h1 : 0 ≤ ∑ j : Fin n, inner ℝ (hahnBDOpA a b N j f) (hahnBDOpA a b N j f) :=
          sum_nonneg fun _ _ ↦ real_inner_self_nonneg
        have h2 :
            0 ≤ (1 / 2 : ℝ) *
              ∑ j : Fin n, ∑ k ∈ univ.erase j,
                inner ℝ (hahnExchOpB a N j k f) (hahnExchOpB a N j k f) :=
          mul_nonneg (by norm_num)
            (sum_nonneg fun _ _ ↦ sum_nonneg fun _ _ ↦ real_inner_self_nonneg)
        linarith
      intro j
      have hj : inner ℝ (hahnBDOpA a b N j f) (hahnBDOpA a b N j f) = 0 :=
        (sum_eq_zero_iff_of_nonneg fun _ _ ↦ real_inner_self_nonneg).mp hsum_zero j (mem_univ j)
      exact inner_self_eq_zero.mp hj
    let x₀ : SimplexLattice n N := ⟨0, zero_mem_simplexLattice n N⟩
    let c : ℝ := f x₀ / hahnMultivariateGroundState a b N x₀
    refine ⟨c, ?_⟩
    have hcoord :
        ∀ (m : ℕ) (x : SimplexLattice n N),
          ∑ i : Fin n, x.1 i = m → f x = c * hahnMultivariateGroundState a b N x := by
      intro m
      induction m with
      | zero =>
        intro x hx
        have hxx₀ : x = x₀ := by
          ext i
          exact Nat.eq_zero_of_le_zero
            ((single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_univ i)).trans hx.le)
        subst hxx₀
        have hpos : hahnMultivariateGroundState a b N x₀ ≠ 0 :=
          (hahnMultivariateGroundState_pos ha hb x₀).ne'
        exact (div_mul_cancel₀ _ hpos).symm
      | succ m ih =>
        intro x hx
        have hex : ∃ j : Fin n, 0 < x.1 j := by
          by_contra hall
          push Not at hall
          have h0 : ∑ i : Fin n, x.1 i = 0 :=
            sum_eq_zero fun i _ ↦ Nat.eq_zero_of_le_zero (hall i)
          omega
        rcases hex with ⟨j, hj⟩
        set y : SimplexLattice n N := stepNegLat x hj
        have hym : ∑ i : Fin n, y.1 i = m := by
          have hc := congrArg (fun h : Fin n → ℝ ↦ ∑ r, h r) (stepNegLat_cast x hj)
          simp only [Pi.sub_apply, sum_sub_distrib, sum_pi_single', mem_univ, ↓reduceIte] at hc
          have hcast : ∑ r : Fin n, (x.1 r : ℝ) = ((m + 1 : ℕ) : ℝ) := by exact_mod_cast hx
          push_cast at hcast
          exact_mod_cast (show (∑ r : Fin n, (y.1 r : ℝ)) = (m : ℝ) by linarith)
        have hlt : ∑ i : Fin n, y.1 i < N := by
          have hle : ∑ i : Fin n, x.1 i ≤ N := mem_simplexLattice.mp x.2
          omega
        have hx_eq : stepPosLat y hlt j = x := by
          ext r
          by_cases hr : r = j
          · subst hr; simp [y, stepPosLat, stepNegLat]; omega
          · simp [y, stepPosLat, stepNegLat, hr]
        have hfy : f y = c * hahnMultivariateGroundState a b N y := ih y hym
        have hAf := congrArg (fun v : EuclideanSpace ℝ (SimplexLattice n N) ↦ v y) (hbd_zero j)
        have hA0 := congrArg (fun v : EuclideanSpace ℝ (SimplexLattice n N) ↦ v y)
          (hahnBDOpA_groundState N ha hb j)
        rw [hahnBDOpA_apply] at hAf hA0
        split_ifs at hAf hA0
        simp only [PiLp.zero_apply, hx_eq] at hAf hA0
        have hD_pos : 0 < ((y.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (y.1 i : ℝ)) + 1) + b) := by
          have hN : (∑ i : Fin n, (y.1 i : ℝ)) + 1 ≤ (N : ℝ) := by
            exact_mod_cast (show ∑ i, y.1 i + 1 ≤ N by omega)
          exact mul_pos (by positivity) (by linarith)
        have hdiff :
            Real.sqrt (((y.1 j : ℝ) + 1) * ((N : ℝ) - ((∑ i, (y.1 i : ℝ)) + 1) + b)) *
              (f x - c * hahnMultivariateGroundState a b N x) = 0 := by
          linear_combination -hAf + c * hA0 +
            Real.sqrt (((N : ℝ) - ∑ i, (y.1 i : ℝ)) * ((y.1 j : ℝ) + a j)) * hfy
        have hzero := (mul_eq_zero.mp hdiff).resolve_left (Real.sqrt_ne_zero'.mpr hD_pos)
        linarith
    ext x
    exact hcoord (∑ i, x.1 i) x rfl
  · rintro ⟨c, rfl⟩
    rw [map_smul, hahnSymTotalOp_def]
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, LinearMap.comp_apply,
      hahnBDOpA_groundState N ha hb, hahnExchOpB_groundState N ha hb, map_zero, sum_const_zero,
      smul_zero, add_zero]

end SymmetricOperators

end Papers.arxiv_2305_09170
