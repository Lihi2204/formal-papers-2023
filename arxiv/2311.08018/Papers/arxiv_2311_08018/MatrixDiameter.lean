module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Dolžan, "The unitary Cayley graph of
   a semiring", arXiv:2311.08018v1, https://arxiv.org/abs/2311.08018v1. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2311_08018.Diameter

/-!
# Matrix Diameter Bounds and Sharpness Examples for Unitary Cayley Graphs

This module is Part 2 of the diameter formalization for David Dolžan, *The unitary Cayley graph
of a semiring* (`arXiv:2311.08018v1`), covering Theorem 3.7 (including Note #2) and
Examples 3.6 & 3.8:

1. **Theorem 3.7 (Note #2)**:
   - *Disproof of unrepaired part (1)*: On `S := AdjoinZero (ZMod 2)`, all hypotheses of Theorem
     3.7(1) hold (`CommSemiring`, `Fintype`, `Nontrivial`, `NoZeroDivisors`, `IsZeroSumFree`,
     connected `unitaryCayley S`, `0 < 1 < 3`, `(1 : ℕ) • 1 = (3 : ℕ) • 1`, `ENat.card Sˣ = 1`),
     yet for every `k ≥ 2`, `unitaryCayley (Matrix (Fin k) (Fin k) S)` is disconnected and has
     `ediam = ⊤`, refuting `ediam ≤ 2 * k * (3 - 1) * ENat.card Sˣ`
     (`SimpleGraph.not_connected_and_ediam_eq_top_matrix_adjoinZero_zmod_two`).
   - *Sharp repaired part (1)* (`SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`),
     *unconditional part (2)* (`SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul`), and
     *unconditional lower bound* (`SimpleGraph.mul_ediam_unitaryCayley_le_matrix`).
2. **Examples 3.6 & 3.8**: The `(2 * r + 1)`-element
   commutative entire antiring `DiameterBoundSemiring r` (`1 ≤ r`), proving sharpness
   `ediam (unitaryCayley (DiameterBoundSemiring r)) = 2 * r` and
   `ediam (unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring r))) = 2 * k * r`
   (`2 ≤ k`), including `ediam = 2` and `ediam = 2 * k` when `r = 1`.

## Main declarations

* `SimpleGraph.not_connected_and_ediam_eq_top_matrix_adjoinZero_zmod_two`,
  `SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`,
  `SimpleGraph.diam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`,
  `SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul`,
  `SimpleGraph.diam_unitaryCayley_matrix_le_two_mul`,
  `SimpleGraph.mul_ediam_unitaryCayley_le_matrix`
* `DiameterBoundSemiring`, `DiameterBoundSemiring.mkNorm`, `DiameterBoundSemiring.top`,
  `DiameterBoundSemiring.x`, `DiameterBoundSemiring.x_ne_zero`,
  `DiameterBoundSemiring.natCast_self`, `DiameterBoundSemiring.natCast_self_add`,
  `DiameterBoundSemiring.edist_zero_x`, `DiameterBoundSemiring.ediam_unitaryCayley`,
  `DiameterBoundSemiring.diam_unitaryCayley`, `DiameterBoundSemiring.ediam_unitaryCayley_one`,
  `DiameterBoundSemiring.ediam_unitaryCayley_matrix`,
  `DiameterBoundSemiring.diam_unitaryCayley_matrix`,
  `DiameterBoundSemiring.ediam_unitaryCayley_matrix_one`

## Source correspondence

* `arXiv:2311.08018v1`:
  * Example 3.6 (lines 252–256):
    `DiameterBoundSemiring`, `DiameterBoundSemiring.x`, `DiameterBoundSemiring.x_ne_zero`,
    `DiameterBoundSemiring.natCast_self`, `DiameterBoundSemiring.natCast_self_add`,
    `DiameterBoundSemiring.card`, `DiameterBoundSemiring.isUnit_iff_eq_one`,
    `DiameterBoundSemiring.nsmul_one_eq_succ`, `DiameterBoundSemiring.connected_unitaryCayley`,
    `DiameterBoundSemiring.edist_zero_x`, `DiameterBoundSemiring.ediam_unitaryCayley`,
    `DiameterBoundSemiring.diam_unitaryCayley`, `DiameterBoundSemiring.ediam_unitaryCayley_one`.
  * Theorem 3.7 (lines 264–274):
    `SimpleGraph.not_connected_and_ediam_eq_top_matrix_adjoinZero_zmod_two`,
    `SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`,
    `SimpleGraph.diam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`,
    `SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul`,
    `SimpleGraph.diam_unitaryCayley_matrix_le_two_mul`,
    `SimpleGraph.mul_ediam_unitaryCayley_le_matrix`.
  * Example 3.8 (lines 305–311):
    `DiameterBoundSemiring.ediam_unitaryCayley_matrix`,
    `DiameterBoundSemiring.diam_unitaryCayley_matrix`,
    `DiameterBoundSemiring.ediam_unitaryCayley_matrix_one`.

## Formalization notes

* **Note #2 — Theorem 3.7(1) (lines 264–274)**:
  Theorem 3.7(1) invokes Remark 3.5 to conclude $\mathrm{diam}(\Gamma(M_k(S))) \le 2k(n-1)|S^*|$
  whenever $m \cdot 1 = n \cdot 1$ ($0 < m < n$) and $\Gamma(S)$ is connected. This fails on
  $S = \mathrm{AdjoinZero}(\mathbb{Z}/2\mathbb{Z})$ with $m = 1, n = 3$: $\Gamma(S)$ is connected,
  $1 \cdot 1 = 3 \cdot 1$, $|S^*| = 1$, yet every invertible matrix in $M_k(S)$ is a permutation
  matrix $P_\sigma$ (each row sum is $\mathrm{of}(1)$), so adding matrix units preserves the parity
  of row sums simultaneously across all rows and leaves $\Gamma(M_k(S))$ disconnected with
  $\mathrm{ediam}(\Gamma(M_k(S))) = \infty$ for every $k \ge 2$
  (`SimpleGraph.not_connected_and_ediam_eq_top_matrix_adjoinZero_zmod_two`). Strengthening to
  $(n - 1) \cdot 1 = n \cdot 1$ ($n \ge 2$) gives the sharp repaired bound
  (`SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`), while part (2) and the
  "Moreover" lower bound hold unconditionally as stated.
-/

@[expose] public section

namespace Papers.arxiv_2311_08018

/-! ### 1. Matrix Semiring Diameter Bounds and Note #2 (Theorem 3.7) -/

section MatrixSemiringDiameter

private lemma adjoinZero_zmod_two_matrix_unit_row_sum {k : ℕ}
    (U : Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2))) (hU : IsUnit U) (i : Fin k) :
    ∑ j : Fin k, U i j = 1 := by
  obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
  have hsub : Subsingleton (AdjoinZero (ZMod 2))ˣ :=
    (AdjoinZero.unitsMulEquiv (ZMod 2)).symm.injective.subsingleton
  have hd : ∀ r : Fin k, (d r : AdjoinZero (ZMod 2)) = 1 := fun r ↦ by
    rw [Subsingleton.elim (d r) 1, Units.val_one]
  calc
    ∑ j : Fin k, (Matrix.diagonal (fun r ↦ (d r : AdjoinZero (ZMod 2))) *
        σ.permMatrix (AdjoinZero (ZMod 2))) i j
      = ∑ j : Fin k, if σ i = j then (1 : AdjoinZero (ZMod 2)) else 0 := by
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Matrix.diagonal_mul_permMatrix_apply, hd i]
    _ = 1 := by simp

private def adjoinZeroParity (x : AdjoinZero (ZMod 2)) : ZMod 2 :=
  match x with
  | AdjoinZero.zero => 0
  | AdjoinZero.of z => z

private lemma adjoinZeroParity_zero : adjoinZeroParity 0 = 0 := rfl
private lemma adjoinZeroParity_one : adjoinZeroParity 1 = 1 := rfl
private lemma adjoinZeroParity_add (a b : AdjoinZero (ZMod 2)) :
    adjoinZeroParity (a + b) = adjoinZeroParity a + adjoinZeroParity b := by
  cases a with
  | zero => simp [AdjoinZero.zero_eq_zero, adjoinZeroParity_zero]
  | of a =>
    cases b with
    | zero => simp [AdjoinZero.zero_eq_zero, adjoinZeroParity_zero]
    | of b => rfl

/-- Disproof of the unrepaired `m < n` matrix diameter bound on `S := AdjoinZero (ZMod 2)`:
`S` is a finite nontrivial commutative entire zero-sum-free semiring with connected unitary Cayley
graph, `0 < 1 < 3`, `(1 : ℕ) • 1 = (3 : ℕ) • 1`, and `ENat.card Sˣ = 1`, yet for every `k ≥ 2`,
`unitaryCayley (Matrix (Fin k) (Fin k) S)` is disconnected, has `ediam = ⊤`, and violates
`ediam ≤ (2 * k * (3 - 1) : ℕ∞) * ENat.card Sˣ`. -/
theorem SimpleGraph.not_connected_and_ediam_eq_top_matrix_adjoinZero_zmod_two :
    Nontrivial (AdjoinZero (ZMod 2)) ∧ NoZeroDivisors (AdjoinZero (ZMod 2)) ∧
      IsZeroSumFree (AdjoinZero (ZMod 2)) ∧
      (SimpleGraph.unitaryCayley (AdjoinZero (ZMod 2))).Connected ∧
      (1 : ℕ) • (1 : AdjoinZero (ZMod 2)) = (3 : ℕ) • (1 : AdjoinZero (ZMod 2)) ∧
      ENat.card (AdjoinZero (ZMod 2))ˣ = 1 ∧
      ∀ {k : ℕ}, 2 ≤ k →
        ¬ (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).Connected ∧
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).ediam = ⊤ ∧
        ¬ (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).ediam ≤
          (2 * k * (3 - 1) : ℕ∞) * ENat.card (AdjoinZero (ZMod 2))ˣ := by
  have hcard_u : ENat.card (AdjoinZero (ZMod 2))ˣ = 1 := by
    rw [AdjoinZero.enatCard_units, ENat.card_eq_coe_fintype_card]
    have hc : Fintype.card (ZMod 2)ˣ = 1 := by decide
    rw [hc, Nat.cast_one]
  refine ⟨inferInstance, inferInstance, inferInstance, AdjoinZero.connected_unitaryCayley_zmod 2,
    AdjoinZero.one_nsmul_eq_add_nsmul_zmod 2, hcard_u, ?_⟩
  intro k hk
  let i₀ : Fin k := ⟨0, by omega⟩
  let i₁ : Fin k := ⟨1, by omega⟩
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁]
  let A : Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)) :=
    fun i j ↦ if (i = i₀ ∨ i = i₁) ∧ j = i₀ then 1 else 0
  let B : Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)) :=
    fun i j ↦ if i = i₀ ∧ j = i₀ then 1 else if i = i₁ ∧ j = i₀ then AdjoinZero.of 0 else 0
  have hnot_reach :
      ¬ (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).Reachable
        A B := by
    intro hr
    obtain ⟨L₁, L₂, hsum⟩ := hr.exists_units_list_sum_eq
    have hrow_list :
        ∀ (L : List (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))ˣ) (i : Fin k),
          adjoinZeroParity (∑ j : Fin k, (L.map Units.val).sum i j) = (L.length : ZMod 2) := by
      intro L i
      induction L with
      | nil => simp [adjoinZeroParity_zero]
      | cons U L ih =>
        simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one,
          Matrix.add_apply, Finset.sum_add_distrib, adjoinZeroParity_add,
          adjoinZero_zmod_two_matrix_unit_row_sum U U.isUnit i, adjoinZeroParity_one, ih,
          add_comm (1 : ZMod 2)]
    have hsum_row : ∀ i : Fin k,
        adjoinZeroParity (∑ j : Fin k, A i j) + (L₁.length : ZMod 2) =
          adjoinZeroParity (∑ j : Fin k, B i j) + (L₂.length : ZMod 2) := by
      intro i
      have h_i := congr_arg (fun M : Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)) ↦
        adjoinZeroParity (∑ j : Fin k, M i j)) hsum
      simp only [Matrix.add_apply, Finset.sum_add_distrib, adjoinZeroParity_add] at h_i
      rw [hrow_list L₁ i, hrow_list L₂ i] at h_i
      exact h_i
    have hA0 : ∑ j : Fin k, A i₀ j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [A]
      · intro j _ hj; simp [A, hj]
      · simp
    have hA1 : ∑ j : Fin k, A i₁ j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [A]
      · intro j _ hj; simp [A, hj]
      · simp
    have hB0 : ∑ j : Fin k, B i₀ j = 1 := by
      rw [Finset.sum_eq_single i₀]
      · simp [B]
      · intro j _ hj; simp [B, hj]
      · simp
    have hB1 : ∑ j : Fin k, B i₁ j = AdjoinZero.of 0 := by
      rw [Finset.sum_eq_single i₀]
      · simp [B, h01.symm]
      · intro j _ hj; simp [B, hj]
      · simp
    have eq0 := hsum_row i₀
    have eq1 := hsum_row i₁
    rw [hA0, hB0, adjoinZeroParity_one] at eq0
    rw [hA1, hB1, adjoinZeroParity_one] at eq1
    have h0_parity : adjoinZeroParity (AdjoinZero.of (0 : ZMod 2)) = 0 := rfl
    rw [h0_parity] at eq1
    have h12 : (L₁.length : ZMod 2) = (L₂.length : ZMod 2) := add_left_cancel eq0
    rw [h12] at eq1
    have h10 : (1 : ZMod 2) = 0 := add_right_cancel eq1
    exact (by decide : (1 : ZMod 2) ≠ 0) h10
  have hnot_conn :
      ¬ (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).Connected :=
    fun hc ↦ hnot_reach (hc A B)
  have hed :
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (AdjoinZero (ZMod 2)))).ediam = ⊤ :=
    SimpleGraph.ediam_eq_top_of_not_connected hnot_conn
  refine ⟨hnot_conn, hed, ?_⟩
  rw [hed, hcard_u, mul_one, top_le_iff]
  exact ENat.natCast_ne_top (2 * k * (3 - 1))

private def finShiftPerm {k : ℕ} (hk : 1 ≤ k) (r : Fin k) : Equiv.Perm (Fin k) where
  toFun i := ⟨(i.val + r.val) % k, Nat.mod_lt _ hk⟩
  invFun j := ⟨(j.val + (k - r.val)) % k, Nat.mod_lt _ hk⟩
  left_inv i := by
    apply Fin.ext
    have hi : i.val < k := i.isLt
    have hr : r.val < k := r.isLt
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : i.val + r.val + (k - r.val) = i.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hi]
  right_inv j := by
    apply Fin.ext
    have hj : j.val < k := j.isLt
    have hr : r.val < k := r.isLt
    dsimp only
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have h1 : j.val + (k - r.val) + r.val = j.val + k := by omega
    rw [h1, Nat.add_mod_right, Nat.mod_eq_of_lt hj]

private lemma finShiftPerm_apply {k : ℕ} (hk : 1 ≤ k) (r i : Fin k) :
    ((finShiftPerm hk r i : Fin k) : ℕ) = (i.val + r.val) % k := rfl

private lemma existsUnique_finShiftPerm {k : ℕ} (hk : 1 ≤ k) (i j : Fin k) :
    ∃! r : Fin k, finShiftPerm hk r i = j := by
  refine ⟨⟨(j.val + (k - i.val)) % k, Nat.mod_lt _ hk⟩, ?_, ?_⟩
  · apply Fin.ext
    rw [finShiftPerm_apply hk]
    have hi : i.val < k := i.isLt
    have hj : j.val < k := j.isLt
    rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
    have heq : i.val + (j.val + (k - i.val)) = k + j.val := by omega
    rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hj]
  · intro r hr
    have hval := congrArg Fin.val hr
    rw [finShiftPerm_apply hk] at hval
    apply Fin.ext
    have hi : i.val < k := i.isLt
    have hrk : r.val < k := r.isLt
    have h1 : (i.val + r.val) % k = j.val := hval
    have h2 : (r.val) % k = ((j.val + (k - i.val)) % k) % k := by
      have hadd : (j.val + (k - i.val)) % k = ((i.val + r.val) % k + (k - i.val)) % k := by
        rw [h1]
      rw [hadd, Nat.mod_mod, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]
      have heq : i.val + r.val + (k - i.val) = k + r.val := by omega
      rw [heq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod, Nat.mod_eq_of_lt hrk]
    rw [Nat.mod_eq_of_lt hrk, Nat.mod_mod] at h2
    exact h2

private lemma sum_finShiftPerm_permMatrix {S : Type*} [Semiring S] {k : ℕ} (hk : 1 ≤ k)
    (i j : Fin k) :
    (∑ r : Fin k, (finShiftPerm hk r).permMatrix S) i j = 1 := by
  classical
  obtain ⟨r₀, hr₀, hr₀_uniq⟩ := existsUnique_finShiftPerm hk i j
  rw [Matrix.sum_apply, Finset.sum_eq_single r₀]
  · simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hr₀]
  · intro r _ hrr₀
    have hne : finShiftPerm hk r i ≠ j := fun h ↦ hrr₀ (hr₀_uniq r h)
    simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply, hne]
  · simp

private lemma list_monomial_smul_permMatrix {S : Type*} [Semiring S] {k : ℕ}
    (σ : Equiv.Perm (Fin k)) (L : List Sˣ) :
    ((L.map fun u ↦ Matrix.monomialUnit (fun _ ↦ u) σ).map Units.val).sum =
      (L.map Units.val).sum • σ.permMatrix S := by
  induction L with
  | nil => simp
  | cons u L ih =>
    simp only [List.map_cons, List.sum_cons, Matrix.val_monomialUnit, ih]
    have hdiag :
        Matrix.diagonal (fun _ : Fin k ↦ (u : S)) * σ.permMatrix S =
          (u : S) • σ.permMatrix S := by
      ext i j
      simp [Matrix.diagonal_mul, smul_eq_mul]
    rw [hdiag, add_smul]

/-- Sharp repaired matrix diameter upper bound: when `2 ≤ k`, `(unitaryCayley S).Connected`,
and `(n - 1) • (1 : S) = n • 1` for `2 ≤ n`, the unitary Cayley graph of `Matrix (Fin k) (Fin k) S`
has extended diameter at most `(2 * k * (n - 1) : ℕ∞) * ENat.card Sˣ`. -/
theorem SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq
    {S : Type*} [Semiring S] {k : ℕ} (hk : 2 ≤ k)
    (hconn : (SimpleGraph.unitaryCayley S).Connected) {n : ℕ} (hn : 2 ≤ n)
    (heq : (n - 1) • (1 : S) = n • (1 : S)) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≤
      (2 * k * (n - 1) : ℕ∞) * ENat.card Sˣ := by
  classical
  have hk1 : 1 ≤ k := by omega
  cases finite_or_infinite Sˣ with
  | inr hinf =>
    rw [ENat.card_eq_top_of_infinite]
    have hpos : (2 * k * (n - 1) : ℕ∞) ≠ 0 := by
      have : 0 < 2 * k * (n - 1) := Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      exact_mod_cast this.ne'
    rw [ENat.mul_top hpos]
    exact le_top
  | inl hfin =>
    have := Fintype.ofFinite Sˣ
    rw [ENat.card_eq_coe_fintype_card]
    let γ : S := ∑ u : Sˣ, (n - 1) • (u : S)
    obtain ⟨Lγ, hlenγ, hsumγ⟩ :=
      SimpleGraph.list_of_mult_spec (Finset.univ : Finset Sˣ) (fun _ ↦ n - 1)
    have hlen_eq : Lγ.length = (n - 1) * Fintype.card Sˣ := by
      rw [hlenγ]; simp [mul_comm]
    have hγ_eq : (Lγ.map Units.val).sum = γ := hsumγ
    have h_all : ∀ A B : Matrix (Fin k) (Fin k) S,
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist A B ≤
          (2 * k * (n - 1) : ℕ∞) * (Fintype.card Sˣ : ℕ∞) := by
      intro A B
      have hcomm : ∀ i j : Fin k, A i j + γ = B i j + γ := fun i j ↦
        (SimpleGraph.edist_common_gamma_of_pred_nsmul_one_eq hconn hn heq (A i j) (B i j)).1
      let C : Matrix (Fin k) (Fin k) S := fun i j ↦ A i j + γ
      have hC_B : C = fun i j ↦ B i j + γ := Matrix.ext hcomm
      let Psum : Matrix (Fin k) (Fin k) S :=
        ∑ r : Fin k, γ • (finShiftPerm hk1 r).permMatrix S
      have hA_eq : A + Psum = C := by
        ext i j
        have hsum_r : Psum i j = γ := by
          simp only [Psum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have h1 : ∑ r : Fin k, (finShiftPerm hk1 r).permMatrix S i j = 1 := by
            simpa [Matrix.sum_apply] using sum_finShiftPerm_permMatrix (S := S) hk1 i j
          rw [h1, mul_one]
        simp [C, hsum_r]
      have hB_eq : B + Psum = C := by
        rw [hC_B]
        ext i j
        have hsum_r : Psum i j = γ := by
          simp only [Psum, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
          have h1 : ∑ r : Fin k, (finShiftPerm hk1 r).permMatrix S i j = 1 := by
            simpa [Matrix.sum_apply] using sum_finShiftPerm_permMatrix (S := S) hk1 i j
          rw [h1, mul_one]
        simp [hsum_r]
      let Lmat : List (Matrix (Fin k) (Fin k) S)ˣ :=
        (List.finRange k).flatMap fun r ↦
          Lγ.map fun u ↦ Matrix.monomialUnit (fun _ ↦ u) (finShiftPerm hk1 r)
      have hLmat_len : Lmat.length = k * Lγ.length := by
        simp [Lmat, List.length_flatMap, List.map_const', List.sum_replicate]
      have hLmat_sum : (Lmat.map Units.val).sum = Psum := by
        have hflat : ∀ (rs : List (Fin k)),
            ((rs.flatMap fun r ↦
              Lγ.map fun u ↦ Matrix.monomialUnit (fun _ ↦ u) (finShiftPerm hk1 r)).map
              Units.val).sum =
            (rs.map fun r ↦ γ • (finShiftPerm hk1 r).permMatrix S).sum := by
          intro rs
          induction rs with
          | nil => simp
          | cons r rs ih =>
            simp only [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons,
              List.sum_cons, ih, list_monomial_smul_permMatrix, hγ_eq]
        calc
          (Lmat.map Units.val).sum
            = ((List.finRange k).map fun r ↦ γ • (finShiftPerm hk1 r).permMatrix S).sum :=
              hflat (List.finRange k)
          _ = ∑ r : Fin k, γ • (finShiftPerm hk1 r).permMatrix S := by
              simpa [List.finRange] using
                Fin.sum_univ_def (fun r : Fin k ↦ γ • (finShiftPerm hk1 r).permMatrix S) |>.symm
      have hdist_Z : ∀ Z : Matrix (Fin k) (Fin k) S, Z + Psum = C →
          (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist Z C ≤
            k * ((n - 1) * Fintype.card Sˣ) := by
        intro Z hZ
        rw [← hZ, ← hLmat_sum]
        calc
          (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist Z
              (Z + (Lmat.map Units.val).sum)
            ≤ Lmat.length := SimpleGraph.edist_unitaryCayley_add_list_sum_le Z Lmat
          _ = (k * ((n - 1) * Fintype.card Sˣ) : ℕ) := by rw [hLmat_len, hlen_eq]
      calc
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist A B
          ≤ (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist A C +
              (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist C B :=
            (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist_triangle
        _ = (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist A C +
              (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist B C := by
            rw [SimpleGraph.edist_comm (u := C) (v := B)]
        _ ≤ (k * ((n - 1) * Fintype.card Sˣ) : ℕ) +
              (k * ((n - 1) * Fintype.card Sˣ) : ℕ) :=
            add_le_add (hdist_Z A hA_eq) (hdist_Z B hB_eq)
        _ = (2 * k * (n - 1) : ℕ∞) * (Fintype.card Sˣ : ℕ∞) := by
            push_cast; ring
    exact SimpleGraph.ediam_le_of_edist_le h_all

/-- Finite-unit connectedness and `ℕ`-diameter corollary of
`SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq`. -/
theorem SimpleGraph.diam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq
    {S : Type*} [Semiring S] [Fintype Sˣ] {k : ℕ} (hk : 2 ≤ k)
    (hconn : (SimpleGraph.unitaryCayley S).Connected) {n : ℕ} (hn : 2 ≤ n)
    (heq : (n - 1) • (1 : S) = n • (1 : S)) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).Connected ∧
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).diam ≤
        2 * k * (n - 1) * Fintype.card Sˣ := by
  have hed := SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq hk hconn hn heq
  rw [ENat.card_eq_coe_fintype_card] at hed
  have hcast :
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≤
        ((2 * k * (n - 1) * Fintype.card Sˣ : ℕ) : ℕ∞) := by
    simpa [mul_assoc] using hed
  have hne_top : (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcast
  exact ⟨SimpleGraph.connected_of_ediam_ne_top hne_top, ENat.toNat_le_of_le_natCast hcast⟩

/-- When `2 ≤ k`, `(unitaryCayley S).Connected`, and sums of units in `S` are units, the unitary
Cayley graph of `Matrix (Fin k) (Fin k) S` is connected and has extended diameter at most
`2 * k`. -/
theorem SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul
    {S : Type*} [Semiring S] {k : ℕ} (hk : 2 ≤ k)
    (hconn : (SimpleGraph.unitaryCayley S).Connected)
    (hadd : ∀ u v : S, IsUnit u → IsUnit v → IsUnit (u + v)) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≤ 2 * k := by
  classical
  have hk1 : 1 ≤ k := by omega
  have hlist : ∀ L : List Sˣ, (L.map Units.val).sum = 0 ∨ IsUnit (L.map Units.val).sum := by
    intro L
    induction L with
    | nil => exact Or.inl rfl
    | cons u L ih =>
      simp only [List.map_cons, List.sum_cons]
      rcases ih with h0 | hu
      · rw [h0, add_zero]
        exact Or.inr u.isUnit
      · exact Or.inr (hadd _ _ u.isUnit hu)
  have hpair_units : ∀ a b : S, ∃ u v : Sˣ, a + (u : S) = b + (v : S) := by
    intro a b
    obtain ⟨L₁, L₂, hsum⟩ := (hconn a b).exists_units_list_sum_eq
    have hadd_one : ∀ L : List Sˣ, IsUnit ((L.map Units.val).sum + 1) := fun L ↦ by
      rcases hlist L with h0 | hu
      · rw [h0, zero_add]; exact isUnit_one
      · exact hadd _ _ hu isUnit_one
    let u : Sˣ := (hadd_one L₁).unit
    let v : Sˣ := (hadd_one L₂).unit
    refine ⟨u, v, ?_⟩
    have hu_eq : (u : S) = (L₁.map Units.val).sum + 1 := (hadd_one L₁).unit_spec
    have hv_eq : (v : S) = (L₂.map Units.val).sum + 1 := (hadd_one L₂).unit_spec
    calc
      a + (u : S) = (a + (L₁.map Units.val).sum) + 1 := by rw [hu_eq, add_assoc]
      _ = (b + (L₂.map Units.val).sum) + 1 := by rw [hsum]
      _ = b + (v : S) := by rw [hv_eq, add_assoc]
  refine SimpleGraph.ediam_le_of_edist_le fun A B ↦ ?_
  let uMat : Fin k → Fin k → Sˣ := fun i j ↦ Classical.choose (hpair_units (A i j) (B i j))
  let vMat : Fin k → Fin k → Sˣ :=
    fun i j ↦ Classical.choose (Classical.choose_spec (hpair_units (A i j) (B i j)))
  have huv : ∀ i j : Fin k, A i j + (uMat i j : S) = B i j + (vMat i j : S) := fun i j ↦
    Classical.choose_spec (Classical.choose_spec (hpair_units (A i j) (B i j)))
  let LA : List (Matrix (Fin k) (Fin k) S)ˣ :=
    (List.finRange k).map fun r ↦
      Matrix.monomialUnit (fun i ↦ uMat i (finShiftPerm hk1 r i)) (finShiftPerm hk1 r)
  let LB : List (Matrix (Fin k) (Fin k) S)ˣ :=
    (List.finRange k).map fun r ↦
      Matrix.monomialUnit (fun i ↦ vMat i (finShiftPerm hk1 r i)) (finShiftPerm hk1 r)
  have hsum_entry : ∀ (f : Fin k → Fin k → Sˣ) (i j : Fin k),
      (((List.finRange k).map fun r ↦
        (Matrix.monomialUnit (fun t ↦ f t (finShiftPerm hk1 r t)) (finShiftPerm hk1 r) :
          Matrix (Fin k) (Fin k) S)).sum) i j = (f i j : S) := by
    intro f i j
    have hsum_eq :
        ((List.finRange k).map fun r ↦
          (Matrix.monomialUnit (fun t ↦ f t (finShiftPerm hk1 r t)) (finShiftPerm hk1 r) :
            Matrix (Fin k) (Fin k) S)).sum =
        ∑ r : Fin k,
          (Matrix.monomialUnit (fun t ↦ f t (finShiftPerm hk1 r t)) (finShiftPerm hk1 r) :
            Matrix (Fin k) (Fin k) S) := by
      simpa [List.finRange] using Fin.sum_univ_def (fun r : Fin k ↦
        (Matrix.monomialUnit (fun t ↦ f t (finShiftPerm hk1 r t)) (finShiftPerm hk1 r) :
          Matrix (Fin k) (Fin k) S)) |>.symm
    rw [hsum_eq, Matrix.sum_apply]
    obtain ⟨r₀, hr₀, hr₀_uniq⟩ := existsUnique_finShiftPerm hk1 i j
    rw [Finset.sum_eq_single r₀]
    · simp [Matrix.val_monomialUnit, hr₀]
    · intro r _ hrr₀
      have hne : finShiftPerm hk1 r i ≠ j := fun h ↦ hrr₀ (hr₀_uniq r h)
      simp [Matrix.val_monomialUnit, hne]
    · simp
  have hsum_eq : A + (LA.map Units.val).sum = B + (LB.map Units.val).sum := by
    ext i j
    simp only [Matrix.add_apply, LA, LB, List.map_map, Function.comp_def]
    rw [hsum_entry uMat i j, hsum_entry vMat i j]
    exact huv i j
  have hle := SimpleGraph.edist_unitaryCayley_le_of_add_list_sum_eq hsum_eq
  have hLA_len : LA.length = k := by simp [LA]
  have hLB_len : LB.length = k := by simp [LB]
  rw [hLA_len, hLB_len] at hle
  calc
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist A B
      ≤ (k : ℕ∞) + k := hle
    _ = 2 * k := by ring

/-- `Connected` and `ℕ`-diameter corollary of `SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul`.
-/
theorem SimpleGraph.diam_unitaryCayley_matrix_le_two_mul
    {S : Type*} [Semiring S] {k : ℕ} (hk : 2 ≤ k)
    (hconn : (SimpleGraph.unitaryCayley S).Connected)
    (hadd : ∀ u v : S, IsUnit u → IsUnit v → IsUnit (u + v)) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).Connected ∧
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).diam ≤ 2 * k := by
  have hed := SimpleGraph.ediam_unitaryCayley_matrix_le_two_mul hk hconn hadd
  have hcast :
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≤ ((2 * k : ℕ) : ℕ∞) := by
    simpa using hed
  have hne_top : (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam ≠ ⊤ :=
    ne_top_of_le_ne_top (ENat.natCast_ne_top _) hcast
  exact ⟨SimpleGraph.connected_of_ediam_ne_top hne_top, ENat.toNat_le_of_le_natCast hcast⟩

/-- Over any entire zero-sum-free semiring `S` and `2 ≤ k`,
`(k : ℕ∞) * (unitaryCayley S).ediam ≤ (unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam`. -/
theorem SimpleGraph.mul_ediam_unitaryCayley_le_matrix
    {S : Type*} [Semiring S] [NoZeroDivisors S] [IsZeroSumFree S] {k : ℕ} (hk : 2 ≤ k) :
    (k : ℕ∞) * (SimpleGraph.unitaryCayley S).ediam ≤
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam := by
  classical
  rcases subsingleton_or_nontrivial S with hsub | hnt
  · simp [SimpleGraph.ediam_eq_zero_of_subsingleton]
  have hi₀ : 0 < k := by omega
  let i₀ : Fin k := ⟨0, hi₀⟩
  have hadj_sum_edist :
      ∀ {X Y : Matrix (Fin k) (Fin k) S},
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).Adj X Y →
        ∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (X i₀ j) (Y i₀ j) ≤ 1 := by
    intro X Y hXY
    obtain ⟨hXY_ne, U, hU, hadd_eq⟩ := SimpleGraph.unitaryCayley_adj.mp hXY
    obtain ⟨d, σ, rfl⟩ := (Matrix.isUnit_iff_exists_diagonal_mul_permMatrix U).mp hU
    have hsingle : ∀ (A B : Matrix (Fin k) (Fin k) S),
        A + Matrix.diagonal (fun i ↦ (d i : S)) * σ.permMatrix S = B →
        ∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (A i₀ j) (B i₀ j) ≤ 1 := by
      intro A B hAB
      rw [Finset.sum_eq_single (σ i₀)]
      · have hentry : A i₀ (σ i₀) + (d i₀ : S) = B i₀ (σ i₀) := by
          simpa [Matrix.diagonal_mul_permMatrix_apply] using congr_fun₂ hAB i₀ (σ i₀)
        rw [← hentry]
        exact SimpleGraph.edist_unitaryCayley_add_unit_le (A i₀ (σ i₀)) (d i₀)
      · intro j _ hj
        have hentry : A i₀ j = B i₀ j := by
          simpa [Matrix.diagonal_mul_permMatrix_apply, Ne.symm hj] using congr_fun₂ hAB i₀ j
        rw [hentry, SimpleGraph.edist_self]
      · simp
    rcases hadd_eq with h1 | h2
    · exact hsingle X Y h1
    · have hcomm : ∀ j : Fin k,
          (SimpleGraph.unitaryCayley S).edist (X i₀ j) (Y i₀ j) =
            (SimpleGraph.unitaryCayley S).edist (Y i₀ j) (X i₀ j) :=
        fun j ↦ SimpleGraph.edist_comm
      simp_rw [hcomm]
      exact hsingle Y X h2
  have hwalk_sum_edist :
      ∀ {X Y : Matrix (Fin k) (Fin k) S}
        (w : (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).Walk X Y),
        ∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (X i₀ j) (Y i₀ j) ≤ w.length := by
    intro X Y w
    induction w with
    | nil => simp
    | @cons A B C hAB w ih =>
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      have htri : ∀ j : Fin k,
          (SimpleGraph.unitaryCayley S).edist (A i₀ j) (C i₀ j) ≤
            (SimpleGraph.unitaryCayley S).edist (A i₀ j) (B i₀ j) +
              (SimpleGraph.unitaryCayley S).edist (B i₀ j) (C i₀ j) :=
        fun j ↦ (SimpleGraph.unitaryCayley S).edist_triangle
      calc
        ∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (A i₀ j) (C i₀ j)
          ≤ ∑ j : Fin k,
              ((SimpleGraph.unitaryCayley S).edist (A i₀ j) (B i₀ j) +
                (SimpleGraph.unitaryCayley S).edist (B i₀ j) (C i₀ j)) :=
            Finset.sum_le_sum fun j _ ↦ htri j
        _ = (∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (A i₀ j) (B i₀ j)) +
              (∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (B i₀ j) (C i₀ j)) :=
            Finset.sum_add_distrib
        _ ≤ 1 + (w.length : ℕ∞) := add_le_add (hadj_sum_edist hAB) ih
        _ = (w.length : ℕ∞) + 1 := add_comm _ _
  have hpair_dist : ∀ a b : S,
      (k : ℕ∞) * (SimpleGraph.unitaryCayley S).edist a b ≤
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam := by
    intro a b
    let rowMat : S → Matrix (Fin k) (Fin k) S := fun s i _ ↦ if i = i₀ then s else 0
    have hle_edist :
        (k : ℕ∞) * (SimpleGraph.unitaryCayley S).edist a b ≤
          (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).edist (rowMat a) (rowMat b) := by
      refine le_iInf fun w ↦ ?_
      have hw := hwalk_sum_edist w
      have hconst :
          ∑ j : Fin k, (SimpleGraph.unitaryCayley S).edist (rowMat a i₀ j) (rowMat b i₀ j) =
            (k : ℕ∞) * (SimpleGraph.unitaryCayley S).edist a b := by
        simp [rowMat]
      exact hconst ▸ hw
    exact hle_edist.trans SimpleGraph.edist_le_ediam
  rw [SimpleGraph.ediam_def]
  have hbound : ∀ p : S × S,
      (k : ℕ∞) * (SimpleGraph.unitaryCayley S).edist p.1 p.2 ≤
        (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) S)).ediam :=
    fun p ↦ hpair_dist p.1 p.2
  rw [ENat.mul_iSup (k : ℕ∞) fun p : S × S ↦ (SimpleGraph.unitaryCayley S).edist p.1 p.2]
  exact iSup_le hbound

end MatrixSemiringDiameter

/-! ### 2. Sharpness Witnesses on `DiameterBoundSemiring r` (Examples 3.6 & 3.8) -/

section DiameterBoundsWitness

/-- The `(2 * r + 1)`-element commutative entire antiring
`{0, 1, ..., r, x, 1 + x, ..., (r - 1) + x}` (`1 ≤ r`) with `x + x = x ^ 2 = x` and
`r + a = r`, represented as pairs `(a : Fin (r + 1), hasX : Bool)` where `hasX = false` when
`a.val = r`. -/
@[ext]
structure DiameterBoundSemiring (r : ℕ) : Type where
  /-- Natural part in `{0, 1, ..., r}`. -/
  nat : Fin (r + 1)
  /-- Whether the idempotent generator `x` is present (forced `false` when `nat = r`). -/
  hasX : Bool
  /-- Normalization invariant: at the absorbing top element `nat = r`, `hasX = false`. -/
  hmax : nat.val = r → hasX = false
  deriving DecidableEq

namespace DiameterBoundSemiring

/-- Normalizing constructor for `DiameterBoundSemiring r`, clamping `n` to the absorbing top
element `(r, false)` whenever `r ≤ n` and preserving `(n, b)` when `n < r`. -/
def mkNorm (r : ℕ) (n : ℕ) (b : Bool) : DiameterBoundSemiring r :=
  if h : r ≤ n then ⟨⟨r, Nat.lt_succ_self r⟩, false, fun _ ↦ rfl⟩
  else ⟨⟨n, Nat.lt_succ_of_le (Nat.le_of_not_ge h)⟩, b,
    fun hnr ↦ absurd hnr (Nat.ne_of_lt (Nat.lt_of_not_ge h))⟩

/-- Definitional expansion of `DiameterBoundSemiring.mkNorm`. -/
theorem mkNorm_def (r : ℕ) (n : ℕ) (b : Bool) :
    mkNorm r n b =
      if h : r ≤ n then ⟨⟨r, Nat.lt_succ_self r⟩, false, fun _ ↦ rfl⟩
      else ⟨⟨n, Nat.lt_succ_of_le (Nat.le_of_not_ge h)⟩, b,
        fun hnr ↦ absurd hnr (Nat.ne_of_lt (Nat.lt_of_not_ge h))⟩ := rfl

private lemma mkNorm_eq_top {r n : ℕ} (b : Bool) (h : r ≤ n) :
    mkNorm r n b = ⟨⟨r, Nat.lt_succ_self r⟩, false, fun _ ↦ rfl⟩ := by
  simp [mkNorm, h]

private lemma mkNorm_eq_of_lt {r n : ℕ} (b : Bool) (h : n < r) :
    mkNorm r n b = ⟨⟨n, Nat.lt_succ_of_le h.le⟩, b, fun hnr ↦ absurd hnr h.ne⟩ := by
  have hnot : ¬ r ≤ n := Nat.not_le_of_gt h
  simp [mkNorm, hnot]

@[simp, grind =]
theorem mkNorm_nat (r n : ℕ) (b : Bool) :
    ((mkNorm r n b).nat : ℕ) = min n r := by
  by_cases h : r ≤ n
  · rw [mkNorm_eq_top b h, min_eq_right h]
  · have hn : n < r := Nat.lt_of_not_ge h
    rw [mkNorm_eq_of_lt b hn, min_eq_left hn.le]

@[simp, grind =]
theorem mkNorm_hasX (r n : ℕ) (b : Bool) :
    (mkNorm r n b).hasX = if r ≤ n then false else b := by
  by_cases h : r ≤ n
  · rw [mkNorm_eq_top b h]; simp [h]
  · rw [mkNorm_eq_of_lt b (Nat.lt_of_not_ge h)]; simp [h]

/-- Canonical absorbing top element `r` in `DiameterBoundSemiring r`. -/
def top (r : ℕ) : DiameterBoundSemiring r := ⟨⟨r, Nat.lt_succ_self r⟩, false, fun _ ↦ rfl⟩

/-- The idempotent element `x` (or `0` when `r = 0`) in `DiameterBoundSemiring r`. -/
def x (r : ℕ) : DiameterBoundSemiring r := mkNorm r 0 true

/-- Zero element `(0, false)` of `DiameterBoundSemiring r`. -/
instance instZero (r : ℕ) : Zero (DiameterBoundSemiring r) :=
  ⟨⟨⟨0, Nat.zero_lt_succ r⟩, false, fun _ ↦ rfl⟩⟩

/-- `DiameterBoundSemiring r` is inhabited by `0`. -/
instance instInhabited (r : ℕ) : Inhabited (DiameterBoundSemiring r) := ⟨0⟩

/-- Multiplicative identity `mkNorm r 1 false` in `DiameterBoundSemiring r`. -/
instance instOne (r : ℕ) : One (DiameterBoundSemiring r) := ⟨mkNorm r 1 false⟩

/-- Addition on `DiameterBoundSemiring r`, adding natural parts up to `r` and combining `hasX` via
Boolean disjunction below `r`. -/
instance instAdd (r : ℕ) : Add (DiameterBoundSemiring r) :=
  ⟨fun a b ↦ mkNorm r (a.nat.val + b.nat.val) (a.hasX || b.hasX)⟩

/-- Multiplication on `DiameterBoundSemiring r` with two-sided absorbing `0` and normalized product
on nonzero elements. -/
instance instMul (r : ℕ) : Mul (DiameterBoundSemiring r) :=
  ⟨fun a b ↦
    if (a.nat.val = 0 ∧ a.hasX = false) ∨ (b.nat.val = 0 ∧ b.hasX = false) then 0
    else mkNorm r (a.nat.val * b.nat.val) (a.hasX || b.hasX)⟩

/-- Definitional expansion of `0 : DiameterBoundSemiring r`. -/
theorem zero_def (r : ℕ) :
    (0 : DiameterBoundSemiring r) = ⟨⟨0, Nat.zero_lt_succ r⟩, false, fun _ ↦ rfl⟩ := rfl

/-- Definitional expansion of `1 : DiameterBoundSemiring r`. -/
theorem one_def (r : ℕ) : (1 : DiameterBoundSemiring r) = mkNorm r 1 false := rfl

/-- Definitional expansion of `DiameterBoundSemiring.x r`. -/
theorem x_def (r : ℕ) : x r = mkNorm r 0 true := rfl

/-- Definitional expansion of `DiameterBoundSemiring.top r`. -/
theorem top_def (r : ℕ) : top r = ⟨⟨r, Nat.lt_succ_self r⟩, false, fun _ ↦ rfl⟩ := rfl

/-- Definitional expansion of addition on `DiameterBoundSemiring r`. -/
theorem add_def {r : ℕ} (a b : DiameterBoundSemiring r) :
    a + b = mkNorm r (a.nat.val + b.nat.val) (a.hasX || b.hasX) := rfl

/-- Definitional expansion of multiplication on `DiameterBoundSemiring r`. -/
theorem mul_def {r : ℕ} (a b : DiameterBoundSemiring r) :
    a * b =
      if (a.nat.val = 0 ∧ a.hasX = false) ∨ (b.nat.val = 0 ∧ b.hasX = false) then 0
      else mkNorm r (a.nat.val * b.nat.val) (a.hasX || b.hasX) := rfl

private lemma eq_zero_iff {r : ℕ} (a : DiameterBoundSemiring r) :
    a = 0 ↔ a.nat.val = 0 ∧ a.hasX = false := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hn, hb⟩; exact DiameterBoundSemiring.ext (Fin.ext hn) hb

@[simp, grind =]
theorem zero_nat (r : ℕ) : ((0 : DiameterBoundSemiring r).nat : ℕ) = 0 := rfl

@[simp, grind =]
theorem zero_hasX (r : ℕ) : (0 : DiameterBoundSemiring r).hasX = false := rfl

@[simp, grind =]
theorem one_nat (r : ℕ) : ((1 : DiameterBoundSemiring r).nat : ℕ) = min 1 r := by
  rw [one_def, mkNorm_nat]

@[simp, grind =]
theorem one_hasX (r : ℕ) : (1 : DiameterBoundSemiring r).hasX = false := by
  rw [one_def, mkNorm_hasX, ite_self]

@[simp, grind =]
theorem top_nat (r : ℕ) : ((top r).nat : ℕ) = r := rfl

@[simp, grind =]
theorem top_hasX (r : ℕ) : (top r).hasX = false := rfl

@[simp, grind =]
theorem x_nat (r : ℕ) : ((x r).nat : ℕ) = 0 := by
  rw [x_def, mkNorm_nat, Nat.zero_min]

@[simp, grind =]
theorem x_hasX (r : ℕ) : (x r).hasX = decide (1 ≤ r) := by
  rw [x_def, mkNorm_hasX]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · simp [Nat.succ_le_of_lt hr, Nat.not_le_of_gt hr]

@[simp, grind =]
theorem add_nat {r : ℕ} (a b : DiameterBoundSemiring r) :
    ((a + b).nat : ℕ) = min ((a.nat : ℕ) + b.nat) r := by
  rw [add_def, mkNorm_nat]

@[simp, grind =]
theorem add_hasX {r : ℕ} (a b : DiameterBoundSemiring r) :
    (a + b).hasX = if r ≤ (a.nat : ℕ) + b.nat then false else (a.hasX || b.hasX) := by
  rw [add_def, mkNorm_hasX]

@[simp, grind =]
theorem mul_nat {r : ℕ} (a b : DiameterBoundSemiring r) :
    ((a * b).nat : ℕ) = min ((a.nat : ℕ) * b.nat) r := by
  rw [mul_def]
  split_ifs with h
  · rcases h with ⟨ha0, -⟩ | ⟨hb0, -⟩
    · simp [ha0]
    · simp [hb0]
  · rw [mkNorm_nat]

@[simp, grind =]
theorem mul_hasX {r : ℕ} (a b : DiameterBoundSemiring r) :
    (a * b).hasX =
      if a = 0 ∨ b = 0 ∨ r ≤ (a.nat : ℕ) * b.nat then false else (a.hasX || b.hasX) := by
  rw [mul_def]
  by_cases ha : a = 0
  · subst ha; simp
  · by_cases hb : b = 0
    · subst hb; simp
    · have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha
      have hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false) := mt (eq_zero_iff b).mpr hb
      rw [ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨ha', hb'⟩), mkNorm_hasX]
      simp [ha, hb]

private lemma mkNorm_eq_mkNorm_iff {r n₁ n₂ : ℕ} {b₁ b₂ : Bool} :
    mkNorm r n₁ b₁ = mkNorm r n₂ b₂ ↔
      (r ≤ n₁ ∧ r ≤ n₂) ∨ (n₁ < r ∧ n₂ < r ∧ n₁ = n₂ ∧ b₁ = b₂) := by
  by_cases h₁ : r ≤ n₁ <;> by_cases h₂ : r ≤ n₂
  · simp [mkNorm, h₁, h₂]
  · have hn₂ : n₂ < r := Nat.lt_of_not_ge h₂
    simp only [mkNorm_eq_top b₁ h₁, mkNorm_eq_of_lt b₂ hn₂, DiameterBoundSemiring.ext_iff,
      Fin.ext_iff]
    omega
  · have hn₁ : n₁ < r := Nat.lt_of_not_ge h₁
    simp only [mkNorm_eq_of_lt b₁ hn₁, mkNorm_eq_top b₂ h₂, DiameterBoundSemiring.ext_iff,
      Fin.ext_iff]
    omega
  · have hn₁ : n₁ < r := Nat.lt_of_not_ge h₁
    have hn₂ : n₂ < r := Nat.lt_of_not_ge h₂
    simp [mkNorm_eq_of_lt _ hn₁, mkNorm_eq_of_lt _ hn₂, hn₁, hn₂, Fin.ext_iff]

private lemma mkNorm_self {r : ℕ} (a : DiameterBoundSemiring r) :
    mkNorm r a.nat.val a.hasX = a := by
  have hle : a.nat.val ≤ r := Nat.le_of_lt_succ a.nat.isLt
  rcases eq_or_lt_of_le hle with h | h
  · rw [mkNorm_eq_top _ h.ge]
    exact DiameterBoundSemiring.ext (Fin.ext h.symm) (a.hmax h).symm
  · rw [mkNorm_eq_of_lt _ h]

private lemma mkNorm_add_left {r n₁ n₂ : ℕ} (b₁ b₂ : Bool) :
    mkNorm r ((mkNorm r n₁ b₁).nat.val + n₂) ((mkNorm r n₁ b₁).hasX || b₂) =
      mkNorm r (n₁ + n₂) (b₁ || b₂) := by
  rw [mkNorm_nat, mkNorm_hasX]
  apply mkNorm_eq_mkNorm_iff.mpr
  by_cases h₁ : r ≤ n₁
  · left; refine ⟨?_, ?_⟩ <;> omega
  · have hn₁ : n₁ < r := Nat.lt_of_not_ge h₁
    simp only [min_eq_left hn₁.le, h₁, ↓reduceIte]
    by_cases h12 : r ≤ n₁ + n₂
    · left; exact ⟨h12, h12⟩
    · right; have hlt : n₁ + n₂ < r := Nat.lt_of_not_ge h12
      simp [hlt]

private lemma mkNorm_mul_left {r n₁ n₂ : ℕ} (b₁ b₂ : Bool) (hn₂ : 0 < n₂) :
    mkNorm r ((mkNorm r n₁ b₁).nat.val * n₂) ((mkNorm r n₁ b₁).hasX || b₂) =
      mkNorm r (n₁ * n₂) (b₁ || b₂) := by
  rw [mkNorm_nat, mkNorm_hasX]
  apply mkNorm_eq_mkNorm_iff.mpr
  by_cases h₁ : r ≤ n₁
  · left
    have hmul : r ≤ r * n₂ := Nat.le_mul_of_pos_right r hn₂
    have hmul' : r ≤ n₁ * n₂ := hmul.trans (Nat.mul_le_mul_right n₂ h₁)
    simp only [min_eq_right h₁, hmul, hmul', and_self]
  · have hn₁ : n₁ < r := Nat.lt_of_not_ge h₁
    simp only [min_eq_left hn₁.le, h₁, ↓reduceIte]
    by_cases h12 : r ≤ n₁ * n₂
    · left; exact ⟨h12, h12⟩
    · right; have hlt : n₁ * n₂ < r := Nat.lt_of_not_ge h12
      simp [hlt]

private lemma ne_zero_hasX_of_nat_zero {r : ℕ} {a : DiameterBoundSemiring r}
    (ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false)) (ha0 : a.nat.val = 0) : a.hasX = true := by
  rcases h : a.hasX with _ | _
  · exact absurd ⟨ha0, h⟩ ha'
  · rfl

private lemma mul_ne_zero_of_ne_zero {r : ℕ} {a b : DiameterBoundSemiring r}
    (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by
  have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha
  have hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false) := mt (eq_zero_iff b).mpr hb
  rw [mul_def, ite_eq_right_iff.mpr (fun h ↦ absurd h (not_or.mpr ⟨ha', hb'⟩))]
  intro h0
  rw [eq_zero_iff, mkNorm_nat, mkNorm_hasX] at h0
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have ha0 : a.nat.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)
    exact ha' ⟨ha0, a.hmax ha0⟩
  · split_ifs at h0 with hr_le
    · omega
    · rcases Nat.mul_eq_zero.mp (by omega : a.nat.val * b.nat.val = 0) with ha0 | hb0
      · simp [ne_zero_hasX_of_nat_zero ha' ha0] at h0
      · simp [ne_zero_hasX_of_nat_zero hb' hb0] at h0

private lemma mul_eq_mkNorm {r : ℕ} {a b : DiameterBoundSemiring r}
    (ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false)) (hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false)) :
    a * b = mkNorm r (a.nat.val * b.nat.val) (a.hasX || b.hasX) := by
  rw [mul_def]
  exact ite_eq_right_iff.mpr fun h ↦ absurd h (not_or.mpr ⟨ha', hb'⟩)

private lemma mul_assoc_aux {r : ℕ} (a b c : DiameterBoundSemiring r) :
    (a * b) * c = a * (b * c) := by
  by_cases ha : a = 0
  · subst ha; simp [mul_def, zero_def]
  by_cases hb : b = 0
  · subst hb; simp [mul_def, zero_def]
  by_cases hc : c = 0
  · subst hc; simp [mul_def, zero_def]
  have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha
  have hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false) := mt (eq_zero_iff b).mpr hb
  have hc' : ¬ (c.nat.val = 0 ∧ c.hasX = false) := mt (eq_zero_iff c).mpr hc
  have hab' : ¬ ((a * b).nat.val = 0 ∧ (a * b).hasX = false) :=
    mt (eq_zero_iff (a * b)).mpr (mul_ne_zero_of_ne_zero ha hb)
  have hbc' : ¬ ((b * c).nat.val = 0 ∧ (b * c).hasX = false) :=
    mt (eq_zero_iff (b * c)).mpr (mul_ne_zero_of_ne_zero hb hc)
  rw [mul_eq_mkNorm hab' hc', mul_eq_mkNorm ha' hbc', mul_eq_mkNorm ha' hb', mul_eq_mkNorm hb' hc']
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have ha0 : a.nat.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)
    exact absurd ⟨ha0, a.hmax ha0⟩ ha'
  · rcases Nat.eq_zero_or_pos c.nat.val with hc0 | hcpos
    · have hcx := ne_zero_hasX_of_nat_zero hc' hc0
      simp [hc0, hcx, mkNorm_nat, mkNorm_hasX, mkNorm_eq_of_lt _ hr]
    · rcases Nat.eq_zero_or_pos a.nat.val with ha0 | hapos
      · have hax := ne_zero_hasX_of_nat_zero ha' ha0
        simp [ha0, hax, mkNorm_nat, mkNorm_hasX, mkNorm_eq_of_lt _ hr]
      · rw [mkNorm_mul_left _ _ hcpos]
        have hcomm_r :
            mkNorm r
              (a.nat.val * (mkNorm r (b.nat.val * c.nat.val) (b.hasX || c.hasX)).nat.val)
              (a.hasX || (mkNorm r (b.nat.val * c.nat.val) (b.hasX || c.hasX)).hasX) =
            mkNorm r
              ((mkNorm r (b.nat.val * c.nat.val) (b.hasX || c.hasX)).nat.val * a.nat.val)
              ((mkNorm r (b.nat.val * c.nat.val) (b.hasX || c.hasX)).hasX || a.hasX) := by
          rw [mul_comm a.nat.val, Bool.or_comm a.hasX]
        rw [hcomm_r, mkNorm_mul_left _ _ hapos, mul_assoc,
          mul_comm (b.nat.val * c.nat.val) a.nat.val]
        congr 1
        cases a.hasX <;> cases b.hasX <;> cases c.hasX <;> rfl

private lemma left_distrib_aux {r : ℕ} (a b c : DiameterBoundSemiring r) :
    a * (b + c) = a * b + a * c := by
  have hzero_add : ∀ y : DiameterBoundSemiring r, (0 : DiameterBoundSemiring r) + y = y :=
    fun y ↦ by rw [add_def]; simpa [zero_def] using mkNorm_self y
  have hadd_zero : ∀ y : DiameterBoundSemiring r, y + (0 : DiameterBoundSemiring r) = y :=
    fun y ↦ by rw [add_def]; simpa [zero_def] using mkNorm_self y
  have hmul_zero : ∀ y : DiameterBoundSemiring r, y * (0 : DiameterBoundSemiring r) = 0 :=
    fun y ↦ by simp [mul_def, zero_def]
  have hzero_mul : ∀ y : DiameterBoundSemiring r, (0 : DiameterBoundSemiring r) * y = 0 :=
    fun y ↦ by simp [mul_def, zero_def]
  by_cases ha : a = 0
  · subst ha; rw [hzero_mul, hzero_mul, hzero_mul, hzero_add]
  have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha
  by_cases hb : b = 0
  · subst hb; rw [hzero_add, hmul_zero, hzero_add]
  by_cases hc : c = 0
  · subst hc; rw [hadd_zero, hmul_zero, hadd_zero]
  have hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false) := mt (eq_zero_iff b).mpr hb
  have hc' : ¬ (c.nat.val = 0 ∧ c.hasX = false) := mt (eq_zero_iff c).mpr hc
  have hbc : b + c ≠ 0 := by
    rw [add_def]
    intro h0
    rw [eq_zero_iff, mkNorm_nat, mkNorm_hasX] at h0
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have hb0 : b.nat.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ b.nat.isLt)
      exact hb' ⟨hb0, b.hmax hb0⟩
    · split_ifs at h0 with hle
      · omega
      · have hbn : b.nat.val = 0 := by omega
        simp [ne_zero_hasX_of_nat_zero hb' hbn] at h0
  have hbc' : ¬ ((b + c).nat.val = 0 ∧ (b + c).hasX = false) := mt (eq_zero_iff (b + c)).mpr hbc
  rw [mul_eq_mkNorm ha' hbc', add_def (a * b) (a * c), mul_eq_mkNorm ha' hb',
    mul_eq_mkNorm ha' hc', add_def b c]
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have ha0 : a.nat.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)
    exact absurd ⟨ha0, a.hmax ha0⟩ ha'
  · rw [mkNorm_add_left]
    have hcomm :
        mkNorm r (a.nat.val * b.nat.val +
            (mkNorm r (a.nat.val * c.nat.val) (a.hasX || c.hasX)).nat.val)
          ((a.hasX || b.hasX) ||
            (mkNorm r (a.nat.val * c.nat.val) (a.hasX || c.hasX)).hasX) =
        mkNorm r ((mkNorm r (a.nat.val * c.nat.val) (a.hasX || c.hasX)).nat.val +
            a.nat.val * b.nat.val)
          ((mkNorm r (a.nat.val * c.nat.val) (a.hasX || c.hasX)).hasX ||
            (a.hasX || b.hasX)) := by
      rw [add_comm (a.nat.val * b.nat.val), Bool.or_comm (a.hasX || b.hasX)]
    rw [hcomm, mkNorm_add_left, add_comm (a.nat.val * c.nat.val) (a.nat.val * b.nat.val),
      Bool.or_comm (a.hasX || c.hasX) (a.hasX || b.hasX)]
    rcases Nat.eq_zero_or_pos a.nat.val with ha0 | hapos
    · have hax := ne_zero_hasX_of_nat_zero ha' ha0
      simp [ha0, hax, mkNorm_nat, mkNorm_hasX, mkNorm_eq_of_lt _ hr]
    · have hcomm_l :
          mkNorm r
            (a.nat.val * (mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).nat.val)
            (a.hasX || (mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).hasX) =
          mkNorm r
            ((mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).nat.val * a.nat.val)
            ((mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).hasX || a.hasX) := by
        rw [mul_comm a.nat.val, Bool.or_comm a.hasX]
      rw [hcomm_l, mkNorm_mul_left _ _ hapos, mul_comm (b.nat.val + c.nat.val) a.nat.val, mul_add]
      congr 1
      cases a.hasX <;> cases b.hasX <;> cases c.hasX <;> rfl

private lemma one_mul_aux {r : ℕ} (a : DiameterBoundSemiring r) :
    (1 : DiameterBoundSemiring r) * a = a := by
  by_cases ha : a = 0
  · subst ha; simp [mul_def, zero_def]
  · have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · have ha0 : a.nat.val = 0 := Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)
      exact absurd ⟨ha0, a.hmax ha0⟩ ha'
    · have h1_nat : (1 : DiameterBoundSemiring r).nat.val = 1 := by
        rw [one_nat]
        exact min_eq_left hr
      have h1_ne : ¬ ((1 : DiameterBoundSemiring r).nat.val = 0 ∧
            (1 : DiameterBoundSemiring r).hasX = false) := by
        rw [h1_nat]; intro h; omega
      rw [mul_eq_mkNorm h1_ne ha']
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hr) with hr1 | hr2
      · have hr_eq : r = 1 := hr1.symm
        have h1_top : (1 : DiameterBoundSemiring r) = top r := by
          rw [one_def, top_def, mkNorm_eq_top _ (by omega)]
        rw [h1_top, top_def]
        dsimp only
        have ha1 : a.nat.val ≤ 1 := by
          have := Nat.le_of_lt_succ a.nat.isLt
          omega
        rcases Nat.eq_zero_or_pos a.nat.val with ha0 | hapos
        · have hax := ne_zero_hasX_of_nat_zero ha' ha0
          rw [ha0, mul_zero, Bool.false_or, mkNorm_eq_of_lt _ hr]
          exact DiameterBoundSemiring.ext (Fin.ext ha0.symm) rfl
        · have ha_r : a.nat.val = r := by omega
          have hax : a.hasX = false := a.hmax ha_r
          rw [ha_r, show r * r = 1 by rw [hr_eq], mkNorm_eq_top _ (by omega)]
          exact DiameterBoundSemiring.ext (Fin.ext ha_r.symm) hax.symm
      · have h1_eq : (1 : DiameterBoundSemiring r) =
            ⟨⟨1, Nat.lt_succ_of_le hr2.le⟩, false, fun h ↦ absurd h hr2.ne⟩ := by
          rw [one_def, mkNorm_eq_of_lt _ hr2]
        rw [h1_eq]
        dsimp only
        rw [one_mul, Bool.false_or]
        exact mkNorm_self a

private lemma mul_comm_aux {r : ℕ} (x y : DiameterBoundSemiring r) : x * y = y * x := by
  by_cases hx : x = 0
  · subst hx; simp [mul_def, zero_def]
  by_cases hy : y = 0
  · subst hy; simp [mul_def, zero_def]
  have hx' : ¬ (x.nat.val = 0 ∧ x.hasX = false) := mt (eq_zero_iff x).mpr hx
  have hy' : ¬ (y.nat.val = 0 ∧ y.hasX = false) := mt (eq_zero_iff y).mpr hy
  rw [mul_eq_mkNorm hx' hy', mul_eq_mkNorm hy' hx', mul_comm, Bool.or_comm]

/-- `DiameterBoundSemiring r` forms a commutative semiring. -/
instance instCommSemiring (r : ℕ) : CommSemiring (DiameterBoundSemiring r) where
  add := (· + ·)
  add_assoc a b c := by
    rw [add_def (a + b) c, add_def a b, mkNorm_add_left]
    rw [add_def a (b + c), add_def b c]
    have hcomm :
        mkNorm r (a.nat.val + (mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).nat.val)
          (a.hasX || (mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).hasX) =
        mkNorm r ((mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).nat.val + a.nat.val)
          ((mkNorm r (b.nat.val + c.nat.val) (b.hasX || c.hasX)).hasX || a.hasX) := by
      rw [add_comm a.nat.val, Bool.or_comm a.hasX]
    rw [hcomm, mkNorm_add_left, add_assoc, add_comm (b.nat.val + c.nat.val) a.nat.val]
    congr 1
    cases a.hasX <;> cases b.hasX <;> cases c.hasX <;> rfl
  zero := 0
  zero_add a := by rw [add_def]; simpa [zero_def] using mkNorm_self a
  add_zero a := by rw [add_def]; simpa [zero_def] using mkNorm_self a
  nsmul := nsmulRec
  add_comm a b := by rw [add_def, add_def, add_comm a.nat.val b.nat.val, Bool.or_comm]
  mul := (· * ·)
  left_distrib a b c := by exact left_distrib_aux a b c
  right_distrib a b c := by
    rw [mul_comm_aux, left_distrib_aux, mul_comm_aux a c, mul_comm_aux b c]
  zero_mul a := by simp [mul_def, zero_def]
  mul_zero a := by simp [mul_def, zero_def]
  mul_assoc a b c := by exact mul_assoc_aux a b c
  one := 1
  one_mul a := by exact one_mul_aux a
  mul_one a := by exact (mul_comm_aux a 1).trans (one_mul_aux a)
  npow := npowRec
  mul_comm a b := by exact mul_comm_aux a b

/-- `DiameterBoundSemiring r` has no zero divisors. -/
instance instNoZeroDivisors (r : ℕ) : NoZeroDivisors (DiameterBoundSemiring r) where
  eq_zero_or_eq_zero_of_mul_eq_zero {a b} hab := by
    by_contra! hne
    exact mul_ne_zero_of_ne_zero hne.1 hne.2 hab

/-- `DiameterBoundSemiring r` is zero-sum-free. -/
instance instIsZeroSumFree (r : ℕ) : IsZeroSumFree (DiameterBoundSemiring r) where
  eq_zero_of_add_eq_zero_left {a b} hab := by
    rw [add_def, eq_zero_iff, mkNorm_nat, mkNorm_hasX] at hab
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact DiameterBoundSemiring.ext
        (Fin.ext (Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)))
        (a.hmax (Nat.le_zero.mp (Nat.le_of_lt_succ a.nat.isLt)))
    · split_ifs at hab with hle
      · omega
      · simp only [Bool.or_eq_false_iff] at hab
        have ha0 : a.nat.val = 0 := by omega
        exact DiameterBoundSemiring.ext (Fin.ext ha0) hab.2.1
  eq_zero_of_add_eq_zero_right {a b} hab := by
    rw [add_def, eq_zero_iff, mkNorm_nat, mkNorm_hasX] at hab
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · exact DiameterBoundSemiring.ext
        (Fin.ext (Nat.le_zero.mp (Nat.le_of_lt_succ b.nat.isLt)))
        (b.hmax (Nat.le_zero.mp (Nat.le_of_lt_succ b.nat.isLt)))
    · split_ifs at hab with hle
      · omega
      · simp only [Bool.or_eq_false_iff] at hab
        have hb0 : b.nat.val = 0 := by omega
        exact DiameterBoundSemiring.ext (Fin.ext hb0) hab.2.2

private def optionSumEquiv (r : ℕ) : DiameterBoundSemiring r ≃ Option (Fin r ⊕ Fin r) where
  toFun a :=
    if h : a.nat.val = r then none
    else
      let i : Fin r := ⟨a.nat.val, lt_of_le_of_ne (Nat.le_of_lt_succ a.nat.isLt) h⟩
      if a.hasX then some (Sum.inr i) else some (Sum.inl i)
  invFun
    | none => top r
    | some (Sum.inl i) => ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, false,
        fun h ↦ absurd h (Nat.ne_of_lt i.isLt)⟩
    | some (Sum.inr i) => ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, true,
        fun h ↦ absurd h (Nat.ne_of_lt i.isLt)⟩
  left_inv a := by
    dsimp only
    split_ifs with h1 h2
    · rw [top_def]
      exact DiameterBoundSemiring.ext (Fin.ext h1.symm) (a.hmax h1).symm
    · exact DiameterBoundSemiring.ext rfl h2.symm
    · exact DiameterBoundSemiring.ext rfl (Bool.eq_false_iff.mpr h2).symm
  right_inv p := by
    rcases p with _ | (i | i)
    · simp [top_def]
    · have hi : i.val ≠ r := Nat.ne_of_lt i.isLt
      simp [hi]
    · have hi : i.val ≠ r := Nat.ne_of_lt i.isLt
      simp [hi]

/-- Finite enumeration of `DiameterBoundSemiring r` via `Option (Fin r ⊕ Fin r)`. -/
@[no_expose] instance instFintype (r : ℕ) : Fintype (DiameterBoundSemiring r) :=
  Fintype.ofEquiv (Option (Fin r ⊕ Fin r)) (optionSumEquiv r).symm

/-- `DiameterBoundSemiring r` has cardinality `2 * r + 1`. -/
@[simp]
theorem card (r : ℕ) : Fintype.card (DiameterBoundSemiring r) = 2 * r + 1 := by
  rw [Fintype.card_congr (optionSumEquiv r), Fintype.card_option, Fintype.card_sum,
    Fintype.card_fin]
  omega

/-- When `1 ≤ r`, `DiameterBoundSemiring r` is nontrivial. -/
theorem nontrivial_of_one_le {r : ℕ} (hr : 1 ≤ r) : Nontrivial (DiameterBoundSemiring r) :=
  ⟨⟨0, 1, fun h ↦ by
    have hv := congrArg (fun a : DiameterBoundSemiring r ↦ a.nat.val) h
    simp only [zero_nat, one_nat] at hv
    omega⟩⟩

/-- When `1 ≤ r`, the idempotent generator `x r` in `DiameterBoundSemiring r` is nonzero. -/
theorem x_ne_zero {r : ℕ} (hr : 1 ≤ r) : x r ≠ 0 := by
  intro h
  have hx := congrArg DiameterBoundSemiring.hasX h
  simp [hr] at hx

@[simp]
theorem x_add_x (r : ℕ) : x r + x r = x r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : x 0 = 0 := by rw [x_def, zero_def, mkNorm_eq_top _ le_rfl]
    rw [h0, add_zero]
  · rw [x_def, add_def, mkNorm_add_left, zero_add]
    simp [mkNorm_eq_of_lt _ hr]

@[simp]
theorem x_mul_x (r : ℕ) : x r * x r = x r := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · have h0 : x 0 = 0 := by rw [x_def, zero_def, mkNorm_eq_top _ le_rfl]
    rw [h0, mul_zero]
  · have hx' : ¬ ((x r).nat.val = 0 ∧ (x r).hasX = false) := by
      rw [x_def, mkNorm_eq_of_lt _ hr]; simp
    rw [mul_eq_mkNorm hx' hx', x_def, mkNorm_eq_of_lt _ hr]
    simp [mkNorm_eq_of_lt _ hr]

@[simp]
theorem top_add (r : ℕ) (a : DiameterBoundSemiring r) : top r + a = top r := by
  rw [top_def, add_def, mkNorm_eq_top _ (Nat.le_add_right r a.nat.val)]

private lemma natCast_eq_mkNorm (r n : ℕ) : (n : DiameterBoundSemiring r) = mkNorm r n false := by
  induction n with
  | zero =>
    rw [Nat.cast_zero]
    rcases Nat.eq_zero_or_pos r with rfl | hr
    · rw [zero_def, mkNorm_eq_top _ le_rfl]
    · rw [zero_def, mkNorm_eq_of_lt _ hr]
  | succ n ih =>
    rw [Nat.cast_succ, ih, one_def, add_def, mkNorm_add_left]
    have hcomm :
        mkNorm r (n + (mkNorm r 1 false).nat.val) (false || (mkNorm r 1 false).hasX) =
        mkNorm r ((mkNorm r 1 false).nat.val + n) ((mkNorm r 1 false).hasX || false) := by
      rw [add_comm, Bool.or_comm]
    rw [hcomm, mkNorm_add_left, add_comm, Bool.false_or]

/-- Casting `r : ℕ` into `DiameterBoundSemiring r` yields the absorbing top element `top r`. -/
@[simp, grind =]
theorem natCast_self (r : ℕ) : (r : DiameterBoundSemiring r) = top r := by
  rw [natCast_eq_mkNorm, top_def, mkNorm_eq_top _ le_rfl]

/-- Adding `1 : DiameterBoundSemiring r` to itself `r` times yields `top r`. -/
theorem nsmul_self_one (r : ℕ) : r • (1 : DiameterBoundSemiring r) = top r := by
  simp

/-- In `DiameterBoundSemiring r`, `(r : DiameterBoundSemiring r) + a = r` for every `a`. -/
theorem natCast_self_add (r : ℕ) (a : DiameterBoundSemiring r) :
    (r : DiameterBoundSemiring r) + a = r := by
  simp

/-- When `1 ≤ r`, `r • (1 : DiameterBoundSemiring r) = (r + 1) • 1`. -/
theorem nsmul_one_eq_succ {r : ℕ} (hr : 1 ≤ r) :
    r • (1 : DiameterBoundSemiring r) = (r + 1) • (1 : DiameterBoundSemiring r) := by
  have hns : ∀ k : ℕ, k • (1 : DiameterBoundSemiring r) = mkNorm r k false := by
    intro k
    induction k with
    | zero => rw [zero_nsmul, zero_def, mkNorm_eq_of_lt _ hr]
    | succ k ih =>
      rw [succ_nsmul, ih, one_def, add_def, mkNorm_add_left]
      have hcomm :
          mkNorm r (k + (mkNorm r 1 false).nat.val) (false || (mkNorm r 1 false).hasX) =
          mkNorm r ((mkNorm r 1 false).nat.val + k) ((mkNorm r 1 false).hasX || false) := by
        rw [add_comm, Bool.or_comm]
      rw [hcomm, mkNorm_add_left, add_comm, Bool.false_or]
  rw [hns r, hns (r + 1), mkNorm_eq_top _ le_rfl, mkNorm_eq_top _ (Nat.le_succ r)]

/-- When `1 ≤ r`, the only unit in `DiameterBoundSemiring r` is `1`. -/
@[simp]
theorem isUnit_iff_eq_one {r : ℕ} (hr : 1 ≤ r) {u : DiameterBoundSemiring r} :
    IsUnit u ↔ u = 1 := by
  constructor
  · rintro ⟨⟨a, b, hab, -⟩, rfl⟩
    have ha_ne : a ≠ 0 := fun ha0 ↦ by
      rw [ha0, zero_mul] at hab
      have hv := congrArg (fun z : DiameterBoundSemiring r ↦ z.nat.val) hab
      simp only [zero_nat, one_nat] at hv
      omega
    have hb_ne : b ≠ 0 := fun hb0 ↦ by
      rw [hb0, mul_zero] at hab
      have hv := congrArg (fun z : DiameterBoundSemiring r ↦ z.nat.val) hab
      simp only [zero_nat, one_nat] at hv
      omega
    have ha' : ¬ (a.nat.val = 0 ∧ a.hasX = false) := mt (eq_zero_iff a).mpr ha_ne
    have hb' : ¬ (b.nat.val = 0 ∧ b.hasX = false) := mt (eq_zero_iff b).mpr hb_ne
    rw [mul_eq_mkNorm ha' hb', one_def] at hab
    rcases eq_or_lt_of_le hr with rfl | hr2
    · have ha1 : a.nat.val ≤ 1 := Nat.le_of_lt_succ a.nat.isLt
      have hnat := congrArg (fun z : DiameterBoundSemiring 1 ↦ z.nat.val) hab
      simp only [mkNorm_nat] at hnat
      have ha_eq : a.nat.val = 1 := by
        rcases Nat.eq_zero_or_pos a.nat.val with ha0 | hapos
        · simp [ha0] at hnat
        · omega
      have hax : a.hasX = false := a.hmax ha_eq
      rw [one_def, mkNorm_eq_top _ le_rfl]
      exact DiameterBoundSemiring.ext (Fin.ext ha_eq) hax
    · have hrel := mkNorm_eq_mkNorm_iff.mp hab
      rcases hrel with ⟨_, h2⟩ | ⟨_, _, hnat, hbool⟩
      · omega
      · have ha1 : a.nat.val = 1 := Nat.eq_one_of_mul_eq_one_right hnat
        have hax : a.hasX = false := (Bool.or_eq_false_iff.mp hbool).1
        rw [one_def, mkNorm_eq_of_lt _ hr2]
        exact DiameterBoundSemiring.ext (Fin.ext ha1) hax
  · rintro rfl
    exact isUnit_one

/-- When `1 ≤ r`, `Fintype.card (DiameterBoundSemiring r)ˣ = 1`. -/
theorem card_units {r : ℕ} (hr : 1 ≤ r) [Fintype (DiameterBoundSemiring r)ˣ] :
    Fintype.card (DiameterBoundSemiring r)ˣ = 1 := by
  have hsub : Subsingleton (DiameterBoundSemiring r)ˣ :=
    ⟨fun u v ↦ Units.ext <|
      ((isUnit_iff_eq_one hr).mp u.isUnit).trans ((isUnit_iff_eq_one hr).mp v.isUnit).symm⟩
  let _ : Unique (DiameterBoundSemiring r)ˣ := ⟨⟨1⟩, fun u ↦ Subsingleton.elim u 1⟩
  exact Fintype.card_unique

private lemma adj_iff {r : ℕ} (hr : 1 ≤ r) {a b : DiameterBoundSemiring r} :
    (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Adj a b ↔
      a ≠ b ∧ (a + 1 = b ∨ b + 1 = a) := by
  rw [SimpleGraph.unitaryCayley_adj]
  refine and_congr_right fun _ ↦ ⟨?_, ?_⟩
  · rintro ⟨u, hu, h⟩
    rwa [(isUnit_iff_eq_one hr).mp hu] at h
  · intro h
    exact ⟨1, isUnit_one, h⟩

/-- When `1 ≤ r`, `SimpleGraph.unitaryCayley (DiameterBoundSemiring r)` is connected. -/
theorem connected_unitaryCayley {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Connected := by
  have hstep_to_top : ∀ (n : ℕ) (b : Bool),
      (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Reachable (mkNorm r n b) (top r) := by
    intro n b
    by_cases hnr : r ≤ n
    · rw [mkNorm_eq_top b hnr]
      exact SimpleGraph.Reachable.refl (top r)
    · have hlt : n < r := Nat.lt_of_not_ge hnr
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hlt.le
      have hwalk : ∀ m : ℕ, (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Reachable
          (mkNorm r n b) (mkNorm r (n + m) b) := by
        intro m
        induction m with
        | zero => exact SimpleGraph.Reachable.refl _
        | succ m ih =>
          refine ih.trans ?_
          by_cases hnm : mkNorm r (n + m) b = mkNorm r (n + (m + 1)) b
          · rw [← hnm]
          · refine SimpleGraph.Adj.reachable ((adj_iff hr).mpr ⟨hnm, Or.inl ?_⟩)
            rw [add_def, one_def, mkNorm_add_left]
            have hcomm :
                mkNorm r (n + m + (mkNorm r 1 false).nat.val)
                  (b || (mkNorm r 1 false).hasX) =
                mkNorm r ((mkNorm r 1 false).nat.val + (n + m))
                  ((mkNorm r 1 false).hasX || b) := by
              rw [add_comm, Bool.or_comm]
            rw [hcomm, mkNorm_add_left, add_comm 1 (n + m), Bool.false_or, add_assoc]
      have hd_eq := hwalk d
      rw [← hd, mkNorm_eq_top b le_rfl] at hd_eq
      exact hd_eq
  have h0 : ∀ a : DiameterBoundSemiring r,
      (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Reachable a (top r) := by
    intro a
    rw [← mkNorm_self a]
    exact hstep_to_top a.nat.val a.hasX
  exact ⟨fun a b ↦ (h0 a).trans (h0 b).symm⟩

private lemma edist_zero_x_ge {r : ℕ} (hr : 1 ≤ r) :
    ((2 * r : ℕ) : ℕ∞) ≤ (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).edist 0 (x r) := by
  let φ : DiameterBoundSemiring r → ℤ := fun a ↦
    if a.nat.val = r then (r : ℤ)
    else if a.hasX then (2 * r - a.nat.val : ℤ) else (a.nat.val : ℤ)
  have hφ_step : ∀ a : DiameterBoundSemiring r, |φ (a + 1) - φ a| ≤ 1 := by
    intro a
    by_cases har : a.nat.val = r
    · have ha_top : a = top r := by
        rw [top_def]; exact DiameterBoundSemiring.ext (Fin.ext har) (a.hmax har)
      rw [ha_top, top_add, sub_self, abs_zero]
      omega
    · have halt : a.nat.val < r := lt_of_le_of_ne (Nat.le_of_lt_succ a.nat.isLt) har
      have ha1 : a + 1 = mkNorm r (a.nat.val + 1) a.hasX := by
        rw [add_def, one_def]
        have hcomm :
            mkNorm r (a.nat.val + (mkNorm r 1 false).nat.val)
              (a.hasX || (mkNorm r 1 false).hasX) =
            mkNorm r ((mkNorm r 1 false).nat.val + a.nat.val)
              ((mkNorm r 1 false).hasX || a.hasX) := by
          rw [add_comm, Bool.or_comm]
        rw [hcomm, mkNorm_add_left, add_comm 1 a.nat.val, Bool.false_or]
      rw [ha1]
      by_cases hsucc : a.nat.val + 1 = r
      · have htop : mkNorm r (a.nat.val + 1) a.hasX = top r := mkNorm_eq_top _ hsucc.ge
        rw [htop]
        have hφtop : φ (top r) = r := by simp [φ]
        rw [hφtop]
        dsimp only [φ]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h har]
        cases ha_x : a.hasX
        · simp only [Bool.false_eq_true, ↓reduceIte]; rw [abs_le]; omega
        · simp only [↓reduceIte]; rw [abs_le]; omega
      · have hlt' : a.nat.val + 1 < r := by omega
        rw [mkNorm_eq_of_lt _ hlt']
        dsimp only [φ]
        have h1' : ¬ a.nat.val + 1 = r := hlt'.ne
        simp only [h1', har, ↓reduceIte]
        cases ha_x : a.hasX
        · simp only [Bool.false_eq_true, ↓reduceIte]; push_cast; rw [abs_le]; omega
        · simp only [↓reduceIte]; push_cast; rw [abs_le]; omega
  have hwalk_le : ∀ {a b : DiameterBoundSemiring r}
      (w : (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).Walk a b),
      |φ b - φ a| ≤ (w.length : ℤ) := by
    intro a b w
    induction w with
    | nil => simp
    | @cons u v z huv w ih =>
      have huv1 : |φ v - φ u| ≤ 1 := by
        rcases (adj_iff hr).mp huv with ⟨_, h1 | h2⟩
        · rw [← h1]; exact hφ_step u
        · rw [← h2, ← abs_neg, neg_sub]; exact hφ_step v
      have htri : |φ z - φ u| ≤ |φ z - φ v| + |φ v - φ u| := by
        calc |φ z - φ u| = |(φ z - φ v) + (φ v - φ u)| := by ring_nf
          _ ≤ |φ z - φ v| + |φ v - φ u| := abs_add_le _ _
      simp only [SimpleGraph.Walk.length_cons, Nat.cast_add, Nat.cast_one]
      omega
  refine le_iInf fun w ↦ ?_
  have hw := hwalk_le w
  have hr0 : (0 : ℕ) ≠ r := by omega
  have hφ0 : φ 0 = 0 := by
    simp [φ, hr0]
  have hφx : φ (x r) = 2 * r := by
    simp [φ, hr, hr0]
  rw [hφx, hφ0, sub_zero, abs_of_nonneg (by positivity)] at hw
  exact_mod_cast (by omega : 2 * r ≤ w.length)

/-- When `1 ≤ r`, `SimpleGraph.unitaryCayley (DiameterBoundSemiring r)` has extended diameter
`2 * r`. -/
theorem ediam_unitaryCayley {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).ediam = 2 * r := by
  have hup : (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).ediam ≤ 2 * r := by
    have hed := SimpleGraph.ediam_unitaryCayley_le_of_nsmul_one_eq (connected_unitaryCayley hr) hr
      (Nat.lt_succ_self r) (nsmul_one_eq_succ hr)
    rw [ENat.card_eq_coe_fintype_card, card_units hr, Nat.cast_one, mul_one] at hed
    simpa [Nat.add_sub_cancel] using hed
  have hlo : ((2 * r : ℕ) : ℕ∞) ≤
      (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).ediam :=
    (edist_zero_x_ge hr).trans SimpleGraph.edist_le_ediam
  exact le_antisymm (by simpa using hup) (by simpa using hlo)

/-- When `1 ≤ r`, the extended distance between `0` and `x r` in
`SimpleGraph.unitaryCayley (DiameterBoundSemiring r)` equals `2 * r`. -/
theorem edist_zero_x {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).edist 0 (x r) = 2 * r :=
  le_antisymm
    (SimpleGraph.edist_le_ediam.trans_eq (ediam_unitaryCayley hr))
    (by simpa using edist_zero_x_ge hr)

/-- When `1 ≤ r`, `SimpleGraph.unitaryCayley (DiameterBoundSemiring r)` has `ℕ`-valued diameter
`2 * r`. -/
theorem diam_unitaryCayley {r : ℕ} (hr : 1 ≤ r) :
    (SimpleGraph.unitaryCayley (DiameterBoundSemiring r)).diam = 2 * r := by
  simp [SimpleGraph.diam, ediam_unitaryCayley hr]

/-- At `r = 1`, `DiameterBoundSemiring 1` is a 3-element commutative entire antiring with
`1 + 1 = 1` (units closed under addition) and `ediam = 2`. -/
theorem ediam_unitaryCayley_one :
    Fintype.card (DiameterBoundSemiring 1) = 3 ∧
      (∀ u v : DiameterBoundSemiring 1, IsUnit u → IsUnit v → IsUnit (u + v)) ∧
      (SimpleGraph.unitaryCayley (DiameterBoundSemiring 1)).ediam = 2 := by
  refine ⟨by simp, ?_, by simpa using ediam_unitaryCayley (r := 1) le_rfl⟩
  rintro u v hu hv
  rw [(isUnit_iff_eq_one le_rfl).mp hu, (isUnit_iff_eq_one le_rfl).mp hv]
  have h11 : (1 : DiameterBoundSemiring 1) + 1 = 1 := by
    rw [one_def, add_def, mkNorm_add_left, mkNorm_eq_top _ (by decide), mkNorm_eq_top _ le_rfl]
  rw [h11]
  exact isUnit_one

/-- For all `1 ≤ r` and `2 ≤ k`,
`(unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring r))).ediam = 2 * k * r`. -/
theorem ediam_unitaryCayley_matrix {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring r))).ediam =
      2 * k * r := by
  refine le_antisymm ?_ ?_
  · have hed := SimpleGraph.ediam_unitaryCayley_matrix_le_of_pred_nsmul_one_eq hk
      (connected_unitaryCayley hr) (n := r + 1) (by omega) (by simp)
    rw [ENat.card_eq_coe_fintype_card, card_units hr, Nat.cast_one, mul_one] at hed
    simpa [Nat.add_sub_cancel, mul_assoc] using hed
  · have hlo := SimpleGraph.mul_ediam_unitaryCayley_le_matrix
      (S := DiameterBoundSemiring r) hk
    rw [ediam_unitaryCayley hr] at hlo
    calc
      ((2 * k * r : ℕ) : ℕ∞) = (k : ℕ∞) * (2 * r) := by push_cast; ring
      _ ≤ (SimpleGraph.unitaryCayley
          (Matrix (Fin k) (Fin k) (DiameterBoundSemiring r))).ediam := hlo

/-- `ℕ`-valued diameter counterpart of `DiameterBoundSemiring.ediam_unitaryCayley_matrix`. -/
theorem diam_unitaryCayley_matrix {r k : ℕ} (hr : 1 ≤ r) (hk : 2 ≤ k) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring r))).diam =
      2 * k * r := by
  simp [SimpleGraph.diam, ediam_unitaryCayley_matrix hr hk]

/-- At `r = 1`, `(unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring 1))).ediam = 2 * k`
and `diam = 2 * k` for every `k ≥ 2`. -/
theorem ediam_unitaryCayley_matrix_one {k : ℕ} (hk : 2 ≤ k) :
    (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring 1))).ediam = 2 * k ∧
      (SimpleGraph.unitaryCayley (Matrix (Fin k) (Fin k) (DiameterBoundSemiring 1))).diam =
        2 * k := by
  refine ⟨?_, ?_⟩
  · simpa using ediam_unitaryCayley_matrix (r := 1) le_rfl hk
  · simpa using diam_unitaryCayley_matrix (r := 1) le_rfl hk

end DiameterBoundSemiring

end DiameterBoundsWitness

end Papers.arxiv_2311_08018
