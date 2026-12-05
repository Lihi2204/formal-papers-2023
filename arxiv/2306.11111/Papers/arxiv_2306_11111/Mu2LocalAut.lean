module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bakhtiyor Yusupov, "Local automorphisms of
   $p$-filiform Leibniz algebras", arXiv:2306.11111, https://arxiv.org/abs/2306.11111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_11111.Mu2Aut
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Local Automorphisms of $\mu_2$

Explicit matrix characterization and dimension of the space of local automorphisms of the
$(m + 2k)$-dimensional right Leibniz algebra $\mu_2$ ($p = 2k$, $k \ge 1$, $m = n - 2k \ge 4$).

## Main declarations

- Matrix form & submodule: `Papers.arxiv_2306_11111.Mu2.IsLocAutBlockForm`,
  `Papers.arxiv_2306_11111.Mu2.IsLocAutMatrixForm`,
  `Papers.arxiv_2306_11111.Mu2.locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu2.id_mem_locAutSubmodule`.
- Minors & bijectivity: `Papers.arxiv_2306_11111.Mu2.locMinor22₁`,
  `Papers.arxiv_2306_11111.Mu2.locMinor22₁_def`, `Papers.arxiv_2306_11111.Mu2.locMinor22₃`,
  `Papers.arxiv_2306_11111.Mu2.locMinor22₃_def`,
  `Papers.arxiv_2306_11111.Mu2.bijective_iff_diag_isUnit`.
- Repaired Theorem 4.2: `Papers.arxiv_2306_11111.Mu2.isLocalAutomorphism_mp`,
  `Papers.arxiv_2306_11111.Mu2.isLocalAutomorphism_iff_of_isAlgClosed`.
- Counterexamples: `Papers.arxiv_2306_11111.Mu2.thm4_2_missing_rel1_counterexample`,
  `Papers.arxiv_2306_11111.Mu2.thm4_2_missing_rel2_counterexample`,
  `Papers.arxiv_2306_11111.Mu2.thm4_2_literal_rows_counterexample`,
  `Papers.arxiv_2306_11111.Mu2.thm4_2_zero_counterexample`,
  `Papers.arxiv_2306_11111.Mu2.thm4_2_real_counterexample`.
- Proper local automorphism, span, & dimension: `Papers.arxiv_2306_11111.Mu2.properLocalAut`,
  `Papers.arxiv_2306_11111.Mu2.properLocalAut_isProperLocalAut`,
  `Papers.arxiv_2306_11111.Mu2.span_isLocalAutomorphism_eq_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu2.finrank_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu2.two_mul_finrank_locAutSubmodule`,
  `Papers.arxiv_2306_11111.Mu2.finrank_locAutSubmodule_ne_source`,
  `Papers.arxiv_2306_11111.Mu2.finrank_span_isLocalAutomorphism`,
  `Papers.arxiv_2306_11111.Mu2.finrank_autParam_lt_finrank_locAutSubmodule`.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`): Theorem 4.2
  (`\label{sec1.4.3}`, lines 590--616), Remark 4.5 (`\label{remsec 1.4.2}`, lines 686--694)
  for $\mu_2$, and Corollary 4.6 witness for $\mu_2$.

## Formalization Notes

- Theorem 4.2 prints upper-triangular $e_{j,i}$ in $\Delta_{1,1}$, places
  column $2$ of $\Delta_{2,1}$ in rows $n - 2k + 1 \dots n - k$ instead of $n - k + 1 \dots n$
  (`main.tex:602`), prints an empty index range $i = n - k + 1 \dots n - k$ in $\Delta_{2,2}^{(2)}$,
  omits invertibility and $r$-th root extraction (requiring `[IsAlgClosed K]`), and omits the two
  linear relations $\delta_{m+1,m+1} = \alpha_{1,1} + \beta_{m+1,1}$ and
  $\alpha_{2,2} = b_{m+k+1,2} + \delta_{m+k+1,m+k+1}$.
- Consequently, Remark 4.5 prints
  $(n^2 + 10k^2 - 4kn + n + 2k + 4)/2$ rather than the true dimension
  $(n^2 + 10k^2 - 4kn + n + 2k)/2 = m(m+1)/2 + 3k^2 + 2k$.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu2

open RightLeibnizAlgebra
open scoped Matrix

private theorem four_le_m {m : ℕ} [Fact (4 ≤ m)] : 4 ≤ m := Fact.out
private theorem one_le_k {k : ℕ} [Fact (1 ≤ k)] : 1 ≤ k := Fact.out
private theorem m_pos {m : ℕ} [Fact (4 ≤ m)] : 0 < m := by have := four_le_m (m := m); omega
private theorem one_lt_m {m : ℕ} [Fact (4 ≤ m)] : 1 < m := by have := four_le_m (m := m); omega
private theorem m_sub_lt {m : ℕ} [Fact (4 ≤ m)] : m - 1 < m := Nat.sub_lt m_pos zero_lt_one
private theorem k_pos {k : ℕ} [Fact (1 ≤ k)] : 0 < k := by have := one_le_k (k := k); omega
private theorem two_k_pos {k : ℕ} [Fact (1 ≤ k)] : 0 < 2 * k := Nat.mul_pos zero_lt_two k_pos
private theorem k_lt_2k {k : ℕ} [Fact (1 ≤ k)] : k < 2 * k := by have := one_le_k (k := k); omega
private theorem lt_2k {k : ℕ} (s : Fin k) : s.1 < 2 * k := by have := s.2; omega
private theorem k_add_lt {k : ℕ} (s : Fin k) : k + s.1 < 2 * k := by have := s.2; omega
private theorem succ_lt_k {k : ℕ} (s : Fin (k - 1)) : s.1 + 1 < k := by have := s.2; omega
private theorem succ_lt_2k {k : ℕ} (s : Fin (k - 1)) : s.1 + 1 < 2 * k := by have := s.2; omega
private theorem k_succ_lt {k : ℕ} (s : Fin (k - 1)) : k + s.1 + 1 < 2 * k := by have := s.2; omega

private def shiftD1 (K : Type u) [CommRing K] (k : ℕ) : Matrix (Fin (k - 1)) (Fin k) K :=
  Matrix.of fun r s ↦ if s.1 = r.1 + 1 then 1 else 0

private theorem shiftD1_isUnit {K : Type u} [Field K] {k : ℕ} :
    IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ shiftD1 K k r ⟨s.1 + 1, succ_lt_k s⟩) := by
  convert isUnit_one (M := Matrix (Fin (k - 1)) (Fin (k - 1)) K) using 1
  ext r s; simp [shiftD1, Matrix.one_apply, Fin.ext_iff, eq_comm]

private theorem sum_shiftD1 {K : Type u} [CommRing K] {k : ℕ} (v : Fin k → K) (r : Fin (k - 1)) :
    (∑ s : Fin k, shiftD1 K k r s * v s) = v ⟨r.1 + 1, succ_lt_k r⟩ := by
  rw [Finset.sum_eq_single ⟨r.1 + 1, succ_lt_k r⟩
    (fun s _ hs ↦ by simp [shiftD1, show s.1 ≠ r.1 + 1 from fun h ↦ hs (Fin.ext h)]) (by simp)]
  simp [shiftD1]

private theorem sum_shiftD1_succ {K : Type u} [CommRing K] {k : ℕ} (α : K) (v : Fin (k - 1) → K)
    (r : Fin (k - 1)) :
    (∑ s : Fin (k - 1), α * shiftD1 K k r ⟨s.1 + 1, succ_lt_k s⟩ * v s) = α * v r := by
  rw [Finset.sum_eq_single r
    (fun s _ hs ↦ by simp [shiftD1, show s.1 ≠ r.1 from fun h ↦ hs (Fin.ext h)]) (by simp)]
  simp [shiftD1]

private theorem exists_pow_eq_ne_zero {K : Type u} [Field K] [IsAlgClosed K] {y : K} (hy : y ≠ 0)
    {n : ℕ} (hn : 0 < n) : ∃ β : K, β ≠ 0 ∧ β ^ n = y := by
  obtain ⟨β, hβp⟩ := IsAlgClosed.exists_pow_nat_eq y hn
  exact ⟨β, fun h ↦ by rw [h, zero_pow hn.ne'] at hβp; exact hy hβp.symm, hβp⟩

private theorem fin_2k_cases {k : ℕ} [Fact (1 ≤ k)] (P : Fin (2 * k) → Prop)
    (h0 : P ⟨0, two_k_pos⟩) (hlt : ∀ r : Fin (k - 1), P ⟨r.1 + 1, succ_lt_2k r⟩)
    (hk0 : P ⟨k, k_lt_2k⟩) (hgt : ∀ r : Fin (k - 1), P ⟨k + r.1 + 1, k_succ_lt r⟩)
    (q : Fin (2 * k)) : P q := by
  have hk := k_pos (k := k); have := q.2
  by_cases hqk : q.1 < k
  · if hq0 : q.1 = 0 then exact (Fin.ext hq0 : q = ⟨0, two_k_pos⟩) ▸ h0 else
      exact (Fin.ext (by dsimp; omega) :
        q = ⟨(⟨q.1 - 1, by omega⟩ : Fin (k - 1)).1 + 1, succ_lt_2k _⟩) ▸ hlt _
  · if hqk0 : q.1 = k then exact (Fin.ext hqk0 : q = ⟨k, k_lt_2k⟩) ▸ hk0 else
      exact (Fin.ext (by dsimp; omega) :
        q = ⟨k + (⟨q.1 - k - 1, by omega⟩ : Fin (k - 1)).1 + 1, k_succ_lt _⟩) ▸ hgt _

private theorem sum_le_eq_single {R : Type u} [CommRing R] {m : ℕ}
    (a v : Fin m → R) (j : Fin m) (hv : ∀ i : Fin m, i.1 < j.1 → v i = 0) :
    (∑ i : Fin m, if i.1 ≤ j.1 then a i * v i else 0) = a j * v j := by
  rw [Finset.sum_eq_single j (fun i _ hi ↦ if hij : i.1 ≤ j.1 then
    by simp [hij, hv i (lt_of_le_of_ne hij fun h ↦ hi (Fin.ext h))] else by simp [hij]) (by simp)]
  simp

section MatrixForm

section FormDefs

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

/-- Block-sparse support conditions (excluding the two linear relations) for a matrix `M` in the
canonical basis `Mu2.basis`. -/
def IsLocAutBlockForm (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) : Prop :=
  (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
  (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
  (∀ r : Fin (2 * k), r.1 < k →
    M (Sum.inr r) (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) = 0) ∧
  (∀ j : Fin m, ∀ s : Fin (2 * k),
    ¬ (j.1 = m - 1 ∧ s.1 < k) → M (Sum.inl j) (Sum.inr s) = 0) ∧
  (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0) ∧
  (∀ s : Fin k, 0 < s.1 →
    M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) (Sum.inr ⟨s.1, by omega⟩) = 0) ∧
  (∀ s : Fin k, 0 < s.1 →
    M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) = 0)

/-- Full corrected matrix form for local automorphisms of `Mu2`, combining `IsLocAutBlockForm`
with the two linear relations among diagonal and off-diagonal entries. -/
def IsLocAutMatrixForm (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) : Prop :=
  IsLocAutBlockForm M ∧
  M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
      (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) =
    M (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)
        (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) +
      M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
        (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) ∧
  M (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩)
      (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) =
    M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
        (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) +
      M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
        (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)

/-- Expanding `IsLocAutBlockForm` into its seven block-sparse conditions. -/
theorem isLocAutBlockForm_iff
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    IsLocAutBlockForm M ↔
      (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
      (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
      (∀ r : Fin (2 * k), r.1 < k →
        M (Sum.inr r) (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) = 0) ∧
      (∀ j : Fin m, ∀ s : Fin (2 * k),
        ¬ (j.1 = m - 1 ∧ s.1 < k) → M (Sum.inl j) (Sum.inr s) = 0) ∧
      (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0) ∧
      (∀ s : Fin k, 0 < s.1 →
        M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) (Sum.inr ⟨s.1, by omega⟩) = 0) ∧
      (∀ s : Fin k, 0 < s.1 →
        M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
          (Sum.inr ⟨k + s.1, by omega⟩) = 0) :=
  Iff.rfl

/-- Expanding `IsLocAutMatrixForm` into `IsLocAutBlockForm` and the two linear relations. -/
theorem isLocAutMatrixForm_iff
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    IsLocAutMatrixForm M ↔
      IsLocAutBlockForm M ∧
      M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
          (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) =
        M (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)
            (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) +
          M (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
            (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) ∧
      M (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩)
          (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) =
        M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
            (Sum.inl ⟨1, by have := four_le_m (m := m); omega⟩) +
          M (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
            (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩) :=
  Iff.rfl

end FormDefs

/-- The `(k - 1) × (k - 1)` minor of rows and columns `1 .. k - 1` inside block `Δ₂,₂⁽¹⁾`. -/
def locMinor22₁ {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) R :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨r.1 + 1, succ_lt_2k r⟩) (Sum.inr ⟨s.1 + 1, succ_lt_2k s⟩)

/-- Definitional formula for `locMinor22₁`. -/
theorem locMinor22₁_def {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locMinor22₁ M = Matrix.of fun r s ↦
      M (Sum.inr ⟨r.1 + 1, by omega⟩) (Sum.inr ⟨s.1 + 1, by omega⟩) := by rfl

/-- Entrywise evaluation of `locMinor22₁`. -/
@[simp] theorem locMinor22₁_apply {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) (r s : Fin (k - 1)) :
    locMinor22₁ M r s =
      M (Sum.inr ⟨r.1 + 1, by omega⟩) (Sum.inr ⟨s.1 + 1, by omega⟩) := by rfl

/-- The `(k - 1) × (k - 1)` minor of rows and columns `k + 1 .. 2k - 1` inside block `Δ₂,₂⁽³⁾`. -/
def locMinor22₃ {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    Matrix (Fin (k - 1)) (Fin (k - 1)) R :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inr ⟨k + s.1 + 1, k_succ_lt s⟩)

/-- Definitional formula for `locMinor22₃`. -/
theorem locMinor22₃_def {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locMinor22₃ M = Matrix.of fun r s ↦
      M (Sum.inr ⟨k + r.1 + 1, by omega⟩) (Sum.inr ⟨k + s.1 + 1, by omega⟩) := by rfl

/-- Entrywise evaluation of `locMinor22₃`. -/
@[simp] theorem locMinor22₃_apply {R : Type u} {m k : ℕ}
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) (r s : Fin (k - 1)) :
    locMinor22₃ M r s =
      M (Sum.inr ⟨k + r.1 + 1, by omega⟩) (Sum.inr ⟨k + s.1 + 1, by omega⟩) := by rfl

/-- Submodule of `R`-linear endomorphisms of `Mu2 R m k` whose matrices in `Mu2.basis` satisfy
`IsLocAutMatrixForm`. -/
def locAutSubmodule (R : Type u) [CommRing R] (m k : ℕ) [Fact (4 ≤ m)] [Fact (1 ≤ k)] :
    Submodule R (Mu2 R m k →ₗ[R] Mu2 R m k) where
  carrier := {Δ | IsLocAutMatrixForm (LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
    (basis (R := R) (m := m) (k := k)) Δ)}
  zero_mem' := by
    change IsLocAutMatrixForm _; rw [map_zero]
    refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, by simp, by simp⟩ <;> intros <;> rfl
  add_mem' ha hb := by
    change IsLocAutMatrixForm _ at ha hb ⊢; rw [map_add]
    simp only [isLocAutMatrixForm_iff, isLocAutBlockForm_iff] at ha hb ⊢
    rcases ha with ⟨⟨a1, a2, a3, a4, a5, a6, a7⟩, ar1, ar2⟩
    rcases hb with ⟨⟨b1, b2, b3, b4, b5, b6, b7⟩, br1, br2⟩
    refine ⟨⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ h ↦ ?_, fun _ _ h ↦ ?_,
      fun _ _ h h' ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩, ?_, ?_⟩ <;> simp_all <;> ring
  smul_mem' c _ h := by
    change IsLocAutMatrixForm _ at h ⊢; rw [map_smul]
    simp only [isLocAutMatrixForm_iff, isLocAutBlockForm_iff] at h ⊢
    rcases h with ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, hr1, hr2⟩
    refine ⟨⟨fun _ _ h ↦ ?_, fun _ _ h ↦ ?_, fun _ h ↦ ?_, fun _ _ h ↦ ?_,
      fun _ _ h h' ↦ ?_, fun _ h ↦ ?_, fun _ h ↦ ?_⟩, ?_, ?_⟩ <;> simp_all <;> ring

section SubmoduleProps

variable {R : Type u} {m k : ℕ} [CommRing R] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

/-- Membership characterization for `locAutSubmodule`. -/
@[simp] theorem mem_locAutSubmodule_iff {Δ : Mu2 R m k →ₗ[R] Mu2 R m k} :
    Δ ∈ locAutSubmodule R m k ↔
      IsLocAutMatrixForm (LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
        (basis (R := R) (m := m) (k := k)) Δ) := by rfl

/-- The identity endomorphism belongs to `locAutSubmodule R m k`. -/
theorem id_mem_locAutSubmodule :
    (LinearMap.id : Mu2 R m k →ₗ[R] Mu2 R m k) ∈ locAutSubmodule R m k := by
  rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_id, isLocAutMatrixForm_iff,
    isLocAutBlockForm_iff]
  exact ⟨⟨fun j i h ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff, Nat.ne_of_lt h]),
    fun _ _ _ ↦ Matrix.one_apply_ne (by simp), fun _ _ ↦ Matrix.one_apply_ne (by simp),
    fun _ _ _ ↦ Matrix.one_apply_ne (by simp),
    fun _ _ _ _ ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega),
    fun _ hs ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega),
    fun _ hs ↦ Matrix.one_apply_ne (by simp [Fin.ext_iff]; omega)⟩, by simp, by simp⟩

end SubmoduleProps

end MatrixForm

section Bijectivity

variable {K : Type u} {m k : ℕ} [Field K]

private noncomputable abbrev mat (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K :=
  LinearMap.toMatrix basis basis Δ

private theorem sum_fin_two_mul {M : Type*} [AddCommMonoid M] (g : Fin (2 * k) → M) :
    (∑ s : Fin (2 * k), g s) =
      (∑ s : Fin k, g ⟨s.1, lt_2k s⟩) + ∑ s : Fin k, g ⟨k + s.1, k_add_lt s⟩ := by
  rw [← Equiv.sum_comp (finCongr (two_mul k)).symm g, Fin.sum_univ_add]; rfl

private theorem sum_fin_pos {M : Type*} [AddCommMonoid M] (hk : 1 ≤ k) (g : Fin k → M) :
    (∑ s : Fin k, g s) = g ⟨0, hk⟩ + ∑ s : Fin (k - 1), g ⟨s.1 + 1, succ_lt_k s⟩ := by
  obtain ⟨k', rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  rw [Fin.sum_univ_succ]; rfl

private theorem eval_e_eq_matrix (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (x : Mu2 K m k) (j : Fin m) :
    (Δ x).e j = (∑ i : Fin m, mat Δ (Sum.inl j) (Sum.inl i) * x.e i) +
      ∑ s : Fin (2 * k), mat Δ (Sum.inl j) (Sum.inr s) * x.f s := by
  simpa [mat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
    (congrFun (LinearMap.toMatrix_mulVec_repr basis basis Δ x) (Sum.inl j)).symm

private theorem eval_f_eq_matrix (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (x : Mu2 K m k)
    (r : Fin (2 * k)) :
    (Δ x).f r = (∑ i : Fin m, mat Δ (Sum.inr r) (Sum.inl i) * x.e i) +
      ∑ s : Fin (2 * k), mat Δ (Sum.inr r) (Sum.inr s) * x.f s := by
  simpa [mat, Matrix.mulVec, dotProduct, Fintype.sum_sum_type] using
    (congrFun (LinearMap.toMatrix_mulVec_repr basis basis Δ x) (Sum.inr r)).symm

private theorem sum_fVec_e_zero {ι : Type*} [Fintype ι] (w : ι → K) (g : ι → Fin (2 * k))
    (i : Fin m) : (∑ s : ι, w s • fVec (R := K) (m := m) (k := k) (g s)).e i = 0 := by
  rw [sum_e]; exact Finset.sum_eq_zero fun _ _ ↦ by simp

private theorem sum_fVec_f_ne {ι : Type*} [Fintype ι] (w : ι → K) (g : ι → Fin (2 * k))
    (j : Fin (2 * k)) (hne : ∀ s, (g s).1 ≠ j.1) :
    (∑ s : ι, w s • fVec (R := K) (m := m) (k := k) (g s)).f j = 0 := by
  rw [sum_f]; exact Finset.sum_eq_zero fun s _ ↦ by simp [Fin.ext_iff, hne s]

private theorem mulVec_eq_zero_of_isUnit {n : ℕ} {A : Matrix (Fin n) (Fin n) K} (hA : IsUnit A)
    {v : Fin n → K} (hv : A *ᵥ v = 0) : v = 0 :=
  (Matrix.mulVec_injective_iff_isUnit.mpr hA) (hv.trans (Matrix.mulVec_zero A).symm)

variable [Fact (4 ≤ m)] [Fact (1 ≤ k)]

private theorem locBlock_of_mem {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) :
    (∀ j i : Fin m, j.1 < i.1 → mat Δ (Sum.inl j) (Sum.inl i) = 0) ∧
    (∀ r : Fin (2 * k), ∀ i : Fin m, 2 ≤ i.1 → mat Δ (Sum.inr r) (Sum.inl i) = 0) ∧
    (∀ r : Fin (2 * k), r.1 < k → mat Δ (Sum.inr r) (Sum.inl ⟨1, one_lt_m⟩) = 0) ∧
    (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
      mat Δ (Sum.inl j) (Sum.inr s) = 0) ∧
    (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → mat Δ (Sum.inr r) (Sum.inr s) = 0) ∧
    (∀ s : Fin k, 0 < s.1 → mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨s.1, lt_2k s⟩) = 0) ∧
    (∀ s : Fin k, 0 < s.1 →
      mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k + s.1, k_add_lt s⟩) = 0) :=
  (isLocAutBlockForm_iff _).mp ((isLocAutMatrixForm_iff _).mp (mem_locAutSubmodule_iff.mp hΔ)).1

private theorem eval_e_of_form {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (x : Mu2 K m k) (j : Fin m) :
    (Δ x).e j = (∑ i : Fin m, if i.1 ≤ j.1 then mat Δ (Sum.inl j) (Sum.inl i) * x.e i else 0) +
      if j.1 = m - 1 then
        ∑ s : Fin k, mat Δ (Sum.inl j) (Sum.inr ⟨s.1, lt_2k s⟩) * x.f ⟨s.1, lt_2k s⟩
      else 0 := by
  rcases locBlock_of_mem hΔ with ⟨h1, _, _, h4, _, _, _⟩; rw [eval_e_eq_matrix]; congr 1
  · exact Finset.sum_congr rfl fun i _ ↦ by split_ifs with hij <;> [rfl; simp [h1 j i (by omega)]]
  · rw [sum_fin_two_mul, add_comm,
      Finset.sum_eq_zero (fun s _ ↦ by rw [h4 j _ (by dsimp; omega), zero_mul]), zero_add]
    split_ifs with hjm <;>
      [rfl; exact Finset.sum_eq_zero fun s _ ↦ by rw [h4 j _ (by simp [hjm]), zero_mul]]

private theorem eval_f_lt_of_form {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (x : Mu2 K m k) :
    (Δ x).f ⟨0, two_k_pos⟩ =
      mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inl ⟨0, m_pos⟩) * x.e ⟨0, m_pos⟩ +
      mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) * x.f ⟨0, two_k_pos⟩ ∧
    ∀ r : Fin (k - 1), (Δ x).f ⟨r.1 + 1, succ_lt_2k r⟩ =
      mat Δ (Sum.inr ⟨r.1 + 1, succ_lt_2k r⟩) (Sum.inl ⟨0, m_pos⟩) * x.e ⟨0, m_pos⟩ +
      mat Δ (Sum.inr ⟨r.1 + 1, succ_lt_2k r⟩) (Sum.inr ⟨0, two_k_pos⟩) * x.f ⟨0, two_k_pos⟩ +
      (locMinor22₁ (mat Δ) *ᵥ fun s : Fin (k - 1) ↦ x.f ⟨s.1 + 1, succ_lt_2k s⟩) r := by
  rcases locBlock_of_mem hΔ with ⟨_, h2, h3, _, h5, h6, _⟩
  have hlt : ∀ r : Fin k, (Δ x).f ⟨r.1, lt_2k r⟩ =
      mat Δ (Sum.inr ⟨r.1, lt_2k r⟩) (Sum.inl ⟨0, m_pos⟩) * x.e ⟨0, m_pos⟩ +
      ∑ s : Fin k, mat Δ (Sum.inr ⟨r.1, lt_2k r⟩) (Sum.inr ⟨s.1, lt_2k s⟩) *
        x.f ⟨s.1, lt_2k s⟩ := fun r ↦ by
    rw [eval_f_eq_matrix]; congr 1
    · rw [Finset.sum_eq_single ⟨0, m_pos⟩ (fun i _ hi ↦ by
        if hi1 : i.1 = 1 then
          rw [show i = ⟨1, one_lt_m⟩ from Fin.ext hi1, h3 ⟨r.1, lt_2k r⟩ r.2, zero_mul]
        else rw [h2 _ i (by have : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h); omega), zero_mul])
          (by simp)]
    · rw [sum_fin_two_mul, add_comm, Finset.sum_eq_zero (fun s _ ↦ by
        rw [h5 ⟨r.1, lt_2k r⟩ ⟨k + s.1, k_add_lt s⟩ r.2 (by dsimp; omega), zero_mul]), zero_add]
  refine ⟨?_, fun r ↦ by
    rw [hlt ⟨r.1 + 1, succ_lt_k r⟩, sum_fin_pos k_pos, add_assoc]
    simp [mat, Matrix.mulVec, dotProduct]⟩
  rw [hlt ⟨0, k_pos⟩, sum_fin_pos k_pos, Finset.sum_eq_zero (fun s _ ↦ by
    rw [h6 ⟨s.1 + 1, succ_lt_k s⟩ (by dsimp; omega), zero_mul]), add_zero]

private theorem eval_f_ge_of_e0_fLt_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {x : Mu2 K m k}
    (he0 : x.e ⟨0, m_pos⟩ = 0) (hf : ∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0) :
    (Δ x).f ⟨k, k_lt_2k⟩ =
      mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inl ⟨1, one_lt_m⟩) * x.e ⟨1, one_lt_m⟩ +
      mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩) * x.f ⟨k, k_lt_2k⟩ ∧
    ∀ r : Fin (k - 1), (Δ x).f ⟨k + r.1 + 1, k_succ_lt r⟩ =
      mat Δ (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inl ⟨1, one_lt_m⟩) * x.e ⟨1, one_lt_m⟩ +
      mat Δ (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inr ⟨k, k_lt_2k⟩) * x.f ⟨k, k_lt_2k⟩ +
      (locMinor22₃ (mat Δ) *ᵥ fun s : Fin (k - 1) ↦ x.f ⟨k + s.1 + 1, k_succ_lt s⟩) r := by
  rcases locBlock_of_mem hΔ with ⟨_, h2, _, _, _, _, h7⟩
  have hge : ∀ r : Fin k, (Δ x).f ⟨k + r.1, k_add_lt r⟩ =
      mat Δ (Sum.inr ⟨k + r.1, k_add_lt r⟩) (Sum.inl ⟨1, one_lt_m⟩) * x.e ⟨1, one_lt_m⟩ +
      mat Δ (Sum.inr ⟨k + r.1, k_add_lt r⟩) (Sum.inr ⟨k, k_lt_2k⟩) * x.f ⟨k, k_lt_2k⟩ +
      ∑ s : Fin (k - 1), mat Δ (Sum.inr ⟨k + r.1, k_add_lt r⟩)
        (Sum.inr ⟨k + s.1 + 1, k_succ_lt s⟩) * x.f ⟨k + s.1 + 1, k_succ_lt s⟩ := fun r ↦ by
    rw [eval_f_eq_matrix, Finset.sum_eq_single ⟨1, one_lt_m⟩ (fun i _ hi ↦ by
        if hi0 : i.1 = 0 then rw [show i = ⟨0, m_pos⟩ from Fin.ext hi0, he0, mul_zero]
        else rw [h2 _ i (by have : i.1 ≠ 1 := fun h ↦ hi (Fin.ext h); omega), zero_mul])
          (by simp),
      sum_fin_two_mul, Finset.sum_eq_zero (fun s _ ↦ by rw [hf s, mul_zero]), zero_add,
      sum_fin_pos k_pos]; simp [add_assoc]
  refine ⟨?_, fun r ↦ by simpa [Matrix.mulVec, dotProduct,
      show k + (r.1 + 1) = k + r.1 + 1 by omega] using hge ⟨r.1 + 1, succ_lt_k r⟩⟩
  have h0 := hge ⟨0, k_pos⟩; simp only [add_zero] at h0
  rw [h0, Finset.sum_eq_zero (fun s _ ↦ by
    rw [show (⟨k + s.1 + 1, k_succ_lt s⟩ : Fin (2 * k)) =
      ⟨k + (s.1 + 1), k_add_lt ⟨s.1 + 1, succ_lt_k s⟩⟩ from Fin.ext (by dsimp; omega),
      h7 ⟨s.1 + 1, succ_lt_k s⟩ (by dsimp; omega), zero_mul]), add_zero]

private theorem e_lt_zero_of_eval_e_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {r : ℕ} (hr : r ≤ m - 1)
    (hdiag : ∀ i : Fin m, i.1 < r → mat Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    {x : Mu2 K m k} (hx : ∀ i : Fin m, i.1 < r → (Δ x).e i = 0) :
    ∀ i : Fin m, i.1 < r → x.e i = 0 := fun i hi ↦ by
  have hm := four_le_m (m := m)
  suffices h : ∀ j : ℕ, (hj : j < r) → x.e ⟨j, by omega⟩ = 0 from h i.1 hi
  intro j; induction j using Nat.strong_induction_on with | ind j ih =>
    intro hj; have hj_eq := hx ⟨j, by omega⟩ hj
    rw [eval_e_of_form hΔ, ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
      sum_le_eq_single _ _ _ fun t ht ↦ by dsimp at ht; exact ih t.1 ht (by omega)] at hj_eq
    exact (mul_eq_zero.mp hj_eq).resolve_left (hdiag ⟨j, by omega⟩ hj)

private theorem f_lt_zero_of_eval_f_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (hf0 : mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) ≠ 0)
    (hm1 : IsUnit (locMinor22₁ (mat Δ))) {x : Mu2 K m k} (hx0 : x.e ⟨0, m_pos⟩ = 0)
    (hr0 : (Δ x).f ⟨0, two_k_pos⟩ = 0)
    (hrpos : ∀ r : Fin (k - 1), (Δ x).f ⟨r.1 + 1, succ_lt_2k r⟩ = 0) :
    ∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0 := fun s ↦ by
  obtain ⟨h0, hpos⟩ := eval_f_lt_of_form hΔ x
  have hxf0 : x.f ⟨0, two_k_pos⟩ = 0 :=
    (mul_eq_zero.mp (by simpa [h0, hx0] using hr0)).resolve_left hf0
  have hxf_pos := mulVec_eq_zero_of_isUnit hm1 <|
    funext fun r ↦ by simpa [hpos r, hx0, hxf0] using hrpos r
  exact if hs0 : s.1 = 0 then (congrArg x.f (Fin.ext hs0)).trans hxf0
    else (congrArg x.f (Fin.ext (by dsimp; omega))).trans
      (congrFun hxf_pos ⟨s.1 - 1, by have := s.2; omega⟩)

private theorem eval_e_last_of_e_lt_f_lt {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {x : Mu2 K m k}
    (he : ∀ i : Fin m, i.1 < m - 1 → x.e i = 0) (hf : ∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0) :
    (Δ x).e ⟨m - 1, m_sub_lt⟩ =
      mat Δ (Sum.inl ⟨m - 1, m_sub_lt⟩) (Sum.inl ⟨m - 1, m_sub_lt⟩) * x.e ⟨m - 1, m_sub_lt⟩ := by
  rw [eval_e_of_form hΔ, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), sum_le_eq_single _ _ _ he,
    Finset.sum_eq_zero (fun s _ ↦ by rw [hf s, mul_zero]), add_zero]

private theorem e_f_lt_zero_of_eval_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hdiag : ∀ i : Fin m, mat Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hf0 : mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) ≠ 0)
    (hm1 : IsUnit (locMinor22₁ (mat Δ))) {x y : Mu2 K m k} (hxy : Δ x = y)
    (hye : ∀ i : Fin m, y.e i = 0) (hy0 : y.f ⟨0, two_k_pos⟩ = 0)
    (hypos : ∀ r : Fin (k - 1), y.f ⟨r.1 + 1, succ_lt_2k r⟩ = 0) :
    (∀ i : Fin m, x.e i = 0) ∧ (∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0) := by
  have hm := four_le_m (m := m)
  have he := e_lt_zero_of_eval_e_zero hΔ le_rfl (fun i _ ↦ hdiag i) fun i _ ↦ hxy ▸ hye i
  have hf := f_lt_zero_of_eval_f_zero hΔ hf0 hm1 (he ⟨0, m_pos⟩ (by simp; omega))
    (hxy ▸ hy0) (fun r ↦ hxy ▸ hypos r)
  refine ⟨fun i ↦ if hi : i.1 < m - 1 then he i hi else ?_, hf⟩
  have hm_eq := congrFun (congrArg Mu2.e hxy) ⟨m - 1, m_sub_lt⟩
  rw [eval_e_last_of_e_lt_f_lt hΔ he hf, hye, mul_eq_zero] at hm_eq
  exact (show i = ⟨m - 1, m_sub_lt⟩ from Fin.ext (by dsimp; omega)) ▸
    hm_eq.resolve_left (hdiag ⟨m - 1, m_sub_lt⟩)

private theorem zero_of_diag_isUnit_eq_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hdiag : ∀ i : Fin m, mat Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hf0 : mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) ≠ 0)
    (hfk : mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩) ≠ 0)
    (hm1 : IsUnit (locMinor22₁ (mat Δ))) (hm3 : IsUnit (locMinor22₃ (mat Δ)))
    {x : Mu2 K m k} (hx : Δ x = 0) : x = 0 := by
  obtain ⟨he_all, hf_lt⟩ :=
    e_f_lt_zero_of_eval_zero hΔ hdiag hf0 hm1 hx (fun _ ↦ rfl) rfl (fun _ ↦ rfl)
  obtain ⟨hfk_eq, hpos_eq⟩ := eval_f_ge_of_e0_fLt_zero hΔ (he_all _) hf_lt
  have hxfk : x.f ⟨k, k_lt_2k⟩ = 0 := (mul_eq_zero.mp (by
    simpa [hfk_eq, he_all ⟨1, one_lt_m⟩] using
      congrFun (congrArg Mu2.f hx) ⟨k, k_lt_2k⟩)).resolve_left hfk
  have hf_gt := mulVec_eq_zero_of_isUnit hm3 <| funext fun r ↦ by
    simpa [hpos_eq r, he_all ⟨1, one_lt_m⟩, hxfk] using
      congrFun (congrArg Mu2.f hx) ⟨k + r.1 + 1, k_succ_lt r⟩
  exact Mu2.ext (funext he_all) <| funext <| fin_2k_cases (fun t ↦ x.f t = 0)
    (hf_lt ⟨0, k_pos⟩) (fun r ↦ hf_lt ⟨r.1 + 1, succ_lt_k r⟩) hxfk (congrFun hf_gt)

omit [Fact (4 ≤ m)] [Fact (1 ≤ k)] in
private theorem isUnit_minor_of_witness {A : Matrix (Fin (k - 1)) (Fin (k - 1)) K}
    (g : Fin (k - 1) → Fin (2 * k)) (hg : Function.Injective g)
    (hw : ∀ w : Fin (k - 1) → K, ∃ v : Fin (k - 1) → K, ∀ r, (A *ᵥ v) r =
      (∑ s : Fin (k - 1), w s • fVec (R := K) (m := m) (k := k) (g s)).f (g r)) : IsUnit A :=
  Matrix.mulVec_injective_iff_isUnit.mp <|
    (LinearMap.injective_iff_surjective (f := A.mulVecLin)).mpr fun w ↦
      let ⟨v, hv⟩ := hw w
      ⟨v, funext fun r ↦ (hv r).trans <| by
        rw [sum_f, Finset.sum_eq_single r (fun s _ hs ↦ by
          simp [Pi.single_eq_of_ne (Ne.symm (hg.ne hs))]) (by simp)]; simp⟩

private theorem diag_isUnit_of_surjective {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hsurj : Function.Surjective Δ) :
    (∀ i : Fin m, mat Δ (Sum.inl i) (Sum.inl i) ≠ 0) ∧
    mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) ≠ 0 ∧
    mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩) ≠ 0 ∧
    IsUnit (locMinor22₁ (mat Δ)) ∧ IsUnit (locMinor22₃ (mat Δ)) := by
  have hm := four_le_m (m := m); have hk := one_le_k (k := k)
  have hdiag_lt : ∀ j : ℕ, (hj : j < m - 1) →
      mat Δ (Sum.inl ⟨j, by omega⟩) (Sum.inl ⟨j, by omega⟩) ≠ 0 := fun j ↦ by
    induction j using Nat.strong_induction_on with | ind j ih =>
      intro hj h0; obtain ⟨x, hx⟩ := hsurj (eVec ⟨j, by omega⟩)
      have hx_lt := e_lt_zero_of_eval_e_zero hΔ (by omega) (fun i hi ↦ ih i.1 hi (by omega))
        fun i hi ↦ by rw [hx, eVec_e, Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      have hj_eq := congrFun (congrArg Mu2.e hx) ⟨j, by omega⟩
      rw [eval_e_of_form hΔ, eVec_e, Pi.single_eq_same,
        ite_eq_right_iff.mpr (fun h ↦ by simp at h; omega), add_zero,
        sum_le_eq_single _ _ _ hx_lt, h0, zero_mul] at hj_eq
      exact one_ne_zero hj_eq.symm
  have he0_of : ∀ {x y : Mu2 K m k}, Δ x = y → (∀ i : Fin m, y.e i = 0) → x.e ⟨0, m_pos⟩ = 0 :=
    fun hxy hye ↦ e_lt_zero_of_eval_e_zero hΔ (r := 1) (by omega)
      (fun i _ ↦ (show i = ⟨0, m_pos⟩ from Fin.ext (by dsimp; omega)) ▸ hdiag_lt 0 (by omega))
      (fun i _ ↦ hxy ▸ hye i) ⟨0, m_pos⟩ (by simp)
  have hf0 : mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := hsurj (fVec ⟨0, two_k_pos⟩)
    simpa [(eval_f_lt_of_form hΔ x).1, he0_of hx (fun _ ↦ by simp), h0] using
      congrFun (congrArg Mu2.f hx) ⟨0, two_k_pos⟩
  have hm1 : IsUnit (locMinor22₁ (mat Δ)) := isUnit_minor_of_witness (m := m)
    (fun s ↦ ⟨s.1 + 1, succ_lt_2k s⟩) (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    fun w ↦ by
      obtain ⟨x, hx⟩ := hsurj (∑ s : Fin (k - 1), w s • fVec (R := K) ⟨s.1 + 1, succ_lt_2k s⟩)
      have hx0 := he0_of hx (sum_fVec_e_zero w _); obtain ⟨h0, hpos⟩ := eval_f_lt_of_form hΔ x
      have hxf0 : x.f ⟨0, two_k_pos⟩ = 0 := by
        have h := congrFun (congrArg Mu2.f hx) ⟨0, two_k_pos⟩
        rw [h0, hx0, mul_zero, zero_add, sum_fVec_f_ne w _ _ (fun _ ↦ by dsimp; omega),
          mul_eq_zero] at h; exact h.resolve_left hf0
      exact ⟨fun s ↦ x.f ⟨s.1 + 1, succ_lt_2k s⟩, fun r ↦ by
        simpa [hpos r, hx0, hxf0] using congrFun (congrArg Mu2.f hx) ⟨r.1 + 1, succ_lt_2k r⟩⟩
  have hdiag_last : mat Δ (Sum.inl ⟨m - 1, m_sub_lt⟩) (Sum.inl ⟨m - 1, m_sub_lt⟩) ≠ 0 :=
    fun h0 ↦ by
      obtain ⟨x, hx⟩ := hsurj (eVec ⟨m - 1, m_sub_lt⟩)
      have hx_lt := e_lt_zero_of_eval_e_zero hΔ le_rfl (fun i hi ↦ hdiag_lt i.1 hi)
        fun i hi ↦ by rw [hx, eVec_e, Pi.single_eq_of_ne (by simp [Fin.ext_iff]; omega)]
      have hf_lt := f_lt_zero_of_eval_f_zero hΔ hf0 hm1 (hx_lt ⟨0, m_pos⟩ (by simp; omega))
        (by rw [hx, eVec_f, Pi.zero_apply]) (fun r ↦ by rw [hx, eVec_f, Pi.zero_apply])
      simpa [eval_e_last_of_e_lt_f_lt hΔ hx_lt hf_lt, h0] using
        congrFun (congrArg Mu2.e hx) ⟨m - 1, m_sub_lt⟩
  have hdiag : ∀ i : Fin m, mat Δ (Sum.inl i) (Sum.inl i) ≠ 0 := fun i ↦
    if hi : i.1 < m - 1 then hdiag_lt i.1 hi
    else (show i = ⟨m - 1, m_sub_lt⟩ from Fin.ext (by dsimp; omega)) ▸ hdiag_last
  have hfk : mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩) ≠ 0 := fun h0 ↦ by
    obtain ⟨x, hx⟩ := hsurj (fVec ⟨k, k_lt_2k⟩)
    obtain ⟨he, hf⟩ := e_f_lt_zero_of_eval_zero hΔ hdiag hf0 hm1 hx (fun _ ↦ by simp)
      (by simp [Fin.ext_iff, k_pos.ne']) (fun r ↦ by simp [Fin.ext_iff, (succ_lt_k r).ne])
    simpa [(eval_f_ge_of_e0_fLt_zero hΔ (he _) hf).1, he _, h0] using
      congrFun (congrArg Mu2.f hx) ⟨k, k_lt_2k⟩
  have hm3 : IsUnit (locMinor22₃ (mat Δ)) := isUnit_minor_of_witness (m := m)
    (fun s ↦ ⟨k + s.1 + 1, k_succ_lt s⟩) (fun _ _ h ↦ Fin.ext (by have := Fin.mk.inj h; omega))
    fun w ↦ by
      obtain ⟨x, hx⟩ := hsurj (∑ s : Fin (k - 1), w s • fVec (R := K) ⟨k + s.1 + 1, k_succ_lt s⟩)
      obtain ⟨he, hf⟩ := e_f_lt_zero_of_eval_zero hΔ hdiag hf0 hm1 hx (sum_fVec_e_zero w _)
        (sum_fVec_f_ne w _ _ (fun _ ↦ by dsimp; omega))
        (fun r ↦ sum_fVec_f_ne w _ _ (fun _ ↦ by dsimp; have := r.2; omega))
      obtain ⟨hfk_eq, hpos_eq⟩ := eval_f_ge_of_e0_fLt_zero hΔ (he _) hf
      have hxfk : x.f ⟨k, k_lt_2k⟩ = 0 := by
        have h := congrFun (congrArg Mu2.f hx) ⟨k, k_lt_2k⟩
        rw [hfk_eq, he _, mul_zero, zero_add, sum_fVec_f_ne w _ _ (fun _ ↦ by dsimp; omega),
          mul_eq_zero] at h; exact h.resolve_left hfk
      exact ⟨fun s ↦ x.f ⟨k + s.1 + 1, k_succ_lt s⟩, fun r ↦ by
        simpa [hpos_eq r, he _, hxfk] using
          congrFun (congrArg Mu2.f hx) ⟨k + r.1 + 1, k_succ_lt r⟩⟩
  exact ⟨hdiag, hf0, hfk, hm1, hm3⟩

/-- Bijectivity criterion for endomorphisms in `locAutSubmodule K m k`: an element `Δ` is
bijective if and only if every `Δ₁,₁` diagonal entry, `Δ(f₀)`'s `f₀`-entry, `Δ(fₖ)`'s `fₖ`-entry,
and the two `(k - 1) × (k - 1)` minors `locMinor22₁` and `locMinor22₃` are nonzero/invertible. -/
theorem bijective_iff_diag_isUnit {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) :
    Function.Bijective Δ ↔
      (∀ i : Fin m, LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ (Sum.inl i) (Sum.inl i) ≠ 0) ∧
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
        (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) ≠ 0 ∧
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩)
        (Sum.inr ⟨k, by have := one_le_k (k := k); omega⟩) ≠ 0 ∧
      IsUnit (locMinor22₁ (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ)) ∧
      IsUnit (locMinor22₃ (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ)) := by
  refine ⟨fun hbij ↦ diag_isUnit_of_surjective hΔ hbij.2, fun ⟨h1, h2, h3, h4, h5⟩ ↦ ?_⟩
  have hinj : Function.Injective Δ := (injective_iff_map_eq_zero Δ).mpr fun _ hx ↦
    zero_of_diag_isUnit_eq_zero hΔ h1 h2 h3 h4 h5 hx
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Bijectivity

section Theorem4_2

variable {K : Type u} {m k : ℕ} [Field K]

private theorem toMatrix_inl_inl (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (j i : Fin m) :
    LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl i) = (Δ (eVec i)).e j := by
  rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inl]

private theorem toMatrix_inr_inl (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (r : Fin (2 * k)) (i : Fin m) :
    LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inl i) = (Δ (eVec i)).f r := by
  rw [LinearMap.toMatrix_apply, basis_inl, basis_repr_inr]

private theorem toMatrix_inl_inr (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (j : Fin m) (s : Fin (2 * k)) :
    LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inr s) = (Δ (fVec s)).e j := by
  rw [LinearMap.toMatrix_apply, basis_inr, basis_repr_inl]

private theorem toMatrix_inr_inr (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (r s : Fin (2 * k)) :
    LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inr s) = (Δ (fVec s)).f r := by
  rw [LinearMap.toMatrix_apply, basis_inr, basis_repr_inr]

private noncomputable def aSeq (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (x : Mu2 K m k)
    (r₀ : ℕ) (hr₀ : r₀ < m) (α β : K) : ℕ → K
  | 0 => α
  | t + 1 =>
    if htm : r₀ + (t + 1) < m then
      ((∑ i : Fin m, (if i.1 ≤ r₀ + (t + 1) then
          mat Δ (Sum.inl ⟨r₀ + (t + 1), htm⟩) (Sum.inl i) else 0) * x.e i) -
        ∑ i : Fin m, (if _ : r₀ < i.1 ∧ i.1 ≤ r₀ + (t + 1) then
          β ^ i.1 * aSeq Δ x r₀ hr₀ α β (r₀ + (t + 1) - i.1) else 0) * x.e i) /
        (β ^ r₀ * x.e ⟨r₀, hr₀⟩)
    else 0
  termination_by t => t
  decreasing_by omega

private theorem aSeq_zero (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) (x : Mu2 K m k)
    (r₀ : ℕ) (hr₀ : r₀ < m) (α β : K) : aSeq Δ x r₀ hr₀ α β 0 = α := by rw [aSeq]

private noncomputable abbrev cOf [Fact (4 ≤ m)] (Δ : Mu2 K m k →ₗ[K] Mu2 K m k) :
    Fin k → K := fun s ↦ mat Δ (Sum.inl ⟨m - 1, m_sub_lt⟩) (Sum.inr ⟨s.1, lt_2k s⟩)

private theorem exists_autLinearMap_at [Fact (4 ≤ m)] [Fact (1 ≤ k)]
    {Δ : Mu2 K m k →ₗ[K] Mu2 K m k} (hΔ : IsLocalAutomorphism K (Mu2 K m k) Δ) (x : Mu2 K m k) :
    ∃ (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
      (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K),
      Δ x = autLinearMap a b c d₁ d₂ x := by
  obtain ⟨φ, hφ⟩ := hΔ x; obtain ⟨a, b, c, d₁, d₂, _, _, _, hmat⟩ := exists_autMatrix_of_equiv φ
  exact ⟨a, b, c, d₁, d₂, hφ.trans <| LinearMap.congr_fun
    ((LinearMap.toMatrix basis basis).injective (by rw [hmat, toMatrix_autLinearMap])) x⟩

variable [Fact (4 ≤ m)] [Fact (1 ≤ k)]

/-- Over any field `K`, every local automorphism of `Mu2 K m k` belongs to `locAutSubmodule K m k`
and is bijective. -/
theorem isLocalAutomorphism_mp {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : IsLocalAutomorphism K (Mu2 K m k) Δ) :
    Δ ∈ locAutSubmodule K m k ∧ Function.Bijective Δ := by
  refine ⟨?_, hΔ.bijective⟩; have hm := four_le_m (m := m)
  rw [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff, isLocAutBlockForm_iff]
  have hc4 : ∀ (j : Fin m) (s : Fin (2 * k)), ¬ (j.1 = m - 1 ∧ s.1 < k) →
      LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inr s) = 0 := fun j s hjs ↦ by
    obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (fVec s)
    rw [toMatrix_inl_inr, h, autLinearMap_fVec]; exact dite_eq_right hjs
  refine ⟨⟨fun j i hji ↦ ?_, fun r i hi ↦ ?_, fun r hr ↦ ?_, hc4, fun r s hr hs ↦ ?_,
      fun s hs ↦ ?_, fun s hs ↦ ?_⟩, ?_, ?_⟩
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (eVec i)
    rw [toMatrix_inl_inl, h, autLinearMap_eVec]; exact ite_eq_right_iff.mpr (by omega)
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (eVec i)
    rw [toMatrix_inr_inl, h, autLinearMap_eVec]
    exact (ite_eq_right_iff.mpr (by omega)).trans (dite_eq_right (by omega))
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (eVec ⟨1, one_lt_m⟩)
    rw [toMatrix_inr_inl, h, autLinearMap_eVec]; simp [Nat.not_le_of_gt hr]
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (fVec s)
    rw [toMatrix_inr_inr, h, autLinearMap_fVec]; simp [hr, show ¬ s.1 < k by omega]
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (fVec ⟨s.1, lt_2k s⟩)
    rw [toMatrix_inr_inr, h, autLinearMap_fVec]; simp [k_pos, s.2, hs]
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ (fVec ⟨k + s.1, k_add_lt s⟩)
    rw [toMatrix_inr_inr, h, autLinearMap_fVec]; dsimp
    rw [dite_eq_right (by omega), dite_eq_right (by omega),
      (Fin.ext (by simp) : (⟨(⟨k, k_lt_2k⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = ⟨0, k_pos⟩),
      (Fin.ext (by simp) : (⟨(⟨k + s.1, k_add_lt s⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = s),
      botRightBlock_of_colPos _ _ _ _ hs, topBlock_zero_of_pos _ _ _ hs, mul_zero]
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ
      (eVec (R := K) (m := m) (k := k) ⟨0, m_pos⟩ - fVec ⟨0, two_k_pos⟩)
    have h0 := congrArg (fun u ↦ u.e ⟨0, m_pos⟩ + u.f ⟨0, two_k_pos⟩) h
    have hfe : (Δ (fVec ⟨0, two_k_pos⟩)).e ⟨0, m_pos⟩ = 0 := by
      simpa [toMatrix_inl_inr] using hc4 ⟨0, m_pos⟩ ⟨0, two_k_pos⟩ (by dsimp; omega)
    simp only [map_sub, sub_e, sub_f, autLinearMap_eVec, autLinearMap_fVec, Pi.sub_apply, le_refl,
      ↓reduceIte, Nat.sub_self, pow_zero, one_mul, hfe, sub_zero, dite_eq_left k_pos,
      dite_eq_right (by omega : ¬ ((0 : ℕ) = m - 1 ∧ (0 : ℕ) < k)), topBlock_zero_zero] at h0
    rw [toMatrix_inr_inr, toMatrix_inl_inl, toMatrix_inr_inl]; linear_combination -h0
  · obtain ⟨_, _, _, _, _, h⟩ := exists_autLinearMap_at hΔ
      (eVec (R := K) (m := m) (k := k) ⟨1, one_lt_m⟩ + fVec ⟨k, k_lt_2k⟩)
    have h0 := congrArg (fun u ↦ u.e ⟨1, one_lt_m⟩ - u.f ⟨k, k_lt_2k⟩) h
    have hfe : (Δ (fVec ⟨k, k_lt_2k⟩)).e ⟨1, one_lt_m⟩ = 0 := by
      simpa [toMatrix_inl_inr] using hc4 ⟨1, one_lt_m⟩ ⟨k, k_lt_2k⟩ (by dsimp; omega)
    simp only [map_add, add_e, add_f, autLinearMap_eVec, autLinearMap_fVec, Pi.add_apply, le_refl,
      ↓reduceIte, Nat.sub_self, pow_one, hfe, add_zero,
      dite_eq_right (by omega : ¬ ((1 : ℕ) = m - 1 ∧ k < k)),
      dite_eq_right (by dsimp; omega : ¬ (⟨k, k_lt_2k⟩ : Fin (2 * k)).1 < k),
      show (1 : ℕ) ≠ 0 by omega, and_self, ↓reduceDIte, botRightBlock_colZero,
      topBlock_zero_zero] at h0
    rw [toMatrix_inl_inl, toMatrix_inr_inl, toMatrix_inr_inr]; linear_combination h0

private theorem autLinearMap_f_zero (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K) (x : Mu2 K m k) :
    (autLinearMap a b c d₁ d₂ x).f ⟨0, two_k_pos⟩ = b ⟨0, two_k_pos⟩ * x.e ⟨0, m_pos⟩ +
      (a ⟨0, m_pos⟩ + b ⟨0, two_k_pos⟩) * x.f ⟨0, two_k_pos⟩ := by
  rw [autLinearMap_f, dite_eq_left k_pos, Finset.sum_eq_single ⟨0, k_pos⟩ (fun s _ hs ↦ by
    rw [topBlock_zero_of_pos _ _ _ (Nat.pos_of_ne_zero fun h ↦ hs (Fin.ext h)), zero_mul])
    (by simp), topBlock_zero_zero]

private theorem autLinearMap_f_pos_lt (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K) (x : Mu2 K m k)
    (r : Fin (k - 1)) : (autLinearMap a b c d₁ d₂ x).f ⟨r.1 + 1, succ_lt_2k r⟩ =
      b ⟨r.1 + 1, succ_lt_2k r⟩ * x.e ⟨0, m_pos⟩ + ∑ s : Fin k, d₁ r s * x.f ⟨s.1, lt_2k s⟩ := by
  rw [autLinearMap_f, dite_eq_left (succ_lt_k r)]; simp

private theorem autLinearMap_f_k (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K) (x : Mu2 K m k) :
    (autLinearMap a b c d₁ d₂ x).f ⟨k, k_lt_2k⟩ =
      b ⟨k, k_lt_2k⟩ * x.e ⟨0, m_pos⟩ + a ⟨0, m_pos⟩ * b ⟨0, two_k_pos⟩ * x.e ⟨1, one_lt_m⟩ +
      (∑ s : Fin k, d₂ ⟨0, k_pos⟩ s * x.f ⟨s.1, lt_2k s⟩) +
      a ⟨0, m_pos⟩ * a ⟨0, m_pos⟩ * x.f ⟨k, k_lt_2k⟩ := by
  rw [autLinearMap_f, dite_eq_right (by dsimp; omega),
    (Fin.ext (by simp) : (⟨(⟨k, k_lt_2k⟩ : Fin (2 * k)).1 - k, by omega⟩ : Fin k) = ⟨0, k_pos⟩)]
  conv_lhs => rhs; rw [sum_fin_pos k_pos]
  simp [botRightBlock_apply, topBlock_apply]

private theorem autLinearMap_f_gt (a : Fin m → K) (b : Fin (2 * k) → K) (c : Fin k → K)
    (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K) (x : Mu2 K m k)
    (r : Fin (k - 1)) :
    (autLinearMap a b c d₁ d₂ x).f ⟨k + r.1 + 1, k_succ_lt r⟩ =
      b ⟨k + r.1 + 1, k_succ_lt r⟩ * x.e ⟨0, m_pos⟩ +
      a ⟨0, m_pos⟩ * b ⟨r.1 + 1, succ_lt_2k r⟩ * x.e ⟨1, one_lt_m⟩ +
      (∑ s : Fin k, d₂ ⟨r.1 + 1, succ_lt_k r⟩ s * x.f ⟨s.1, lt_2k s⟩) +
      a ⟨0, m_pos⟩ * (d₁ r ⟨0, k_pos⟩ - b ⟨r.1 + 1, succ_lt_2k r⟩) * x.f ⟨k, k_lt_2k⟩ +
      ∑ s : Fin (k - 1), a ⟨0, m_pos⟩ * d₁ r ⟨s.1 + 1, succ_lt_k s⟩ *
        x.f ⟨k + s.1 + 1, k_succ_lt s⟩ := by
  rw [autLinearMap_f, dite_eq_right (by dsimp; omega),
    (Fin.ext (by simp; omega) : (⟨(⟨k + r.1 + 1, k_succ_lt r⟩ : Fin (2 * k)).1 - k, by omega⟩ :
      Fin k) = ⟨r.1 + 1, succ_lt_k r⟩),
    (Fin.ext (by simp; omega) : (⟨k + r.1 + 1 - k, by omega⟩ : Fin (2 * k)) =
      ⟨r.1 + 1, succ_lt_2k r⟩)]
  conv_lhs => rhs; rw [sum_fin_pos k_pos]
  simp [botRightBlock_apply, mul_assoc,
    show ∀ s : Fin (k - 1), k + (s.1 + 1) = k + s.1 + 1 by omega]; ring

private theorem autLinearMap_e_eq_of_aSeq {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {x : Mu2 K m k}
    {r₀ : ℕ} (hr₀ : r₀ < m) (hxr : x.e ⟨r₀, hr₀⟩ ≠ 0) (hx_lt : ∀ i : Fin m, i.1 < r₀ → x.e i = 0)
    {α β : K} (hβ : β ≠ 0)
    (hpow : β ^ r₀ * α = mat Δ (Sum.inl ⟨r₀, hr₀⟩) (Sum.inl ⟨r₀, hr₀⟩))
    (b : Fin (2 * k) → K) (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K)
    (hsum : aSeq Δ x r₀ hr₀ α β 0 + b ⟨0, two_k_pos⟩ = β) (j : Fin m) :
    (autLinearMap (fun i ↦ aSeq Δ x r₀ hr₀ α β i.1) b (cOf Δ) d₁ d₂ x).e j = (Δ x).e j := by
  rw [aSeq_zero] at hsum; rw [autLinearMap_e, eval_e_of_form hΔ]; congr 1
  · simp only [aSeq_zero, hsum]; by_cases hjlt : j.1 < r₀
    · have hz : ∀ i : Fin m, i.1 ≤ j.1 → x.e i = 0 := fun i hij ↦ hx_lt i (by omega)
      rw [Finset.sum_eq_zero fun i _ ↦ by by_cases hij : i.1 ≤ j.1 <;> simp [hij, hz],
        Finset.sum_eq_zero fun i _ ↦ by by_cases hij : i.1 ≤ j.1 <;> simp [hij, hz]]
    · by_cases hjeq : j.1 = r₀
      · obtain rfl : j = ⟨r₀, hr₀⟩ := Fin.ext hjeq; simp only [ite_mul, zero_mul]
        rw [sum_le_eq_single _ x.e ⟨r₀, hr₀⟩ hx_lt, sum_le_eq_single _ x.e ⟨r₀, hr₀⟩ hx_lt]
        simp [aSeq_zero, hpow]
      · have hjgt : r₀ < j.1 := by omega
        let t := j.1 - r₀ - 1; have hjt : j.1 = r₀ + (t + 1) := by dsimp [t]; omega
        have htm : r₀ + (t + 1) < m := hjt ▸ j.2
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r₀, hr₀⟩),
          ite_eq_left_iff.mpr fun h ↦ absurd (le_of_lt hjgt) h, show j.1 - r₀ = t + 1 by omega,
          aSeq, dite_eq_left htm, mul_right_comm,
          mul_div_cancel₀ _ (mul_ne_zero (pow_ne_zero r₀ hβ) hxr),
          show (⟨r₀ + (t + 1), htm⟩ : Fin m) = j from Fin.ext hjt.symm]
        rw [show (∑ i ∈ Finset.univ.erase ⟨r₀, hr₀⟩,
            (if i.1 ≤ j.1 then β ^ i.1 * aSeq Δ x r₀ hr₀ α β (j.1 - i.1) else 0) * x.e i) =
            ∑ i : Fin m, (if _ : r₀ < i.1 ∧ i.1 ≤ j.1 then
              β ^ i.1 * aSeq Δ x r₀ hr₀ α β (j.1 - i.1) else 0) * x.e i from by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ ⟨r₀, hr₀⟩)]
          simp only [lt_self_iff_false, false_and, ↓reduceDIte, zero_mul, zero_add]
          exact Finset.sum_congr rfl fun i hi ↦ by
            have hne : i.1 ≠ r₀ := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
            if hir : i.1 < r₀ then simp [hx_lt i hir]
            else if hij : i.1 ≤ j.1 then simp [hij, show r₀ < i.1 by omega] else simp [hij]]
        simp only [← hjt, sub_add_cancel]
        exact Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp
  · split_ifs with hjm
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [show j = ⟨m - 1, m_sub_lt⟩ from Fin.ext hjm]
    · rfl

private theorem autLinearMap_f_eq_of_e0_ne_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k)
    (hrel1 : mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) =
      mat Δ (Sum.inl ⟨0, m_pos⟩) (Sum.inl ⟨0, m_pos⟩) +
        mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inl ⟨0, m_pos⟩))
    {x : Mu2 K m k} (hxe0 : x.e ⟨0, m_pos⟩ ≠ 0) (a : Fin m → K)
    (ha0 : a ⟨0, m_pos⟩ = mat Δ (Sum.inl ⟨0, m_pos⟩) (Sum.inl ⟨0, m_pos⟩))
    (c : Fin k → K) (b₀ : K)
    (hb₀ : b₀ * (x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩) =
      mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inl ⟨0, m_pos⟩) *
        (x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩)) :
    ∃ (b : Fin (2 * k) → K) (d₁ : Matrix (Fin (k - 1)) (Fin k) K), b ⟨0, two_k_pos⟩ = b₀ ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, succ_lt_k s⟩) ∧
      ∀ q : Fin (2 * k), (autLinearMap a b c d₁ 0 x).f q = (Δ x).f q := by
  have hk := k_pos (k := k); let α := mat Δ (Sum.inl ⟨0, m_pos⟩) (Sum.inl ⟨0, m_pos⟩)
  let bpos : Fin (k - 1) → K := fun r ↦
    ((Δ x).f ⟨r.1 + 1, succ_lt_2k r⟩ - x.f ⟨r.1 + 1, succ_lt_2k r⟩) / x.e ⟨0, m_pos⟩
  let b : Fin (2 * k) → K := fun r ↦ have := r.2
    if hr0 : r.1 = 0 then b₀ else if hrk : r.1 < k then bpos ⟨r.1 - 1, by omega⟩
    else if hrk0 : r.1 = k then ((Δ x).f ⟨k, k_lt_2k⟩ - α * b₀ * x.e ⟨1, one_lt_m⟩ -
      α * α * x.f ⟨k, k_lt_2k⟩) / x.e ⟨0, m_pos⟩
    else ((Δ x).f ⟨r.1, r.2⟩ - α * bpos ⟨r.1 - k - 1, by omega⟩ * x.e ⟨1, one_lt_m⟩ -
      α * (-bpos ⟨r.1 - k - 1, by omega⟩) * x.f ⟨k, k_lt_2k⟩ - α * x.f ⟨r.1, r.2⟩) /
      x.e ⟨0, m_pos⟩
  have hb0 : b ⟨0, two_k_pos⟩ = b₀ := by simp [b]
  have hb_pos : ∀ r : Fin (k - 1), b ⟨r.1 + 1, succ_lt_2k r⟩ = bpos r :=
    fun r ↦ by simp [b, succ_lt_k r]
  refine ⟨b, shiftD1 K k, hb0, shiftD1_isUnit, fin_2k_cases _
    (by rw [autLinearMap_f_zero, (eval_f_lt_of_form hΔ x).1, ha0, hb0, hrel1]
        linear_combination hb₀)
    (fun r' ↦ by rw [autLinearMap_f_pos_lt, hb_pos r', sum_shiftD1]; dsimp [bpos]
                 rw [div_mul_cancel₀ _ hxe0]; ring)
    (by rw [autLinearMap_f_k, ha0, hb0]; simp [α, b, hk.ne', div_mul_cancel₀ _ hxe0]; ring)
    (fun r' ↦ by
      rw [autLinearMap_f_gt, ha0, hb_pos r', sum_shiftD1_succ]
      simp [α, b, show ¬ k + r'.1 + 1 < k by omega, show k + r'.1 + 1 ≠ k by omega,
        (Fin.ext (by dsimp; omega) : (⟨k + r'.1 + 1 - k - 1, by omega⟩ : Fin (k - 1)) = r'),
        show shiftD1 K k r' ⟨0, k_pos⟩ = 0 by simp [shiftD1], div_mul_cancel₀ _ hxe0]; ring)⟩

private theorem autLinearMap_f_eq_of_fLt_ne_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hm1 : IsUnit (locMinor22₁ (mat Δ)))
    {x : Mu2 K m k} (hx0 : x.e ⟨0, m_pos⟩ = 0) (s₀ : Fin k) (hs₀ : x.f ⟨s₀.1, lt_2k s₀⟩ ≠ 0)
    (a : Fin m → K) (b₀ : K) (c : Fin k → K)
    (hf0 : x.f ⟨0, two_k_pos⟩ = 0 ∨
      a ⟨0, m_pos⟩ + b₀ = mat Δ (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩)) :
    ∃ (b : Fin (2 * k) → K) (d₁ : Matrix (Fin (k - 1)) (Fin k) K) (d₂ : Matrix (Fin k) (Fin k) K),
      b ⟨0, two_k_pos⟩ = b₀ ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, succ_lt_k s⟩) ∧
      ∀ q : Fin (2 * k), (autLinearMap a b c d₁ d₂ x).f q = (Δ x).f q := by
  let b : Fin (2 * k) → K := fun r ↦ if r.1 = 0 then b₀ else 0
  let d₁ : Matrix (Fin (k - 1)) (Fin k) K := Matrix.of fun r s ↦
    mat Δ (Sum.inr ⟨r.1 + 1, succ_lt_2k r⟩) (Sum.inr ⟨s.1, lt_2k s⟩)
  let d₂ : Matrix (Fin k) (Fin k) K := Matrix.of fun r s ↦
    if s = s₀ then ((Δ x).f ⟨k + r.1, k_add_lt r⟩ -
      (autLinearMap a b c d₁ 0 x).f ⟨k + r.1, k_add_lt r⟩) / x.f ⟨s₀.1, lt_2k s₀⟩ else 0
  refine ⟨b, d₁, d₂, by simp [b], by simpa [d₁, locMinor22₁] using hm1, fun q ↦ ?_⟩
  by_cases hqk : q.1 < k
  · if hq0 : q.1 = 0 then
      rw [show q = ⟨0, two_k_pos⟩ from Fin.ext hq0, autLinearMap_f_zero,
        (eval_f_lt_of_form hΔ x).1, hx0]; rcases hf0 with h0 | h0 <;> simp [b, h0]
    else let r' : Fin (k - 1) := ⟨q.1 - 1, by omega⟩
         rw [show q = ⟨r'.1 + 1, succ_lt_2k r'⟩ from Fin.ext (by dsimp [r']; omega),
           autLinearMap_f_pos_lt, (eval_f_lt_of_form hΔ x).2 r', hx0, sum_fin_pos k_pos]
         simp [d₁, mat, Matrix.mulVec, dotProduct]
  · have hz := autLinearMap_f a b c d₁ (0 : Matrix (Fin k) (Fin k) K) x q
    simp only [dite_eq_right hqk, Matrix.zero_apply, zero_mul, Finset.sum_const_zero,
      add_zero] at hz
    rw [autLinearMap_f, dite_eq_right hqk, Finset.sum_eq_single s₀
      (fun s _ hs ↦ by simp [d₂, hs]) (by simp)]
    simp only [d₂, Matrix.of_apply, ↓reduceIte, show (⟨k + (⟨q.1 - k,
      by have := q.2; omega⟩ : Fin k).1, k_add_lt _⟩ : Fin (2 * k)) = q from
        Fin.ext (by dsimp; omega), div_mul_cancel₀ _ hs₀]
    linear_combination -hz

private theorem autLinearMap_f_eq_of_fLt_zero {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) (hm3 : IsUnit (locMinor22₃ (mat Δ)))
    {x : Mu2 K m k} (hx0 : x.e ⟨0, m_pos⟩ = 0) (hxflt : ∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0)
    {α : K} (hα : α ≠ 0) (hαsq : α ^ 2 = mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩))
    (a : Fin m → K) (b₀ : K) (c : Fin k → K) (ha0 : a ⟨0, m_pos⟩ = α)
    (hb0 : x.e ⟨1, one_lt_m⟩ = 0 ∨
      α * b₀ = mat Δ (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inl ⟨1, one_lt_m⟩)) :
    ∃ (b : Fin (2 * k) → K) (d₁ : Matrix (Fin (k - 1)) (Fin k) K), b ⟨0, two_k_pos⟩ = b₀ ∧
      IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, succ_lt_k s⟩) ∧
      ∀ q : Fin (2 * k), (autLinearMap a b c d₁ 0 x).f q = (Δ x).f q := by
  let b : Fin (2 * k) → K := fun r ↦ if r.1 = 0 then b₀
    else if hrk : r.1 < k then mat Δ (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inl ⟨1, one_lt_m⟩) / α
    else 0
  let d₁ : Matrix (Fin (k - 1)) (Fin k) K := Matrix.of fun r s ↦
    if s.1 = 0 then b ⟨r.1 + 1, succ_lt_2k r⟩ +
      mat Δ (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inr ⟨k, k_lt_2k⟩) / α
    else mat Δ (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inr ⟨k + s.1, k_add_lt s⟩) / α
  have hd_unit : IsUnit (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, succ_lt_k s⟩) := by
    rw [show (Matrix.of fun r s : Fin (k - 1) ↦ d₁ r ⟨s.1 + 1, succ_lt_k s⟩) = α⁻¹ • locMinor22₃
        (mat Δ) from by ext r s; simp [d₁, locMinor22₃, div_eq_inv_mul, add_assoc],
      Matrix.isUnit_iff_isUnit_det, Matrix.det_smul]
    exact (pow_ne_zero _ (inv_ne_zero hα)).isUnit.mul ((Matrix.isUnit_iff_isUnit_det _).mp hm3)
  obtain ⟨hfk_eq, hpos_eq⟩ := eval_f_ge_of_e0_fLt_zero hΔ hx0 hxflt
  refine ⟨b, d₁, by simp [b], hd_unit, fin_2k_cases _
    (by rw [autLinearMap_f_zero, (eval_f_lt_of_form hΔ x).1, hx0, hxflt ⟨0, k_pos⟩]; ring)
    (fun r' ↦ by
      rw [autLinearMap_f_pos_lt, (eval_f_lt_of_form hΔ x).2 r', hx0, hxflt ⟨0, k_pos⟩]
      simp [hxflt, show (fun s : Fin (k - 1) ↦ x.f ⟨s.1 + 1, succ_lt_2k s⟩) = 0 from
        funext fun s ↦ hxflt ⟨s.1 + 1, succ_lt_k s⟩])
    (by rw [autLinearMap_f_k, hfk_eq, ha0, show b ⟨0, two_k_pos⟩ = b₀ by simp [b], hx0]
        simp only [Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
          show α * α * x.f ⟨k, k_lt_2k⟩ = α ^ 2 * x.f ⟨k, k_lt_2k⟩ by ring, hαsq]
        rcases hb0 with he1 | he1 <;> simp [he1])
    (fun r' ↦ by
      rw [autLinearMap_f_gt, hpos_eq r', ha0, hx0]
      have hds : (∑ s : Fin (k - 1), α * d₁ r' ⟨s.1 + 1, succ_lt_k s⟩ *
          x.f ⟨k + s.1 + 1, k_succ_lt s⟩) =
          (locMinor22₃ (mat Δ) *ᵥ fun s : Fin (k - 1) ↦ x.f ⟨k + s.1 + 1, k_succ_lt s⟩) r' := by
        simp only [Matrix.mulVec, dotProduct, locMinor22₃_apply]
        exact Finset.sum_congr rfl fun s _ ↦ by
          simp only [d₁, Matrix.of_apply, show s.1 + 1 ≠ 0 by omega, ↓reduceIte,
            show k + (s.1 + 1) = k + s.1 + 1 by omega]; rw [mul_div_cancel₀ _ hα]
      simp only [Matrix.zero_apply, zero_mul, mul_zero, Finset.sum_const_zero, add_zero, zero_add,
        hds, show α * (d₁ r' ⟨0, k_pos⟩ - b ⟨r'.1 + 1, succ_lt_2k r'⟩) =
          mat Δ (Sum.inr ⟨k + r'.1 + 1, k_succ_lt r'⟩) (Sum.inr ⟨k, k_lt_2k⟩) by
          simp [d₁, mul_div_cancel₀ _ hα]]
      rw [show b ⟨r'.1 + 1, succ_lt_2k r'⟩ = mat Δ (Sum.inr ⟨k + r'.1 + 1, k_succ_lt r'⟩)
        (Sum.inl ⟨1, one_lt_m⟩) / α from by simp [b, succ_lt_k r', add_assoc],
        mul_div_cancel₀ _ hα])⟩

private theorem exists_e_match_of_choice {Δ : Mu2 K m k →ₗ[K] Mu2 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) {x : Mu2 K m k} (hx0 : x.e ⟨0, m_pos⟩ = 0)
    (P : K → K → Prop)
    (hpos : ∀ (r₀ : ℕ) (hr₀ : r₀ < m), 0 < r₀ → x.e ⟨r₀, hr₀⟩ ≠ 0 →
      (∀ i : Fin m, i.1 < r₀ → x.e i = 0) → ∃ α β : K, α ≠ 0 ∧ β ≠ 0 ∧
        β ^ r₀ * α = mat Δ (Sum.inl ⟨r₀, hr₀⟩) (Sum.inl ⟨r₀, hr₀⟩) ∧ P α (β - α))
    (hzero : (∀ i : Fin m, x.e i = 0) → ∃ α b₀ : K, α ≠ 0 ∧ α + b₀ ≠ 0 ∧ P α b₀) :
    ∃ (a : Fin m → K) (b₀ : K), a ⟨0, m_pos⟩ ≠ 0 ∧ a ⟨0, m_pos⟩ + b₀ ≠ 0 ∧
      P (a ⟨0, m_pos⟩) b₀ ∧ ∀ (b : Fin (2 * k) → K) d₁ d₂, b ⟨0, two_k_pos⟩ = b₀ →
        ∀ j : Fin m, (autLinearMap a b (cOf Δ) d₁ d₂ x).e j = (Δ x).e j := by
  classical
  by_cases hex : ∃ i : Fin m, x.e i ≠ 0
  · let Q : ℕ → Prop := fun r ↦ ∃ h : r < m, x.e ⟨r, h⟩ ≠ 0
    have hQ : ∃ r : ℕ, Q r := let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
    let r₀ := Nat.find hQ; obtain ⟨hr₀, hxr⟩ := Nat.find_spec hQ
    have hr₀_pos : 0 < r₀ := Nat.pos_of_ne_zero fun h ↦ hxr ((congrArg x.e (Fin.ext h)).trans hx0)
    have hx_lt : ∀ i : Fin m, i.1 < r₀ → x.e i = 0 :=
      fun i hi ↦ not_not.mp fun h ↦ Nat.find_min hQ hi ⟨i.2, h⟩
    obtain ⟨α, β, hα, hβ, hpow, hP⟩ := hpos r₀ hr₀ hr₀_pos hxr hx_lt
    exact ⟨fun i ↦ aSeq Δ x r₀ hr₀ α β i.1, β - α, by simpa [aSeq_zero] using hα,
      by simpa [aSeq_zero] using hβ, by simpa [aSeq_zero] using hP, fun b d₁ d₂ hb j ↦
        autLinearMap_e_eq_of_aSeq hΔ hr₀ hxr hx_lt hβ hpow b d₁ d₂ (by simp [aSeq_zero, hb]) j⟩
  · have hxe_all : ∀ i : Fin m, x.e i = 0 := fun i ↦ not_not.mp fun h ↦ hex ⟨i, h⟩
    obtain ⟨α, b₀, hα, hab, hP⟩ := hzero hxe_all
    refine ⟨fun _ ↦ α, b₀, hα, hab, hP, fun b d₁ d₂ _ j ↦ ?_⟩
    rw [autLinearMap_e, eval_e_of_form hΔ]
    simp only [hxe_all, mul_zero, ite_self, Finset.sum_const_zero, zero_add]; split_ifs with hjm
    · exact Finset.sum_congr rfl fun s _ ↦ by rw [show j = ⟨m - 1, m_sub_lt⟩ from Fin.ext hjm]
    · rfl

/-- Over an algebraically closed field `K`, any bijective endomorphism in `locAutSubmodule K m k`
is a local automorphism of `Mu2 K m k`. -/
theorem isLocalAutomorphism_mpr_of_isAlgClosed [IsAlgClosed K]
    {Δ : Mu2 K m k →ₗ[K] Mu2 K m k} (hΔ : Δ ∈ locAutSubmodule K m k)
    (hbij : Function.Bijective Δ) : IsLocalAutomorphism K (Mu2 K m k) Δ := by
  classical
  obtain ⟨hdiag, hf0, hfk, hm1, hm3⟩ := (bijective_iff_diag_isUnit hΔ).mp hbij
  obtain ⟨_, hrel1, hrel2⟩ := (isLocAutMatrixForm_iff _).mp (mem_locAutSubmodule_iff.mp hΔ)
  let M := mat Δ; intro x; by_cases hxe0 : x.e ⟨0, m_pos⟩ ≠ 0
  · let α := M (Sum.inl ⟨0, m_pos⟩) (Sum.inl ⟨0, m_pos⟩)
    let b₀ : K := if x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩ = 0 then 0
      else M (Sum.inr ⟨0, two_k_pos⟩) (Sum.inl ⟨0, m_pos⟩)
    have hb₀_eq : b₀ * (x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩) =
        M (Sum.inr ⟨0, two_k_pos⟩) (Sum.inl ⟨0, m_pos⟩) *
          (x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩) := by
      by_cases hs : x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩ = 0 <;> simp [b₀, hs]
    let β := α + b₀; let a : Fin m → K := fun i ↦ aSeq Δ x 0 m_pos α β i.1
    have hβ : β ≠ 0 := if hs : x.e ⟨0, m_pos⟩ + x.f ⟨0, two_k_pos⟩ = 0 then
      by simpa [β, b₀, hs] using hdiag ⟨0, m_pos⟩
      else by simpa [β, b₀, hs, α, M, ← hrel1] using hf0
    have ha0 : a ⟨0, m_pos⟩ = α := aSeq_zero _ _ _ _ _ _
    obtain ⟨b, d₁, hb0, hd₁, hf⟩ :=
      autLinearMap_f_eq_of_e0_ne_zero hΔ hrel1 hxe0 a ha0 (cOf Δ) b₀ hb₀_eq
    exact ⟨autEquiv a b (cOf Δ) d₁ 0 (ha0.symm ▸ hdiag ⟨0, m_pos⟩)
      (by rw [ha0, hb0]; exact hβ) hd₁, by
      rw [autEquiv_apply]; exact (Mu2.ext (funext fun j ↦ autLinearMap_e_eq_of_aSeq hΔ m_pos hxe0
        (fun _ _ ↦ by omega) hβ (by simp [α, M]) b d₁ 0 (by simp [aSeq_zero, hb0, β]) j)
        (funext hf)).symm⟩
  · have hx0 : x.e ⟨0, m_pos⟩ = 0 := not_not.mp hxe0
    by_cases hflt : ∃ s₀ : Fin k, x.f ⟨s₀.1, lt_2k s₀⟩ ≠ 0
    · obtain ⟨s₀, hs₀⟩ := hflt
      obtain ⟨a, b₀, ha0, hab, hrel, he⟩ := exists_e_match_of_choice hΔ hx0
        (fun a0 b0 ↦ x.f ⟨0, two_k_pos⟩ = 0 ∨
          a0 + b0 = M (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩))
        (fun r₀ hr₀ hr₀_pos _ _ ↦ by
          by_cases hxf0 : x.f ⟨0, two_k_pos⟩ = 0
          · obtain ⟨β, hβ, hβp⟩ := exists_pow_eq_ne_zero (hdiag ⟨r₀, hr₀⟩) hr₀_pos
            exact ⟨1, β, one_ne_zero, hβ, (mul_one (β ^ r₀)).symm ▸ hβp, Or.inl hxf0⟩
          · let β := M (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩)
            exact ⟨M (Sum.inl ⟨r₀, hr₀⟩) (Sum.inl ⟨r₀, hr₀⟩) / β ^ r₀, β,
              div_ne_zero (hdiag _) (pow_ne_zero r₀ hf0), hf0,
              mul_div_cancel₀ _ (pow_ne_zero r₀ hf0), Or.inr (by simp [β])⟩)
        (fun _ ↦ if hxf0 : x.f ⟨0, two_k_pos⟩ = 0 then ⟨1, 0, one_ne_zero, by simp, Or.inl hxf0⟩
          else ⟨1, M (Sum.inr ⟨0, two_k_pos⟩) (Sum.inr ⟨0, two_k_pos⟩) - 1, one_ne_zero,
            by simpa using hf0, Or.inr (by simp)⟩)
      obtain ⟨b, d₁, d₂, hb0, hd₁, hf⟩ :=
        autLinearMap_f_eq_of_fLt_ne_zero hΔ hm1 hx0 s₀ hs₀ a b₀ (cOf Δ) hrel
      exact ⟨autEquiv a b (cOf Δ) d₁ d₂ ha0 (hb0 ▸ hab) hd₁, by
        rw [autEquiv_apply]; exact (Mu2.ext (funext (he b d₁ d₂ hb0)) (funext hf)).symm⟩
    · have hxflt : ∀ s : Fin k, x.f ⟨s.1, lt_2k s⟩ = 0 := fun s ↦ not_not.mp fun h ↦ hflt ⟨s, h⟩
      obtain ⟨α, hα, hα_sq⟩ := exists_pow_eq_ne_zero hfk (n := 2) (by omega)
      obtain ⟨a, b₀, _, hab, ⟨ha0, hrel⟩, he⟩ := exists_e_match_of_choice hΔ hx0
        (fun a0 b0 ↦ a0 = α ∧ (x.e ⟨1, one_lt_m⟩ = 0 ∨
          α * b0 = M (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inl ⟨1, one_lt_m⟩)))
        (fun r₀ hr₀ hr₀_pos _ hx_lt ↦ by
          if hr1 : r₀ = 1 then
            let β := M (Sum.inl ⟨1, one_lt_m⟩) (Sum.inl ⟨1, one_lt_m⟩) / α
            refine ⟨α, β, hα, div_ne_zero (hdiag _) hα, ?_, rfl, Or.inr ?_⟩
            · rw [show (⟨r₀, hr₀⟩ : Fin m) = ⟨1, one_lt_m⟩ from Fin.ext hr1, hr1, pow_one,
                div_mul_cancel₀ _ hα]
            · change M _ _ = _ at hrel2; dsimp [β]
              rw [mul_sub, mul_div_cancel₀ _ hα, ← pow_two, hα_sq, hrel2, add_sub_cancel_right]
          else obtain ⟨β, hβ, hβp⟩ :=
              exists_pow_eq_ne_zero (div_ne_zero (hdiag ⟨r₀, hr₀⟩) hα) hr₀_pos
               exact ⟨α, β, hα, hβ, by rw [hβp, div_mul_cancel₀ _ hα], rfl,
                 Or.inl (hx_lt ⟨1, one_lt_m⟩ (by simp; omega))⟩)
        (fun hxe_all ↦ ⟨α, 0, hα, by simpa using hα, rfl, Or.inl (hxe_all _)⟩)
      obtain ⟨b, d₁, hb0, hd₁, hf⟩ :=
        autLinearMap_f_eq_of_fLt_zero hΔ hm3 hx0 hxflt hα hα_sq a b₀ (cOf Δ) ha0 hrel
      exact ⟨autEquiv a b (cOf Δ) d₁ 0 (ha0.symm ▸ hα) (hb0 ▸ hab) hd₁, by
        rw [autEquiv_apply]; exact (Mu2.ext (funext (he b d₁ 0 hb0)) (funext hf)).symm⟩

/-- Full characterization of local automorphisms of `Mu2 K m k` over an algebraically closed
field `K`. -/
theorem isLocalAutomorphism_iff_of_isAlgClosed [IsAlgClosed K] {Δ : Mu2 K m k →ₗ[K] Mu2 K m k} :
    IsLocalAutomorphism K (Mu2 K m k) Δ ↔ Δ ∈ locAutSubmodule K m k ∧ Function.Bijective Δ :=
  ⟨isLocalAutomorphism_mp, fun ⟨hmem, hbij⟩ ↦ isLocalAutomorphism_mpr_of_isAlgClosed hmem hbij⟩

end Theorem4_2

section Counterexamples

variable {K : Type u} {m k : ℕ} [Field K]

private def rankOneAdd (i₀ : Fin m) (r₀ : Fin (2 * k)) : Mu2 K m k →ₗ[K] Mu2 K m k where
  toFun x := x + x.e i₀ • fVec r₀
  map_add' _ _ := Mu2.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp; ring)
  map_smul' _ _ := Mu2.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp; ring)

private theorem rankOneAdd_bijective (i₀ : Fin m) (r₀ : Fin (2 * k)) :
    Function.Bijective (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀) :=
  have hinj : Function.Injective (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ by
      have hi : x.e i₀ = 0 := by simpa [rankOneAdd] using congrFun (congrArg Mu2.e hx) i₀
      simpa [rankOneAdd, hi] using hx
  ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private theorem toMatrix_rankOneAdd (i₀ : Fin m) (r₀ : Fin (2 * k)) :
    (∀ j i : Fin m, mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀)
      (Sum.inl j) (Sum.inl i) = if j = i then 1 else 0) ∧
    (∀ j : Fin m, ∀ s : Fin (2 * k), mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀)
      (Sum.inl j) (Sum.inr s) = 0) ∧
    (∀ r : Fin (2 * k), ∀ i : Fin m, mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀)
      (Sum.inr r) (Sum.inl i) = if r = r₀ ∧ i = i₀ then 1 else 0) ∧
    (∀ r s : Fin (2 * k), mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀)
      (Sum.inr r) (Sum.inr s) = if r = s then 1 else 0) :=
  ⟨fun _ i ↦ by by_cases hi : i = i₀ <;> simp [mat, toMatrix_inl_inl, rankOneAdd, hi,
      Pi.single_apply], fun _ _ ↦ by simp [mat, toMatrix_inl_inr, rankOneAdd],
    fun r i ↦ by rw [mat, toMatrix_inr_inl]; by_cases hr : r = r₀ <;> by_cases hi : i = i₀ <;>
      simp [rankOneAdd, hr, hi, Ne.symm],
    fun _ _ ↦ by simp [mat, toMatrix_inr_inr, rankOneAdd, Pi.single_apply]⟩

variable [Fact (4 ≤ m)] [Fact (1 ≤ k)]

private theorem rankOneAdd_isLocAutBlockForm (i₀ : Fin m) (r₀ : Fin (2 * k))
    (hi0 : i₀.1 < 2) (hir : i₀.1 = 1 → k ≤ r₀.1) :
    IsLocAutBlockForm (mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀)) := by
  obtain ⟨h11, h12, h21, h22⟩ := toMatrix_rankOneAdd (K := K) (m := m) (k := k) i₀ r₀
  have hne : ∀ a b : Fin (2 * k), a.1 ≠ b.1 →
      mat (rankOneAdd (K := K) (m := m) (k := k) i₀ r₀) (Sum.inr a) (Sum.inr b) = 0 :=
    fun a b hab ↦ by simp [h22, Fin.ext_iff, hab]
  refine (isLocAutBlockForm_iff _).mpr ⟨fun j i hij ↦ by simp [h11, Fin.ext_iff, hij.ne],
    fun r i hi ↦ by rw [h21, ite_eq_right_iff]; rintro ⟨_, rfl⟩; omega,
    fun r hr ↦ by
      rw [h21, ite_eq_right_iff]; rintro ⟨_, h⟩; have := hir (congrArg Fin.val h.symm); omega,
    fun j s _ ↦ h12 j s, fun r s _ _ ↦ hne r s (by omega),
    fun _ hs ↦ hne _ _ (by dsimp; omega), fun _ hs ↦ hne _ _ (by dsimp; omega)⟩

/-- Counterexample showing necessity of the first linear relation `δ_{m+1,m+1} = α_{1,1} +
β_{m+1,1}` over any field `K`. -/
theorem thm4_2_missing_rel1_counterexample :
    ∃ Δ : Mu2 K m k →ₗ[K] Mu2 K m k,
      IsLocAutBlockForm (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ) ∧
      Function.Bijective Δ ∧ ¬ IsLocalAutomorphism K (Mu2 K m k) Δ := by
  let Δ := rankOneAdd (K := K) (m := m) (k := k) ⟨0, m_pos⟩ ⟨0, two_k_pos⟩
  obtain ⟨h11, _, h21, h22⟩ :=
    toMatrix_rankOneAdd (K := K) (m := m) (k := k) ⟨0, m_pos⟩ ⟨0, two_k_pos⟩
  refine ⟨Δ, rankOneAdd_isLocAutBlockForm _ _ (by simp) (by simp), rankOneAdd_bijective _ _,
    fun hloc ↦ ?_⟩
  have hr : mat Δ _ _ = mat Δ _ _ + mat Δ _ _ := ((isLocAutMatrixForm_iff _).mp
    (mem_locAutSubmodule_iff.mp (isLocalAutomorphism_mp hloc).1)).2.1
  rw [h22, h11, h21] at hr; simp at hr

/-- Counterexample showing necessity of the second linear relation `α_{2,2} = b_{m+k+1,2} +
δ_{m+k+1,m+k+1}` over any field `K`. -/
theorem thm4_2_missing_rel2_counterexample :
    ∃ Δ : Mu2 K m k →ₗ[K] Mu2 K m k,
      IsLocAutBlockForm (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ) ∧
      (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
        (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩) =
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)
        (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩) +
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨0, by have := one_le_k (k := k); omega⟩)
        (Sum.inl ⟨0, by have := four_le_m (m := m); omega⟩)) ∧
      Function.Bijective Δ ∧ ¬ IsLocalAutomorphism K (Mu2 K m k) Δ := by
  let Δ := rankOneAdd (K := K) (m := m) (k := k) ⟨1, one_lt_m⟩ ⟨k, k_lt_2k⟩
  obtain ⟨h11, _, h21, h22⟩ :=
    toMatrix_rankOneAdd (K := K) (m := m) (k := k) ⟨1, one_lt_m⟩ ⟨k, k_lt_2k⟩
  refine ⟨Δ, rankOneAdd_isLocAutBlockForm _ _ (by simp) (by simp),
    by change mat Δ _ _ = mat Δ _ _ + mat Δ _ _; rw [h22, h11, h21]; simp [Fin.ext_iff],
    rankOneAdd_bijective _ _, fun hloc ↦ ?_⟩
  have hr : mat Δ _ _ = mat Δ _ _ + mat Δ _ _ := ((isLocAutMatrixForm_iff _).mp
    (mem_locAutSubmodule_iff.mp (isLocalAutomorphism_mp hloc).1)).2.2
  rw [h11, h21, h22] at hr; simp at hr

/-- Counterexample to the literal $\Delta_{2,1}$ row indices in Theorem 4.2 (`main.tex:602`):
(a) when `(2 : K) ≠ 0`, a genuine local automorphism has nonzero entry at
`(Sum.inr ⟨k, _⟩, Sum.inl ⟨1, _⟩)`, and (b) over any field `K`, `x ↦ x + x.e 1 • fVec 0` has col 2
supported in `[0, k)` and satisfies both linear relations yet is not a local automorphism. -/
theorem thm4_2_literal_rows_counterexample :
    ((2 : K) ≠ 0 → ∃ Δ : Mu2 K m k →ₗ[K] Mu2 K m k, IsLocalAutomorphism K (Mu2 K m k) Δ ∧
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨k, by have : 1 ≤ k := Fact.out; omega⟩)
        (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) ≠ 0) ∧
    (∃ Δ : Mu2 K m k →ₗ[K] Mu2 K m k,
      let M := LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ
      Function.Bijective Δ ∧
      (∀ r : Fin (2 * k), ∀ i : Fin m, k ≤ r.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
      (∀ j i : Fin m, M (Sum.inl j) (Sum.inl i) = if j = i then 1 else 0) ∧
      (∀ j : Fin m, ∀ s : Fin (2 * k), M (Sum.inl j) (Sum.inr s) = 0) ∧
      (∀ r s : Fin (2 * k), M (Sum.inr r) (Sum.inr s) = if r = s then 1 else 0) ∧
      (∀ r : Fin (2 * k), ∀ i : Fin m, i.1 ≠ 1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
      M (Sum.inr ⟨0, by have : 1 ≤ k := Fact.out; omega⟩)
          (Sum.inr ⟨0, by have : 1 ≤ k := Fact.out; omega⟩) =
        M (Sum.inl ⟨0, by have : 4 ≤ m := Fact.out; omega⟩)
            (Sum.inl ⟨0, by have : 4 ≤ m := Fact.out; omega⟩) +
          M (Sum.inr ⟨0, by have : 1 ≤ k := Fact.out; omega⟩)
            (Sum.inl ⟨0, by have : 4 ≤ m := Fact.out; omega⟩) ∧
      M (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩)
          (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) =
        M (Sum.inr ⟨k, by have : 1 ≤ k := Fact.out; omega⟩)
            (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) +
          M (Sum.inr ⟨k, by have : 1 ≤ k := Fact.out; omega⟩)
            (Sum.inr ⟨k, by have : 1 ≤ k := Fact.out; omega⟩) ∧
      ¬ IsLocalAutomorphism K (Mu2 K m k) Δ) := by
  refine ⟨fun h2 ↦ ?_, ?_⟩
  · let φ := autEquiv (m := m) (k := k) (fun i ↦ if i.1 = 0 then 1 else 0)
      (fun r ↦ if r.1 = 0 then 1 else 0) 0 (shiftD1 K k) 0 (by simp)
      (by simpa [one_add_one_eq_two] using h2) shiftD1_isUnit
    exact ⟨(φ : Mu2 K m k ≃ₗ[K] Mu2 K m k).toLinearMap, isLocalAutomorphism_of_equiv φ, by
      rw [toMatrix_autEquiv, autMatrix_inr_inl]; simp⟩
  · let Δ := rankOneAdd (K := K) (m := m) (k := k) ⟨1, one_lt_m⟩ ⟨0, two_k_pos⟩
    obtain ⟨h11, h12, h21, h22⟩ :=
      toMatrix_rankOneAdd (K := K) (m := m) (k := k) ⟨1, one_lt_m⟩ ⟨0, two_k_pos⟩
    refine ⟨Δ, rankOneAdd_bijective _ _,
      fun r i hr ↦ by change mat Δ _ _ = 0; rw [h21]; simp [Fin.ext_iff, show r.1 ≠ 0 by omega],
      h11, h12, h22, fun r i hi ↦ by change mat Δ _ _ = 0; rw [h21]; simp [Fin.ext_iff, hi],
      by change mat Δ _ _ = mat Δ _ _ + mat Δ _ _; rw [h22, h11, h21]; simp,
      by change mat Δ _ _ = mat Δ _ _ + mat Δ _ _; rw [h11, h21, h22]; simp [k_pos.ne'],
      fun hloc ↦ ?_⟩
    have hz := ((isLocAutBlockForm_iff _).mp ((isLocAutMatrixForm_iff _).mp
      (mem_locAutSubmodule_iff.mp (isLocalAutomorphism_mp hloc).1)).1).2.2.1 ⟨0, two_k_pos⟩ k_pos
    change mat Δ _ _ = 0 at hz; rw [h21] at hz; simp at hz

/-- The zero operator belongs to `locAutSubmodule K m k` over any field `K`, yet is not a local
automorphism. -/
theorem thm4_2_zero_counterexample :
    (0 : Mu2 K m k →ₗ[K] Mu2 K m k) ∈ locAutSubmodule K m k ∧
      ¬ IsLocalAutomorphism K (Mu2 K m k) 0 := by
  refine ⟨Submodule.zero_mem _, fun hloc ↦ ?_⟩; obtain ⟨φ, hφ⟩ := hloc (eVec ⟨0, m_pos⟩)
  simpa using congrFun (congrArg Mu2.e (φ.injective (hφ.symm.trans (map_zero φ).symm))) ⟨0, m_pos⟩

/-- Over `ℝ`, the involution `e₁ ↦ e₁ + 2fₖ`, `fₖ ↦ -fₖ` satisfies `IsLocAutMatrixForm` and
bijectivity, yet is not a local automorphism because `-1` has no real square root. -/
theorem thm4_2_real_counterexample :
    ∃ Δ : Mu2 ℝ m k →ₗ[ℝ] Mu2 ℝ m k,
      Δ ∈ locAutSubmodule ℝ m k ∧ Function.Bijective Δ ∧
        ¬ IsLocalAutomorphism ℝ (Mu2 ℝ m k) Δ := by
  let Δ : Mu2 ℝ m k →ₗ[ℝ] Mu2 ℝ m k :=
    { toFun := fun x ↦ x + (2 * x.e ⟨1, one_lt_m⟩ - 2 * x.f ⟨k, k_lt_2k⟩) • fVec ⟨k, k_lt_2k⟩
      map_add' _ _ := Mu2.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp; ring)
      map_smul' _ _ := Mu2.ext (funext fun _ ↦ by simp) (funext fun _ ↦ by simp; ring) }
  have hinv : Function.Involutive Δ := fun x ↦ Mu2.ext (funext fun _ ↦ by simp [Δ]) <|
    funext fun t ↦ by by_cases ht : t = ⟨k, k_lt_2k⟩ <;> simp [Δ, ht]; ring
  have hΔe : ∀ x j, (Δ x).e j = x.e j := fun x j ↦ by simp [Δ]
  have hΔf : ∀ x r, (Δ x).f r =
      x.f r + if r.1 = k then 2 * x.e ⟨1, one_lt_m⟩ - 2 * x.f ⟨k, k_lt_2k⟩ else 0 :=
    fun x r ↦ by simp [Δ, fVec_f, Pi.single_apply, Fin.ext_iff, eq_comm]
  have hmem : Δ ∈ locAutSubmodule ℝ m k := by
    have hk := k_pos (k := k)
    simp only [mem_locAutSubmodule_iff, isLocAutMatrixForm_iff, isLocAutBlockForm_iff,
      toMatrix_inl_inl, toMatrix_inr_inl, toMatrix_inl_inr, toMatrix_inr_inr]
    refine ⟨⟨fun j i hij ↦ by simp [hΔe, eVec_e, Fin.ext_iff, hij.ne],
      fun r i hi ↦ by simp [hΔf, eVec_e, eVec_f, Fin.ext_iff, show i.1 ≠ 1 by omega],
      fun r hr ↦ by simp [hΔf, eVec_f, hr.ne], fun j s _ ↦ by simp [hΔe],
      fun r s hr hs ↦ by simp [hΔf, fVec_f, Fin.ext_iff, hr.ne, show s.1 ≠ r.1 by omega],
      fun s hs ↦ by simp [hΔf, fVec_f, Fin.ext_iff, hk.ne, hs.ne'], fun s hs ↦ by
        simp [hΔf, fVec_f, Fin.ext_iff, hs.ne']⟩, ?_, ?_⟩ <;>
      simp [hΔe, hΔf, eVec_e, eVec_f, fVec_f, hk.ne']
  refine ⟨Δ, hmem, hinv.bijective, fun hloc ↦ ?_⟩
  obtain ⟨a, b, c, d₁, d₂, h⟩ := exists_autLinearMap_at hloc (fVec ⟨k, k_lt_2k⟩)
  have hval := congrFun (congrArg Mu2.f h) ⟨k, k_lt_2k⟩
  rw [autLinearMap_f_k] at hval; simp [hΔf, fVec_f, Fin.ext_iff, fun s : Fin k ↦ s.2.ne] at hval
  nlinarith [sq_nonneg (a ⟨0, m_pos⟩)]

end Counterexamples

section ProperAndDimension

section ProperDef

variable {K : Type u} {m k : ℕ} [CommRing K] [Fact (4 ≤ m)]

/-- Explicit proper local automorphism `x ↦ x + x.e 1 • e_{m - 1}` of `Mu2 K m k`. -/
def properLocalAut : Mu2 K m k →ₗ[K] Mu2 K m k where
  toFun x := x + x.e ⟨1, by have := four_le_m (m := m); omega⟩ •
    eVec ⟨m - 1, by have := four_le_m (m := m); omega⟩
  map_add' _ _ := Mu2.ext (funext fun _ ↦ by simp; ring) (funext fun _ ↦ by simp)
  map_smul' _ _ := Mu2.ext (funext fun _ ↦ by simp; ring) (funext fun _ ↦ by simp)

/-- Definitional formula for `properLocalAut`. -/
theorem properLocalAut_def :
    (properLocalAut : Mu2 K m k →ₗ[K] Mu2 K m k) =
      { toFun := fun x ↦ x + x.e ⟨1, by have := four_le_m (m := m); omega⟩ •
          eVec ⟨m - 1, by have := four_le_m (m := m); omega⟩
        map_add' := fun _ _ ↦ Mu2.ext (funext fun _ ↦ by simp; ring) (funext fun _ ↦ by simp)
        map_smul' := fun _ _ ↦ Mu2.ext (funext fun _ ↦ by simp; ring)
          (funext fun _ ↦ by simp) } := by rfl

/-- Evaluation of `properLocalAut` on `x : Mu2 K m k`. -/
@[simp] theorem properLocalAut_apply (x : Mu2 K m k) :
    properLocalAut x = x + x.e ⟨1, by have := four_le_m (m := m); omega⟩ •
      eVec ⟨m - 1, by have := four_le_m (m := m); omega⟩ := by rfl

end ProperDef

variable {K : Type u} {m k : ℕ} [Field K] [Fact (4 ≤ m)] [Fact (1 ≤ k)]

private theorem autLinearMap_shear_of_two (x : Mu2 K m k) (i₀ : ℕ) (β : K)
    (hi₀ : (i₀ = m - 2 ∧ x.e ⟨0, m_pos⟩ = 0) ∨ i₀ = m - 1)
    (hβ : β * x.e ⟨m - 1 - i₀, by have := four_le_m (m := m); omega⟩ = x.e ⟨1, one_lt_m⟩) :
    let a : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = i₀ then β else 0
    autLinearMap a 0 0 (shiftD1 K k) 0 x = properLocalAut x := by
  have hm := four_le_m (m := m); intro a; have ha0 : a ⟨0, m_pos⟩ = 1 := by simp [a]
  rw [properLocalAut_apply]; ext j
  · rw [autLinearMap_e, add_e, smul_e, Pi.add_apply, Pi.smul_apply, smul_eq_mul, eVec_e,
      ← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, ite_self, add_zero, le_refl,
      ↓reduceIte, Nat.sub_self, one_pow, ha0, mul_one, one_mul]; congr 1
    by_cases hjm : j.1 = m - 1
    · obtain rfl : j = ⟨m - 1, m_sub_lt⟩ := Fin.ext hjm
      let kIdx : Fin m := ⟨m - 1 - i₀, by rcases hi₀ with ⟨rfl, _⟩ | rfl <;> omega⟩
      rw [Pi.single_eq_same, mul_one, Finset.sum_eq_single kIdx (fun i hi hne ↦ by
        have := i.2; have h1 : i.1 ≠ m - 1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
        have h2 : i.1 ≠ m - 1 - i₀ := fun h ↦ hne (Fin.ext h)
        simp [a, show i.1 ≤ m - 1 by omega, show m - 1 - i.1 ≠ 0 by omega,
          show m - 1 - i.1 ≠ i₀ by omega]) (fun h ↦ absurd (Finset.mem_erase.mpr
        ⟨by simp [kIdx, Fin.ext_iff]; omega, Finset.mem_univ _⟩) h)]
      simp [kIdx, a, show m - 1 - (m - 1 - i₀) = i₀ by omega, show i₀ ≠ 0 by omega, hβ]
    · rw [Pi.single_eq_of_ne (by simp [Fin.ext_iff, hjm]), mul_zero]
      refine Finset.sum_eq_zero fun i hi ↦ ?_; have := j.2
      have hne : i.1 ≠ j.1 := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
      by_cases hij : i.1 ≤ j.1 <;> [skip; simp [hij]]
      simp only [a, hij, ↓reduceIte, show j.1 - i.1 ≠ 0 by omega]
      split_ifs with hsub <;> [skip; simp]
      rcases hi₀ with ⟨rfl, hx0⟩ | rfl <;>
        [rw [show i = ⟨0, m_pos⟩ from Fin.ext (by dsimp; omega), hx0, mul_zero]; omega]
  · simp only [add_f, smul_f, Pi.add_apply, eVec_f, Pi.zero_apply, smul_zero, add_zero]
    refine fin_2k_cases (fun q ↦ (autLinearMap a 0 0 (shiftD1 K k) 0 x).f q = x.f q)
      (by rw [autLinearMap_f_zero, ha0]; simp)
      (fun r' ↦ by rw [autLinearMap_f_pos_lt]; simp [sum_shiftD1])
      (by rw [autLinearMap_f_k, ha0]; simp) (fun r' ↦ by
        rw [autLinearMap_f_gt, ha0]; simp [show shiftD1 K k r' ⟨0, k_pos⟩ = 0 by simp [shiftD1]]
        simpa using sum_shiftD1_succ (1 : K) (fun s ↦ x.f ⟨k + s.1 + 1, k_succ_lt s⟩) r') j

/-- Over any field `K`, `properLocalAut` is a proper local automorphism of `Mu2 K m k`. -/
theorem properLocalAut_isProperLocalAut :
    IsProperLocalAutomorphism K (Mu2 K m k) (properLocalAut (K := K) (m := m) (k := k)) := by
  have hm := four_le_m (m := m); rw [isProperLocalAutomorphism_iff]; refine ⟨fun x ↦ ?_, ?_⟩
  · by_cases hx0 : x.e ⟨0, m_pos⟩ = 0
    · let a : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = m - 2 then 1 else 0
      exact ⟨autEquiv a 0 0 (shiftD1 K k) 0 (by simp [a]) (by simp [a]) shiftD1_isUnit, by
        rw [autEquiv_apply]; exact (autLinearMap_shear_of_two x (m - 2) 1 (Or.inl ⟨rfl, hx0⟩) <|
          by rw [one_mul]; congr 1; ext; dsimp; omega).symm⟩
    · let β := x.e ⟨1, one_lt_m⟩ / x.e ⟨0, m_pos⟩
      let a : Fin m → K := fun i ↦ if i.1 = 0 then 1 else if i.1 = m - 1 then β else 0
      exact ⟨autEquiv a 0 0 (shiftD1 K k) 0 (by simp [a]) (by simp [a]) shiftD1_isUnit, by
        rw [autEquiv_apply]; exact (autLinearMap_shear_of_two x (m - 1) β (Or.inr rfl) <|
          by rw [show (⟨m - 1 - (m - 1), by omega⟩ : Fin m) = ⟨0, m_pos⟩ from
            Fin.ext (by dsimp; omega), div_mul_cancel₀ _ hx0]).symm⟩
  · rintro ⟨φ, hφ⟩
    have h0 : φ (eVec ⟨0, m_pos⟩) = eVec ⟨0, m_pos⟩ := by
      simpa [properLocalAut_apply, eVec_e] using LinearMap.congr_fun hφ (eVec ⟨0, m_pos⟩)
    have hbr := bracket_eVec_eZero (R := K) (m := m) (k := k) (i := 0) (by omega)
    have h1 : φ (eVec ⟨1, one_lt_m⟩) = eVec ⟨1, one_lt_m⟩ := by rw [← hbr, φ.map_lie, h0, hbr]
    simpa [properLocalAut_apply, eVec_e, Fin.ext_iff, show m - 1 ≠ 1 by omega] using
      congrFun (congrArg Mu2.e (h1.symm.trans (LinearMap.congr_fun hφ _))) ⟨m - 1, m_sub_lt⟩

/-- Over an algebraically closed field `K`, the linear span of local automorphisms of `Mu2 K m k`
equals `locAutSubmodule K m k`. -/
theorem span_isLocalAutomorphism_eq_locAutSubmodule [IsAlgClosed K] :
    Submodule.span K {Δ : Mu2 K m k →ₗ[K] Mu2 K m k | IsLocalAutomorphism K (Mu2 K m k) Δ} =
      locAutSubmodule K m k := by
  refine le_antisymm (Submodule.span_le.mpr fun _ h ↦ (isLocalAutomorphism_mp h).1) fun Δ hΔ ↦ ?_
  let M := mat Δ; let q : Polynomial K := Polynomial.C 1 + Polynomial.X * M.charpoly
  obtain ⟨c, hc⟩ := IsAlgClosed.exists_root q <| ne_of_gt <|
    Polynomial.natDegree_pos_iff_degree_pos.mp <| by
      dsimp [q]; rw [Polynomial.natDegree_C_add,
        Polynomial.natDegree_X_mul (Matrix.charpoly_monic M).ne_zero]; omega
  have hmul : c * M.charpoly.eval c = -1 := eq_neg_of_add_eq_zero_right (by simpa [q] using hc)
  have hc0 : c ≠ 0 := fun h ↦ by simp [h] at hmul
  let idL : Mu2 K m k →ₗ[K] Mu2 K m k := LinearMap.id
  have hsub_bij : Function.Bijective (Δ - c • idL) := (Module.End.isUnit_iff _).mp <| by
    rw [← MulEquiv.isUnit_map (LinearMap.toMatrixAlgEquiv basis)]
    have hneg : mat (Δ - c • idL) = -(Matrix.scalar (Fin m ⊕ Fin (2 * k)) c - M) := by
      ext i j; simp [M, mat, idL, Matrix.scalar_apply, Matrix.diagonal, Matrix.one_apply]
    change IsUnit (mat (Δ - c • idL)); rw [hneg]
    exact (Matrix.isUnit_iff_isUnit_det _ |>.mpr (Ne.isUnit
      (by rw [← Matrix.eval_charpoly]; exact fun h ↦ by simp [h] at hmul))).neg
  have hsmul_bij : Function.Bijective (c • idL) :=
    ⟨fun _ _ h ↦ smul_right_injective (Mu2 K m k) hc0 (by simpa [idL] using h),
      fun y ↦ ⟨c⁻¹ • y, by simp [idL, smul_smul, inv_mul_cancel₀ hc0]⟩⟩
  exact sub_add_cancel Δ (c • idL) ▸ Submodule.add_mem _
    (Submodule.subset_span (isLocalAutomorphism_mpr_of_isAlgClosed (Submodule.sub_mem _ hΔ
      (Submodule.smul_mem _ c id_mem_locAutSubmodule)) hsub_bij))
    (Submodule.subset_span (isLocalAutomorphism_mpr_of_isAlgClosed
      (Submodule.smul_mem _ c id_mem_locAutSubmodule) hsmul_bij))

private abbrev LocAutParam (K : Type u) (m k : ℕ) : Type u :=
  ((Σ j : Fin m, Fin (j.1 + 1)) → K) × (Fin k → K) × (Fin (2 * k) → K) ×
    (Fin (k - 1) → K) × Matrix (Fin (k - 1)) (Fin k) K × Matrix (Fin k) (Fin k) K ×
    K × Matrix (Fin (k - 1)) (Fin k) K

private def locParamMatrix (p : LocAutParam K m k) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K :=
  let ⟨α, c, b₀, b₁, d₁, d₂, δₖ, d₃⟩ := p
  Matrix.of fun
    | Sum.inl j, Sum.inl i => if hi : i.1 ≤ j.1 then α ⟨j, ⟨i.1, by omega⟩⟩ else 0
    | Sum.inl j, Sum.inr s => if h : j.1 = m - 1 ∧ s.1 < k then c ⟨s.1, h.2⟩ else 0
    | Sum.inr r, Sum.inl i => have := r.2
      if i.1 = 0 then b₀ r else if h1 : i.1 = 1 ∧ k ≤ r.1 then
        if hrk : r.1 = k then α ⟨⟨1, one_lt_m⟩, ⟨1, by simp⟩⟩ - δₖ
        else b₁ ⟨r.1 - k - 1, by omega⟩ else 0
    | Sum.inr r, Sum.inr s => have := r.2; have := s.2
      if hr : r.1 < k then if hs : s.1 < k then
        if hr0 : r.1 = 0 then
          if hs0 : s.1 = 0 then α ⟨⟨0, m_pos⟩, ⟨0, by simp⟩⟩ + b₀ ⟨0, two_k_pos⟩ else 0
        else d₁ ⟨r.1 - 1, by omega⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then d₂ ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else if hrk : r.1 = k then if hsk : s.1 = k then δₖ else 0
      else d₃ ⟨r.1 - k - 1, by omega⟩ ⟨s.1 - k, by omega⟩

private noncomputable def locAutParamEquiv : locAutSubmodule K m k ≃ₗ[K] LocAutParam K m k where
  toFun Δ := let M := mat Δ.1
    (fun p ↦ M (Sum.inl p.1) (Sum.inl ⟨p.2.1, by have := p.2.2; omega⟩),
     fun s ↦ M (Sum.inl ⟨m - 1, m_sub_lt⟩) (Sum.inr ⟨s.1, lt_2k s⟩),
     fun r ↦ M (Sum.inr r) (Sum.inl ⟨0, m_pos⟩),
     fun r ↦ M (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inl ⟨1, one_lt_m⟩),
     Matrix.of fun r s ↦ M (Sum.inr ⟨r.1 + 1, succ_lt_2k r⟩) (Sum.inr ⟨s.1, lt_2k s⟩),
     Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, k_add_lt r⟩) (Sum.inr ⟨s.1, lt_2k s⟩),
     M (Sum.inr ⟨k, k_lt_2k⟩) (Sum.inr ⟨k, k_lt_2k⟩),
     Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1 + 1, k_succ_lt r⟩) (Sum.inr ⟨k + s.1, k_add_lt s⟩))
  map_add' _ _ := by ext <;> simp [mat, map_add]
  map_smul' _ _ := by ext <;> simp [mat, map_smul]
  invFun p := ⟨Matrix.toLin basis basis (locParamMatrix p), by
    rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_toLin, isLocAutMatrixForm_iff,
      isLocAutBlockForm_iff]
    refine ⟨⟨fun j i hij ↦ by simp [locParamMatrix, not_le_of_gt (Fin.lt_def.mpr hij)],
      fun r i hi ↦ by
        simp [locParamMatrix, show i.1 ≠ 0 by omega, show ¬ (i.1 = 1 ∧ k ≤ r.1) by omega],
      fun r hr ↦ by simp [locParamMatrix, show ¬ k ≤ r.1 by omega],
      fun j s hjs ↦ by simp [locParamMatrix, hjs],
      fun r s hr hs ↦ by simp [locParamMatrix, hr, show ¬ s.1 < k by omega],
      fun s hs ↦ by simp [locParamMatrix, k_pos, s.2, hs.ne'],
      fun s hs ↦ by simp [locParamMatrix, show ¬ k + s.1 < k by omega, hs.ne']⟩,
      by simp [locParamMatrix, k_pos], by simp [locParamMatrix]⟩⟩
  left_inv Δ := by
    have hk := one_le_k (k := k)
    ext1; apply (LinearMap.toMatrix basis basis).injective; rw [LinearMap.toMatrix_toLin]
    rcases (isLocAutMatrixForm_iff _).mp (mem_locAutSubmodule_iff.mp Δ.2) with ⟨hblk, hr1, hr2⟩
    rcases (isLocAutBlockForm_iff _).mp hblk with ⟨h1, h2, h3, h4, h5, h6, h7⟩
    ext u v; rcases u with j | r <;> rcases v with i | s <;>
      simp only [locParamMatrix, Matrix.of_apply]
    · split_ifs with hij <;> [rfl; exact (h1 j i (Fin.lt_def.mp (lt_of_not_ge hij))).symm]
    · split_ifs with hjs <;> [congr 2; exact (h4 j s hjs).symm]; exact Fin.ext hjs.1.symm
    · have := r.2; by_cases hi0 : i.1 = 0
      · obtain rfl : i = ⟨0, m_pos⟩ := Fin.ext hi0; simp [mat]
      · by_cases hi1 : i.1 = 1 ∧ k ≤ r.1
        · obtain rfl : i = ⟨1, one_lt_m⟩ := Fin.ext hi1.1; rcases eq_or_ne r.1 k with hrk | hrk
          · obtain rfl : r = ⟨k, k_lt_2k⟩ := Fin.ext hrk; simp [mat, hr2]
          · simp only [Nat.one_ne_zero, ↓reduceIte, hi1.2, and_self, ↓reduceDIte, hrk]
            congr 2; ext; dsimp; omega
        · simp only [hi0, ↓reduceIte, dite_eq_right hi1]
          exact if hi2 : 2 ≤ i.1 then (h2 r i hi2).symm
            else (show i = ⟨1, one_lt_m⟩ from Fin.ext (by dsimp; omega)) ▸ (h3 r (by omega)).symm
    · have := r.2; have := s.2; by_cases hr : r.1 < k <;> by_cases hs : s.1 < k
      · by_cases hr0 : r.1 = 0
        · obtain rfl : r = ⟨0, two_k_pos⟩ := Fin.ext hr0; by_cases hs0 : s.1 = 0
          · obtain rfl : s = ⟨0, two_k_pos⟩ := Fin.ext hs0; simp [mat, k_pos, hr1]
          · simp [k_pos, hs, hs0, h6 ⟨s.1, hs⟩ (by dsimp; omega)]
        · simp only [hr, hs, hr0, ↓reduceDIte]; congr 2; ext; dsimp; omega
      · simp [hr, hs, h5 r s hr (by omega)]
      · simp only [hr, hs, ↓reduceDIte]; congr 2; ext; dsimp; omega
      · by_cases hrk : r.1 = k
        · obtain rfl : r = ⟨k, k_lt_2k⟩ := Fin.ext hrk; by_cases hsk : s.1 = k
          · obtain rfl : s = ⟨k, k_lt_2k⟩ := Fin.ext hsk; simp
          · have h7s := h7 ⟨s.1 - k, by omega⟩ (by dsimp; omega)
            rw [show (⟨k + (s.1 - k), _⟩ : Fin (2 * k)) = s from Fin.ext (by dsimp; omega)] at h7s
            simp [hs, hsk, h7s]
        · simp only [hr, hs, hrk, ↓reduceDIte]; congr 2 <;> ext <;> dsimp <;> omega
  right_inv p := by
    rcases p with ⟨α, c, b₀, b₁, d₁, d₂, δₖ, d₃⟩
    have hsub : ∀ r : Fin (k - 1), (⟨k + r.1 + 1 - k - 1, by omega⟩ : Fin (k - 1)) = r :=
      fun r ↦ Fin.ext (by dsimp; omega)
    simp only [Prod.mk.injEq, mat, LinearMap.toMatrix_toLin, locParamMatrix, Matrix.of_apply]
    refine ⟨funext fun x ↦ dite_eq_left (Nat.lt_succ_iff.mp x.2.2), funext fun s ↦ by simp [s.2],
      funext fun _ ↦ by simp, funext fun r ↦ by
        have := r.2; simp [show k + r.1 + 1 ≠ k by omega, show k ≤ k + r.1 + 1 by omega, hsub r],
      Matrix.ext fun r _ ↦ by have := r.2; simp [succ_lt_k r], Matrix.ext fun _ _ ↦ by simp,
      by simp, Matrix.ext fun r _ ↦ by
        have := r.2; simp [show ¬ k + r.1 + 1 < k by omega, show k + r.1 + 1 ≠ k by omega, hsub r]⟩

/-- Dimension of the local-automorphism submodule `locAutSubmodule K m k`:
`m * (m + 1) / 2 + 3 * k ^ 2 + 2 * k`. -/
theorem finrank_locAutSubmodule :
    Module.finrank K (locAutSubmodule K m k) = m * (m + 1) / 2 + 3 * k ^ 2 + 2 * k := by
  have hk := one_le_k (k := k); rw [(locAutParamEquiv (K := K) (m := m) (k := k)).finrank_eq]
  simp only [Module.finrank_prod, Module.finrank_pi, Module.finrank_matrix,
    Fintype.card_sigma, Fintype.card_fin, Module.finrank_self, mul_one]
  have hsum : (∑ j : Fin m, (j.1 + 1)) = m * (m + 1) / 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun j ↦ j + 1) m, ← add_zero (∑ j ∈ Finset.range m, (j + 1)),
      ← Finset.sum_range_succ' (fun j ↦ j) m, Finset.sum_range_id, Nat.add_sub_cancel, mul_comm]
  rw [hsum, show 3 * k ^ 2 = (k - 1) * k + k + k * k + ((k - 1) * k + k) by zify [hk]; ring]; omega

/-- Polynomial identity matching `2 * dim LocAut(μ₂) = n² + 10k² - 4kn + n + 2k` with
`n = m + 2k`. -/
theorem two_mul_finrank_locAutSubmodule :
    2 * Module.finrank K (locAutSubmodule K m k) + 4 * k * (m + 2 * k) =
      (m + 2 * k) ^ 2 + 10 * k ^ 2 + (m + 2 * k) + 2 * k := by
  rw [finrank_locAutSubmodule (K := K) (m := m) (k := k)]
  linear_combination Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd

/-- The doubled source dimension formula `n² + 10k² - 4kn + n + 2k + 4` exceeds `2 * dim
LocAut(μ₂)` by `4`. -/
theorem finrank_locAutSubmodule_ne_source :
    2 * Module.finrank K (locAutSubmodule K m k) + 4 * k * (m + 2 * k) ≠
      (m + 2 * k) ^ 2 + 10 * k ^ 2 + (m + 2 * k) + 2 * k + 4 := by
  rw [two_mul_finrank_locAutSubmodule]; omega

/-- Over an algebraically closed field `K`, the linear span of local automorphisms of `Mu2 K m k`
has dimension `m * (m + 1) / 2 + 3 * k ^ 2 + 2 * k`. -/
theorem finrank_span_isLocalAutomorphism [IsAlgClosed K] :
    Module.finrank K (Submodule.span K
      {Δ : Mu2 K m k →ₗ[K] Mu2 K m k | IsLocalAutomorphism K (Mu2 K m k) Δ}) =
      m * (m + 1) / 2 + 3 * k ^ 2 + 2 * k := by
  rw [span_isLocalAutomorphism_eq_locAutSubmodule, finrank_locAutSubmodule]

/-- Strict dimension inequality `dim Aut(μ₂) < dim LocAut(μ₂)` over any field `K`
(`4 ≤ m`, `1 ≤ k`). -/
theorem finrank_autParam_lt_finrank_locAutSubmodule :
    Module.finrank K (AutParam K m k) < Module.finrank K (locAutSubmodule K m k) := by
  have hm := four_le_m (m := m); have hk := one_le_k (k := k)
  rw [finrank_autParam K m k, finrank_locAutSubmodule]
  have := Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd; nlinarith

end ProperAndDimension

end Mu2

end Papers.arxiv_2306_11111
