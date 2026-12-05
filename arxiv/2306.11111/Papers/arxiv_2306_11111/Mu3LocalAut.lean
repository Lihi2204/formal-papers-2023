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

public import Papers.arxiv_2306_11111.Mu3Aut
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

/-!
# Local Automorphisms of the $(2k+1)$-Filiform Leibniz Algebra $\mu_3$

Complete characterization, dimension computation, proper local automorphism witness, and source
errata verification for the $(m + 2k)$-dimensional naturally graded non-Lie $(2k + 1)$-filiform
right Leibniz algebra $\mu_3$ ($m = n - 2k \ge 5$) over an arbitrary field `K`, proved under
standard Lean axioms.

## Main declarations (`Papers.arxiv_2306_11111.Mu3`)

- `locBlock22₁`, `locBlock22₂`, `locBlock22₃` (`locBlock22₁_def`, `locBlock22₂_def`,
  `locBlock22₃_def`), `IsLocAutMatrixForm`, `locAutSubmodule`, `id_mem_locAutSubmodule`,
  `bijective_iff_diag_isUnit`, `isLocalAutomorphism_iff`: corrected Theorem 4.3 over any `K`.
- `thm4_3_zero_counterexample`, `thm4_3_literal_rows_counterexample`: counterexamples for
  omitted invertibility and misplaced $\Delta_{2,1}$ row support.
- `properLocalAut`, `properLocalAut_isProperLocalAut`,
  `span_isLocalAutomorphism_eq_locAutSubmodule`, `LocAutParam`, `locAutMatrix`,
  `locAutLinearEquiv`, `finrank_locAutSubmodule_eq`, `finrank_locAutSubmodule`,
  `finrank_autParam_lt_finrank_locAutSubmodule`: Remark 4.5 and Corollary 4.6 for $\mu_3$.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`): Theorem 4.3 (`\label{sec1.4.4}`,
  lines 620--647), Remark 4.5 (`\label{remsec 1.4.2}`, lines 686--694), Corollary 4.6 (696--701).

## Formalization Notes

- In Theorem 4.3 (`\label{sec1.4.4}`, lines 620--647, `main.tex`),
  $\Delta_{1,1}$ is printed upper- instead of lower-triangular ($i \le j$), cols $2, 3$ of
  $\Delta_{2,1}$ sit in rows $n - 2k + 1 \dots n - k$ instead of $n - k + 1 \dots n$,
  $\Delta_{2,2}^{(2)}$ prints an empty range, and $\det \Delta \neq 0$ is omitted
  (`thm4_3_zero_counterexample`, `thm4_3_literal_rows_counterexample`).
-/

public section

universe u

namespace Papers.arxiv_2306_11111

namespace Mu3

open RightLeibnizAlgebra

private abbrev Mat (R : Type u) (m k : ℕ) :=
  Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R
private abbrev EndMu3 (R : Type u) (m k : ℕ) [CommRing R] := Mu3 R m k →ₗ[R] Mu3 R m k

section MatrixForm

variable {R : Type u} {m k : ℕ}

/-- Top-left `k × k` subblock of the `(2, 2)` block of an endomorphism matrix on `Mu3 R m k`. -/
def locBlock22₁ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)

/-- Bottom-left `k × k` subblock of the `(2, 2)` block of an endomorphism matrix on
`Mu3 R m k`. -/
def locBlock22₂ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)

/-- Bottom-right `k × k` subblock of the `(2, 2)` block of an endomorphism matrix on
`Mu3 R m k`. -/
def locBlock22₃ (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    Matrix (Fin k) (Fin k) R :=
  Matrix.of fun r s ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩)

theorem locBlock22₁_def (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₁ M = Matrix.of fun r s ↦
      M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by rfl

theorem locBlock22₂_def (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₂ M = Matrix.of fun r s ↦
      M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by rfl

theorem locBlock22₃_def (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₃ M = Matrix.of fun r s ↦
      M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) := by rfl

@[simp] theorem locBlock22₁_apply
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) (r s : Fin k) :
    locBlock22₁ M r s = M (Sum.inr ⟨r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by rfl

@[simp] theorem locBlock22₂_apply
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) (r s : Fin k) :
    locBlock22₂ M r s = M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) := by rfl

@[simp] theorem locBlock22₃_apply
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) (r s : Fin k) :
    locBlock22₃ M r s = M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inr ⟨k + s.1, by omega⟩) := by rfl

@[simp] theorem locBlock22₁_one [Zero R] [One R] :
    locBlock22₁ (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) = 1 := by
  ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs, Fin.ext_iff, Fin.val_ne_of_ne]

@[simp] theorem locBlock22₃_one [Zero R] [One R] :
    locBlock22₃ (1 : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) = 1 := by
  ext r s; by_cases hrs : r = s <;> simp [Matrix.one_apply, hrs, Fin.ext_iff, Fin.val_ne_of_ne]

@[simp] theorem locBlock22₁_add [Add R]
    (M N : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₁ (M + N) = locBlock22₁ M + locBlock22₁ N := by rfl

@[simp] theorem locBlock22₃_add [Add R]
    (M N : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₃ (M + N) = locBlock22₃ M + locBlock22₃ N := by rfl

@[simp] theorem locBlock22₁_smul [SMul R R] (c : R)
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₁ (c • M) = c • locBlock22₁ M := by rfl

@[simp] theorem locBlock22₃_smul [SMul R R] (c : R)
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    locBlock22₃ (c • M) = c • locBlock22₃ M := by rfl

/-- Corrected matrix sparsity and linear relations characterizing local automorphisms of
`Mu3 R m k` (prior to invertibility). -/
def IsLocAutMatrixForm [AddCommMonoid R] [Fact (5 ≤ m)]
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) : Prop :=
  (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
    M (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
        (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) =
      M (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩)
          (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) +
        M (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
          (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) ∧
    (∀ i : Fin m, 2 ≤ i.1 → i.1 < m - 1 →
      M (Sum.inl i) (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) =
        M (Sum.inl i) (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)) ∧
    (∀ r : Fin (2 * k), ∀ i : Fin m, 3 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
    (∀ r : Fin (2 * k), r.1 < k →
      M (Sum.inr r) (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) = 0) ∧
    (∀ r : Fin (2 * k), r.1 < k →
      M (Sum.inr r) (Sum.inl ⟨2, by have : 5 ≤ m := Fact.out; omega⟩) = 0) ∧
    (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
      M (Sum.inl j) (Sum.inr s) = 0) ∧
    (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0)

theorem isLocAutMatrixForm_iff [AddCommMonoid R] [Fact (5 ≤ m)]
    (M : Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) R) :
    IsLocAutMatrixForm M ↔
      (∀ j i : Fin m, j.1 < i.1 → M (Sum.inl j) (Sum.inl i) = 0) ∧
        M (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
            (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) =
          M (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩)
              (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) +
            M (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)
              (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) ∧
        (∀ i : Fin m, 2 ≤ i.1 → i.1 < m - 1 →
          M (Sum.inl i) (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) =
            M (Sum.inl i) (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩)) ∧
        (∀ r : Fin (2 * k), ∀ i : Fin m, 3 ≤ i.1 → M (Sum.inr r) (Sum.inl i) = 0) ∧
        (∀ r : Fin (2 * k), r.1 < k →
          M (Sum.inr r) (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) = 0) ∧
        (∀ r : Fin (2 * k), r.1 < k →
          M (Sum.inr r) (Sum.inl ⟨2, by have : 5 ≤ m := Fact.out; omega⟩) = 0) ∧
        (∀ j : Fin m, ∀ s : Fin (2 * k), ¬ (j.1 = m - 1 ∧ s.1 < k) →
          M (Sum.inl j) (Sum.inr s) = 0) ∧
        (∀ r s : Fin (2 * k), r.1 < k → k ≤ s.1 → M (Sum.inr r) (Sum.inr s) = 0) :=
  Iff.rfl

private theorem autMatrix_isLocAutMatrixForm [CommRing R] [Fact (5 ≤ m)]
    (a : Fin m → R) (β : R) (b₁ : Fin (2 * k) → R) (b₂ c : Fin k → R)
    (d₁ d₂ : Matrix (Fin k) (Fin k) R) : IsLocAutMatrixForm (autMatrix a β b₁ b₂ c d₁ d₂) := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨fun j i hji ↦ by simp only [autMatrix_inl_inl]; split_ifs <;> first | rfl | omega,
    by simp [autMatrix_inl_inl],
    fun i _ him ↦ by simp [autMatrix_inl_inl, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, him],
    fun r i hi ↦ by simp [autMatrix_inr_inl, show i.1 ≠ 0 by omega,
      show ¬ (i.1 = 1 ∧ k ≤ r.1) by omega, show ¬ (i.1 = 2 ∧ k ≤ r.1) by omega],
    fun r hr ↦ by simp [autMatrix_inr_inl, show ¬ k ≤ r.1 by omega],
    fun r hr ↦ by simp [autMatrix_inr_inl, show ¬ k ≤ r.1 by omega],
    fun j s hjs ↦ by simp [autMatrix_inl_inr, hjs],
    fun r s hr hs ↦ by simp [autMatrix_inr_inr, hr, show ¬ s.1 < k by omega]⟩

/-- The `R`-submodule of `Mu3 R m k →ₗ[R] Mu3 R m k` cut out by `IsLocAutMatrixForm`. -/
def locAutSubmodule (R : Type u) [CommRing R] (m k : ℕ) [Fact (5 ≤ m)] :
    Submodule R (Mu3 R m k →ₗ[R] Mu3 R m k) where
  carrier := {Δ | IsLocAutMatrixForm (LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
    (basis (R := R) (m := m) (k := k)) Δ)}
  zero_mem' := by simp [IsLocAutMatrixForm]
  add_mem' h₁ h₂ := by
    simp only [Set.mem_ofPred_eq, map_add] at h₁ h₂ ⊢
    exact ⟨fun j i h ↦ by simp [h₁.1 j i h, h₂.1 j i h],
      by simp only [Matrix.add_apply, h₁.2.1, h₂.2.1]; abel,
      fun i h2 hm ↦ by simp [h₁.2.2.1 i h2 hm, h₂.2.2.1 i h2 hm],
      fun r i h ↦ by simp [h₁.2.2.2.1 r i h, h₂.2.2.2.1 r i h],
      fun r h ↦ by simp [h₁.2.2.2.2.1 r h, h₂.2.2.2.2.1 r h],
      fun r h ↦ by simp [h₁.2.2.2.2.2.1 r h, h₂.2.2.2.2.2.1 r h],
      fun j s h ↦ by simp [h₁.2.2.2.2.2.2.1 j s h, h₂.2.2.2.2.2.2.1 j s h],
      fun r s hr hs ↦ by simp [h₁.2.2.2.2.2.2.2 r s hr hs, h₂.2.2.2.2.2.2.2 r s hr hs]⟩
  smul_mem' c _ h := by
    simp only [Set.mem_ofPred_eq, map_smul] at h ⊢
    exact ⟨fun j i hij ↦ by simp [h.1 j i hij], by simp [h.2.1, mul_add],
      fun i h2 hm ↦ by simp [h.2.2.1 i h2 hm], fun r i hi ↦ by simp [h.2.2.2.1 r i hi],
      fun r hr ↦ by simp [h.2.2.2.2.1 r hr], fun r hr ↦ by simp [h.2.2.2.2.2.1 r hr],
      fun j s hjs ↦ by simp [h.2.2.2.2.2.2.1 j s hjs],
      fun r s hr hs ↦ by simp [h.2.2.2.2.2.2.2 r s hr hs]⟩

@[simp] theorem mem_locAutSubmodule_iff [CommRing R] [Fact (5 ≤ m)]
    {Δ : Mu3 R m k →ₗ[R] Mu3 R m k} :
    Δ ∈ locAutSubmodule R m k ↔
      IsLocAutMatrixForm (LinearMap.toMatrix (basis (R := R) (m := m) (k := k))
        (basis (R := R) (m := m) (k := k)) Δ) := by rfl

/-- The identity map lies in `locAutSubmodule R m k`. -/
theorem id_mem_locAutSubmodule [CommRing R] [Fact (5 ≤ m)] :
    (LinearMap.id : Mu3 R m k →ₗ[R] Mu3 R m k) ∈ locAutSubmodule R m k := by
  have hm : 5 ≤ m := Fact.out; rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_id]
  exact ⟨fun j i h ↦ by simp [Fin.ext_iff, h.ne], by simp,
    fun i _ _ ↦ by simp [Fin.ext_iff, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega],
    fun _ _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ ↦ by simp, fun _ _ _ ↦ by simp,
    fun r s hr hs ↦ by simp [Fin.ext_iff, show r.1 ≠ s.1 by omega]⟩

end MatrixForm

section Helpers

variable {R : Type u} {m k : ℕ}

private def natAt {α : Type*} [Zero α] {m : ℕ} (v : Fin m → α) (i : ℕ) : α :=
  if hi : i < m then v ⟨i, hi⟩ else 0
@[simp] private theorem natAt_lt {α : Type*} [Zero α] {m : ℕ} (v : Fin m → α) {i : ℕ}
    (hi : i < m) : natAt v i = v ⟨i, hi⟩ := by simp [natAt, hi]
private theorem natAt_fin {α : Type*} [Zero α] {m : ℕ} (v : Fin m → α) (i : Fin m) :
    natAt v i.1 = v i := by simp [natAt, i.2]

private theorem f_eq_of_lt_ge {y z : Mu3 R m k}
    (hlt : ∀ r : Fin k, y.f ⟨r.1, by omega⟩ = z.f ⟨r.1, by omega⟩)
    (hge : ∀ u : Fin k, y.f ⟨k + u.1, by omega⟩ = z.f ⟨k + u.1, by omega⟩) : y.f = z.f :=
  funext fun t ↦ if htk : t.1 < k then hlt ⟨t.1, htk⟩ else
    (Fin.ext (by dsimp; omega) : (⟨k + (t.1 - k), by omega⟩ : Fin (2 * k)) = t) ▸
      hge ⟨t.1 - k, by omega⟩

private theorem sum_smul_eVec_e [CommRing R] {n : ℕ} (hn : n ≤ m) (w : Fin n → R) (j : Fin n) :
    (∑ i : Fin n, w i • eVec ⟨i.1, by omega⟩ : Mu3 R m k).e ⟨j.1, by omega⟩ = w j := by
  simp only [sum_e, smul_e, Pi.smul_apply, smul_eq_mul, eVec_e, Pi.single_apply, Fin.ext_iff]
  rw [Finset.sum_eq_single j (fun b _ hb ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext h.symm) hb, mul_zero]) (by simp)]; simp

private theorem sum_smul_fVec_f [CommRing R] (off : ℕ) (hoff : off + k ≤ 2 * k) (w : Fin k → R)
    (r : Fin k) : (∑ s : Fin k, w s • fVec ⟨off + s.1, by omega⟩ : Mu3 R m k).f
      ⟨off + r.1, by omega⟩ = w r := by
  simp only [sum_f, smul_f, Pi.smul_apply, smul_eq_mul, fVec_f, Pi.single_apply, Fin.ext_iff]
  rw [Finset.sum_eq_single r (fun b _ hb ↦ by
    rw [ite_eq_right_iff.mpr fun h ↦ absurd (Fin.ext (by omega)) hb, mul_zero]) (by simp)]; simp

private theorem toMatrix_inl_inl [CommRing R] (Δ : EndMu3 R m k) (j i : Fin m) :
    LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl i) = (Δ (eVec i)).e j := by
  simp [LinearMap.toMatrix_apply]
private theorem toMatrix_inr_inl [CommRing R] (Δ : EndMu3 R m k) (r : Fin (2 * k)) (i : Fin m) :
    LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inl i) = (Δ (eVec i)).f r := by
  simp [LinearMap.toMatrix_apply]
private theorem toMatrix_inl_inr [CommRing R] (Δ : EndMu3 R m k) (j : Fin m) (s : Fin (2 * k)) :
    LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inr s) = (Δ (fVec s)).e j := by
  simp [LinearMap.toMatrix_apply]
private theorem toMatrix_inr_inr [CommRing R] (Δ : EndMu3 R m k) (r s : Fin (2 * k)) :
    LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inr s) = (Δ (fVec s)).f r := by
  simp [LinearMap.toMatrix_apply]

private theorem delta_e_eq [CommRing R] (Δ : EndMu3 R m k) (x : Mu3 R m k) (j : Fin m) :
    (Δ x).e j = ∑ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl i) * x.e i +
      ∑ s : Fin (2 * k), LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inr s) * x.f s := by
  conv_lhs => rw [eq_sum_eVec_add_sum_fVec x]
  simp only [map_add, map_sum, map_smul, add_e, sum_e, smul_e, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, toMatrix_inl_inl, toMatrix_inl_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem delta_f_eq [CommRing R] (Δ : EndMu3 R m k) (x : Mu3 R m k) (r : Fin (2 * k)) :
    (Δ x).f r = ∑ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inl i) * x.e i +
      ∑ s : Fin (2 * k), LinearMap.toMatrix basis basis Δ (Sum.inr r) (Sum.inr s) * x.f s := by
  conv_lhs => rw [eq_sum_eVec_add_sum_fVec x]
  simp only [map_add, map_sum, map_smul, add_f, sum_f, smul_f, Pi.add_apply, Pi.smul_apply,
    smul_eq_mul, toMatrix_inr_inl, toMatrix_inr_inr]
  congr 1 <;> exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _

private theorem sum_fin_two_mul {α : Type*} [AddCommMonoid α] (k : ℕ) (g : Fin (2 * k) → α) :
    ∑ s : Fin (2 * k), g s =
      ∑ s : Fin k, g ⟨s.1, by omega⟩ + ∑ s : Fin k, g ⟨k + s.1, by omega⟩ := by
  rw [← Equiv.sum_comp (finCongr (by omega : k + k = 2 * k)) g, Fin.sum_univ_add]; rfl

private theorem sum_fin_range_eq_of_ge {α : Type*} [AddCommMonoid α] {m k₀ : ℕ}
    (hk : k₀ ≤ m) (g : Fin m → α) (hhi : ∀ i : Fin m, k₀ ≤ i.1 → g i = 0) :
    ∑ i : Fin m, g i = ∑ i ∈ Finset.range k₀, natAt g i := by
  have h0 : ∑ i : Fin m, g i = ∑ i ∈ Finset.range m, natAt g i := by
    rw [← Fin.sum_univ_eq_sum_range (natAt g)]; exact Finset.sum_congr rfl fun i _ ↦ by simp
  have hzero : ∑ i ∈ Finset.Ico k₀ m, natAt g i = 0 := Finset.sum_eq_zero fun i hi ↦ by
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi; rw [natAt_lt g hi2, hhi ⟨i, hi2⟩ hi1]
  rw [h0, ← Finset.sum_range_add_sum_Ico (natAt g) hk, hzero, add_zero]

private theorem sum_fin_split_of_ge_two {α : Type*} [AddCommMonoid α] {m : ℕ}
    (hm : 5 ≤ m) {j : Fin m} (hj : 2 ≤ j.1) (g : Fin m → α)
    (hhi : ∀ i : Fin m, j.1 < i.1 → g i = 0) :
    ∑ i : Fin m, g i =
      g ⟨0, by omega⟩ + g ⟨1, by omega⟩ + (∑ i ∈ Finset.Ico 2 j.1, natAt g i) + g j := by
  rw [sum_fin_range_eq_of_ge (k₀ := j.1 + 1) (by have := j.2; omega) g fun i hi ↦
      hhi i (by omega), Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico (natAt g) hj,
    Finset.sum_range_succ, Finset.sum_range_one, natAt_lt g (by omega : 0 < m),
    natAt_lt g (by omega : 1 < m), natAt_fin]

end Helpers

section CoordinateFormulas

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

private theorem sum_inr_e_zero (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k) {j : Fin m}
    (hj : j.1 < m - 1) :
    ∑ s : Fin (2 * k), LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inr s) * x.f s = 0 :=
  Finset.sum_eq_zero fun s _ ↦ by rw [hM.2.2.2.2.2.2.1 j s (by omega), zero_mul]

private theorem mat_e_zero (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k)
    (hm : 5 ≤ m := Fact.out) : (Δ x).e ⟨0, by omega⟩ =
    LinearMap.toMatrix basis basis Δ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨0, by omega⟩ := by
  rw [delta_e_eq, sum_inr_e_zero Δ hM x (by dsimp; omega), add_zero]
  exact Finset.sum_eq_single (⟨0, by omega⟩ : Fin m) (fun i _ hi ↦ by
    rw [hM.1 ⟨0, by omega⟩ i (Nat.pos_of_ne_zero (Fin.val_ne_of_ne hi)), zero_mul]) (by simp)

private theorem mat_e_one (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k)
    (hm : 5 ≤ m := Fact.out) : (Δ x).e ⟨1, by omega⟩ =
    LinearMap.toMatrix basis basis Δ (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨0, by omega⟩ + LinearMap.toMatrix basis basis Δ (Sum.inl ⟨1, by omega⟩)
      (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ := by
  rw [delta_e_eq, sum_inr_e_zero Δ hM x (by dsimp; omega), add_zero, sum_fin_range_eq_of_ge
      (k₀ := 2) (by omega) _ fun i hi ↦ by rw [hM.1 ⟨1, by omega⟩ i (by dsimp; omega), zero_mul],
    Finset.sum_range_succ, Finset.sum_range_one, natAt_lt _ (by omega : 0 < m),
    natAt_lt _ (by omega : 1 < m)]

private theorem mat_e_mid (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k) {j : Fin m}
    (hj2 : 2 ≤ j.1) (hjm : j.1 < m - 1) (hm : 5 ≤ m := Fact.out) : (Δ x).e j =
    LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl ⟨0, by omega⟩) *
      (x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩) + (∑ i ∈ Finset.Ico 2 j.1,
        natAt (fun i ↦ LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl i) * x.e i) i) +
      LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl j) * x.e j := by
  rw [delta_e_eq, sum_inr_e_zero Δ hM x hjm, add_zero,
    sum_fin_split_of_ge_two hm hj2 _ fun i hji ↦ by rw [hM.1 j i hji, zero_mul],
    ← hM.2.2.1 j hj2 hjm]; ring

private theorem mat_e_last (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k)
    (hm : 5 ≤ m := Fact.out) : (Δ x).e ⟨m - 1, by omega⟩ =
    LinearMap.toMatrix basis basis Δ (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨0, by omega⟩ + LinearMap.toMatrix basis basis Δ (Sum.inl ⟨m - 1, by omega⟩)
      (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ + (∑ i ∈ Finset.Ico 2 (m - 1), natAt (fun i ↦
        LinearMap.toMatrix basis basis Δ (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl i) * x.e i) i) +
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl ⟨m - 1, by omega⟩) *
        x.e ⟨m - 1, by omega⟩ + ∑ s : Fin k, LinearMap.toMatrix basis basis Δ
        (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩) * x.f ⟨s.1, by omega⟩ := by
  rw [delta_e_eq, sum_fin_split_of_ge_two hm (by dsimp; omega : 2 ≤ (⟨m - 1, by omega⟩ : Fin m).1)
    _ fun i hji ↦ by have := i.2; dsimp at hji; omega]
  congr 1; rw [sum_fin_two_mul, add_eq_left]
  exact Finset.sum_eq_zero fun s _ ↦ by
    rw [hM.2.2.2.2.2.2.1 ⟨m - 1, by omega⟩ ⟨k + s.1, by omega⟩ (by dsimp; omega), zero_mul]

private theorem mat_f_lt (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k) (r : Fin k)
    (hm : 5 ≤ m := Fact.out) : (Δ x).f ⟨r.1, by omega⟩ =
    LinearMap.toMatrix basis basis Δ (Sum.inr ⟨r.1, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨0, by omega⟩ +
    ∑ s : Fin k, locBlock22₁ (LinearMap.toMatrix basis basis Δ) r s * x.f ⟨s.1, by omega⟩ := by
  have hzero : (∑ s : Fin k, LinearMap.toMatrix basis basis Δ (Sum.inr ⟨r.1, by omega⟩)
      (Sum.inr ⟨k + s.1, by omega⟩) * x.f ⟨k + s.1, by omega⟩) = 0 :=
    Finset.sum_eq_zero fun s _ ↦ by
      rw [hM.2.2.2.2.2.2.2 ⟨r.1, by omega⟩ ⟨k + s.1, by omega⟩ r.2 (by dsimp; omega), zero_mul]
  rw [delta_f_eq, Finset.sum_eq_single (⟨0, by omega⟩ : Fin m) (fun i _ hi ↦ by
      have hi0 : i.1 ≠ 0 := fun h ↦ hi (Fin.ext h)
      rcases (by omega : i.1 = 1 ∨ i.1 = 2 ∨ 3 ≤ i.1) with h1 | h2 | h3
      · rw [show i = ⟨1, by omega⟩ from Fin.ext h1, hM.2.2.2.2.1 ⟨r.1, by omega⟩ r.2, zero_mul]
      · rw [show i = ⟨2, by omega⟩ from Fin.ext h2, hM.2.2.2.2.2.1 ⟨r.1, by omega⟩ r.2, zero_mul]
      · rw [hM.2.2.2.1 ⟨r.1, by omega⟩ i h3, zero_mul]) (by simp),
    sum_fin_two_mul, hzero, add_zero]; rfl

private theorem mat_f_ge (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (x : Mu3 K m k) (u : Fin k)
    (hm : 5 ≤ m := Fact.out) : (Δ x).f ⟨k + u.1, by omega⟩ =
    LinearMap.toMatrix basis basis Δ (Sum.inr ⟨k + u.1, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨0, by omega⟩ + LinearMap.toMatrix basis basis Δ (Sum.inr ⟨k + u.1, by omega⟩)
      (Sum.inl ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ + LinearMap.toMatrix basis basis Δ
      (Sum.inr ⟨k + u.1, by omega⟩) (Sum.inl ⟨2, by omega⟩) * x.e ⟨2, by omega⟩ +
      ∑ s : Fin k, locBlock22₂ (LinearMap.toMatrix basis basis Δ) u s * x.f ⟨s.1, by omega⟩ +
      ∑ s : Fin k, locBlock22₃ (LinearMap.toMatrix basis basis Δ) u s *
        x.f ⟨k + s.1, by omega⟩ := by
  rw [delta_f_eq, sum_fin_range_eq_of_ge (k₀ := 3) (by omega) _ fun i hi ↦ by
      rw [hM.2.2.2.1 ⟨k + u.1, by omega⟩ i hi, zero_mul],
    Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one,
    natAt_lt _ (by omega : 0 < m), natAt_lt _ (by omega : 1 < m), natAt_lt _ (by omega : 2 < m),
    sum_fin_two_mul]; simp only [locBlock22₂_apply, locBlock22₃_apply]; ring

private theorem autLinearMap_e_congr (a : Fin m → K) (β : K) (b₁ b₁' : Fin (2 * k) → K)
    (b₂ b₂' c : Fin k → K) (d₁ d₁' d₂ d₂' : Matrix (Fin k) (Fin k) K) (x : Mu3 K m k) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e = (autLinearMap a β b₁' b₂' c d₁' d₂' x).e := by
  ext j; simp [autLinearMap_e]

variable (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K) (b₂ c : Fin k → K)
  (d₁ d₂ : Matrix (Fin k) (Fin k) K)

private theorem autLinearMap_form :
    IsLocAutMatrixForm (LinearMap.toMatrix basis basis (autLinearMap a β b₁ b₂ c d₁ d₂)) :=
  (toMatrix_autLinearMap a β b₁ b₂ c d₁ d₂).symm ▸ autMatrix_isLocAutMatrixForm a β b₁ b₂ c d₁ d₂

private theorem autLinearMap_e_zero (x : Mu3 K m k) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e ⟨0, by omega⟩ = a ⟨0, by omega⟩ * x.e ⟨0, by omega⟩ := by
  simpa [toMatrix_autLinearMap] using mat_e_zero _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x

private theorem autLinearMap_e_one (x : Mu3 K m k) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e ⟨1, by omega⟩ = a ⟨1, by omega⟩ * x.e ⟨0, by omega⟩ +
      (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) * x.e ⟨1, by omega⟩ := by
  simpa [toMatrix_autLinearMap] using mat_e_one _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x

private theorem autMatrix_ico_sum (x : Mu3 K m k) (j : Fin m) (hm : 5 ≤ m := Fact.out) :
    ∑ i ∈ Finset.Ico 2 j.1,
      natAt (fun i ↦ autMatrix a β b₁ b₂ c d₁ d₂ (Sum.inl j) (Sum.inl i) * x.e i) i =
    ∑ i ∈ Finset.Ico 2 j.1, a ⟨0, by omega⟩ ^ (i - 1) * natAt a (j.1 - i + 1) * natAt x.e i :=
  Finset.sum_congr rfl fun i hi ↦ by
    obtain ⟨_, hij⟩ := Finset.mem_Ico.mp hi; have hjm := j.2; have him : i < m := by omega
    simp [him, show i ≠ 0 by omega, show i ≠ 1 by omega, show ¬ j < ⟨i, him⟩ from
      not_lt.mpr (by simpa [Fin.le_def] using hij.le), show j.1 ≠ i by omega,
      show j.1 - i + 1 < m by omega]

private theorem autLinearMap_e_mid (x : Mu3 K m k) {j : Fin m} (hj2 : 2 ≤ j.1)
    (hjm : j.1 < m - 1) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e j = a j * (x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩) +
      (∑ i ∈ Finset.Ico 2 j.1, a ⟨0, by omega⟩ ^ (i - 1) * natAt a (j.1 - i + 1) * natAt x.e i) +
      a ⟨0, by omega⟩ ^ (j.1 - 1) * (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) * x.e j := by
  rw [mat_e_mid _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x hj2 hjm, toMatrix_autLinearMap,
    autMatrix_ico_sum]; simp [show j.1 ≠ 0 by omega, show j.1 ≠ 1 by omega]

private theorem autLinearMap_e_last (x : Mu3 K m k) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).e ⟨m - 1, by omega⟩ =
      a ⟨m - 1, by omega⟩ * x.e ⟨0, by omega⟩ + β * x.e ⟨1, by omega⟩ +
        (∑ i ∈ Finset.Ico 2 (m - 1),
          a ⟨0, by omega⟩ ^ (i - 1) * natAt a ((m - 1) - i + 1) * natAt x.e i) +
        a ⟨0, by omega⟩ ^ (m - 2) * (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) *
          x.e ⟨m - 1, by omega⟩ + ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ := by
  rw [mat_e_last _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x, toMatrix_autLinearMap,
    autMatrix_ico_sum a β b₁ b₂ c d₁ d₂ x ⟨m - 1, by omega⟩]
  simp [show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega, show m - 1 - 1 = m - 2 by omega]

private theorem autLinearMap_f_lt (x : Mu3 K m k) (r : Fin k) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).f ⟨r.1, by omega⟩ =
      b₁ ⟨r.1, by omega⟩ * x.e ⟨0, by omega⟩ + ∑ s : Fin k, d₁ r s * x.f ⟨s.1, by omega⟩ := by
  rw [mat_f_lt _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x r, toMatrix_autLinearMap]
  simp [locBlock22₁_apply, r.2]

private theorem autLinearMap_f_ge (x : Mu3 K m k) (u : Fin k) (hm : 5 ≤ m := Fact.out) :
    (autLinearMap a β b₁ b₂ c d₁ d₂ x).f ⟨k + u.1, by omega⟩ =
      b₁ ⟨k + u.1, by omega⟩ * x.e ⟨0, by omega⟩ + b₂ u * x.e ⟨1, by omega⟩ +
        (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) * b₁ ⟨u.1, by omega⟩ * x.e ⟨2, by omega⟩ +
        ∑ s : Fin k, d₂ u s * x.f ⟨s.1, by omega⟩ +
        (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) * ∑ s : Fin k, d₁ u s * x.f ⟨k + s.1, by omega⟩ := by
  rw [mat_f_ge _ (autLinearMap_form a β b₁ b₂ c d₁ d₂) x u, toMatrix_autLinearMap, Finset.mul_sum]
  simp [locBlock22₂_apply, locBlock22₃_apply, Nat.not_lt.mpr (Nat.le_add_right k _),
    show (1 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega, mul_assoc]

end CoordinateFormulas

section Bijectivity

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

private theorem isUnit_mulVec_bijective {n : ℕ} (A : Matrix (Fin n) (Fin n) K) :
    IsUnit A ↔ Function.Bijective A.mulVec := by
  refine ⟨fun hA ↦ ⟨fun v w hvw ↦ ?_, fun w ↦ ?_⟩, fun hbij ↦ ?_⟩
  · obtain ⟨B, hBA⟩ := hA.exists_left_inv
    simpa [Matrix.mulVec_mulVec, hBA] using congrArg B.mulVec hvw
  · obtain ⟨C, hAC⟩ := hA.exists_right_inv
    exact ⟨C.mulVec w, by simp [Matrix.mulVec_mulVec, hAC]⟩
  · rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
    obtain ⟨v, hv_nz, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
    exact hv_nz (hbij.1 (hv0.trans (Matrix.mulVec_zero _).symm))

private theorem injective_of_diag_isUnit (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hdiag : ∀ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ)))
    (hd3 : IsUnit (locBlock22₃ (LinearMap.toMatrix basis basis Δ)))
    (hm : 5 ≤ m := Fact.out) : Function.Injective Δ := by
  rw [injective_iff_map_eq_zero]; intro x hx
  have hmul0 {A : Matrix (Fin k) (Fin k) K} (hA : IsUnit A) {v : Fin k → K}
      (hv : A.mulVec v = 0) : v = 0 :=
    ((isUnit_mulVec_bijective A).mp hA).1 (hv.trans (Matrix.mulVec_zero A).symm)
  have he_lt (j : ℕ) (hjm : j < m - 1) (hj : j < m) : x.e ⟨j, hj⟩ = 0 := by
    induction j using Nat.strong_induction_on with | ind j ih =>
    have hj_eq := congrFun (congrArg Mu3.e hx) ⟨j, hj⟩
    rw [delta_e_eq, sum_inr_e_zero Δ hM x (by dsimp; omega), add_zero, zero_e, Pi.zero_apply,
      Finset.sum_eq_single (⟨j, hj⟩ : Fin m) (fun i _ hi ↦ if hlt : i.1 < j then by
        rw [ih i.1 hlt (by omega) i.2, mul_zero]
      else by rw [hM.1 ⟨j, hj⟩ i (lt_of_le_of_ne (Nat.le_of_not_lt hlt)
        (Fin.val_ne_of_ne hi).symm), zero_mul]) (by simp)] at hj_eq
    exact (mul_eq_zero.mp hj_eq).resolve_left (hdiag ⟨j, hj⟩)
  have he0 : x.e ⟨0, by omega⟩ = 0 := he_lt 0 (by omega) (by omega)
  have hf_low (r : Fin k) : x.f ⟨r.1, by omega⟩ = 0 := congrFun (hmul0 hd1 <| funext fun i ↦ by
    have hi := congrFun (congrArg Mu3.f hx) ⟨i.1, by omega⟩
    rwa [mat_f_lt Δ hM x i, he0, mul_zero, zero_add, zero_f, Pi.zero_apply] at hi) r
  have he_last : x.e ⟨m - 1, by omega⟩ = 0 := by
    have hm1 := congrFun (congrArg Mu3.e hx) ⟨m - 1, by omega⟩
    rw [mat_e_last Δ hM x, he0, he_lt 1 (by omega) (by omega), Finset.sum_eq_zero fun i hi ↦ by
        have him := (Finset.mem_Ico.mp hi).2
        rw [natAt_lt _ (by omega : i < m), he_lt i him (by omega), mul_zero],
      Finset.sum_eq_zero fun s _ ↦ by rw [hf_low s, mul_zero]] at hm1
    simp only [zero_e, Pi.zero_apply, mul_zero, add_zero, zero_add] at hm1
    exact (mul_eq_zero.mp hm1).resolve_left (hdiag ⟨m - 1, by omega⟩)
  have he_all (i : Fin m) : x.e i = 0 := if him : i.1 < m - 1 then he_lt i.1 him i.2
    else (show i = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; have := i.2; omega)) ▸ he_last
  have hf_high (r : Fin k) : x.f ⟨k + r.1, by omega⟩ = 0 :=
    congrFun (hmul0 hd3 <| funext fun i ↦ by
      have hi := congrFun (congrArg Mu3.f hx) ⟨k + i.1, by omega⟩
      rw [mat_f_ge Δ hM x i, he_all, he_all, he_all,
        Finset.sum_eq_zero fun s _ ↦ by rw [hf_low s, mul_zero]] at hi
      simpa [Matrix.mulVec, dotProduct] using hi) r
  exact Mu3.ext (funext he_all) (f_eq_of_lt_ge hf_low hf_high)

private theorem diag_ne_zero_of_bijective (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hbij : Function.Bijective Δ) (i : Fin m) (hm : 5 ≤ m := Fact.out) :
    LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl i) ≠ 0 := by
  intro hii; by_cases him : i.1 = m - 1
  · have hzero : Δ (eVec i) = 0 := by
      ext t
      · rw [zero_e, Pi.zero_apply, ← toMatrix_inl_inl]
        exact if hti : t.1 < i.1 then hM.1 t i hti
          else (show t = i from Fin.ext (by have := t.2; omega)) ▸ hii
      · rw [zero_f, Pi.zero_apply, ← toMatrix_inr_inl]; exact hM.2.2.2.1 t i (by omega)
    have hc := congrFun (congrArg Mu3.e (hbij.1 (hzero.trans (map_zero Δ).symm))) i; simp at hc
  · have hil : i.1 < m - 1 := by have := i.2; omega
    let A : Matrix (Fin (i.1 + 1)) (Fin i.1) K := Matrix.of fun j t ↦
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨j.1, by omega⟩) (Sum.inl ⟨t.1, by omega⟩)
    have hsurj : Function.Surjective (Matrix.mulVecLin A) := fun w ↦ by
      obtain ⟨x, hx⟩ := hbij.2 (∑ j : Fin (i.1 + 1), w j • eVec ⟨j.1, by omega⟩)
      refine ⟨fun t ↦ x.e ⟨t.1, by omega⟩, funext fun j ↦ ?_⟩
      have hxj := (congrFun (congrArg Mu3.e hx) ⟨j.1, by omega⟩).trans
        (sum_smul_eVec_e (by omega) w j)
      rw [delta_e_eq, sum_inr_e_zero Δ hM x (by have := j.2; dsimp; omega), add_zero,
        sum_fin_range_eq_of_ge (k₀ := i.1) (by omega) _ fun t hti ↦ by
          rcases lt_or_eq_of_le (show j.1 ≤ t.1 by have := j.2; omega) with hlt | _
          · rw [hM.1 ⟨j.1, by omega⟩ t (Fin.lt_def.mpr hlt), zero_mul]
          · rw [show (⟨j.1, by omega⟩ : Fin m) = i from Fin.ext (by dsimp; omega),
              show t = i from Fin.ext (by omega), hii, zero_mul],
        ← Fin.sum_univ_eq_sum_range] at hxj; rw [← hxj]
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, A, Matrix.of_apply]
      exact Finset.sum_congr rfl fun t _ ↦ by rw [natAt_lt _ (by have := t.2; omega : t.1 < m)]
    have hle := LinearMap.finrank_le_finrank_of_surjective hsurj
    simp only [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hle; omega

private theorem isUnit_locBlock22₁_of_bijective (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) (hbij : Function.Bijective Δ)
    (hdiag0 : LinearMap.toMatrix basis basis Δ
      (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩)
      (Sum.inl ⟨0, by have : 5 ≤ m := Fact.out; omega⟩) ≠ 0)
    (hm : 5 ≤ m := Fact.out) : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ)) := by
  have hsurj : Function.Surjective (Matrix.mulVecLin
      (locBlock22₁ (LinearMap.toMatrix basis basis Δ))) := fun w ↦ by
    obtain ⟨x, hx⟩ := hbij.2 (∑ r : Fin k, w r • fVec ⟨r.1, by omega⟩)
    have hx0 : x.e ⟨0, by omega⟩ = 0 := by
      have h0 := congrFun (congrArg Mu3.e hx) ⟨0, by omega⟩
      rw [mat_e_zero Δ hM x, show (∑ r : Fin k, w r • fVec ⟨r.1, by omega⟩ : Mu3 K m k).e
        ⟨0, by omega⟩ = 0 by simp] at h0
      exact (mul_eq_zero.mp h0).resolve_left hdiag0
    refine ⟨fun s : Fin k ↦ x.f ⟨s.1, by omega⟩, funext fun r ↦ ?_⟩
    have hr := congrFun (congrArg Mu3.f hx) ⟨r.1, by omega⟩
    rw [mat_f_lt Δ hM x r, hx0, mul_zero, zero_add] at hr
    have hyr := sum_smul_fVec_f (R := K) (m := m) 0 (by omega) w r
    simp only [Nat.zero_add] at hyr; simpa [Matrix.mulVec, dotProduct] using hr.trans hyr
  exact (isUnit_mulVec_bijective _).mpr ⟨LinearMap.injective_iff_surjective.mpr hsurj, hsurj⟩

private theorem isUnit_locBlock22₃_of_bijective (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hbij : Function.Bijective Δ) : IsUnit (locBlock22₃ (LinearMap.toMatrix basis basis Δ)) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  obtain ⟨v, hv_nz, hv0⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hdet
  let x : Mu3 K m k := ∑ s : Fin k, v s • fVec ⟨k + s.1, by omega⟩
  have hxe (i : Fin m) : x.e i = 0 := by simp [x]
  have hxf_low (s : Fin k) : x.f ⟨s.1, by omega⟩ = 0 := by
    simp [x, Fin.ext_iff, show ∀ b : Fin k, s.1 ≠ k + b.1 by omega]
  have hxf_hi : ∀ s : Fin k, x.f ⟨k + s.1, by omega⟩ = v s := sum_smul_fVec_f k (by omega) v
  have hΔx : Δ x = 0 := by
    ext t
    · rw [zero_e, Pi.zero_apply, delta_e_eq,
        Finset.sum_eq_zero (fun i _ ↦ by rw [hxe i, mul_zero]), zero_add, sum_fin_two_mul,
        Finset.sum_eq_zero (fun s _ ↦ by rw [hxf_low s, mul_zero]),
        Finset.sum_eq_zero (fun s _ ↦ by
          rw [hM.2.2.2.2.2.2.1 t ⟨k + s.1, by omega⟩ (by dsimp; omega), zero_mul]), add_zero]
    · rw [zero_f, Pi.zero_apply]; by_cases htk : t.1 < k
      · rw [show t = ⟨t.1, by omega⟩ from rfl, mat_f_lt Δ hM x ⟨t.1, htk⟩, hxe, mul_zero,
          zero_add, Finset.sum_eq_zero fun s _ ↦ by rw [hxf_low s, mul_zero]]
      · rw [show t = ⟨k + (t.1 - k), by omega⟩ from Fin.ext (by dsimp; omega),
          mat_f_ge Δ hM x ⟨t.1 - k, by omega⟩, hxe, hxe, hxe,
          Finset.sum_eq_zero fun s _ ↦ by rw [hxf_low s, mul_zero]]
        simpa [Matrix.mulVec, dotProduct, hxf_hi] using congrFun hv0 ⟨t.1 - k, by omega⟩
  refine hv_nz (funext fun s ↦ ?_)
  have hs := congrFun (congrArg Mu3.f (hbij.1 (hΔx.trans (map_zero Δ).symm))) ⟨k + s.1, by omega⟩
  rwa [hxf_hi s, zero_f, Pi.zero_apply] at hs

/-- Inside `locAutSubmodule K m k`, a linear operator `Δ` is bijective if and only if its
`e`-block diagonal entries are nonzero and both `locBlock22₁` and `locBlock22₃` are invertible. -/
theorem bijective_iff_diag_isUnit {Δ : Mu3 K m k →ₗ[K] Mu3 K m k}
    (hΔ : Δ ∈ locAutSubmodule K m k) :
    Function.Bijective Δ ↔
      (∀ i : Fin m, LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ (Sum.inl i) (Sum.inl i) ≠ 0) ∧
        IsUnit (locBlock22₁ (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
          (basis (R := K) (m := m) (k := k)) Δ)) ∧
        IsUnit (locBlock22₃ (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
          (basis (R := K) (m := m) (k := k)) Δ)) := by
  have hm : 5 ≤ m := Fact.out
  have hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ) := mem_locAutSubmodule_iff.mp hΔ
  refine ⟨fun hbij ↦ ?_, fun ⟨hdiag, hd1, hd3⟩ ↦ ?_⟩
  · have hdiag := diag_ne_zero_of_bijective Δ hM hbij
    exact ⟨hdiag, isUnit_locBlock22₁_of_bijective Δ hM hbij (hdiag ⟨0, by omega⟩),
      isUnit_locBlock22₃_of_bijective Δ hM hbij⟩
  · have hinj := injective_of_diag_isUnit Δ hM hdiag hd1 hd3
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end Bijectivity

section LocalWitnessHelpers

variable {K : Type u} {m k : ℕ} [Field K]

private def solveACaseA (a0 a01 : K) (xe target : ℕ → K) : ℕ → K
  | j => if _ : 2 ≤ j then (target j - a0 ^ (j - 1) * a01 * xe j -
      ∑ i ∈ (Finset.Ico 2 j).attach,
        a0 ^ (i.1 - 1) * solveACaseA a0 a01 xe target (j - i.1 + 1) * xe i.1) / (xe 0 + xe 1)
    else 0
termination_by j => j
decreasing_by have := Finset.mem_Ico.mp i.2; omega

private theorem solveACaseA_eq (a0 a01 : K) (xe target : ℕ → K) {j : ℕ} (hj : 2 ≤ j)
    (hdenom : xe 0 + xe 1 ≠ 0) : solveACaseA a0 a01 xe target j * (xe 0 + xe 1) +
      (∑ i ∈ Finset.Ico 2 j, a0 ^ (i - 1) * solveACaseA a0 a01 xe target (j - i + 1) * xe i) +
      a0 ^ (j - 1) * a01 * xe j = target j := by
  rw [solveACaseA]; simp only [hj, dite_true]
  rw [Finset.sum_attach (Finset.Ico 2 j)
    (fun i ↦ a0 ^ (i - 1) * solveACaseA a0 a01 xe target (j - i + 1) * xe i),
    div_mul_cancel₀ _ hdenom]; ring

private def solveATail (a0 a01 : K) (r₀ : ℕ) (xe target : ℕ → K) : ℕ → K
  | t => if _ : 2 ≤ t then let j := r₀ + t - 1
      (target j - a0 ^ (j - 1) * a01 * xe j - ∑ i ∈ (Finset.Ico (r₀ + 1) j).attach,
        a0 ^ (i.1 - 1) * solveATail a0 a01 r₀ xe target (j - i.1 + 1) * xe i.1) /
      (a0 ^ (r₀ - 1) * xe r₀) else 0
termination_by t => t
decreasing_by have := Finset.mem_Ico.mp i.2; omega

private theorem solveATail_eq (a0 a01 : K) (r₀ : ℕ) (xe target : ℕ → K) {t : ℕ} (ht : 2 ≤ t)
    (hdenom : a0 ^ (r₀ - 1) * xe r₀ ≠ 0) : let j := r₀ + t - 1
    a0 ^ (r₀ - 1) * solveATail a0 a01 r₀ xe target t * xe r₀ + (∑ i ∈ Finset.Ico (r₀ + 1) j,
        a0 ^ (i - 1) * solveATail a0 a01 r₀ xe target (j - i + 1) * xe i) +
      a0 ^ (j - 1) * a01 * xe j = target j := by
  intro j; rw [solveATail]; simp only [ht, dite_true]
  rw [Finset.sum_attach (Finset.Ico (r₀ + 1) j)
    (fun i ↦ a0 ^ (i - 1) * solveATail a0 a01 r₀ xe target (j - i + 1) * xe i),
    mul_right_comm (a0 ^ (r₀ - 1)) _ (xe r₀), mul_div_cancel₀ _ hdenom]; ring

private theorem exists_least_nz (x : Mu3 K m k) {bound : ℕ}
    (hex : ∃ r : ℕ, 2 ≤ r ∧ r < bound ∧ ∃ hr : r < m, x.e ⟨r, hr⟩ ≠ 0) :
    ∃ (r₀ : ℕ) (_ : 2 ≤ r₀) (_ : r₀ < bound) (hr₀m : r₀ < m),
      x.e ⟨r₀, hr₀m⟩ ≠ 0 ∧ ∀ i : ℕ, 2 ≤ i → i < r₀ → natAt x.e i = 0 := by
  classical
  let r₀ := Nat.find hex; obtain ⟨hr₀2, hr₀b, hr₀m, hxr₀⟩ := Nat.find_spec hex
  exact ⟨r₀, hr₀2, hr₀b, hr₀m, hxr₀, fun i hi2 hir ↦ if him : i < m then
    by_contra fun hnz ↦ Nat.find_min hex hir ⟨hi2, by omega, him, by simpa [him] using hnz⟩
    else by simp [natAt, him]⟩

private theorem ico_sum_mul_natAt_xe_zero {x : Mu3 K m k} {r₀ : ℕ}
    (hxe : ∀ i : ℕ, 2 ≤ i → i < r₀ → natAt x.e i = 0) (g : ℕ → K) {t : ℕ} (ht : t ≤ r₀) :
    ∑ i ∈ Finset.Ico 2 t, g i * natAt x.e i = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    rw [hxe i (Finset.mem_Ico.mp hi).1 (by have := (Finset.mem_Ico.mp hi).2; omega), mul_zero]

private theorem ico_sum_natAt_xe_zero {x : Mu3 K m k} {r₀ : ℕ}
    (hxe : ∀ i : ℕ, 2 ≤ i → i < r₀ → natAt x.e i = 0) (f : Fin m → K) {t : ℕ}
    (ht : t ≤ r₀) (htm : t ≤ m) :
    ∑ i ∈ Finset.Ico 2 t, natAt (fun i ↦ f i * x.e i) i = 0 :=
  Finset.sum_eq_zero fun i hi ↦ by
    obtain ⟨hi2, _⟩ := Finset.mem_Ico.mp hi; have him : i < m := by omega
    simp [him, show x.e ⟨i, him⟩ = 0 by simpa [him] using hxe i hi2 (by omega)]

private theorem solveATail_sum_eq {x : Mu3 K m k} {r₀ : ℕ} (hr₀2 : 2 ≤ r₀) (hr₀m : r₀ < m)
    (hxr₀ : x.e ⟨r₀, hr₀m⟩ ≠ 0) (hxe_zero : ∀ i : ℕ, 2 ≤ i → i < r₀ → natAt x.e i = 0)
    {a0 a1 : K} (ha0 : a0 ≠ 0) (a : Fin m → K) (target : ℕ → K) {j : ℕ} (hgt : r₀ < j)
    (htail : ∀ t : ℕ, 2 ≤ t → r₀ + t - 1 ≤ j →
      natAt a t = solveATail a0 (a0 + a1) r₀ (natAt x.e) target t) :
    (∑ i ∈ Finset.Ico 2 j, a0 ^ (i - 1) * natAt a (j - i + 1) * natAt x.e i) +
      a0 ^ (j - 1) * (a0 + a1) * natAt x.e j = target j := by
  rw [← Finset.sum_Ico_consecutive _ hr₀2 (by omega : r₀ ≤ j),
    ico_sum_mul_natAt_xe_zero hxe_zero (fun i ↦ a0 ^ (i - 1) * natAt a (j - i + 1)) le_rfl,
    zero_add, Finset.sum_eq_sum_Ico_succ_bot hgt, htail (j - r₀ + 1) (by omega) (by omega),
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨_, hij⟩ := Finset.mem_Ico.mp hi; rw [htail (j - i + 1) (by omega) (by omega)]]
  have hsolve := solveATail_eq a0 (a0 + a1) r₀ (natAt x.e) target (t := j - r₀ + 1) (by omega)
    (by rw [natAt_lt _ hr₀m]; exact mul_ne_zero (pow_ne_zero _ ha0) hxr₀)
  rwa [show r₀ + (j - r₀ + 1) - 1 = j by omega] at hsolve

end LocalWitnessHelpers

section LocalAutomorphismTheorem

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

private theorem isLocAutMatrixForm_of_isLocalAutomorphism {Δ : EndMu3 K m k}
    (hΔ : IsLocalAutomorphism K (Mu3 K m k) Δ) (hm : 5 ≤ m := Fact.out) :
    Δ ∈ locAutSubmodule K m k := by
  rw [mem_locAutSubmodule_iff]
  have hcol (v : Mu3 K m k) : ∃ (a : Fin m → K) (β : K) (b₁ : Fin (2 * k) → K)
      (b₂ c : Fin k → K) (d₁ d₂ : Matrix (Fin k) (Fin k) K),
      Δ v = autLinearMap a β b₁ b₂ c d₁ d₂ v := by
    obtain ⟨φ, hφ⟩ := hΔ v
    obtain ⟨a, β, b₁, b₂, c, d₁, d₂, _, _, _, hmat⟩ := exists_autMatrix_of_equiv φ
    exact ⟨a, β, b₁, b₂, c, d₁, d₂, hφ.trans (LinearMap.congr_fun ((LinearMap.toMatrix
      (basis (R := K) (m := m) (k := k)) (basis (R := K) (m := m) (k := k))).injective
      (hmat.trans (toMatrix_autLinearMap _ _ _ _ _ _ _).symm)) v)⟩
  have hcolM (b : Fin m ⊕ Fin (2 * k)) : ∃ M : Mat K m k, IsLocAutMatrixForm M ∧
      (∀ j, LinearMap.toMatrix basis basis Δ (Sum.inl j) b = M (Sum.inl j) b) ∧
      (∀ r, LinearMap.toMatrix basis basis Δ (Sum.inr r) b = M (Sum.inr r) b) := by
    rcases b with i | s
    · obtain ⟨a, β, b₁, b₂, c, d₁, d₂, h⟩ := hcol (eVec i)
      exact ⟨_, autMatrix_isLocAutMatrixForm a β b₁ b₂ c d₁ d₂,
        fun j ↦ by rw [toMatrix_inl_inl, h, autLinearMap_eVec],
        fun r ↦ by rw [toMatrix_inr_inl, h, autLinearMap_eVec]⟩
    · obtain ⟨a, β, b₁, b₂, c, d₁, d₂, h⟩ := hcol (fVec s)
      exact ⟨_, autMatrix_isLocAutMatrixForm a β b₁ b₂ c d₁ d₂,
        fun j ↦ by rw [toMatrix_inl_inr, h, autLinearMap_fVec],
        fun r ↦ by rw [toMatrix_inr_inr, h, autLinearMap_fVec]⟩
  have hupper (j i : Fin m) (hji : j.1 < i.1) :
      LinearMap.toMatrix basis basis Δ (Sum.inl j) (Sum.inl i) = 0 :=
    let ⟨_, hM, he, _⟩ := hcolM (Sum.inl i); (he j).trans (hM.1 j i hji)
  let d01 : Mu3 K m k := eVec ⟨0, by omega⟩ - eVec ⟨1, by omega⟩
  obtain ⟨a, β, b₁, b₂, c, d₁, d₂, heq_diff⟩ := hcol d01
  have hd01e (t : Fin m) : (Δ d01).e t =
      LinearMap.toMatrix basis basis Δ (Sum.inl t) (Sum.inl ⟨0, by omega⟩) -
      LinearMap.toMatrix basis basis Δ (Sum.inl t) (Sum.inl ⟨1, by omega⟩) := by
    rw [map_sub, sub_e, Pi.sub_apply, toMatrix_inl_inl, toMatrix_inl_inl]
  have h11 : LinearMap.toMatrix basis basis Δ (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩) =
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) +
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩) := by
    have h0 := (hd01e ⟨0, by omega⟩).symm.trans (congrFun (congrArg Mu3.e heq_diff) ⟨0, by omega⟩)
    have h1 := (hd01e ⟨1, by omega⟩).symm.trans (congrFun (congrArg Mu3.e heq_diff) ⟨1, by omega⟩)
    rw [autLinearMap_e_zero, hupper ⟨0, by omega⟩ ⟨1, by omega⟩ (by simp), sub_zero] at h0
    rw [autLinearMap_e_one] at h1
    simp only [d01, sub_e, Pi.sub_apply, eVec_e, Pi.single_apply, Fin.ext_iff,
      show (0 : ℕ) ≠ 1 by omega, show (1 : ℕ) ≠ 0 by omega, ite_true, ite_false] at h0 h1
    linear_combination -h0 - h1
  have hmid (i : Fin m) (hi2 : 2 ≤ i.1) (him : i.1 < m - 1) :
      LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl ⟨0, by omega⟩) =
      LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl ⟨1, by omega⟩) := by
    have hi := (hd01e i).symm.trans (congrFun (congrArg Mu3.e heq_diff) i)
    rw [autLinearMap_e_mid a β b₁ b₂ c d₁ d₂ d01 hi2 him, Finset.sum_eq_zero fun t ht ↦ by
      obtain ⟨ht2, _⟩ := Finset.mem_Ico.mp ht
      simp [d01, natAt_lt _ (by have := i.2; omega : t < m), show t ≠ 0 by omega,
        show t ≠ 1 by omega]] at hi
    simp only [d01, sub_e, Pi.sub_apply, eVec_e, Pi.single_apply, Fin.ext_iff,
      show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show (0 : ℕ) ≠ 1 by omega,
      show (1 : ℕ) ≠ 0 by omega, ite_true, ite_false, sub_self, sub_zero, zero_sub,
      add_neg_cancel, add_zero, mul_zero] at hi
    exact sub_eq_zero.mp hi
  exact ⟨hupper, h11, hmid,
    fun r i hi ↦ let ⟨_, hM, _, hf⟩ := hcolM (Sum.inl i); (hf r).trans (hM.2.2.2.1 r i hi),
    fun r hr ↦ let ⟨_, hM, _, hf⟩ := hcolM (Sum.inl ⟨1, by omega⟩)
      (hf r).trans (hM.2.2.2.2.1 r hr),
    fun r hr ↦ let ⟨_, hM, _, hf⟩ := hcolM (Sum.inl ⟨2, by omega⟩)
      (hf r).trans (hM.2.2.2.2.2.1 r hr),
    fun j s hjs ↦ let ⟨_, hM, he, _⟩ := hcolM (Sum.inr s)
      (he j).trans (hM.2.2.2.2.2.2.1 j s hjs),
    fun r s hr hs ↦ let ⟨_, hM, _, hf⟩ := hcolM (Sum.inr s)
      (hf r).trans (hM.2.2.2.2.2.2.2 r s hr hs)⟩

private def eLastTail (a : Fin m → K) (c : Fin k → K) (x : Mu3 K m k) (hm : 5 ≤ m := Fact.out) :
    K :=
  (∑ i ∈ Finset.Ico 2 (m - 1), a ⟨0, by omega⟩ ^ (i - 1) * natAt a ((m - 1) - i + 1) *
    natAt x.e i) + a ⟨0, by omega⟩ ^ (m - 2) * (a ⟨0, by omega⟩ + a ⟨1, by omega⟩) *
    x.e ⟨m - 1, by omega⟩ + ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩

private theorem exists_autEquiv_of_e_f {Δ : EndMu3 K m k} {x : Mu3 K m k} {a : Fin m → K}
    {β : K} {b₁ : Fin (2 * k) → K} {b₂ c : Fin k → K} {d₁ d₂ : Matrix (Fin k) (Fin k) K}
    (hm : 5 ≤ m := Fact.out) (ha0 : a ⟨0, by omega⟩ ≠ 0)
    (ha01 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0) (hd₁ : IsUnit d₁)
    (he : ∀ t : Fin m, (autLinearMap a β 0 0 c 1 0 x).e t = (Δ x).e t)
    (hf : (autLinearMap a β b₁ b₂ c d₁ d₂ x).f = (Δ x).f) :
    ∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k), Δ x = φ x :=
  ⟨autEquiv a β b₁ b₂ c d₁ d₂ ha0 ha01 hd₁, by
    rw [autEquiv_apply]; ext t
    · rw [congrFun (autLinearMap_e_congr a β b₁ 0 b₂ 0 c d₁ 1 d₂ 0 x) t]; exact (he t).symm
    · exact (congrFun hf t).symm⟩

private theorem fParams_of_xe0_ne_zero (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ))) (a01 : K) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx0 : x.e ⟨0, by omega⟩ ≠ 0) :
    ∃ (b₁ : Fin (2 * k) → K) (d₁ d₂ : Matrix (Fin k) (Fin k) K), IsUnit d₁ ∧
      ∀ (a : Fin m → K) (β : K) (c : Fin k → K), a ⟨0, by omega⟩ + a ⟨1, by omega⟩ = a01 →
        (autLinearMap a β b₁ 0 c d₁ d₂ x).f = (Δ x).f := by
  let M := LinearMap.toMatrix basis basis Δ; let d₁ := locBlock22₁ M; let d₂ := locBlock22₂ M
  let b₁ : Fin (2 * k) → K := fun r ↦ if _ : r.1 < k then M (Sum.inr r) (Sum.inl ⟨0, by omega⟩)
    else ((Δ x).f r - a01 * M (Sum.inr ⟨r.1 - k, by omega⟩) (Sum.inl ⟨0, by omega⟩) *
      x.e ⟨2, by omega⟩ - ∑ s : Fin k, d₂ ⟨r.1 - k, by omega⟩ s * x.f ⟨s.1, by omega⟩ -
      a01 * ∑ s : Fin k, d₁ ⟨r.1 - k, by omega⟩ s * x.f ⟨k + s.1, by omega⟩) / x.e ⟨0, by omega⟩
  refine ⟨b₁, d₁, d₂, hd1, fun a β c ha_eq ↦ f_eq_of_lt_ge
    (fun r ↦ by rw [autLinearMap_f_lt, mat_f_lt Δ hM x r]; simp [M, b₁, r.2, d₁]) fun u ↦ by
    rw [autLinearMap_f_ge, ha_eq]
    simp only [b₁, show ¬ k + u.1 < k by omega, u.2, dite_false, dite_true,
      show (⟨k + u.1 - k, by omega⟩ : Fin k) = u from Fin.ext (by dsimp; omega),
      show (⟨k + u.1 - k, by omega⟩ : Fin (2 * k)) = ⟨u.1, by omega⟩ from
        Fin.ext (by dsimp; omega), div_mul_cancel₀ _ hx0, Pi.zero_apply, zero_mul, add_zero]
    ring⟩

private theorem fParams_of_xe0_zero (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ)))
    (hd3 : IsUnit (locBlock22₃ (LinearMap.toMatrix basis basis Δ)))
    {a01 : K} (ha01 : a01 ≠ 0) {x : Mu3 K m k} (hm : 5 ≤ m := Fact.out)
    (hx0 : x.e ⟨0, by omega⟩ = 0) :
    ∃ (b₁ : Fin (2 * k) → K) (b₂ : Fin k → K) (d₁ d₂ : Matrix (Fin k) (Fin k) K), IsUnit d₁ ∧
      ∀ (a : Fin m → K) (β : K) (c : Fin k → K), a ⟨0, by omega⟩ + a ⟨1, by omega⟩ = a01 →
        (autLinearMap a β b₁ b₂ c d₁ d₂ x).f = (Δ x).f := by
  classical
  let M := LinearMap.toMatrix basis basis Δ; let d₁ := locBlock22₁ M; let d₂ := locBlock22₂ M
  have hlow (b₁' : Fin (2 * k) → K) (b₂' c' : Fin k → K) (d₂' : Matrix (Fin k) (Fin k) K)
      (a : Fin m → K) (β : K) (r : Fin k) :
      (autLinearMap a β b₁' b₂' c' d₁ d₂' x).f ⟨r.1, by omega⟩ = (Δ x).f ⟨r.1, by omega⟩ := by
    rw [autLinearMap_f_lt, mat_f_lt Δ hM x r, hx0]; simp [M, d₁]
  by_cases hx1 : x.e ⟨1, by omega⟩ ≠ 0
  · refine ⟨0, fun u ↦ ((Δ x).f ⟨k + u.1, by omega⟩ - ∑ s : Fin k, d₂ u s * x.f ⟨s.1, by omega⟩ -
      a01 * ∑ s : Fin k, d₁ u s * x.f ⟨k + s.1, by omega⟩) / x.e ⟨1, by omega⟩, d₁, d₂, hd1,
      fun a β c ha_eq ↦ f_eq_of_lt_ge (hlow 0 _ c d₂ a β) fun u ↦ by
        rw [autLinearMap_f_ge, hx0, ha_eq]; simp [div_mul_cancel₀ _ hx1]; ring⟩
  · have hx1_eq : x.e ⟨1, by omega⟩ = 0 := not_not.mp hx1
    by_cases hx2 : x.e ⟨2, by omega⟩ ≠ 0
    · let b₁ : Fin (2 * k) → K := fun u ↦ if hu : u.1 < k then ((Δ x).f ⟨k + u.1, by omega⟩ -
        ∑ s : Fin k, d₂ ⟨u.1, hu⟩ s * x.f ⟨s.1, by omega⟩ - a01 * ∑ s : Fin k,
          d₁ ⟨u.1, hu⟩ s * x.f ⟨k + s.1, by omega⟩) / (a01 * x.e ⟨2, by omega⟩) else 0
      refine ⟨b₁, 0, d₁, d₂, hd1, fun a β c ha_eq ↦ f_eq_of_lt_ge (hlow b₁ 0 c d₂ a β) fun u ↦ by
        rw [autLinearMap_f_ge, hx0, hx1_eq, ha_eq]
        simp only [b₁, u.2, dite_true, Pi.zero_apply, mul_zero, add_zero, zero_add]
        rw [mul_right_comm a01 _ (x.e ⟨2, by omega⟩), mul_div_cancel₀ _ (mul_ne_zero ha01 hx2)]
        ring⟩
    · have hx2_eq : x.e ⟨2, by omega⟩ = 0 := not_not.mp hx2
      by_cases hfl : ∃ s₀ : Fin k, x.f ⟨s₀.1, by omega⟩ ≠ 0
      · obtain ⟨s₀, hs₀⟩ := hfl
        let w : Fin k → K := fun u ↦ ∑ s : Fin k, d₂ u s * x.f ⟨s.1, by omega⟩ +
          ∑ s : Fin k, locBlock22₃ M u s * x.f ⟨k + s.1, by omega⟩ -
          a01 * ∑ s : Fin k, d₁ u s * x.f ⟨k + s.1, by omega⟩
        let d₂' : Matrix (Fin k) (Fin k) K :=
          Matrix.of fun u s ↦ if s = s₀ then w u / x.f ⟨s₀.1, by omega⟩ else 0
        refine ⟨0, 0, d₁, d₂', hd1, fun a β c ha_eq ↦
          f_eq_of_lt_ge (hlow 0 0 c d₂' a β) fun u ↦ by
            rw [autLinearMap_f_ge, mat_f_ge Δ hM x u, hx0, hx1_eq, hx2_eq, ha_eq]
            have hd2u : ∑ s : Fin k, d₂' u s * x.f ⟨s.1, by omega⟩ = w u :=
              (Finset.sum_eq_single s₀ (fun s _ hs ↦ by simp [d₂', hs]) fun h ↦
                absurd (Finset.mem_univ _) h).trans (by simp [d₂', div_mul_cancel₀ _ hs₀])
            simp only [M, Pi.zero_apply, mul_zero, add_zero, zero_add, hd2u, w, d₁, d₂]; ring⟩
      · have hfl0 : ∀ s : Fin k, x.f ⟨s.1, by omega⟩ = 0 := by simpa using hfl
        have hd1' : IsUnit (a01⁻¹ • locBlock22₃ M) := by
          rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_smul, isUnit_iff_ne_zero]
          exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero ha01))
            (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hd3))
        refine ⟨0, 0, a01⁻¹ • locBlock22₃ M, 0, hd1', fun a β c ha_eq ↦ f_eq_of_lt_ge
          (fun r ↦ by rw [autLinearMap_f_lt, mat_f_lt Δ hM x r, hx0]; simp [hfl0]) fun u ↦ by
          rw [autLinearMap_f_ge, mat_f_ge Δ hM x u, hx0, hx1_eq, hx2_eq, ha_eq]
          simp [M, hfl0, Finset.mul_sum, mul_assoc, mul_inv_cancel_left₀ ha01]⟩

private theorem finish_of_xe0_ne_zero (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ))) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx0 : x.e ⟨0, by omega⟩ ≠ 0) (aRest : Fin m → K)
    (ha0 : aRest ⟨0, by omega⟩ ≠ 0) (ha01 : aRest ⟨0, by omega⟩ + aRest ⟨1, by omega⟩ ≠ 0)
    (he_lt : ∀ t : Fin m, t.1 < m - 1 → (autLinearMap aRest 0 0 0 0 1 0 x).e t = (Δ x).e t) :
    ∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k), Δ x = φ x := by
  let c : Fin k → K := fun s ↦
    LinearMap.toMatrix basis basis Δ (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
  let aLast : K := ((Δ x).e ⟨m - 1, by omega⟩ - eLastTail aRest c x) / x.e ⟨0, by omega⟩
  let a : Fin m → K := fun j ↦ if j.1 = m - 1 then aLast else aRest j
  have ha_0 : a ⟨0, by omega⟩ = aRest ⟨0, by omega⟩ := by simp [a, show (0 : ℕ) ≠ m - 1 by omega]
  have ha_1 : a ⟨1, by omega⟩ = aRest ⟨1, by omega⟩ := by simp [a, show (1 : ℕ) ≠ m - 1 by omega]
  have hcongr (k₀ : ℕ) (hk₀ : k₀ ≤ m - 1) : ∑ i ∈ Finset.Ico 2 k₀,
      a ⟨0, by omega⟩ ^ (i - 1) * natAt a (k₀ - i + 1) * natAt x.e i = ∑ i ∈ Finset.Ico 2 k₀,
      aRest ⟨0, by omega⟩ ^ (i - 1) * natAt aRest (k₀ - i + 1) * natAt x.e i :=
    Finset.sum_congr rfl fun i hi ↦ by
      obtain ⟨hi2, _⟩ := Finset.mem_Ico.mp hi
      simp [a, ha_0, show k₀ - i + 1 < m by omega, show k₀ - i + 1 ≠ m - 1 by omega]
  obtain ⟨b₁, d₁, d₂, hd₁, hf_eq⟩ :=
    fParams_of_xe0_ne_zero Δ hM hd1 (aRest ⟨0, by omega⟩ + aRest ⟨1, by omega⟩) hm hx0
  refine exists_autEquiv_of_e_f hm (ha_0 ▸ ha0) (by rw [ha_0, ha_1]; exact ha01) hd₁ (fun t ↦ ?_)
    (hf_eq a 0 c (by rw [ha_0, ha_1]))
  rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ (2 ≤ t.1 ∧ t.1 < m - 1) ∨ t.1 = m - 1) with
    ht0 | ht1 | ⟨ht2, htm⟩ | htm
  · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, autLinearMap_e_zero, ha_0,
      ← autLinearMap_e_zero aRest 0 0 0 0 1 0 x, he_lt ⟨0, by omega⟩ (by dsimp; omega)]
  · rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, autLinearMap_e_one, ha_0, ha_1,
      ← autLinearMap_e_one aRest 0 0 0 0 1 0 x, he_lt ⟨1, by omega⟩ (by dsimp; omega)]
  · have hmid := autLinearMap_e_mid a 0 0 0 c 1 0 x ht2 htm
    rw [hcongr t.1 htm.le, ha_0, ha_1, show a t = aRest t by simp [a, htm.ne],
      ← autLinearMap_e_mid aRest 0 0 0 0 1 0 x ht2 htm] at hmid; exact hmid.trans (he_lt t htm)
  · rw [show t = ⟨m - 1, by omega⟩ from Fin.ext htm, autLinearMap_e_last a 0 0 0 c 1 0 x,
      hcongr (m - 1) le_rfl, show a ⟨m - 1, by omega⟩ = aLast by simp [a], ha_0, ha_1]
    simp only [aLast, eLastTail, zero_mul, add_zero, div_mul_cancel₀ _ hx0]; ring

private def caseAFn (a0 a1 : K) (x Δx : Mu3 K m k) : Fin m → K :=
  fun j ↦ if j.1 = 0 then a0 else if j.1 = 1 then a1
    else if j.1 < m - 1 then solveACaseA a0 (a0 + a1) (natAt x.e) (natAt Δx.e) j.1 else 0

private theorem solveACaseA_e_lt (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ)) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx01 : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ ≠ 0) (a0 a1 : K)
    (ha01 : a0 + a1 =
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩))
    (he0 : a0 * x.e ⟨0, by omega⟩ = LinearMap.toMatrix basis basis Δ
      (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩) * x.e ⟨0, by omega⟩)
    (he1 : a1 * x.e ⟨0, by omega⟩ = LinearMap.toMatrix basis basis Δ
      (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩) * x.e ⟨0, by omega⟩)
    (β : K) (c : Fin k → K) {t : Fin m} (htm : t.1 < m - 1) :
    (autLinearMap (caseAFn a0 a1 x (Δ x)) β 0 0 c 1 0 x).e t = (Δ x).e t := by
  have ha0 : caseAFn a0 a1 x (Δ x) ⟨0, by omega⟩ = a0 := by simp [caseAFn]
  have ha1 : caseAFn a0 a1 x (Δ x) ⟨1, by omega⟩ = a1 := by simp [caseAFn]
  have hmid (j : ℕ) (hj2 : 2 ≤ j) (hjm : j < m - 1) : natAt (caseAFn a0 a1 x (Δ x)) j =
      solveACaseA a0 (a0 + a1) (natAt x.e) (natAt (Δ x).e) j := by
    simp [caseAFn, show j < m by omega, show j ≠ 0 by omega, show j ≠ 1 by omega, hjm]
  rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ 2 ≤ t.1) with ht0 | ht1 | ht2
  · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, autLinearMap_e_zero, mat_e_zero Δ hM x, ha0, he0]
  · rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, autLinearMap_e_one, mat_e_one Δ hM x, ha0, ha1,
      he1, ha01]
  · rw [autLinearMap_e_mid _ β 0 0 c 1 0 x ht2 htm, ha0, ha1,
      ← natAt_fin (caseAFn a0 a1 x (Δ x)) t, hmid t.1 ht2 htm, Finset.sum_congr rfl fun i hi ↦ by
        obtain ⟨_, _⟩ := Finset.mem_Ico.mp hi; rw [hmid (t.1 - i + 1) (by omega) (by omega)]]
    have hsolve := solveACaseA_eq a0 (a0 + a1) (natAt x.e) (natAt (Δ x).e) (j := t.1) ht2
      (by simpa [natAt_lt _ (by omega : 0 < m), natAt_lt _ (by omega : 1 < m)] using hx01)
    simpa [natAt_fin, natAt_lt _ (by omega : 0 < m), natAt_lt _ (by omega : 1 < m)] using hsolve

private theorem exists_equiv_caseA (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hdiag : ∀ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ)))
    (hd3 : IsUnit (locBlock22₃ (LinearMap.toMatrix basis basis Δ))) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx01 : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ ≠ 0) :
    ∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k), Δ x = φ x := by
  classical
  let M := LinearMap.toMatrix basis basis Δ
  by_cases hx0 : x.e ⟨0, by omega⟩ ≠ 0
  · let a0 := M (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)
    let a1 := M (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨0, by omega⟩)
    have ha01 : a0 + a1 = M (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩) := hM.2.1.symm
    exact finish_of_xe0_ne_zero Δ hM hd1 hm hx0 (caseAFn a0 a1 x (Δ x))
      (by simpa [caseAFn] using hdiag ⟨0, by omega⟩)
      (by simpa [caseAFn, ha01] using hdiag ⟨1, by omega⟩) fun t htm ↦
      solveACaseA_e_lt Δ hM hm hx01 a0 a1 ha01 rfl rfl 0 0 htm
  · have hx0_eq : x.e ⟨0, by omega⟩ = 0 := not_not.mp hx0
    have hx1 : x.e ⟨1, by omega⟩ ≠ 0 := by simpa [hx0_eq] using hx01
    let a1 : K := M (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩) - 1
    have ha01 : 1 + a1 = M (Sum.inl ⟨1, by omega⟩) (Sum.inl ⟨1, by omega⟩) := by simp [a1]
    let a := caseAFn 1 a1 x (Δ x)
    let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
    let β : K := ((Δ x).e ⟨m - 1, by omega⟩ - eLastTail a c x) / x.e ⟨1, by omega⟩
    have ha01_nz : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ ≠ 0 := by
      simpa [a, caseAFn, ha01] using hdiag ⟨1, by omega⟩
    obtain ⟨b₁, b₂, d₁, d₂, hd₁, hf_eq⟩ := fParams_of_xe0_zero Δ hM hd1 hd3 ha01_nz hm hx0_eq
    refine exists_autEquiv_of_e_f hm (by simp [a, caseAFn]) ha01_nz hd₁ (fun t ↦ ?_)
      (hf_eq a β c rfl)
    by_cases htm : t.1 < m - 1
    · exact solveACaseA_e_lt Δ hM hm hx01 1 a1 ha01 (by simp [hx0_eq]) (by simp [hx0_eq]) β c htm
    · rw [show t = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; have := t.2; omega),
        autLinearMap_e_last a β 0 0 c 1 0 x, hx0_eq, show a ⟨m - 1, by omega⟩ = 0 by
          simp [a, caseAFn, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega]]
      simp only [β, eLastTail, zero_mul, zero_add, div_mul_cancel₀ _ hx1]; ring

private theorem solveATail_e_mid (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    {x : Mu3 K m k} {r₀ : ℕ} (hr₀2 : 2 ≤ r₀) (hr₀m : r₀ < m) (hxr₀ : x.e ⟨r₀, hr₀m⟩ ≠ 0)
    (hxe_zero : ∀ i : ℕ, 2 ≤ i → i < r₀ → natAt x.e i = 0) (hm : 5 ≤ m := Fact.out)
    (hx01 : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ = 0) {a0 a1 : K} (ha0 : a0 ≠ 0)
    (ha01_r₀ : a0 ^ (r₀ - 1) * (a0 + a1) =
      LinearMap.toMatrix basis basis Δ (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩))
    (a : Fin m → K) (ha0_eq : a ⟨0, by omega⟩ = a0) (ha1_eq : a ⟨1, by omega⟩ = a1)
    (c : Fin k → K) (target : ℕ → K)
    (htail : ∀ t : ℕ, 2 ≤ t → r₀ + t - 1 < m - 1 →
      natAt a t = solveATail a0 (a0 + a1) r₀ (natAt x.e) target t)
    {t : Fin m} (ht2 : 2 ≤ t.1) (htm : t.1 < m - 1) (htar : r₀ < t.1 → target t.1 = (Δ x).e t) :
    (autLinearMap a 0 0 0 c 1 0 x).e t = (Δ x).e t := by
  rw [autLinearMap_e_mid a 0 0 0 c 1 0 x ht2 htm, hx01, mul_zero, zero_add, ha0_eq, ha1_eq]
  rcases lt_trichotomy t.1 r₀ with hlt | heq | hgt
  · rw [mat_e_mid Δ hM x ht2 htm, hx01, mul_zero, zero_add,
      ico_sum_mul_natAt_xe_zero hxe_zero _ hlt.le,
      ico_sum_natAt_xe_zero hxe_zero _ hlt.le (by have := t.2; omega),
      show x.e t = 0 by simpa [natAt_fin] using hxe_zero t.1 ht2 hlt, mul_zero, mul_zero]
  · rw [show t = ⟨r₀, hr₀m⟩ from Fin.ext heq,
      mat_e_mid Δ hM x hr₀2 (by dsimp; omega : (⟨r₀, hr₀m⟩ : Fin m).1 < m - 1),
      hx01, mul_zero, zero_add, ico_sum_mul_natAt_xe_zero hxe_zero _ le_rfl,
      ico_sum_natAt_xe_zero hxe_zero _ le_rfl hr₀m.le, zero_add, zero_add, ha01_r₀]
  · have hs := solveATail_sum_eq hr₀2 hr₀m hxr₀ hxe_zero ha0 a target hgt
      fun t' ht'2 hrt' ↦ htail t' ht'2 (by omega)
    rwa [htar hgt, natAt_fin x.e t] at hs

private theorem exists_equiv_caseB (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hdiag : ∀ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ))) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx01 : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ = 0)
    (hx0 : x.e ⟨0, by omega⟩ ≠ 0) :
    ∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k), Δ x = φ x := by
  classical
  let M := LinearMap.toMatrix basis basis Δ
  let a0 := M (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨0, by omega⟩)
  have ha0 : a0 ≠ 0 := hdiag ⟨0, by omega⟩
  have h01 (aRest : Fin m → K) (hr0 : aRest ⟨0, by omega⟩ = a0) (t : Fin m) (ht2 : t.1 < 2) :
      (autLinearMap aRest 0 0 0 0 1 0 x).e t = (Δ x).e t := by
    rcases (by omega : t.1 = 0 ∨ t.1 = 1) with h0 | h1
    · rw [show t = ⟨0, by omega⟩ from Fin.ext h0, autLinearMap_e_zero, mat_e_zero Δ hM x, hr0]
    · rw [show t = ⟨1, by omega⟩ from Fin.ext h1, autLinearMap_e_one, mat_e_one Δ hM x,
        eq_neg_of_add_eq_zero_right hx01, hM.2.1, hr0]; simp only [M, a0]; ring
  by_cases hex : ∃ r : ℕ, 2 ≤ r ∧ r < m - 1 ∧ ∃ hr : r < m, x.e ⟨r, hr⟩ ≠ 0
  · obtain ⟨r₀, hr₀2, _, hr₀m, hxr₀, hxe_zero⟩ := exists_least_nz x hex
    let a1 := M (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩) / a0 ^ (r₀ - 1) - a0
    have ha01_r₀ : a0 ^ (r₀ - 1) * (a0 + a1) = M (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩) := by
      simp [a1, mul_div_cancel₀ _ (pow_ne_zero _ ha0)]
    have ha01_nz : a0 + a1 ≠ 0 := by
      rw [show a0 + a1 = M (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩) / a0 ^ (r₀ - 1) by simp [a1]]
      exact div_ne_zero (hdiag ⟨r₀, hr₀m⟩) (pow_ne_zero _ ha0)
    let aRest : Fin m → K := fun t ↦ if t.1 = 0 then a0 else if t.1 = 1 then a1
      else if t.1 ≤ m - 1 - r₀ then solveATail a0 (a0 + a1) r₀ (natAt x.e) (natAt (Δ x).e) t.1
      else 0
    refine finish_of_xe0_ne_zero Δ hM hd1 hm hx0 aRest (by simp [aRest, ha0])
      (by simp [aRest, ha01_nz]) fun t htm ↦
      if ht2 : t.1 < 2 then h01 aRest (by simp [aRest]) t ht2
      else solveATail_e_mid Δ hM hr₀2 hr₀m hxr₀ hxe_zero hm hx01 ha0 ha01_r₀ aRest
        (by simp [aRest]) (by simp [aRest]) 0 (natAt (Δ x).e) (fun t' ht'2 hrt' ↦ by
          simp [aRest, show t' < m by omega, show t' ≠ 0 by omega, show t' ≠ 1 by omega,
            show t' ≤ m - 1 - r₀ by omega]) (by omega) htm fun _ ↦ natAt_fin _ t
  · have hxe_zero (i : ℕ) (hi2 : 2 ≤ i) (him : i < m - 1) : natAt x.e i = 0 :=
      by_contra fun hnz ↦ hex ⟨i, hi2, him, by omega, by simpa [show i < m by omega] using hnz⟩
    let aRest : Fin m → K := fun j ↦ if j.1 = 0 then a0 else if j.1 = 1 then 1 - a0 else 0
    refine finish_of_xe0_ne_zero Δ hM hd1 hm hx0 aRest (by simp [aRest, ha0]) (by simp [aRest])
      fun t htm ↦ if ht2 : t.1 < 2 then h01 aRest (by simp [aRest]) t ht2 else by
        rw [autLinearMap_e_mid aRest 0 0 0 0 1 0 x (by omega) htm,
          mat_e_mid Δ hM x (by omega) htm, hx01, mul_zero, mul_zero, zero_add, zero_add,
          ico_sum_mul_natAt_xe_zero hxe_zero _ htm.le,
          ico_sum_natAt_xe_zero hxe_zero _ htm.le (by have := t.2; omega),
          show x.e t = 0 by simpa [natAt_fin] using hxe_zero t.1 (by omega) htm,
          mul_zero, mul_zero]

private theorem exists_equiv_caseC (Δ : EndMu3 K m k)
    (hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ))
    (hdiag : ∀ i : Fin m, LinearMap.toMatrix basis basis Δ (Sum.inl i) (Sum.inl i) ≠ 0)
    (hd1 : IsUnit (locBlock22₁ (LinearMap.toMatrix basis basis Δ)))
    (hd3 : IsUnit (locBlock22₃ (LinearMap.toMatrix basis basis Δ))) {x : Mu3 K m k}
    (hm : 5 ≤ m := Fact.out) (hx0 : x.e ⟨0, by omega⟩ = 0) (hx1 : x.e ⟨1, by omega⟩ = 0) :
    ∃ φ : RightLeibnizEquiv K (Mu3 K m k) (Mu3 K m k), Δ x = φ x := by
  classical
  let M := LinearMap.toMatrix basis basis Δ
  let c : Fin k → K := fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩)
  by_cases hex : ∃ r : ℕ, 2 ≤ r ∧ r < m ∧ ∃ hr : r < m, x.e ⟨r, hr⟩ ≠ 0
  · obtain ⟨r₀, hr₀2, _, hr₀m, hxr₀, hxe_zero⟩ := exists_least_nz x hex
    let a1 : K := M (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩) - 1
    have ha01 : 1 + a1 = M (Sum.inl ⟨r₀, hr₀m⟩) (Sum.inl ⟨r₀, hr₀m⟩) := by simp [a1]
    have ha01_nz : 1 + a1 ≠ 0 := ha01 ▸ hdiag ⟨r₀, hr₀m⟩
    let target : ℕ → K := fun j ↦
      natAt (Δ x).e j - if j = m - 1 then ∑ s : Fin k, c s * x.f ⟨s.1, by omega⟩ else 0
    let a : Fin m → K := fun t ↦ if t.1 = 0 then 1 else if t.1 = 1 then a1
      else if t.1 ≤ m - r₀ then solveATail 1 (1 + a1) r₀ (natAt x.e) target t.1 else 0
    have ha_0 : a ⟨0, by omega⟩ = 1 := by simp [a]
    have ha_1 : a ⟨1, by omega⟩ = a1 := by simp [a]
    have ha_mid (t : ℕ) (ht2 : 2 ≤ t) (hrt : r₀ + t - 1 ≤ m - 1) :
        natAt a t = solveATail 1 (1 + a1) r₀ (natAt x.e) target t := by
      simp [a, show t < m by omega, show t ≠ 0 by omega, show t ≠ 1 by omega,
        show t ≤ m - r₀ by omega]
    obtain ⟨b₁, b₂, d₁, d₂, hd₁, hf_eq⟩ := fParams_of_xe0_zero Δ hM hd1 hd3 ha01_nz hm hx0
    refine exists_autEquiv_of_e_f hm (ha_0 ▸ one_ne_zero) (by rw [ha_0, ha_1]; exact ha01_nz) hd₁
      (fun t ↦ ?_) (hf_eq a 0 c (by rw [ha_0, ha_1]))
    rcases (by omega : t.1 = 0 ∨ t.1 = 1 ∨ (2 ≤ t.1 ∧ t.1 < m - 1) ∨ t.1 = m - 1) with
      ht0 | ht1 | ⟨ht2, htm⟩ | htm
    · rw [show t = ⟨0, by omega⟩ from Fin.ext ht0, autLinearMap_e_zero, mat_e_zero Δ hM x, hx0,
        mul_zero, mul_zero]
    · rw [show t = ⟨1, by omega⟩ from Fin.ext ht1, autLinearMap_e_one, mat_e_one Δ hM x, hx0, hx1]
      simp
    · exact solveATail_e_mid Δ hM hr₀2 hr₀m hxr₀ hxe_zero hm (by simp [hx0, hx1]) one_ne_zero
        (by simp [M, ha01]) a ha_0 ha_1 c target (fun t' ht'2 hrt' ↦ ha_mid t' ht'2 (by omega))
        ht2 htm fun _ ↦ by simp [target, htm.ne]
    · rw [show t = ⟨m - 1, by omega⟩ from Fin.ext htm, autLinearMap_e_last a 0 0 0 c 1 0 x, hx0,
        hx1, mul_zero, mul_zero, add_zero, zero_add, ha_0, ha_1]
      rcases lt_or_eq_of_le (show r₀ ≤ m - 1 by omega) with hr₀_lt | hr₀_eq
      · have hs := solveATail_sum_eq hr₀2 hr₀m hxr₀ hxe_zero one_ne_zero a target hr₀_lt ha_mid
        simp only [target, ↓reduceIte, natAt_lt _ (by omega : m - 1 < m), one_pow] at hs ⊢
        linear_combination hs
      · rw [ico_sum_mul_natAt_xe_zero hxe_zero _ hr₀_eq.ge, zero_add, one_pow, one_mul, ha01,
          mat_e_last Δ hM x, hx0, hx1, mul_zero, mul_zero, add_zero, zero_add,
          ico_sum_natAt_xe_zero hxe_zero _ hr₀_eq.ge (by omega), zero_add]
        simp [M, c, hr₀_eq]
  · have hxe_all (i : Fin m) : x.e i = 0 :=
      if hi2 : 2 ≤ i.1 then by_contra fun hnz ↦ hex ⟨i.1, hi2, i.2, i.2, hnz⟩
      else if hi0 : i.1 = 0 then (show i = ⟨0, by omega⟩ from Fin.ext hi0) ▸ hx0
      else (show i = ⟨1, by omega⟩ from Fin.ext (by dsimp; omega)) ▸ hx1
    let a : Fin m → K := fun j ↦ if j.1 = 0 then 1 else 0
    have ha_01 : a ⟨0, by omega⟩ + a ⟨1, by omega⟩ = 1 := by simp [a]
    obtain ⟨b₁, b₂, d₁, d₂, hd₁, hf_eq⟩ := fParams_of_xe0_zero Δ hM hd1 hd3 one_ne_zero hm hx0
    refine exists_autEquiv_of_e_f hm (by simp [a]) (by simp [ha_01]) hd₁ (fun t ↦ ?_)
      (hf_eq a 0 c ha_01)
    simp only [delta_e_eq, hxe_all, mul_zero, Finset.sum_const_zero, zero_add]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    by_cases htm : t.1 = m - 1 <;> by_cases hsk : s.1 < k
    · simp [M, c, htm, hsk, show (⟨m - 1, by omega⟩ : Fin m) = t from Fin.ext htm.symm]
    all_goals simp [hM.2.2.2.2.2.2.1 t s (by omega), htm, hsk]

end LocalAutomorphismTheorem

/-- Corrected Theorem 4.3 over an arbitrary field `K`: a `K`-linear
endomorphism `Δ` of `Mu3 K m k` is a local automorphism if and only if `Δ ∈ locAutSubmodule K m k`
and `Δ` is bijective. -/
theorem isLocalAutomorphism_iff {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]
    (Δ : Mu3 K m k →ₗ[K] Mu3 K m k) :
    IsLocalAutomorphism K (Mu3 K m k) Δ ↔ Δ ∈ locAutSubmodule K m k ∧ Function.Bijective Δ := by
  classical
  have hm : 5 ≤ m := Fact.out
  refine ⟨fun hΔ ↦ ⟨isLocAutMatrixForm_of_isLocalAutomorphism hΔ, hΔ.bijective⟩,
    fun ⟨hΔ, hbij⟩ x ↦ ?_⟩
  have hM : IsLocAutMatrixForm (LinearMap.toMatrix basis basis Δ) := mem_locAutSubmodule_iff.mp hΔ
  obtain ⟨hdiag, hd1, hd3⟩ := (bijective_iff_diag_isUnit hΔ).mp hbij
  by_cases hx01 : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ ≠ 0
  · exact exists_equiv_caseA Δ hM hdiag hd1 hd3 hm hx01
  · have hx01_eq : x.e ⟨0, by omega⟩ + x.e ⟨1, by omega⟩ = 0 := not_not.mp hx01
    by_cases hx0 : x.e ⟨0, by omega⟩ ≠ 0
    · exact exists_equiv_caseB Δ hM hdiag hd1 hm hx01_eq hx0
    · have hx0_eq : x.e ⟨0, by omega⟩ = 0 := not_not.mp hx0
      exact exists_equiv_caseC Δ hM hdiag hd1 hd3 hm hx0_eq (by simpa [hx0_eq] using hx01_eq)

section CounterexamplesAndProper

/-- Explicit linear operator `x ↦ x + x.e 2 • eVec (m - 1)` on `Mu3 K m k`. -/
def properLocalAut (K : Type u) [Field K] (m k : ℕ) [Fact (5 ≤ m)] :
    Mu3 K m k →ₗ[K] Mu3 K m k where
  toFun x := x + x.e ⟨2, by have : 5 ≤ m := Fact.out; omega⟩ •
    eVec ⟨m - 1, by have : 5 ≤ m := Fact.out; omega⟩
  map_add' x y := by ext t <;> simp [add_smul]; ring
  map_smul' c x := by ext t <;> simp [smul_smul]

@[simp] theorem properLocalAut_apply (K : Type u) [Field K] (m k : ℕ) [Fact (5 ≤ m)]
    (x : Mu3 K m k) :
    properLocalAut K m k x = x + x.e ⟨2, by have : 5 ≤ m := Fact.out; omega⟩ •
      eVec ⟨m - 1, by have : 5 ≤ m := Fact.out; omega⟩ := by rfl

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

/-- Counterexample showing that invertibility is essential in Theorem 4.3:
the zero endomorphism lies in `locAutSubmodule K m k` without being a local automorphism. -/
theorem thm4_3_zero_counterexample :
    (0 : Mu3 K m k →ₗ[K] Mu3 K m k) ∈ locAutSubmodule K m k ∧
      ¬ IsLocalAutomorphism K (Mu3 K m k) (0 : Mu3 K m k →ₗ[K] Mu3 K m k) := by
  have hm : 5 ≤ m := Fact.out; refine ⟨Submodule.zero_mem _, fun hloc ↦ ?_⟩
  have h0 : (0 : EndMu3 K m k) (eVec ⟨0, by omega⟩) = (0 : EndMu3 K m k) 0 := rfl
  have hc := congrFun (congrArg Mu3.e (hloc.bijective.1 h0)) ⟨0, by omega⟩; simp at hc

/-- Counterexample to the literal $\Delta_{2,1}$ row indices printed in Theorem 4.3 when `1 ≤ k`:
(a) an automorphism with `b₂ 0 = 1` is a genuine local automorphism with nonzero entry at
`(Sum.inr ⟨k, _⟩, Sum.inl ⟨1, _⟩)` outside `[0, k)`, and
(b) the bijective shear `x ↦ x + x.e 1 • fVec 0` has column 2 supported in `[0, k)` (with
diagonal blocks equal to `1` and all other off-diagonal blocks `0`) yet is not a local
automorphism. -/
theorem thm4_3_literal_rows_counterexample [Fact (1 ≤ k)] :
    (∃ Δ : Mu3 K m k →ₗ[K] Mu3 K m k, IsLocalAutomorphism K (Mu3 K m k) Δ ∧
      LinearMap.toMatrix (basis (R := K) (m := m) (k := k)) (basis (R := K) (m := m) (k := k)) Δ
        (Sum.inr ⟨k, by have : 1 ≤ k := Fact.out; omega⟩)
        (Sum.inl ⟨1, by have : 5 ≤ m := Fact.out; omega⟩) ≠ 0) ∧
    (∃ Δ : Mu3 K m k →ₗ[K] Mu3 K m k, Function.Bijective Δ ∧
      (∀ r : Fin (2 * k), ∀ i : Fin m, k ≤ r.1 →
        LinearMap.toMatrix (basis (R := K) (m := m) (k := k)) (basis (R := K) (m := m) (k := k)) Δ
          (Sum.inr r) (Sum.inl i) = 0) ∧
      (∀ j i : Fin m, LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ (Sum.inl j) (Sum.inl i) = if j = i then 1 else 0) ∧
      (∀ j : Fin m, ∀ s : Fin (2 * k), LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ (Sum.inl j) (Sum.inr s) = 0) ∧
      (∀ r s : Fin (2 * k), LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) Δ (Sum.inr r) (Sum.inr s) = if r = s then 1 else 0) ∧
      (∀ r : Fin (2 * k), ∀ i : Fin m, i.1 ≠ 1 →
        LinearMap.toMatrix (basis (R := K) (m := m) (k := k)) (basis (R := K) (m := m) (k := k)) Δ
          (Sum.inr r) (Sum.inl i) = 0) ∧
      ¬ IsLocalAutomorphism K (Mu3 K m k) Δ) := by
  have hm : 5 ≤ m := Fact.out; have hk : 1 ≤ k := Fact.out
  refine ⟨?_, ?_⟩
  · let a : Fin m → K := fun i ↦ if i.1 = 0 then 1 else 0
    let b₂ : Fin k → K := fun r ↦ if r.1 = 0 then 1 else 0
    let φ := autEquiv a 0 0 b₂ 0 1 0 (by simp [a]) (by simp [a]) isUnit_one
    refine ⟨(φ : Mu3 K m k ≃ₗ[K] Mu3 K m k).toLinearMap, isLocalAutomorphism_of_equiv φ, ?_⟩
    rw [toLinearMap_autEquiv, toMatrix_autLinearMap, autMatrix_inr_inl]; simp [b₂]
  · let Δ : EndMu3 K m k :=
      { toFun := fun x ↦ x + x.e ⟨1, by omega⟩ • fVec ⟨0, by omega⟩
        map_add' := fun x y ↦ by ext t <;> simp [add_smul]; ring
        map_smul' := fun c x ↦ by ext t <;> simp [smul_smul] }
    let eΔ : Mu3 K m k ≃ Mu3 K m k := ⟨Δ, fun x ↦ x - x.e ⟨1, by omega⟩ • fVec ⟨0, by omega⟩,
      fun x ↦ by ext t <;> simp [Δ], fun x ↦ by ext t <;> simp [Δ]⟩
    refine ⟨Δ, eΔ.bijective,
      fun r i hr ↦ by rw [toMatrix_inr_inl]; by_cases hi1 : i.1 = 1 <;>
        simp [Δ, hi1, Pi.single_apply, Fin.ext_iff, show r.1 ≠ 0 by omega],
      fun j i ↦ by rw [toMatrix_inl_inl]
                   simp [Δ, Pi.single_apply, Fin.ext_iff, eq_comm]; split_ifs <;> simp,
      fun j s ↦ by rw [toMatrix_inl_inr]; simp [Δ],
      fun r s ↦ by rw [toMatrix_inr_inr]; simp [Δ, Pi.single_apply, Fin.ext_iff],
      fun r i hi ↦ by rw [toMatrix_inr_inl]; simp [Δ, Fin.ext_iff, hi.symm], fun hloc ↦ ?_⟩
    have hz := (mem_locAutSubmodule_iff.mp ((isLocalAutomorphism_iff Δ).mp hloc).1).2.2.2.2.1
      ⟨0, by omega⟩ hk
    rw [toMatrix_inr_inl] at hz; simp [Δ] at hz

/-- Over any field `K`, `properLocalAut K m k` is a proper local automorphism on `Mu3 K m k`
(witnessing Corollary 4.6 for $\mu_3$). -/
theorem properLocalAut_isProperLocalAut :
    IsProperLocalAutomorphism K (Mu3 K m k) (properLocalAut K m k) := by
  have hm : 5 ≤ m := Fact.out; let Φ := properLocalAut K m k
  have hM_inl (j i : Fin m) : LinearMap.toMatrix basis basis Φ (Sum.inl j) (Sum.inl i) =
      (if j = i then 1 else 0) + (if j.1 = m - 1 ∧ i.1 = 2 then 1 else 0) := by
    rw [toMatrix_inl_inl]; simp only [Φ, properLocalAut_apply, add_e, smul_e, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul, eVec_e, Pi.single_apply, Fin.ext_iff]
    by_cases hij : i.1 = 2 <;> by_cases hjm : j.1 = m - 1 <;>
      simp [hij, hjm, eq_comm, show (m - 1 : ℕ) ≠ 2 by omega]
  have hM_inr (r s : Fin (2 * k)) : LinearMap.toMatrix basis basis Φ (Sum.inr r) (Sum.inr s) =
      if r = s then 1 else 0 := by rw [toMatrix_inr_inr]; simp [Φ, Pi.single_apply, Fin.ext_iff]
  have h0ri (r : Fin (2 * k)) (i : Fin m) :
      LinearMap.toMatrix basis basis Φ (Sum.inr r) (Sum.inl i) = 0 := by
    rw [toMatrix_inr_inl]; simp [Φ]
  have hmem : Φ ∈ locAutSubmodule K m k := mem_locAutSubmodule_iff.mpr
    ⟨fun j i hji ↦ by
        rw [hM_inl]; simp [Fin.ext_iff, hji.ne, show ¬ (j.1 = m - 1 ∧ i.1 = 2) by omega],
      by rw [hM_inl, hM_inl, hM_inl]; simp [show 1 ≠ m - 1 by omega, show 0 ≠ m - 1 by omega],
      fun i _ him ↦ by
        rw [hM_inl, hM_inl]
        simp [Fin.ext_iff, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, him.ne],
      fun r i _ ↦ h0ri r i, fun r _ ↦ h0ri r _, fun r _ ↦ h0ri r _,
      fun _ _ _ ↦ by rw [toMatrix_inl_inr]; simp [Φ],
      fun r s _ _ ↦ by rw [hM_inr]; simp [show r ≠ s from Fin.ne_of_val_ne (by omega)]⟩
  refine ⟨(isLocalAutomorphism_iff Φ).mpr ⟨hmem, (bijective_iff_diag_isUnit hmem).mpr
    ⟨fun i ↦ by rw [hM_inl]; simp [show ¬ (i.1 = m - 1 ∧ i.1 = 2) by omega],
    (by ext r s; simp [hM_inr, Matrix.one_apply, Fin.ext_iff] :
      locBlock22₁ (LinearMap.toMatrix basis basis Φ) = 1) ▸ isUnit_one,
    (by ext r s; simp [hM_inr, Matrix.one_apply, Fin.ext_iff] :
      locBlock22₃ (LinearMap.toMatrix basis basis Φ) = 1) ▸ isUnit_one⟩⟩, ?_⟩
  rintro ⟨φ, hφ⟩; obtain ⟨a, β, b₁, b₂, c, d₁, d₂, _, _, _, hmat⟩ := exists_autMatrix_of_equiv φ
  rw [hφ] at hmat
  have h := congrFun (congrFun hmat (Sum.inl ⟨m - 2, by omega⟩)) (Sum.inl ⟨0, by omega⟩)
  rw [hM_inl, autMatrix_inl_inl] at h
  have h0m2 : a ⟨m - 2, by omega⟩ = 0 := by
    simpa [Fin.ext_iff, show m - 2 ≠ 0 by omega, show m - 2 ≠ m - 1 by omega] using h.symm
  have hm12 := congrFun (congrFun hmat (Sum.inl ⟨m - 1, by omega⟩)) (Sum.inl ⟨2, by omega⟩)
  rw [hM_inl, autMatrix_inl_inl] at hm12
  simp [Fin.ext_iff, show (2 : ℕ) ≠ 0 by omega, show (2 : ℕ) ≠ 1 by omega,
    show ¬ m - 1 < 2 by omega, show m - 1 ≠ 2 by omega,
    show (m - 1) - 2 + 1 = m - 2 by omega, h0m2] at hm12

private theorem isUnit_add_smul_one_of_not_root {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (c : K)
    (hc : -c ∉ A.charpoly.roots) : IsUnit (A + c • 1) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]; intro hdet
  have hneg : Matrix.scalar (Fin n) (-c) - A = -(A + c • 1) := by
    ext r s; by_cases hrs : r = s <;> simp [hrs, Matrix.scalar_apply]; ring
  exact hc (by rw [Polynomial.mem_roots (Matrix.charpoly_monic _).ne_zero, Polynomial.IsRoot.def,
    Matrix.eval_charpoly, hneg, Matrix.det_neg, hdet, mul_zero])

/-- Over any infinite field `K`, the `K`-linear span of all local automorphisms of `Mu3 K m k`
equals `locAutSubmodule K m k`. -/
theorem span_isLocalAutomorphism_eq_locAutSubmodule [Infinite K] :
    Submodule.span K {Δ : Mu3 K m k →ₗ[K] Mu3 K m k | IsLocalAutomorphism K (Mu3 K m k) Δ} =
      locAutSubmodule K m k := by
  classical
  refine le_antisymm (Submodule.span_le.mpr fun Δ hΔ ↦ ((isLocalAutomorphism_iff Δ).mp hΔ).1)
    fun Δ hΔ ↦ ?_
  let M := LinearMap.toMatrix basis basis Δ
  obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset
    (((Finset.univ.image fun i : Fin m ↦ -M (Sum.inl i) (Sum.inl i)) ∪
      ((locBlock22₁ M).charpoly.roots.map Neg.neg).toFinset) ∪
      ((locBlock22₃ M).charpoly.roots.map Neg.neg).toFinset)
  simp only [Finset.mem_union, Finset.mem_image, Multiset.mem_toFinset, Multiset.mem_map,
    Finset.mem_univ, true_and, not_or, not_exists] at hc
  have hmem := Submodule.add_mem _ hΔ (Submodule.smul_mem _ c id_mem_locAutSubmodule)
  have hloc : IsLocalAutomorphism K (Mu3 K m k) (Δ + c • LinearMap.id) := by
    refine (isLocalAutomorphism_iff _).mpr ⟨hmem, (bijective_iff_diag_isUnit hmem).mpr
      ⟨fun i heq ↦ hc.1.1 i ?_, ?_, ?_⟩⟩
    · simp only [map_add, map_smul, LinearMap.toMatrix_id, Matrix.add_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one] at heq; linear_combination -heq
    · rw [map_add, map_smul, LinearMap.toMatrix_id, locBlock22₁_add, locBlock22₁_smul,
        locBlock22₁_one]
      exact isUnit_add_smul_one_of_not_root _ c fun hr ↦ hc.1.2 (-c) ⟨hr, neg_neg c⟩
    · rw [map_add, map_smul, LinearMap.toMatrix_id, locBlock22₃_add, locBlock22₃_smul,
        locBlock22₃_one]
      exact isUnit_add_smul_one_of_not_root _ c fun hr ↦ hc.2 (-c) ⟨hr, neg_neg c⟩
  rw [show Δ = (Δ + c • LinearMap.id) - c • LinearMap.id by simp]
  exact Submodule.sub_mem _ (Submodule.subset_span hloc) (Submodule.smul_mem _ c
    (Submodule.subset_span (isLocalAutomorphism_of_equiv (RightLeibnizEquiv.refl :
      RightLeibnizEquiv K (Mu3 K m k) _))))

end CounterexamplesAndProper

section DimensionFormula

/-- Canonical product of function and matrix spaces parameterizing `locAutSubmodule K m k`. -/
abbrev LocAutParam (K : Type u) (m k : ℕ) : Type u :=
  (Fin m → K) × K × ((c : Fin (m - 2)) → Fin (m - 2 - c.1) → K) ×
    (Fin (2 * k) → K) × (Fin k → K) × (Fin k → K) × (Fin k → K) ×
    Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K × Matrix (Fin k) (Fin k) K

section DimensionEquiv

variable {K : Type u} {m k : ℕ} [Field K] [Fact (5 ≤ m)]

/-- Block matrix associated to a parameter tuple in `LocAutParam K m k`. -/
def locAutMatrix (p : LocAutParam K m k) :
    Matrix (Fin m ⊕ Fin (2 * k)) (Fin m ⊕ Fin (2 * k)) K :=
  have hm : 5 ≤ m := Fact.out
  Matrix.fromBlocks
    (Matrix.of fun j i ↦ if hi0 : i.1 = 0 then p.1 j
      else if hi1 : i.1 = 1 then if j.1 = 0 then 0
        else if j.1 = 1 then p.1 ⟨0, by omega⟩ + p.1 ⟨1, by omega⟩
        else if j.1 < m - 1 then p.1 j else p.2.1
      else if hj : i.1 ≤ j.1 then p.2.2.1 ⟨i.1 - 2, by omega⟩ ⟨j.1 - i.1, by dsimp; omega⟩
      else 0)
    (Matrix.of fun j s ↦ if h : j.1 = m - 1 ∧ s.1 < k then p.2.2.2.2.2.2.1 ⟨s.1, h.2⟩ else 0)
    (Matrix.of fun r i ↦ if i.1 = 0 then p.2.2.2.1 r
      else if h : i.1 = 1 ∧ k ≤ r.1 then p.2.2.2.2.1 ⟨r.1 - k, by omega⟩
      else if h : i.1 = 2 ∧ k ≤ r.1 then p.2.2.2.2.2.1 ⟨r.1 - k, by omega⟩ else 0)
    (Matrix.of fun r s ↦ if hr : r.1 < k then
        if hs : s.1 < k then p.2.2.2.2.2.2.2.1 ⟨r.1, hr⟩ ⟨s.1, hs⟩ else 0
      else if hs : s.1 < k then p.2.2.2.2.2.2.2.2.1 ⟨r.1 - k, by omega⟩ ⟨s.1, hs⟩
      else p.2.2.2.2.2.2.2.2.2 ⟨r.1 - k, by omega⟩ ⟨s.1 - k, by omega⟩)

private theorem locAutMatrix_isLocAutMatrixForm (p : LocAutParam K m k) :
    IsLocAutMatrixForm (locAutMatrix p) := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨fun j i hji ↦ by
      simp only [locAutMatrix, Matrix.fromBlocks_apply₁₁, Matrix.of_apply]
      split_ifs <;> first | rfl | omega,
    by simp [locAutMatrix],
    fun i _ him ↦ by simp [locAutMatrix, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, him],
    fun r i hi ↦ by
      simp [locAutMatrix, show i.1 ≠ 0 by omega, show i.1 ≠ 1 by omega, show i.1 ≠ 2 by omega],
    fun r hr ↦ by simp [locAutMatrix, show ¬ k ≤ r.1 by omega],
    fun r hr ↦ by simp [locAutMatrix, show ¬ k ≤ r.1 by omega],
    fun j s hjs ↦ by simp [locAutMatrix, hjs],
    fun r s hr hs ↦ by simp [locAutMatrix, hr, show ¬ s.1 < k by omega]⟩

private def extractLocAutParam (M : Mat K m k) (hm : 5 ≤ m := Fact.out) : LocAutParam K m k :=
  (fun j ↦ M (Sum.inl j) (Sum.inl ⟨0, by omega⟩),
   M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inl ⟨1, by omega⟩),
   fun c r ↦ M (Sum.inl ⟨c.1 + 2 + r.1, by omega⟩) (Sum.inl ⟨c.1 + 2, by omega⟩),
   fun r ↦ M (Sum.inr r) (Sum.inl ⟨0, by omega⟩),
   fun r ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inl ⟨1, by omega⟩),
   fun r ↦ M (Sum.inr ⟨k + r.1, by omega⟩) (Sum.inl ⟨2, by omega⟩),
   fun s ↦ M (Sum.inl ⟨m - 1, by omega⟩) (Sum.inr ⟨s.1, by omega⟩),
   locBlock22₁ M, locBlock22₂ M, locBlock22₃ M)

/-- Explicit `K`-linear equivalence between `locAutSubmodule K m k` and the canonical parameter
product `LocAutParam K m k`. -/
noncomputable def locAutLinearEquiv : locAutSubmodule K m k ≃ₗ[K] LocAutParam K m k where
  toFun Δ := extractLocAutParam (LinearMap.toMatrix basis basis Δ.1)
  map_add' _ _ := by ext <;> simp [extractLocAutParam]
  map_smul' _ _ := by ext <;> simp [extractLocAutParam]
  invFun p := ⟨Matrix.toLin (basis (R := K) (m := m) (k := k))
    (basis (R := K) (m := m) (k := k)) (locAutMatrix p),
    by rw [mem_locAutSubmodule_iff, LinearMap.toMatrix_toLin]
       exact locAutMatrix_isLocAutMatrixForm p⟩
  left_inv Δ := by
    have hm : 5 ≤ m := Fact.out
    refine Subtype.ext <| (LinearMap.toMatrix (basis (R := K) (m := m) (k := k))
      (basis (R := K) (m := m) (k := k))).injective ?_
    rw [LinearMap.toMatrix_toLin]; let M := LinearMap.toMatrix basis basis Δ.1
    have hM : IsLocAutMatrixForm M := mem_locAutSubmodule_iff.mp Δ.2
    change locAutMatrix (extractLocAutParam M) = M
    ext u v; rcases u with j | r <;> rcases v with i | s <;>
      simp only [locAutMatrix, extractLocAutParam, Matrix.of_apply, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂]
    · split_ifs with hi0 hi1 hj0 hj1 hjm hij
      · exact congrArg (M (Sum.inl j) ∘ Sum.inl) (Fin.ext hi0.symm)
      · exact (hM.1 j i (by omega)).symm
      · rw [← hM.2.1, show j = ⟨1, by omega⟩ from Fin.ext hj1]
        exact congrArg (M (Sum.inl ⟨1, by omega⟩) ∘ Sum.inl) (Fin.ext hi1.symm)
      · rw [hM.2.2.1 j (by omega) hjm]
        exact congrArg (M (Sum.inl j) ∘ Sum.inl) (Fin.ext hi1.symm)
      · rw [show j = ⟨m - 1, by omega⟩ from Fin.ext (by dsimp; have := j.2; omega)]
        exact congrArg (M (Sum.inl ⟨m - 1, by omega⟩) ∘ Sum.inl) (Fin.ext hi1.symm)
      · congr 2 <;> exact Fin.ext (by simp; omega)
      · exact (hM.1 j i (Nat.lt_of_not_le hij)).symm
    · split_ifs with hjs
      · exact congrArg (fun x ↦ M (Sum.inl x) (Sum.inr s)) (Fin.ext (by simp [hjs.1]))
      · exact (hM.2.2.2.2.2.2.1 j s hjs).symm
    · split_ifs with hi0 h1 h2
      · exact congrArg (M (Sum.inr r) ∘ Sum.inl) (Fin.ext hi0.symm)
      · congr 2 <;> exact Fin.ext (by simp [h1.1, Nat.add_sub_cancel' h1.2])
      · congr 2 <;> exact Fin.ext (by simp [h2.1, Nat.add_sub_cancel' h2.2])
      · rcases (by omega : i.1 = 1 ∨ i.1 = 2 ∨ 3 ≤ i.1) with hi1 | hi2 | hi3
        · exact (show i = ⟨1, by omega⟩ from Fin.ext hi1) ▸ (hM.2.2.2.2.1 r (by omega)).symm
        · exact (show i = ⟨2, by omega⟩ from Fin.ext hi2) ▸ (hM.2.2.2.2.2.1 r (by omega)).symm
        · exact (hM.2.2.2.1 r i hi3).symm
    · split_ifs with hr hs hs'
      · rfl
      · exact (hM.2.2.2.2.2.2.2 r s hr (Nat.not_lt.mp hs)).symm
      · simp only [locBlock22₂_apply]; congr 2; exact Fin.ext (by simp; omega)
      · simp only [locBlock22₃_apply]; congr 2 <;> exact Fin.ext (by simp; omega)
  right_inv p := by
    have hm : 5 ≤ m := Fact.out; rcases p with ⟨a0, β, tail, b₁, b₂, b₃, c₁₂, d₁, d₂, d₃⟩
    simp only [extractLocAutParam, LinearMap.toMatrix_toLin, Prod.mk.injEq]
    refine ⟨funext fun j ↦ by simp [locAutMatrix],
      by simp [locAutMatrix, show m - 1 ≠ 0 by omega, show m - 1 ≠ 1 by omega],
      funext fun c ↦ funext fun r ↦ by simp [locAutMatrix, show c.1 + 2 ≠ 1 by omega,
        show c.1 + 2 ≤ c.1 + 2 + r.1 by omega]; rfl,
      funext fun r ↦ by simp [locAutMatrix],
      funext fun r ↦ by simp [locAutMatrix, show k ≤ k + r.1 by omega],
      funext fun r ↦ by simp [locAutMatrix, show k ≤ k + r.1 by omega],
      funext fun s ↦ by simp [locAutMatrix, s.2], by ext r s; simp [locAutMatrix, r.2, s.2],
      by ext r s; simp [locAutMatrix, show ¬ k + r.1 < k by omega, s.2],
      by ext r s; simp [locAutMatrix, show ¬ k + r.1 < k by omega, show ¬ k + s.1 < k by omega]⟩

@[simp] theorem locAutLinearEquiv_symm_apply (p : LocAutParam K m k) :
    (locAutLinearEquiv.symm p : Mu3 K m k →ₗ[K] Mu3 K m k) =
      Matrix.toLin (basis (R := K) (m := m) (k := k))
        (basis (R := K) (m := m) (k := k)) (locAutMatrix p) := by rfl

end DimensionEquiv

private theorem sum_range_sub_eq (n : ℕ) : 2 * (∑ c ∈ Finset.range n, (n - c)) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ', Nat.sub_zero]; simp only [Nat.succ_sub_succ_eq_sub]; linarith

private theorem tri_mul_two {m : ℕ} (hm : 5 ≤ m) :
    2 * (m * (m + 1) / 2) = m * (m + 1) ∧ m - 2 ≤ m * (m + 1) / 2 :=
  have h2 := Nat.two_mul_div_two_of_even (Nat.even_mul_succ_self m)
  ⟨h2, by have : 2 * m ≤ m * (m + 1) := by nlinarith
          omega⟩

/-- Exact dimension of `locAutSubmodule K m k` in natural numbers. -/
theorem finrank_locAutSubmodule_eq (K : Type u) [Field K] (m k : ℕ) [Fact (5 ≤ m)] :
    Module.finrank K (locAutSubmodule K m k) = m * (m + 1) / 2 - (m - 2) + 5 * k + 3 * k ^ 2 := by
  have hm : 5 ≤ m := Fact.out; obtain ⟨hT2, hTle⟩ := tri_mul_two hm
  rw [(locAutLinearEquiv (K := K) (m := m) (k := k)).finrank_eq]
  simp only [LocAutParam, Module.finrank_prod, Module.finrank_pi_fintype, Module.finrank_matrix,
    Module.finrank_self, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul,
    mul_one]
  set S := ∑ c : Fin (m - 2), (m - 2 - c.1)
  have hS : 2 * S = (m - 2) * (m - 1) := by
    rw [show S = ∑ c ∈ Finset.range (m - 2), (m - 2 - c) from
      Fin.sum_univ_eq_sum_range (fun c ↦ m - 2 - c) (m - 2), sum_range_sub_eq]; congr 1; omega
  zify [hTle, show 2 ≤ m by omega] at hT2 ⊢
  zify [show 2 ≤ m by omega, show 1 ≤ m by omega] at hS; nlinarith [hS, hT2]

/-- Remark 4.5 dimension identity for $\mu_3$:
`2 * dim LocAut(μ₃) + 4kn + n = n² + 10k² + 12k + 4` where `n = m + 2k`. -/
theorem finrank_locAutSubmodule (K : Type u) [Field K] (m k : ℕ) [Fact (5 ≤ m)] :
    2 * Module.finrank K (locAutSubmodule K m k) + 4 * k * (m + 2 * k) + (m + 2 * k) =
      (m + 2 * k) ^ 2 + 10 * k ^ 2 + 12 * k + 4 := by
  have hm : 5 ≤ m := Fact.out; obtain ⟨hT2, hTle⟩ := tri_mul_two hm
  rw [finrank_locAutSubmodule_eq K m k]
  zify [hTle, show 2 ≤ m by omega] at hT2 ⊢; nlinarith [hT2]

/-- The space of local automorphisms of `Mu3 K m k` has strictly larger dimension than `AutParam`
(Corollary 4.6 inequality for $\mu_3$). -/
theorem finrank_autParam_lt_finrank_locAutSubmodule (K : Type u) [Field K] (m k : ℕ)
    [Fact (5 ≤ m)] :
    Module.finrank K (AutParam K m k) < Module.finrank K (locAutSubmodule K m k) := by
  have hm : 5 ≤ m := Fact.out; obtain ⟨hT2, hTle⟩ := tri_mul_two hm
  rw [finrank_autParam K m k, finrank_locAutSubmodule_eq K m k]
  zify [hTle, show 2 ≤ m by omega] at hT2 ⊢
  nlinarith [hT2, show (5 : ℤ) ≤ m by omega, sq_nonneg (k : ℤ)]

end DimensionFormula

end Mu3

end Papers.arxiv_2306_11111
