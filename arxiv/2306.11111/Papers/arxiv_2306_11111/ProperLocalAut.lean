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

public import Papers.arxiv_2306_11111.Mu1LocalAut
public import Papers.arxiv_2306_11111.Mu2LocalAut
public import Papers.arxiv_2306_11111.Mu3LocalAut

/-!
# Proper Local Automorphisms and Dimension Comparisons Across $\mu_1, \mu_2, \mu_3$

Unified summary of the automorphism and local-automorphism dimension formulas (Remarks 3.4 and
4.5), strict dimension inequalities between automorphisms and local automorphisms, Corollary 4.6
establishing the existence of proper local automorphisms on all three families
$\mu_1, \mu_2, \mu_3$ over an arbitrary field `K`, and explicit counterexamples to the literal
upper-triangular index printings in Theorems 4.2 and 4.3, all proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2306_11111.Mu1.finrank_autParam_lt_finrank_locAutSubmodule`: strict
  dimension gap `dim Aut(μ₁) < dim LocAut(μ₁)` over any field `K` (`4 ≤ m`).
- `Papers.arxiv_2306_11111.remark3_4_dimensions`: unified statement of Remark 3.4 parameter-space
  dimensions (including the repaired `Mu2` dimension `n + 2k²` and refutation of `n + 2k² + 1`).
- `Papers.arxiv_2306_11111.remark4_5_dimensions`: unified statement of Remark 4.5 dimension
  identities (including the repaired `Mu2` formula and refutation of the source `+ 4` term).
- `Papers.arxiv_2306_11111.remark4_5_spans_of_isAlgClosed`: linear-span characterizations over
  algebraically closed fields for $\mu_1, \mu_2, \mu_3$.
- `Papers.arxiv_2306_11111.finrank_autParam_lt_finrank_locAutSubmodule_all`: combined strict
  dimension inequalities $\dim \mathrm{Aut}(\mu_i) < \dim \mathrm{LocAut}(\mu_i)$ ($i = 1, 2, 3$).
- `Papers.arxiv_2306_11111.corollary_4_6`: Corollary 4.6 over any field `K` (`Mu1`, `Mu2`, `Mu3`
  all admit proper local automorphisms).
- `Papers.arxiv_2306_11111.thm4_2_upper_triangular_counterexample` and
  `Papers.arxiv_2306_11111.thm4_3_upper_triangular_counterexample`: counterexamples showing that
  genuine local automorphisms of `Mu2` and `Mu3` have nonzero entries strictly below the main
  diagonal, refuting the literal upper-triangular $\Delta_{1,1}$ index ranges printed in
  Theorems 4.2 and 4.3.

## Source correspondence

- `main.tex` (`arXiv:2306.11111`):
  - Remark 3.4 (`\label{remsec 1.4.1}`, lines 419--427): `remark3_4_dimensions`.
  - Theorems 4.2--4.3 (`\label{sec1.4.3}`, lines 590--616; `\label{sec1.4.4}`, lines 620--647):
    `thm4_2_upper_triangular_counterexample`, `thm4_3_upper_triangular_counterexample`.
  - Remark 4.5 (`\label{remsec 1.4.2}`, lines 686--694): `remark4_5_dimensions`,
    `remark4_5_spans_of_isAlgClosed`.
  - Corollary 4.6 (lines 696--701): `finrank_autParam_lt_finrank_locAutSubmodule_all`,
    `corollary_4_6`.

## Formalization Notes

- Remark 3.4 (`main.tex:423`) prints $\dim \mathrm{Aut}(\mu_2) = n + 2k^2 + 1$ instead of
  $n + 2k^2$, and line 426 / line 693 state $n \ge 2k + 4$, whereas $\mu_3$ ($p = 2k + 1$)
  requires $n \ge 2k + 5$ ($m = n - 2k \ge 5$).
- Theorems 4.2 and 4.3 (`main.tex:601, 631`) print upper-triangular indices $i \ge j$ on
  $e_{j,i}$ in $\Delta_{1,1}$ instead of lower-triangular $e_{i,j}$, refuted by
  `thm4_2_upper_triangular_counterexample` and `thm4_3_upper_triangular_counterexample`.
- Remark 4.5 (`main.tex:689--691`) writes `LocDer` for `LocAut` and prints
  $(n^2 + 10k^2 - 4kn + n + 2k + 4)/2$ for $\mu_2$ instead of $(n^2 + 10k^2 - 4kn + n + 2k)/2$.
-/

public section

universe u

namespace Papers.arxiv_2306_11111

open RightLeibnizAlgebra

namespace Mu1

/-- Strict dimension inequality `dim Aut(μ₁) < dim LocAut(μ₁)` over any field `K` (`4 ≤ m`). -/
theorem finrank_autParam_lt_finrank_locAutSubmodule (K : Type u) [Field K] (m k : ℕ)
    [Fact (4 ≤ m)] :
    Module.finrank K (AutParam K m k) < Module.finrank K (locAutSubmodule K m k) := by
  have hm : 4 ≤ m := Fact.out
  rw [finrank_autParam (K := K) (m := m) (k := k),
    finrank_locAutSubmodule (K := K) (m := m) (k := k)]
  have hdiv : 2 * (m * (m + 1) / 2) = m * (m + 1) :=
    Nat.mul_div_cancel' (Nat.even_mul_succ_self m).two_dvd
  nlinarith

end Mu1

section Synthesis

/-- Remark 3.4: dimensions of the automorphism parameter spaces of
$\mu_1, \mu_2, \mu_3$ over any field `K`, together with the refutation of the source formula
`n + 2k² + 1` for $\mu_2$. -/
theorem remark3_4_dimensions (K : Type u) [Field K] (m₁ k₁ m₂ k₂ m₃ k₃ : ℕ) [Fact (1 ≤ k₂)] :
    Module.finrank K (Mu1.AutParam K m₁ k₁) = (m₁ + 2 * k₁) + 2 * k₁ ^ 2 + k₁ ∧
      Module.finrank K (Mu2.AutParam K m₂ k₂) = (m₂ + 2 * k₂) + 2 * k₂ ^ 2 ∧
      Module.finrank K (Mu2.AutParam K m₂ k₂) ≠ (m₂ + 2 * k₂) + 2 * k₂ ^ 2 + 1 ∧
      Module.finrank K (Mu3.AutParam K m₃ k₃) = (m₃ + 2 * k₃) + 2 * k₃ ^ 2 + 2 * k₃ + 1 :=
  ⟨Mu1.finrank_autParam (K := K) (m := m₁) (k := k₁), Mu2.finrank_autParam K m₂ k₂,
    Mu2.finrank_autParam_ne_source K m₂ k₂, Mu3.finrank_autParam K m₃ k₃⟩

/-- Remark 4.5: polynomial dimension identities for `locAutSubmodule`
of $\mu_1, \mu_2, \mu_3$ over any field `K` (with $n_i = m_i + 2k_i$), together with the
refutation of the source `+ 4` term for $\mu_2$. -/
theorem remark4_5_dimensions (K : Type u) [Field K] (m₁ k₁ m₂ k₂ m₃ k₃ : ℕ)
    [Fact (4 ≤ m₁)] [Fact (4 ≤ m₂)] [Fact (1 ≤ k₂)] [Fact (5 ≤ m₃)] :
    2 * Module.finrank K (Mu1.locAutSubmodule K m₁ k₁) + 4 * k₁ * (m₁ + 2 * k₁) =
        (m₁ + 2 * k₁) ^ 2 + 10 * k₁ ^ 2 + (m₁ + 2 * k₁) + 6 * k₁ ∧
      2 * Module.finrank K (Mu2.locAutSubmodule K m₂ k₂) + 4 * k₂ * (m₂ + 2 * k₂) =
        (m₂ + 2 * k₂) ^ 2 + 10 * k₂ ^ 2 + (m₂ + 2 * k₂) + 2 * k₂ ∧
      2 * Module.finrank K (Mu2.locAutSubmodule K m₂ k₂) + 4 * k₂ * (m₂ + 2 * k₂) ≠
        (m₂ + 2 * k₂) ^ 2 + 10 * k₂ ^ 2 + (m₂ + 2 * k₂) + 2 * k₂ + 4 ∧
      2 * Module.finrank K (Mu3.locAutSubmodule K m₃ k₃) + 4 * k₃ * (m₃ + 2 * k₃) +
          (m₃ + 2 * k₃) =
        (m₃ + 2 * k₃) ^ 2 + 10 * k₃ ^ 2 + 12 * k₃ + 4 :=
  ⟨Mu1.two_mul_finrank_locAutSubmodule, Mu2.two_mul_finrank_locAutSubmodule,
    Mu2.finrank_locAutSubmodule_ne_source, Mu3.finrank_locAutSubmodule K m₃ k₃⟩

/-- Over an algebraically closed field `K`, the linear span of local automorphisms equals
`locAutSubmodule K mᵢ kᵢ` for all three families $\mu_1, \mu_2, \mu_3$. -/
theorem remark4_5_spans_of_isAlgClosed (K : Type u) [Field K] [IsAlgClosed K]
    (m₁ k₁ m₂ k₂ m₃ k₃ : ℕ) [Fact (4 ≤ m₁)] [Fact (4 ≤ m₂)] [Fact (1 ≤ k₂)] [Fact (5 ≤ m₃)] :
    Submodule.span K {Δ : Mu1 K m₁ k₁ →ₗ[K] Mu1 K m₁ k₁ |
        IsLocalAutomorphism K (Mu1 K m₁ k₁) Δ} = Mu1.locAutSubmodule K m₁ k₁ ∧
      Submodule.span K {Δ : Mu2 K m₂ k₂ →ₗ[K] Mu2 K m₂ k₂ |
        IsLocalAutomorphism K (Mu2 K m₂ k₂) Δ} = Mu2.locAutSubmodule K m₂ k₂ ∧
      Submodule.span K {Δ : Mu3 K m₃ k₃ →ₗ[K] Mu3 K m₃ k₃ |
        IsLocalAutomorphism K (Mu3 K m₃ k₃) Δ} = Mu3.locAutSubmodule K m₃ k₃ :=
  ⟨Mu1.span_isLocalAutomorphism_eq_locAutSubmodule,
    Mu2.span_isLocalAutomorphism_eq_locAutSubmodule,
    Mu3.span_isLocalAutomorphism_eq_locAutSubmodule⟩

/-- Combined strict dimension inequalities $\dim \mathrm{Aut}(\mu_i) < \dim \mathrm{LocAut}(\mu_i)$
across $\mu_1, \mu_2, \mu_3$ over any field `K`. -/
theorem finrank_autParam_lt_finrank_locAutSubmodule_all (K : Type u) [Field K]
    (m₁ k₁ m₂ k₂ m₃ k₃ : ℕ) [Fact (4 ≤ m₁)] [Fact (4 ≤ m₂)] [Fact (1 ≤ k₂)] [Fact (5 ≤ m₃)] :
    Module.finrank K (Mu1.AutParam K m₁ k₁) < Module.finrank K (Mu1.locAutSubmodule K m₁ k₁) ∧
      Module.finrank K (Mu2.AutParam K m₂ k₂) < Module.finrank K (Mu2.locAutSubmodule K m₂ k₂) ∧
      Module.finrank K (Mu3.AutParam K m₃ k₃) < Module.finrank K (Mu3.locAutSubmodule K m₃ k₃) :=
  ⟨Mu1.finrank_autParam_lt_finrank_locAutSubmodule K m₁ k₁,
    Mu2.finrank_autParam_lt_finrank_locAutSubmodule,
    Mu3.finrank_autParam_lt_finrank_locAutSubmodule K m₃ k₃⟩

/-- Corollary 4.6: over any field `K`, each of the algebras $\mu_1, \mu_2, \mu_3$ admits a proper
local automorphism. -/
theorem corollary_4_6 (K : Type u) [Field K] (m₁ k₁ m₂ k₂ m₃ k₃ : ℕ)
    [Fact (4 ≤ m₁)] [Fact (4 ≤ m₂)] [Fact (1 ≤ k₂)] [Fact (5 ≤ m₃)] :
    (∃ Φ : Mu1 K m₁ k₁ →ₗ[K] Mu1 K m₁ k₁, IsProperLocalAutomorphism K (Mu1 K m₁ k₁) Φ) ∧
      (∃ Φ : Mu2 K m₂ k₂ →ₗ[K] Mu2 K m₂ k₂, IsProperLocalAutomorphism K (Mu2 K m₂ k₂) Φ) ∧
      (∃ Φ : Mu3 K m₃ k₃ →ₗ[K] Mu3 K m₃ k₃, IsProperLocalAutomorphism K (Mu3 K m₃ k₃) Φ) :=
  ⟨⟨Mu1.properExampleMap, Mu1.properExampleMap_isProperLocalAut⟩,
    ⟨Mu2.properLocalAut, Mu2.properLocalAut_isProperLocalAut⟩,
    ⟨Mu3.properLocalAut K m₃ k₃, Mu3.properLocalAut_isProperLocalAut⟩⟩

/-- Counterexample to the literal upper-triangular $\Delta_{1,1}$ index range printed in Theorem 4.2
(`\label{sec1.4.3}`, `main.tex:601`): on `Mu2 K m k`, `Mu2.properLocalAut` is a local automorphism
with nonzero entry `1` strictly below the diagonal at `(Sum.inl ⟨m - 1, _⟩, Sum.inl ⟨1, _⟩)`. -/
theorem thm4_2_upper_triangular_counterexample (K : Type u) [Field K] (m k : ℕ)
    [Fact (4 ≤ m)] [Fact (1 ≤ k)] :
    ∃ Δ : Mu2 K m k →ₗ[K] Mu2 K m k,
      IsLocalAutomorphism K (Mu2 K m k) Δ ∧
      LinearMap.toMatrix Mu2.basis Mu2.basis Δ
        (Sum.inl ⟨m - 1, by have : 4 ≤ m := Fact.out; omega⟩)
        (Sum.inl ⟨1, by have : 4 ≤ m := Fact.out; omega⟩) ≠ 0 := by
  have hm : 4 ≤ m := Fact.out
  refine ⟨Mu2.properLocalAut, Mu2.properLocalAut_isProperLocalAut.1, ?_⟩
  rw [LinearMap.toMatrix_apply, Mu2.basis_inl, Mu2.basis_repr_inl, Mu2.properLocalAut_apply]
  simp [Mu2.eVec_e, show (1 : ℕ) ≠ m - 1 by omega]

/-- Counterexample to the literal upper-triangular $\Delta_{1,1}$ index range printed in Theorem 4.3
(`\label{sec1.4.4}`, `main.tex:631`): on `Mu3 K m k`, `Mu3.properLocalAut` is a local automorphism
with nonzero entry `1` strictly below the diagonal at `(Sum.inl ⟨m - 1, _⟩, Sum.inl ⟨2, _⟩)`. -/
theorem thm4_3_upper_triangular_counterexample (K : Type u) [Field K] (m k : ℕ) [Fact (5 ≤ m)] :
    ∃ Δ : Mu3 K m k →ₗ[K] Mu3 K m k,
      IsLocalAutomorphism K (Mu3 K m k) Δ ∧
      LinearMap.toMatrix (Mu3.basis (R := K) (m := m) (k := k))
        (Mu3.basis (R := K) (m := m) (k := k)) Δ
        (Sum.inl ⟨m - 1, by have : 5 ≤ m := Fact.out; omega⟩)
        (Sum.inl ⟨2, by have : 5 ≤ m := Fact.out; omega⟩) ≠ 0 := by
  have hm : 5 ≤ m := Fact.out
  refine ⟨Mu3.properLocalAut K m k, Mu3.properLocalAut_isProperLocalAut.1, ?_⟩
  rw [LinearMap.toMatrix_apply, Mu3.basis_inl, Mu3.basis_repr_inl, Mu3.properLocalAut_apply]
  simp [Mu3.eVec_e, show (2 : ℕ) ≠ m - 1 by omega]

end Synthesis

end Papers.arxiv_2306_11111
