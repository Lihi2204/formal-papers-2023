module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Juemin Lin, Jianchun Wu, "Deciding whether
   a mapping torus is of full rank", arXiv:2306.07602, https://arxiv.org/abs/2306.07602.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_07602.Defs

/-!
# Section 2: Preliminaries on Orbit Generators, Entry GCD, and Mapping Tori

This module formalizes all results of Section 2 of Juemin Lin and Jianchun Wu,
*Deciding whether a mapping torus is of full rank* (`arXiv:2306.07602`):
- `lemma_2_2_minOrbitGen_sub_smul_one` (Lemma 2.2): $m_A = m_{A - \lambda I}$.
- `lemma_2_3_rank_mappingTorus` and `lemma_2_3_rank_mappingTorusOfAddAut` (Lemma 2.3):
  $\mathrm{rank}(\mathbb{Z}^n \rtimes_\phi \mathbb{Z}) = m_A + 1$ (Levitt--Metaftsis).
- `lemma_2_4_minOrbitGen_conj` (Lemma 2.4): integral conjugacy invariance of
  $m_A$.
- `lemma_2_5_minOrbitGen_eq_dim_of_entryGcd_ne_one` (Lemma 2.5):
  $\gcd(A) \neq 1 \implies m_A = n$.
- `lemma_2_6_entryGcd_mul` (Lemma 2.6): $\gcd(A X B) = \gcd(X)$ for
  $A \in GL_n(\mathbb{Z})$ and $B \in GL_m(\mathbb{Z})$.
-/

public section

namespace Papers.arxiv_2306_07602

open PaperLib

/-- **Lemma 2.2**: Shifting an integer matrix by a scalar multiple of the identity
preserves the minimal number of orbit generators, $m_{A - \lambda I} = m_A$. -/
theorem lemma_2_2_minOrbitGen_sub_smul_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (c : ℤ) :
    minOrbitGen (A - c • 1) = minOrbitGen A :=
  Matrix.minOrbitGen_sub_smul_one A c

/-- **Lemma 2.3 (`\label{LM}`, Levitt--Metaftsis, GL version)**: The rank of the free abelian
mapping torus $\mathbb{Z}^n \rtimes_g \mathbb{Z}$ induced by $g \in GL_n(\mathbb{Z})$ equals
$m_g + 1$. -/
theorem lemma_2_3_rank_mappingTorus {n : ℕ} (g : GL (Fin n) ℤ) :
    Group.rank (mappingTorus g) = minOrbitGen (g : Matrix (Fin n) (Fin n) ℤ) + 1 :=
  FreeByCyclic.rank_freeAbelianMappingTorus g

/-- **Lemma 2.3 (`\label{LM}`, Levitt--Metaftsis, automorphism version)**: The rank of the free
abelian mapping torus $\mathbb{Z}^n \rtimes_\phi \mathbb{Z}$ induced by
$\phi \in \mathrm{Aut}(\mathbb{Z}^n)$ equals $m_A + 1$, where $A \in GL_n(\mathbb{Z})$ is the
matrix of $\phi$ in the standard basis. -/
theorem lemma_2_3_rank_mappingTorusOfAddAut {n : ℕ} (φ : AddAut (Fin n → ℤ)) :
    Group.rank (mappingTorusOfAddAut φ) =
      minOrbitGen (LinearMap.toMatrix' (φ.toIntLinearEquiv.toLinearMap)) + 1 :=
  FreeByCyclic.rank_freeAbelianMappingTorusOfAddAut φ

/-- **Lemma 2.4**: The minimal orbit generator count $m_A$ is invariant under
integral conjugacy. -/
theorem lemma_2_4_minOrbitGen_conj {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℤ}
    (h : IsIntegrallyConjugate A B) : minOrbitGen A = minOrbitGen B := by
  obtain ⟨X, rfl⟩ := (isIntegrallyConjugate_def A B).mp h
  exact (Matrix.minOrbitGen_conj X A).symm

/-- **Lemma 2.5**: If the greatest common divisor $\gcd(A)$ of all entries of an
$n \times n$ integer matrix $A$ is not $1$, then $m_A = n$. -/
theorem lemma_2_5_minOrbitGen_eq_dim_of_entryGcd_ne_one {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ)
    (h : entryGcd A ≠ 1) : minOrbitGen A = n :=
  Matrix.minOrbitGen_eq_dim_of_entryGcd_ne_one A h

/-- **Lemma 2.6**: Multiplying an $n \times m$ integer matrix $X$ on the left by
$A \in GL_n(\mathbb{Z})$ and on the right by $B \in GL_m(\mathbb{Z})$ preserves $\gcd(X)$. -/
theorem lemma_2_6_entryGcd_mul {n m : ℕ} (X : Matrix (Fin n) (Fin m) ℤ)
    (A : GL (Fin n) ℤ) (B : GL (Fin m) ℤ) :
    entryGcd ((A : Matrix (Fin n) (Fin n) ℤ) * X * (B : Matrix (Fin m) (Fin m) ℤ)) =
      entryGcd X :=
  Matrix.entryGcd_unit_mul_unit A X B

end Papers.arxiv_2306_07602
