module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v1), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ReedMuller.Basic
public import PaperLib.LinearAlgebra.Projectivization.ZeroLocus
public import Mathlib.LinearAlgebra.Projectivization.Cardinality
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.InformationTheory.Coding.Equivalence
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Projective Reed-Muller Codes, Projective Reduction, and Basic Evaluation Properties

This module formalizes the foundational definitions and Section 2 results of Sudhir R. Ghorpade
and Rati Ludhani, *"On the Minimum Distance, Minimum Weight Codewords, and the Dimension of
Projective Reed-Muller Codes"* (`arXiv:2309.10196v1`), proved unconditionally under standard Lean
axioms.

## Main declarations

- `Papers.«arxiv-2309.10196».projCard`, `Papers.«arxiv-2309.10196».fintypeCard_projectivization`:
  the projective point-count sequence $p_k = 1 + q + \dots + q^k$ ($k \ge 0$) and $p_k = 0$
  ($k < 0$), matching $|\mathbb{P}^m(\mathbb{F}_q)| = p_m$.
- `Papers.«arxiv-2309.10196».lastNonzeroIdx`, `Papers.«arxiv-2309.10196».normRep`,
  `Papers.«arxiv-2309.10196».eq_normRep_iff`, `Papers.«arxiv-2309.10196».normRep_injective`:
  the unique normalized coordinate representative in $F^{m+1}$ of each point of
  $\mathbb{P}^m(F)$ whose last nonzero coordinate equals $1$.
- `Papers.«arxiv-2309.10196».codeword`, `Papers.«arxiv-2309.10196».projEvalLinearMap`,
  `Papers.«arxiv-2309.10196».projectiveReedMullerCode`,
  `Papers.«arxiv-2309.10196».isPermutationEquivalent_reindex_projectiveReedMullerCode`:
  homogeneous evaluation at normalized projective representatives and the projective Reed-Muller
  code $\mathsf{PRM}_q(d, m)$.
- `Papers.«arxiv-2309.10196».reduceCoord`, `Papers.«arxiv-2309.10196».projReduceExp`,
  `Papers.«arxiv-2309.10196».projReduce`, `Papers.«arxiv-2309.10196».IsProjectivelyReduced`,
  `Papers.«arxiv-2309.10196».projReducedSubmodule`: projective reduction of monomials and
  polynomials, pointwise evaluation invariance, and the subspace $C_q(d, m)$ of projectively
  reduced homogeneous polynomials of degree $d$.
- `Papers.«arxiv-2309.10196».projZeroFinset`, `Papers.«arxiv-2309.10196».codewordSupport`,
  `Papers.«arxiv-2309.10196».affZeroFinset`: projective zero sets $V(G)$, codeword supports,
  affine zero sets $Z(f)$, and their Hamming-weight identities.
- `Papers.«arxiv-2309.10196».projEval_injOn_projReducedSubmodule`,
  `Papers.«arxiv-2309.10196».map_projReducedSubmodule_eq_projectiveReedMullerCode`,
  `Papers.«arxiv-2309.10196».projReducedEvalEquiv` (Lemma 2.1),
  `Papers.«arxiv-2309.10196».card_projZeroFinset_le_projCard_sub_one` (Corollary 2.2), and
  `Papers.«arxiv-2309.10196».lagrangeHomogPoly`,
  `Papers.«arxiv-2309.10196».projectiveReedMullerCode_eq_top_of_ge`,
  `Papers.«arxiv-2309.10196».projectiveReedMullerCode_eq_of_ge` (Lemma 2.3).
-/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial
open scoped BigOperators LinearAlgebra.Projectivization

/-! ### 1. Projective space cardinality sequence $p_k$ -/

/-- The projective point-count sequence $p_k$: equal to $\sum_{i=0}^k q^i$ for $k \ge 0$, and $0$
for $k < 0$. -/
def projCard (q : ℕ) (k : ℤ) : ℕ :=
  if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), q ^ i

/-- Unfolding equation for `projCard`. -/
theorem projCard_def (q : ℕ) (k : ℤ) :
    projCard q k = if k < 0 then 0 else ∑ i ∈ Finset.range (k.toNat + 1), q ^ i := by rfl

/-- For negative $k$, $p_k = 0$. -/
@[simp, grind =]
theorem projCard_of_neg {q : ℕ} {k : ℤ} (hk : k < 0) : projCard q k = 0 := by simp [projCard, hk]

/-- For nonnegative $k$, $p_k = \sum_{i=0}^{k} q^i$. -/
theorem projCard_of_nonneg {q : ℕ} {k : ℤ} (hk : 0 ≤ k) :
    projCard q k = ∑ i ∈ Finset.range (k.toNat + 1), q ^ i := by simp [projCard, not_lt.mpr hk]

/-- For a natural number $n$, $p_n = \sum_{i=0}^n q^i$. -/
@[simp, grind =]
theorem projCard_natCast (q n : ℕ) :
    projCard q (n : ℤ) = ∑ i ∈ Finset.range (n + 1), q ^ i := by simp [projCard]

/-- At index $0$, $p_0 = 1$. -/
@[simp]
theorem projCard_zero (q : ℕ) : projCard q 0 = 1 := by simp [projCard]

/-- At index $-1$, $p_{-1} = 0$. -/
theorem projCard_neg_one (q : ℕ) : projCard q (-1) = 0 := by simp

/-- Step identity $p_{n+1} = p_n + q^{n+1}$ for natural indices. -/
theorem projCard_succ (q n : ℕ) :
    projCard q ((n + 1 : ℕ) : ℤ) = projCard q (n : ℤ) + q ^ (n + 1) := by
  rw [projCard_natCast, projCard_natCast, Finset.sum_range_succ]

/-- Uniform recurrence $p_{n-1} + q^n = p_n$ holding for every $n \in \mathbb{N}$ (including
$n = 0$, where $p_{-1} = 0$). -/
theorem projCard_sub_one_add_pow (q n : ℕ) :
    projCard q ((n : ℤ) - 1) + q ^ n = projCard q (n : ℤ) := by
  cases n with
  | zero => simp
  | succ m =>
    have h : (((m + 1 : ℕ) : ℤ) - 1) = (m : ℤ) := by omega
    rw [h, ← projCard_succ]

/-- Every nonnegative projective point count $p_n$ is strictly positive. -/
theorem projCard_pos (q n : ℕ) : 0 < projCard q (n : ℤ) := by
  rw [projCard_natCast, Finset.sum_range_succ', pow_zero]; omega

/-- Geometric telescoping identity $p_n (q - 1) = q^{n+1} - 1$ for $q \ge 1$. -/
theorem projCard_mul_sub_one {q : ℕ} (hq : 1 ≤ q) (n : ℕ) :
    projCard q (n : ℤ) * (q - 1) = q ^ (n + 1) - 1 := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [projCard_succ, add_mul, ih, Nat.mul_sub_one, pow_succ q (m + 1)]
    have hpow : 1 ≤ q ^ (m + 1) := Nat.one_le_pow (m + 1) q hq
    have hle : q ^ (m + 1) ≤ q ^ (m + 1) * q := Nat.le_mul_of_pos_right _ (by omega)
    omega

/-- Scoped `Fintype` instance on the projective space $\mathbb{P}^m(F)$ over a finite field $F$. -/
noncomputable scoped instance instFintypeProjectivization (F : Type*) [Field F] [Fintype F]
    (m : ℕ) : Fintype (ℙ F (Fin (m + 1) → F)) :=
  Fintype.ofFinite _

/-- The cardinality of $\mathbb{P}^m(F)$ over a finite field $F$ of size $q$ equals $p_m$. -/
theorem fintypeCard_projectivization (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    Fintype.card (ℙ F (Fin (m + 1) → F)) = projCard (Fintype.card F) (m : ℤ) := by
  have h := Projectivization.card_of_finrank (k := F) (V := Fin (m + 1) → F)
    (Module.finrank_fin_fun (R := F) (n := m + 1))
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h
  rw [h, projCard_natCast]

/-! ### 2. Normalized projective coordinate representatives -/

/-- The largest coordinate index $j \in \mathrm{Fin}(m + 1)$ at which the chosen nonzero
representative `P.rep` of a projective point `P` is nonzero. Below we prove that this index depends
only on `P` and equals the last nonzero coordinate of every representative of `P`. -/
noncomputable def lastNonzeroIdx {F : Type*} [Field F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) : Fin (m + 1) := by
  classical
  exact (Finset.univ.filter fun j : Fin (m + 1) ↦ P.rep j ≠ 0).max'
    (by
      obtain ⟨j, hj⟩ := Function.ne_iff.mp P.rep_ne_zero
      exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, hj⟩⟩)

private theorem rep_lastNonzeroIdx_ne_zero {F : Type*} [Field F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) : P.rep (lastNonzeroIdx P) ≠ 0 := by
  classical
  have hmem : lastNonzeroIdx P ∈ Finset.univ.filter (fun j : Fin (m + 1) ↦ P.rep j ≠ 0) := by
    dsimp [lastNonzeroIdx]; convert Finset.max'_mem _ _
  exact (Finset.mem_filter.mp hmem).2

private theorem rep_eq_zero_of_gt {F : Type*} [Field F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) {k : Fin (m + 1)} (hk : lastNonzeroIdx P < k) :
    P.rep k = 0 := by
  classical
  by_contra hne
  have hle : k ≤ lastNonzeroIdx P := by
    dsimp [lastNonzeroIdx]
    convert Finset.le_max' (Finset.univ.filter fun j : Fin (m + 1) ↦ P.rep j ≠ 0) k
      (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hne⟩)
  exact not_le_of_gt hk hle

/-- The unique representative in $F^{m+1}$ of a projective point $P \in \mathbb{P}^m(F)$ whose
last nonzero coordinate equals $1$. -/
noncomputable def normRep {F : Type*} [Field F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) : Fin (m + 1) → F :=
  (P.rep (lastNonzeroIdx P))⁻¹ • P.rep

/-- Unfolding equation for `normRep`. -/
theorem normRep_def {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    normRep P = (P.rep (lastNonzeroIdx P))⁻¹ • P.rep := by rfl

/-- At `lastNonzeroIdx P`, the normalized representative `normRep P` equals $1$. -/
@[simp, grind =]
theorem normRep_lastNonzeroIdx {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    normRep P (lastNonzeroIdx P) = 1 := by exact inv_mul_cancel₀ (rep_lastNonzeroIdx_ne_zero P)

/-- Every coordinate strictly after `lastNonzeroIdx P` of `normRep P` vanishes. -/
theorem normRep_eq_zero_of_gt {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F))
    {k : Fin (m + 1)} (hk : lastNonzeroIdx P < k) : normRep P k = 0 := by
  change (P.rep (lastNonzeroIdx P))⁻¹ * P.rep k = 0
  rw [rep_eq_zero_of_gt P hk, mul_zero]

/-- Every nonzero coordinate of `normRep P` has index at most `lastNonzeroIdx P`. -/
theorem le_lastNonzeroIdx_of_normRep_ne_zero {F : Type*} [Field F] {m : ℕ}
    (P : ℙ F (Fin (m + 1) → F)) {k : Fin (m + 1)} (hk : normRep P k ≠ 0) :
    k ≤ lastNonzeroIdx P := by
  by_contra hlt; exact hk (normRep_eq_zero_of_gt P (lt_of_not_ge hlt))

/-- The normalized representative `normRep P` is a nonzero vector in $F^{m+1}$. -/
theorem normRep_ne_zero {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    normRep P ≠ 0 := by
  intro h
  have h1 : normRep P (lastNonzeroIdx P) = 0 := congr_fun h (lastNonzeroIdx P)
  rw [normRep_lastNonzeroIdx] at h1
  exact one_ne_zero h1

/-- Projectivizing `normRep P` recovers `P`. -/
@[simp, grind =]
theorem mk_normRep {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    Projectivization.mk F (normRep P) (normRep_ne_zero P) = P := by
  conv_rhs => rw [← P.mk_rep]
  rw [Projectivization.mk_eq_mk_iff']
  exact ⟨(P.rep (lastNonzeroIdx P))⁻¹, rfl⟩

/-- The underlying $1$-dimensional subspace of `P` is spanned by `normRep P`. -/
theorem submodule_eq_span_normRep {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    P.submodule = Submodule.span F {normRep P} := by
  conv_lhs => rw [← mk_normRep P]
  exact Projectivization.submodule_mk (normRep P) (normRep_ne_zero P)

/-- The normalized representative `normRep P` belongs to `P.submodule`. -/
theorem normRep_mem_submodule {F : Type*} [Field F] {m : ℕ} (P : ℙ F (Fin (m + 1) → F)) :
    normRep P ∈ P.submodule := by
  rw [submodule_eq_span_normRep]; exact Submodule.mem_span_singleton_self (normRep P)

/-- Every nonzero vector representing `P` is a nonzero scalar multiple of `normRep P`. -/
theorem exists_ne_zero_smul_normRep {F : Type*} [Field F] {m : ℕ}
    {P : ℙ F (Fin (m + 1) → F)} {v : Fin (m + 1) → F} (hv : v ≠ 0)
    (hmk : Projectivization.mk F v hv = P) :
    ∃ c : F, c ≠ 0 ∧ v = c • normRep P := by
  rw [← mk_normRep P, Projectivization.mk_eq_mk_iff] at hmk
  obtain ⟨u, hu⟩ := hmk
  exact ⟨(u : F), u.ne_zero, hu.symm⟩

/-- If `v` is already normalized so that `v j = 1` and `v k = 0` for all `k > j`, then
`lastNonzeroIdx` of `[v]` equals `j`. -/
theorem lastNonzeroIdx_mk_of_isNormalized {F : Type*} [Field F] {m : ℕ}
    {v : Fin (m + 1) → F} (hv : v ≠ 0) {j : Fin (m + 1)}
    (hvj : v j = 1) (hvk : ∀ k, j < k → v k = 0) :
    lastNonzeroIdx (Projectivization.mk F v hv) = j := by
  set P := Projectivization.mk F v hv
  obtain ⟨c, hc0, hvc⟩ := exists_ne_zero_smul_normRep hv (P := P) rfl
  have hle₁ : lastNonzeroIdx P ≤ j := by
    by_contra hlt
    have hv0 : v (lastNonzeroIdx P) = 0 := hvk (lastNonzeroIdx P) (lt_of_not_ge hlt)
    rw [hvc, Pi.smul_apply, smul_eq_mul, normRep_lastNonzeroIdx, mul_one] at hv0
    exact hc0 hv0
  have hle₂ : j ≤ lastNonzeroIdx P := by
    apply le_lastNonzeroIdx_of_normRep_ne_zero P
    intro h0
    have hv1 : v j = 0 := by rw [hvc, Pi.smul_apply, smul_eq_mul, h0, mul_zero]
    rw [hvj] at hv1
    exact one_ne_zero hv1
  exact le_antisymm hle₁ hle₂

/-- If `v` is normalized so that `v j = 1` and `v k = 0` for all `k > j`, then `normRep` of `[v]`
is `v` itself. -/
theorem normRep_mk_of_isNormalized {F : Type*} [Field F] {m : ℕ}
    {v : Fin (m + 1) → F} (hv : v ≠ 0) {j : Fin (m + 1)}
    (hvj : v j = 1) (hvk : ∀ k, j < k → v k = 0) :
    normRep (Projectivization.mk F v hv) = v := by
  set P := Projectivization.mk F v hv
  have hj : lastNonzeroIdx P = j := lastNonzeroIdx_mk_of_isNormalized hv hvj hvk
  obtain ⟨c, _, hvc⟩ := exists_ne_zero_smul_normRep hv (P := P) rfl
  have hc1 : c = 1 := by
    have h1 := congr_fun hvc (lastNonzeroIdx P)
    rw [Pi.smul_apply, smul_eq_mul, normRep_lastNonzeroIdx, mul_one, hj, hvj] at h1
    exact h1.symm
  rw [hvc, hc1, one_smul]

/-- Canonical characterization of `normRep P`: a vector `v` equals `normRep P` if and only if `v`
is a representative of `P` whose last nonzero coordinate equals $1$. -/
theorem eq_normRep_iff {F : Type*} [Field F] {m : ℕ}
    {P : ℙ F (Fin (m + 1) → F)} {v : Fin (m + 1) → F} :
    v = normRep P ↔
      ∃ (hv : v ≠ 0) (j : Fin (m + 1)),
        v j = 1 ∧ (∀ k, j < k → v k = 0) ∧ Projectivization.mk F v hv = P := by
  constructor
  · rintro rfl
    exact ⟨normRep_ne_zero P, lastNonzeroIdx P, normRep_lastNonzeroIdx P,
      fun k hk ↦ normRep_eq_zero_of_gt P hk, mk_normRep P⟩
  · rintro ⟨hv, j, hvj, hvk, rfl⟩
    exact (normRep_mk_of_isNormalized hv hvj hvk).symm

/-- Taking normalized projective representatives is injective on $\mathbb{P}^m(F)$. -/
theorem normRep_injective {F : Type*} [Field F] {m : ℕ} :
    Function.Injective (normRep (F := F) (m := m)) := by
  intro P Q hPQ
  apply Projectivization.submodule_injective
  rw [submodule_eq_span_normRep P, submodule_eq_span_normRep Q, hPQ]

/-! ### 3. Projective evaluation and projective Reed-Muller codes -/

/-- The codeword on $\mathbb{P}^m(F)$ obtained by evaluating a multivariate polynomial
$G \in F[X_0, \dots, X_m]$ at the normalized representative `normRep P` of each projective point
$P \in \mathbb{P}^m(F)$. -/
noncomputable def codeword (F : Type*) [Field F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) : ℙ F (Fin (m + 1) → F) → F :=
  fun P ↦ MvPolynomial.eval (normRep P) G

/-- Unfolding equation for `codeword`. -/
theorem codeword_def (F : Type*) [Field F] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) F) :
    codeword F G = fun P ↦ MvPolynomial.eval (normRep P) G := by rfl

/-- Coordinatewise evaluation formula for `codeword`. -/
@[simp, grind =]
theorem codeword_apply (F : Type*) [Field F] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) F)
    (P : ℙ F (Fin (m + 1) → F)) : codeword F G P = MvPolynomial.eval (normRep P) G := by rfl

/-- Evaluating the zero polynomial yields the zero word. -/
@[simp]
theorem codeword_zero (F : Type*) [Field F] {m : ℕ} :
    codeword F (0 : MvPolynomial (Fin (m + 1)) F) = 0 := by ext P; simp

/-- Evaluating the constant polynomial $1$ yields the all-ones word. -/
@[simp]
theorem codeword_one (F : Type*) [Field F] {m : ℕ} :
    codeword F (1 : MvPolynomial (Fin (m + 1)) F) = 1 := by ext P; simp

/-- Projective codeword evaluation preserves addition. -/
theorem codeword_add (F : Type*) [Field F] {m : ℕ} (G₁ G₂ : MvPolynomial (Fin (m + 1)) F) :
    codeword F (G₁ + G₂) = codeword F G₁ + codeword F G₂ := by ext P; simp

/-- Projective codeword evaluation preserves subtraction. -/
theorem codeword_sub (F : Type*) [Field F] {m : ℕ} (G₁ G₂ : MvPolynomial (Fin (m + 1)) F) :
    codeword F (G₁ - G₂) = codeword F G₁ - codeword F G₂ := by ext P; simp

/-- Projective codeword evaluation preserves negation. -/
theorem codeword_neg (F : Type*) [Field F] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) F) :
    codeword F (-G) = -codeword F G := by ext P; simp

/-- Projective codeword evaluation preserves multiplication. -/
theorem codeword_mul (F : Type*) [Field F] {m : ℕ} (G₁ G₂ : MvPolynomial (Fin (m + 1)) F) :
    codeword F (G₁ * G₂) = codeword F G₁ * codeword F G₂ := by ext P; simp

/-- Projective codeword evaluation preserves powers. -/
theorem codeword_pow (F : Type*) [Field F] {m : ℕ} (G : MvPolynomial (Fin (m + 1)) F) (n : ℕ) :
    codeword F (G ^ n) = codeword F G ^ n := by ext P; simp

/-- Projective codeword evaluation preserves scalar multiplication. -/
theorem codeword_smul (F : Type*) [Field F] {m : ℕ} (c : F) (G : MvPolynomial (Fin (m + 1)) F) :
    codeword F (c • G) = c • codeword F G := by ext P; simp

/-- Multiplying by `MvPolynomial.C c` scales the projective codeword by `c`. -/
theorem codeword_C_mul (F : Type*) [Field F] {m : ℕ} (c : F) (G : MvPolynomial (Fin (m + 1)) F) :
    codeword F (MvPolynomial.C c * G) = c • codeword F G := by ext P; simp

/-- Projective codeword evaluation commutes with finite sums. -/
theorem codeword_sum (F : Type*) [Field F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial (Fin (m + 1)) F) :
    codeword F (∑ i ∈ s, g i) = ∑ i ∈ s, codeword F (g i) := by ext P; simp

/-- Projective codeword evaluation commutes with finite products. -/
theorem codeword_prod (F : Type*) [Field F] {m : ℕ} {ι : Type*}
    (s : Finset ι) (g : ι → MvPolynomial (Fin (m + 1)) F) :
    codeword F (∏ i ∈ s, g i) = ∏ i ∈ s, codeword F (g i) := by ext P; simp

/-- The $F$-linear projective evaluation map
$\mathrm{Ev} : F[X_0, \dots, X_m]_d \to F^{\mathbb{P}^m(F)}$ on homogeneous polynomials of
degree $d$. -/
noncomputable def projEvalLinearMap (F : Type*) [Field F] (d m : ℕ) :
    MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d →ₗ[F] (ℙ F (Fin (m + 1) → F) → F) where
  toFun G := codeword F G.1
  map_add' G₁ G₂ := codeword_add F G₁.1 G₂.1
  map_smul' c G := codeword_smul F c G.1

/-- Unfolding equation for `projEvalLinearMap`. -/
theorem projEvalLinearMap_def (F : Type*) [Field F] (d m : ℕ) :
    projEvalLinearMap F d m =
      { toFun := fun G ↦ codeword F G.1
        map_add' := fun G₁ G₂ ↦ codeword_add F G₁.1 G₂.1
        map_smul' := fun c G ↦ codeword_smul F c G.1 } := by rfl

/-- Applying `projEvalLinearMap` to a homogeneous polynomial equals `codeword`. -/
theorem projEvalLinearMap_eq_codeword (F : Type*) [Field F] (d m : ℕ)
    (G : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d) :
    projEvalLinearMap F d m G = codeword F G.1 := by rfl

/-- Pointwise evaluation formula for `projEvalLinearMap`. -/
@[simp, grind =]
theorem projEvalLinearMap_apply (F : Type*) [Field F] (d m : ℕ)
    (G : MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d) (P : ℙ F (Fin (m + 1) → F)) :
    projEvalLinearMap F d m G P = MvPolynomial.eval (normRep P) G.1 := by rfl

/-- The projective Reed-Muller code $\mathsf{PRM}_F(d, m)$ of order $d$ over $F$: the image of
homogeneous polynomials of degree $d$ in $m + 1$ variables under projective evaluation at
normalized representatives of $\mathbb{P}^m(F)$. -/
noncomputable def projectiveReedMullerCode (F : Type*) [Field F] (d m : ℕ) :
    TauCeti.LinearCode F (ℙ F (Fin (m + 1) → F)) :=
  LinearMap.range (projEvalLinearMap F d m)

/-- Unfolding equation for `projectiveReedMullerCode`. -/
theorem projectiveReedMullerCode_def (F : Type*) [Field F] (d m : ℕ) :
    projectiveReedMullerCode F d m = LinearMap.range (projEvalLinearMap F d m) := by rfl

/-- Membership in `projectiveReedMullerCode F d m` holds if and only if the word is the projective
codeword of a homogeneous polynomial of degree $d$. -/
@[simp, grind =]
theorem mem_projectiveReedMullerCode_iff {F : Type*} [Field F] {d m : ℕ}
    {c : ℙ F (Fin (m + 1) → F) → F} :
    c ∈ projectiveReedMullerCode F d m ↔
      ∃ G : MvPolynomial (Fin (m + 1)) F, G.IsHomogeneous d ∧ codeword F G = c := by
  simp only [projectiveReedMullerCode, LinearMap.mem_range, Subtype.exists,
    MvPolynomial.mem_homogeneousSubmodule, projEvalLinearMap_eq_codeword, exists_prop]

/-- The codeword of any homogeneous polynomial of degree $d$ belongs to
`projectiveReedMullerCode F d m`. -/
theorem codeword_mem_projectiveReedMullerCode {F : Type*} [Field F] {d m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) :
    codeword F G ∈ projectiveReedMullerCode F d m :=
  mem_projectiveReedMullerCode_iff.mpr ⟨G, hG, rfl⟩

/-- Every projective Reed-Muller code $\mathsf{PRM}_F(d, m)$ is nonzero (contains a nonzero
codeword, witnessed by $X_0^d$). -/
theorem projectiveReedMullerCode_ne_bot (F : Type*) [Field F] (d m : ℕ) :
    projectiveReedMullerCode F d m ≠ ⊥ := by
  intro hbot
  have hmem : codeword F (MvPolynomial.X (0 : Fin (m + 1)) ^ d) ∈
      projectiveReedMullerCode F d m :=
    codeword_mem_projectiveReedMullerCode (MvPolynomial.isHomogeneous_X_pow 0 d)
  rw [hbot, Submodule.mem_bot] at hmem
  let v : Fin (m + 1) → F := Pi.single 0 1
  have hv : v ≠ 0 := fun h ↦
    one_ne_zero (α := F) (by simpa [v] using congr_fun h (0 : Fin (m + 1)))
  have hnorm : normRep (Projectivization.mk F v hv) = v :=
    normRep_mk_of_isNormalized hv (Pi.single_eq_same 0 1) fun k hk ↦
      Pi.single_eq_of_ne (ne_of_gt hk) 1
  have heval := congr_fun hmem (Projectivization.mk F v hv)
  simp only [codeword_apply, hnorm, Pi.zero_apply, map_pow, eval_X, v, Pi.single_eq_same,
    one_pow] at heval
  exact one_ne_zero heval

/-- Reindexing $\mathbb{P}^m(F)$ by any ordered listing $P_1, \dots, P_{p_m}$ yields a permutation
equivalent linear code in $F^{p_m}$. -/
theorem isPermutationEquivalent_reindex_projectiveReedMullerCode
    (F : Type*) [Field F] [Fintype F] (d m : ℕ)
    (e : Fin (projCard (Fintype.card F) (m : ℤ)) ≃ ℙ F (Fin (m + 1) → F)) :
    TauCeti.IsPermutationEquivalent (projectiveReedMullerCode F d m)
      ((projectiveReedMullerCode F d m).map (LinearEquiv.funCongrLeft F F e).toLinearMap) := by
  rw [TauCeti.isPermutationEquivalent_iff]
  exact ⟨e.symm, by simp⟩

/-! ### 4. Projective reduction and projectively reduced polynomials $C_q(d, m)$ -/

private theorem univ_eq_filter_lt_union_insert_gt {m : ℕ} (j : Fin (m + 1)) :
    (Finset.univ : Finset (Fin (m + 1))) =
      Finset.univ.filter (· < j) ∪ insert j (Finset.univ.filter (j < ·)) := by
  ext r
  simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_filter, Finset.mem_insert,
    true_and, true_iff]
  rcases lt_trichotomy r j with h | rfl | h
  · exact Or.inl h
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr h)

private theorem disjoint_filter_lt_insert_gt {m : ℕ} (j : Fin (m + 1)) :
    Disjoint (Finset.univ.filter (· < j)) (insert j (Finset.univ.filter (j < ·))) :=
  Finset.disjoint_left.mpr fun r hr₁ hr₂ ↦ by
    have hlt := (Finset.mem_filter.mp hr₁).2
    rcases Finset.mem_insert.mp hr₂ with rfl | hr₂
    · exact lt_irrefl _ hlt
    · exact lt_asymm hlt (Finset.mem_filter.mp hr₂).2

private theorem sum_univ_lt_eq_gt {α : Type*} [AddCommMonoid α] {m : ℕ}
    (j : Fin (m + 1)) (f : Fin (m + 1) → α) :
    ∑ r : Fin (m + 1), f r =
      (∑ r ∈ Finset.univ.filter (· < j), f r) + f j +
        (∑ r ∈ Finset.univ.filter (j < ·), f r) := by
  conv_lhs => rw [univ_eq_filter_lt_union_insert_gt j]
  rw [Finset.sum_union (disjoint_filter_lt_insert_gt j), Finset.sum_insert (by simp), add_assoc]

private theorem prod_univ_lt_eq_gt {α : Type*} [CommMonoid α] {m : ℕ}
    (j : Fin (m + 1)) (f : Fin (m + 1) → α) :
    ∏ r : Fin (m + 1), f r =
      (∏ r ∈ Finset.univ.filter (· < j), f r) * f j *
        (∏ r ∈ Finset.univ.filter (j < ·), f r) := by
  conv_lhs => rw [univ_eq_filter_lt_union_insert_gt j]
  rw [Finset.prod_union (disjoint_filter_lt_insert_gt j), Finset.prod_insert (by simp), mul_assoc]

private theorem degree_eq_of_isHomogeneous {F : Type*} [CommSemiring F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d)
    {a : Fin (m + 1) →₀ ℕ} (ha : a ∈ G.support) : a.degree = d :=
  (Finsupp.degree_apply a).trans (hG.degree_eq_sum_deg_support ha).symm

/-- Coordinate exponent reduction modulo $q - 1$: sends $0$ to $0$, and sends $a \ge 1$ to the
unique integer $\overline{a} \in \{1, \dots, q - 1\}$ congruent to $a$ modulo $q - 1$. -/
def reduceCoord (q a : ℕ) : ℕ :=
  if a = 0 then 0 else (a - 1) % (q - 1) + 1

/-- Unfolding equation for `reduceCoord`. -/
theorem reduceCoord_def (q a : ℕ) :
    reduceCoord q a = if a = 0 then 0 else (a - 1) % (q - 1) + 1 := by rfl

/-- Reducing exponent $0$ gives $0$. -/
@[simp]
theorem reduceCoord_zero (q : ℕ) : reduceCoord q 0 = 0 := by rfl

/-- Reducing a nonzero exponent gives $(a - 1) \bmod (q - 1) + 1$. -/
theorem reduceCoord_of_ne_zero (q : ℕ) {a : ℕ} (ha : a ≠ 0) :
    reduceCoord q a = (a - 1) % (q - 1) + 1 := by simp [reduceCoord, ha]

/-- For $a \ne 0$, `reduceCoord q a` is at least $1$. -/
theorem one_le_reduceCoord (q : ℕ) {a : ℕ} (ha : a ≠ 0) : 1 ≤ reduceCoord q a := by
  rw [reduceCoord_of_ne_zero q ha]; omega

/-- `reduceCoord q a` vanishes if and only if $a = 0$. -/
@[simp]
theorem reduceCoord_eq_zero_iff {q a : ℕ} : reduceCoord q a = 0 ↔ a = 0 := by
  by_cases ha : a = 0 <;> simp [reduceCoord, ha]

/-- When $a < q$, `reduceCoord q a` leaves $a$ unchanged. -/
theorem reduceCoord_eq_self_of_lt {q a : ℕ} (ha : a < q) : reduceCoord q a = a := by
  by_cases ha0 : a = 0
  · simp [ha0]
  · rw [reduceCoord_of_ne_zero q ha0, Nat.mod_eq_of_lt (by omega)]; omega

/-- For $q \ge 2$, `reduceCoord q a` is strictly less than $q$. -/
theorem reduceCoord_lt {q a : ℕ} (hq : 2 ≤ q) : reduceCoord q a < q := by
  by_cases ha : a = 0
  · subst ha; simp only [reduceCoord_zero]; omega
  · rw [reduceCoord_of_ne_zero q ha]
    have hlt : (a - 1) % (q - 1) < q - 1 := Nat.mod_lt (a - 1) (by omega)
    omega

/-- For $q \ge 2$, `reduceCoord q a` equals $a$ if and only if $a < q$. -/
theorem reduceCoord_eq_self_iff {q a : ℕ} (hq : 2 ≤ q) : reduceCoord q a = a ↔ a < q :=
  ⟨fun h ↦ h ▸ reduceCoord_lt hq, reduceCoord_eq_self_of_lt⟩

/-- `reduceCoord q a` never exceeds $a$. -/
theorem reduceCoord_le (q a : ℕ) : reduceCoord q a ≤ a := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [reduceCoord_of_ne_zero q ha]
    have hle : (a - 1) % (q - 1) ≤ a - 1 := Nat.mod_le (a - 1) (q - 1)
    omega

/-- The difference $a - \overline{a}$ is divisible by $q - 1$. -/
theorem dvd_sub_reduceCoord (q a : ℕ) : (q - 1) ∣ (a - reduceCoord q a) := by
  by_cases ha : a = 0
  · simp [ha]
  · rw [reduceCoord_of_ne_zero q ha]
    refine ⟨(a - 1) / (q - 1), ?_⟩
    have hdiv := Nat.div_add_mod (a - 1) (q - 1)
    have hle : (a - 1) % (q - 1) ≤ a - 1 := Nat.mod_le (a - 1) (q - 1)
    omega

/-- For $q \ge 2$, `reduceCoord q` is idempotent. -/
@[simp]
theorem reduceCoord_idem {q : ℕ} (hq : 2 ≤ q) (a : ℕ) :
    reduceCoord q (reduceCoord q a) = reduceCoord q a :=
  reduceCoord_eq_self_of_lt (reduceCoord_lt hq)

/-- Over a finite field $F$ of cardinality $q$, $x^{\overline{a}} = x^a$ for every $x \in F$ and
every $a \in \mathbb{N}$. -/
theorem pow_reduceCoord_eq_pow {F : Type*} [Field F] [Fintype F] (x : F) (a : ℕ) :
    x ^ reduceCoord (Fintype.card F) a = x ^ a := by
  set q := Fintype.card F
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hx : x = 0
    · subst hx
      have hr : reduceCoord q a ≠ 0 := by have h1 := one_le_reduceCoord q ha; omega
      rw [zero_pow hr, zero_pow ha]
    · obtain ⟨k, hk⟩ := dvd_sub_reduceCoord q a
      have ha_eq : a = reduceCoord q a + (q - 1) * k := by
        have hle := reduceCoord_le q a; omega
      conv_rhs => rw [ha_eq, pow_add, pow_mul, FiniteField.pow_card_sub_one_eq_one x hx, one_pow,
        mul_one]

/-- Projective reduction of a monomial exponent tuple $a \in \mathbb{N}_0^{m+1}$: fixes $0$, and
for a nonzero exponent tuple with last nonzero index $\ell$, reduces each coordinate $i < \ell$ via
`reduceCoord q` while absorbing $\sum_{i < \ell} (a_i - \overline{a}_i)$ into coordinate $\ell$. -/
noncomputable def projReduceExp (q : ℕ) {m : ℕ} (a : Fin (m + 1) →₀ ℕ) : Fin (m + 1) →₀ ℕ :=
  if ha : a.support.Nonempty then
    let ℓ := a.support.max' ha
    Finsupp.equivFunOnFinite.symm fun i ↦
      if i < ℓ then reduceCoord q (a i)
      else if i = ℓ then a ℓ + ∑ j ∈ Finset.univ.filter (· < ℓ), (a j - reduceCoord q (a j))
      else 0
  else 0

/-- Unfolding equation for `projReduceExp`. -/
theorem projReduceExp_def (q : ℕ) {m : ℕ} (a : Fin (m + 1) →₀ ℕ) :
    projReduceExp q a =
      if ha : a.support.Nonempty then
        let ℓ := a.support.max' ha
        Finsupp.equivFunOnFinite.symm fun i ↦
          if i < ℓ then reduceCoord q (a i)
          else if i = ℓ then a ℓ + ∑ j ∈ Finset.univ.filter (· < ℓ), (a j - reduceCoord q (a j))
          else 0
      else 0 := by rfl

/-- Projective exponent reduction fixes the zero exponent tuple. -/
@[simp]
theorem projReduceExp_zero (q : ℕ) {m : ℕ} :
    projReduceExp q (0 : Fin (m + 1) →₀ ℕ) = 0 := by simp [projReduceExp]

private theorem projReduceExp_apply_lt (q : ℕ) {m : ℕ} {a : Fin (m + 1) →₀ ℕ}
    (ha : a.support.Nonempty) {i : Fin (m + 1)} (hi : i < a.support.max' ha) :
    projReduceExp q a i = reduceCoord q (a i) := by simp [projReduceExp, ha, hi]

private theorem projReduceExp_apply_max (q : ℕ) {m : ℕ} {a : Fin (m + 1) →₀ ℕ}
    (ha : a.support.Nonempty) :
    projReduceExp q a (a.support.max' ha) =
      a (a.support.max' ha) +
        ∑ j ∈ Finset.univ.filter (· < a.support.max' ha), (a j - reduceCoord q (a j)) := by
  simp [projReduceExp, ha]

private theorem projReduceExp_apply_gt (q : ℕ) {m : ℕ} {a : Fin (m + 1) →₀ ℕ}
    (ha : a.support.Nonempty) {i : Fin (m + 1)} (hi : a.support.max' ha < i) :
    projReduceExp q a i = 0 := by simp [projReduceExp, ha, not_lt_of_gt hi, ne_of_gt hi]

private theorem projReduceExp_max_ne_zero (q : ℕ) {m : ℕ} {a : Fin (m + 1) →₀ ℕ}
    (ha : a.support.Nonempty) : projReduceExp q a (a.support.max' ha) ≠ 0 := by
  have haℓ : a (a.support.max' ha) ≠ 0 :=
    Finsupp.mem_support_iff.mp (Finset.max'_mem a.support ha)
  rw [projReduceExp_apply_max q ha]; omega

private theorem support_projReduceExp_nonempty_and_max (q : ℕ) {m : ℕ} {a : Fin (m + 1) →₀ ℕ}
    (ha : a.support.Nonempty) :
    ∃ hb : (projReduceExp q a).support.Nonempty,
      (projReduceExp q a).support.max' hb = a.support.max' ha := by
  have hbℓ := projReduceExp_max_ne_zero q ha
  have hb : (projReduceExp q a).support.Nonempty :=
    ⟨a.support.max' ha, Finsupp.mem_support_iff.mpr hbℓ⟩
  refine ⟨hb, le_antisymm ?_ (Finset.le_max' _ _ (Finsupp.mem_support_iff.mpr hbℓ))⟩
  apply Finset.max'_le
  intro i hi
  by_contra hnotle
  exact Finsupp.mem_support_iff.mp hi (projReduceExp_apply_gt q ha (lt_of_not_ge hnotle))

/-- Projective exponent reduction preserves total degree. -/
theorem degree_projReduceExp (q : ℕ) {m : ℕ} (a : Fin (m + 1) →₀ ℕ) :
    (projReduceExp q a).degree = a.degree := by
  by_cases ha : a.support.Nonempty
  · rw [Finsupp.degree_eq_sum, Finsupp.degree_eq_sum,
      sum_univ_lt_eq_gt (a.support.max' ha) (projReduceExp q a),
      sum_univ_lt_eq_gt (a.support.max' ha) a]
    have hlt_sum : ∑ i ∈ Finset.univ.filter (· < a.support.max' ha), projReduceExp q a i =
        ∑ i ∈ Finset.univ.filter (· < a.support.max' ha), reduceCoord q (a i) :=
      Finset.sum_congr rfl fun i hi ↦ projReduceExp_apply_lt q ha (Finset.mem_filter.mp hi).2
    have hgt_b : ∑ i ∈ Finset.univ.filter (a.support.max' ha < ·), projReduceExp q a i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ projReduceExp_apply_gt q ha (Finset.mem_filter.mp hi).2
    have hgt_a : ∑ i ∈ Finset.univ.filter (a.support.max' ha < ·), a i = 0 :=
      Finset.sum_eq_zero fun i hi ↦ by
        by_contra hne
        exact not_le_of_gt (Finset.mem_filter.mp hi).2
          (Finset.le_max' a.support i (Finsupp.mem_support_iff.mpr hne))
    rw [hlt_sum, projReduceExp_apply_max q ha, hgt_b, hgt_a, add_zero, add_zero,
      add_left_comm (∑ i ∈ Finset.univ.filter (· < a.support.max' ha), reduceCoord q (a i)),
      ← Finset.sum_add_distrib, add_comm (a (a.support.max' ha))]
    congr 1
    exact Finset.sum_congr rfl fun i _ ↦ Nat.add_sub_of_le (reduceCoord_le q (a i))
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at ha; simp [ha]

/-- Projective exponent reduction preserves `Finsupp.sum (fun _ e ↦ e)`. -/
theorem sum_projReduceExp (q : ℕ) {m : ℕ} (a : Fin (m + 1) →₀ ℕ) :
    (projReduceExp q a).sum (fun _ e ↦ e) = a.sum (fun _ e ↦ e) :=
  degree_projReduceExp q a

/-- Fixed-point characterization of `projReduceExp` for $q \ge 2$: an exponent tuple $a$ is fixed
by `projReduceExp q` if and only if $a_i < q$ whenever $i < j$ and $a_j \ne 0$. -/
theorem projReduceExp_eq_self_iff {q : ℕ} (hq : 2 ≤ q) {m : ℕ} {a : Fin (m + 1) →₀ ℕ} :
    projReduceExp q a = a ↔ ∀ i j : Fin (m + 1), i < j → a j ≠ 0 → a i < q := by
  constructor
  · intro h i j hij haj
    have hj_mem : j ∈ a.support := Finsupp.mem_support_iff.mpr haj
    have ha : a.support.Nonempty := ⟨j, hj_mem⟩
    have hi_lt : i < a.support.max' ha := lt_of_lt_of_le hij (Finset.le_max' a.support j hj_mem)
    have happ := projReduceExp_apply_lt q ha hi_lt
    rw [h] at happ
    exact happ.symm ▸ reduceCoord_lt hq
  · intro h
    by_cases ha : a.support.Nonempty
    · have haℓ : a (a.support.max' ha) ≠ 0 :=
        Finsupp.mem_support_iff.mp (Finset.max'_mem a.support ha)
      have hred : ∀ i : Fin (m + 1), i < a.support.max' ha → reduceCoord q (a i) = a i :=
        fun i hi ↦ reduceCoord_eq_self_of_lt (h i (a.support.max' ha) hi haℓ)
      ext i
      rcases lt_trichotomy i (a.support.max' ha) with hi | rfl | hi
      · rw [projReduceExp_apply_lt q ha hi, hred i hi]
      · rw [projReduceExp_apply_max q ha, Finset.sum_eq_zero (fun j hj ↦ by
          rw [hred j (Finset.mem_filter.mp hj).2, Nat.sub_self]), add_zero]
      · rw [projReduceExp_apply_gt q ha hi]
        symm
        by_contra hne
        exact not_le_of_gt hi (Finset.le_max' a.support i (Finsupp.mem_support_iff.mpr hne))
    · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at ha; simp [ha]

/-- For $q \ge 2$, `projReduceExp q` is idempotent. -/
@[simp]
theorem projReduceExp_idem {q : ℕ} (hq : 2 ≤ q) {m : ℕ} (a : Fin (m + 1) →₀ ℕ) :
    projReduceExp q (projReduceExp q a) = projReduceExp q a := by
  rw [projReduceExp_eq_self_iff hq]
  by_cases ha : a.support.Nonempty
  · obtain ⟨hb, hmax⟩ := support_projReduceExp_nonempty_and_max q ha
    intro i j hij hbj
    have hj_le : j ≤ a.support.max' ha := by
      rw [← hmax]; exact Finset.le_max' _ j (Finsupp.mem_support_iff.mpr hbj)
    rw [projReduceExp_apply_lt q ha (lt_of_lt_of_le hij hj_le)]
    exact reduceCoord_lt hq
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at ha; simp [ha]

private theorem eval_monomial_projReduceExp {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (x : Fin (m + 1) → F) (a : Fin (m + 1) →₀ ℕ) (c : F) :
    MvPolynomial.eval x (MvPolynomial.monomial (projReduceExp (Fintype.card F) a) c) =
      MvPolynomial.eval x (MvPolynomial.monomial a c) := by
  set q := Fintype.card F
  by_cases ha : a.support.Nonempty
  · have haℓ : a (a.support.max' ha) ≠ 0 :=
      Finsupp.mem_support_iff.mp (Finset.max'_mem a.support ha)
    have hprod_eq : ∀ b : Fin (m + 1) →₀ ℕ,
        MvPolynomial.eval x (MvPolynomial.monomial b c) = c * ∏ i : Fin (m + 1), x i ^ b i := by
      intro b; rw [MvPolynomial.eval_monomial]; congr 1
      exact Finsupp.prod_fintype b (fun i e ↦ x i ^ e) (fun _ ↦ pow_zero _)
    rw [hprod_eq, hprod_eq]
    congr 1
    by_cases hxℓ : x (a.support.max' ha) = 0
    · have hbℓ := projReduceExp_max_ne_zero q ha
      rw [Finset.prod_eq_zero (Finset.mem_univ (a.support.max' ha)) (by rw [hxℓ, zero_pow hbℓ]),
        Finset.prod_eq_zero (Finset.mem_univ (a.support.max' ha)) (by rw [hxℓ, zero_pow haℓ])]
    · refine Finset.prod_congr rfl fun i _ ↦ ?_
      rcases lt_trichotomy i (a.support.max' ha) with hi | rfl | hi
      · rw [projReduceExp_apply_lt q ha hi, pow_reduceCoord_eq_pow]
      · have hdvd : (q - 1) ∣
            ∑ j ∈ Finset.univ.filter (· < a.support.max' ha), (a j - reduceCoord q (a j)) :=
          Finset.dvd_sum fun j _ ↦ dvd_sub_reduceCoord q (a j)
        obtain ⟨k, hk⟩ := hdvd
        rw [projReduceExp_apply_max q ha, hk, pow_add, pow_mul,
          FiniteField.pow_card_sub_one_eq_one _ hxℓ, one_pow, mul_one]
      · have ha0 : a i = 0 := by
          by_contra hne
          exact not_le_of_gt hi (Finset.le_max' a.support i (Finsupp.mem_support_iff.mpr hne))
        rw [projReduceExp_apply_gt q ha hi, ha0]
  · rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at ha; simp [ha]

/-- The $F$-linear projective reduction operator on $F[X_0, \dots, X_m]$, sending each monomial
$c X^a$ to $c X^{\overline{a}}$ where $\overline{a} = \mathrm{projReduceExp}(|F|, a)$. -/
noncomputable def projReduce (F : Type*) [Field F] [Fintype F] (m : ℕ) :
    MvPolynomial (Fin (m + 1)) F →ₗ[F] MvPolynomial (Fin (m + 1)) F where
  toFun G := ∑ a ∈ G.support, MvPolynomial.monomial (projReduceExp (Fintype.card F) a) (G.coeff a)
  map_add' G₁ G₂ := by
    classical
    let s := G₁.support ∪ G₂.support
    have hsum : ∀ G : MvPolynomial (Fin (m + 1)) F, G.support ⊆ s →
        ∑ a ∈ G.support, MvPolynomial.monomial (projReduceExp (Fintype.card F) a) (G.coeff a) =
          ∑ a ∈ s, MvPolynomial.monomial (projReduceExp (Fintype.card F) a) (G.coeff a) := by
      intro G hGs
      refine Finset.sum_subset hGs fun a _ ha ↦ ?_
      rw [MvPolynomial.notMem_support_iff.mp ha, map_zero]
    rw [hsum (G₁ + G₂) MvPolynomial.support_add, hsum G₁ Finset.subset_union_left,
      hsum G₂ Finset.subset_union_right, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hc : (G₁ + G₂).coeff a = G₁.coeff a + G₂.coeff a :=
      (MvPolynomial.lcoeff F a).map_add G₁ G₂
    rw [hc, map_add]
  map_smul' c G := by
    simp only [RingHom.id_apply, Finset.smul_sum]
    have hsub : (c • G).support ⊆ G.support := MvPolynomial.support_smul
    have hsupp :
        ∑ a ∈ (c • G).support,
          MvPolynomial.monomial (projReduceExp (Fintype.card F) a) ((c • G).coeff a) =
        ∑ a ∈ G.support,
          MvPolynomial.monomial (projReduceExp (Fintype.card F) a) ((c • G).coeff a) :=
      Finset.sum_subset hsub fun a _ ha ↦ by rw [MvPolynomial.notMem_support_iff.mp ha, map_zero]
    rw [hsupp]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [MvPolynomial.coeff_smul]
    exact (MvPolynomial.monomial (projReduceExp (Fintype.card F) a)).map_smul c (G.coeff a)

/-- Explicit support-sum formula for `projReduce`. -/
theorem projReduce_eq_sum_support (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (G : MvPolynomial (Fin (m + 1)) F) :
    projReduce F m G =
      ∑ a ∈ G.support, MvPolynomial.monomial (projReduceExp (Fintype.card F) a) (G.coeff a) := by
  rfl

/-- Projective reduction acts on a monomial by applying `projReduceExp (Fintype.card F)` to its
exponent tuple. -/
@[simp, grind =]
theorem projReduce_monomial (F : Type*) [Field F] [Fintype F] (m : ℕ)
    (a : Fin (m + 1) →₀ ℕ) (c : F) :
    projReduce F m (MvPolynomial.monomial a c) =
      MvPolynomial.monomial (projReduceExp (Fintype.card F) a) c := by
  classical
  rw [projReduce_eq_sum_support]
  have hsub : (MvPolynomial.monomial a c).support ⊆ {a} := MvPolynomial.support_monomial_subset
  rw [Finset.sum_subset hsub fun b _ hb ↦ by
    rw [MvPolynomial.notMem_support_iff.mp hb, map_zero]]
  simp

/-- Projective reduction preserves homogeneity of any degree $d$. -/
theorem isHomogeneous_projReduce {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) :
    (projReduce F m G).IsHomogeneous d := by
  rw [projReduce_eq_sum_support]
  refine MvPolynomial.IsHomogeneous.sum G.support _ d fun a ha ↦ ?_
  apply MvPolynomial.isHomogeneous_monomial
  rw [degree_projReduceExp]
  exact degree_eq_of_isHomogeneous hG ha

/-- Projective reduction is idempotent on $F[X_0, \dots, X_m]$. -/
@[simp]
theorem projReduce_idem {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) :
    projReduce F m (projReduce F m G) = projReduce F m G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, projReduce_monomial]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [projReduceExp_idem (Nat.succ_le_of_lt Fintype.one_lt_card)]

/-- Pointwise evaluation invariance: `projReduce F m G` has the same evaluation as `G` at every
vector $x \in F^{m+1}$. -/
theorem eval_projReduce {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (x : Fin (m + 1) → F) (G : MvPolynomial (Fin (m + 1)) F) :
    MvPolynomial.eval x (projReduce F m G) = MvPolynomial.eval x G := by
  conv_lhs => rw [G.as_sum]
  conv_rhs => rw [G.as_sum]
  simp only [map_sum, projReduce_monomial]
  exact Finset.sum_congr rfl fun a _ ↦ eval_monomial_projReduceExp x a (G.coeff a)

/-- Projective reduction leaves the projective codeword unchanged. -/
@[simp, grind =]
theorem codeword_projReduce {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) :
    codeword F (projReduce F m G) = codeword F G := by
  ext P; simp [eval_projReduce]

/-- A polynomial $G \in F[X_0, \dots, X_m]$ over a finite field $F$ is *projectively reduced* if
it equals its own projective reduction. -/
def IsProjectivelyReduced {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) : Prop :=
  projReduce F m G = G

/-- Unfolding equation for `IsProjectivelyReduced`. -/
theorem isProjectivelyReduced_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) :
    IsProjectivelyReduced G = (projReduce F m G = G) := by
  rfl

/-- Support-exponent characterization of projectively reduced polynomials: $G$ is projectively
reduced if and only if for every exponent tuple $a$ in the support of $G$ and every $i < j$ with
$a_j \ne 0$, one has $a_i < |F|$. -/
@[simp, grind =]
theorem isProjectivelyReduced_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} :
    IsProjectivelyReduced G ↔
      ∀ a ∈ G.support, ∀ i j : Fin (m + 1), i < j → a j ≠ 0 → a i < Fintype.card F := by
  have hq : 2 ≤ Fintype.card F := Nat.succ_le_of_lt Fintype.one_lt_card
  constructor
  · intro hG b hb
    rw [IsProjectivelyReduced, projReduce_eq_sum_support] at hG
    classical
    rw [← hG] at hb
    obtain ⟨a, _, hb_mem⟩ := Finset.mem_biUnion.mp (MvPolynomial.support_sum hb)
    have hab : projReduceExp (Fintype.card F) a = b :=
      (Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb_mem)).symm
    have hfix : projReduceExp (Fintype.card F) b = b := by
      rw [← hab, projReduceExp_idem hq]
    exact (projReduceExp_eq_self_iff hq).mp hfix
  · intro h
    rw [IsProjectivelyReduced, projReduce_eq_sum_support]
    conv_rhs => rw [G.as_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    rw [(projReduceExp_eq_self_iff hq).mpr (h a ha)]

/-- The $F$-linear subspace $C_q(d, m)$ of projectively reduced homogeneous polynomials of
degree $d$ in $F[X_0, \dots, X_m]$. -/
noncomputable def projReducedSubmodule (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    Submodule F (MvPolynomial (Fin (m + 1)) F) where
  carrier := {G | G.IsHomogeneous d ∧ IsProjectivelyReduced G}
  zero_mem' := ⟨MvPolynomial.isHomogeneous_zero (Fin (m + 1)) F d, map_zero (projReduce F m)⟩
  add_mem' {G₁ G₂} h₁ h₂ :=
    ⟨h₁.1.add h₂.1, by rw [IsProjectivelyReduced, map_add, h₁.2, h₂.2]⟩
  smul_mem' c {G} h :=
    ⟨(MvPolynomial.mem_homogeneousSubmodule d (c • G)).mp
      (Submodule.smul_mem _ c ((MvPolynomial.mem_homogeneousSubmodule d G).mpr h.1)),
      by rw [IsProjectivelyReduced, map_smul, h.2]⟩

/-- Unfolding equation for `projReducedSubmodule`. -/
theorem projReducedSubmodule_def (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    (projReducedSubmodule F d m : Set (MvPolynomial (Fin (m + 1)) F)) =
      {G | G.IsHomogeneous d ∧ IsProjectivelyReduced G} := by rfl

/-- Membership criterion for `projReducedSubmodule`. -/
@[simp, grind =]
theorem mem_projReducedSubmodule_iff {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} :
    G ∈ projReducedSubmodule F d m ↔ G.IsHomogeneous d ∧ IsProjectivelyReduced G := by rfl

/-- Every element of $C_q(d, m)$ lies in the degree-$d$ homogeneous submodule. -/
theorem projReducedSubmodule_le_homogeneousSubmodule (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    projReducedSubmodule F d m ≤ MvPolynomial.homogeneousSubmodule (Fin (m + 1)) F d :=
  fun _ hG ↦ (MvPolynomial.mem_homogeneousSubmodule d _).mpr hG.1

/-- Projectively reducing any homogeneous polynomial of degree $d$ produces an element of
`projReducedSubmodule F d m`. -/
theorem projReduce_mem_projReducedSubmodule {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) :
    projReduce F m G ∈ projReducedSubmodule F d m :=
  mem_projReducedSubmodule_iff.mpr ⟨isHomogeneous_projReduce hG, projReduce_idem G⟩

/-! ### 5. Projective and affine zero sets, codeword support, and Hamming weight -/

/-- The finite set $V(G) \subseteq \mathbb{P}^m(F)$ of projective zeros of a polynomial
$G \in F[X_0, \dots, X_m]$ over a finite field $F$. -/
noncomputable def projZeroFinset {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) : Finset (ℙ F (Fin (m + 1) → F)) := by
  classical exact Finset.univ.filter fun P ↦ P ∈ Projectivization.zeroLocus (fun _ : Unit ↦ G)

/-- Unfolding equation for `projZeroFinset`. -/
theorem projZeroFinset_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) :
    projZeroFinset G = by
      classical
      exact Finset.univ.filter fun P ↦ P ∈ Projectivization.zeroLocus (fun _ : Unit ↦ G) := by rfl

/-- Membership in `projZeroFinset G` agrees with `Projectivization.zeroLocus`. -/
@[simp, grind =]
theorem mem_projZeroFinset_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ projZeroFinset G ↔ P ∈ Projectivization.zeroLocus (fun _ : Unit ↦ G) := by
  classical simp [projZeroFinset]

/-- For a homogeneous polynomial $G$, $P \in V(G)$ if and only if $G$ vanishes at `normRep P`. -/
theorem mem_projZeroFinset_iff_eval_normRep {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ projZeroFinset G ↔ MvPolynomial.eval (normRep P) G = 0 := by
  conv_lhs => rw [← mk_normRep P, mem_projZeroFinset_iff,
    Projectivization.mk_mem_zeroLocus_iff (fun _ : Unit ↦ hG)]
  simp

/-- For a homogeneous polynomial $G$, $P \in V(G)$ if and only if `codeword F G P = 0`. -/
theorem mem_projZeroFinset_iff_codeword_eq_zero {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ projZeroFinset G ↔ codeword F G P = 0 :=
  mem_projZeroFinset_iff_eval_normRep hG

/-- For a homogeneous polynomial $G$ and nonzero vector $v \in F^{m+1}$, $[v] \in V(G)$ if and
only if $G(v) = 0$. -/
theorem mem_projZeroFinset_mk_iff {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d)
    {v : Fin (m + 1) → F} (hv : v ≠ 0) :
    Projectivization.mk F v hv ∈ projZeroFinset G ↔ MvPolynomial.eval v G = 0 := by
  rw [mem_projZeroFinset_iff, Projectivization.mk_mem_zeroLocus_iff (fun _ : Unit ↦ hG)]; simp

/-- Projective reduction preserves the projective zero set of any polynomial. -/
@[simp]
theorem projZeroFinset_projReduce {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (G : MvPolynomial (Fin (m + 1)) F) :
    projZeroFinset (projReduce F m G) = projZeroFinset G := by
  ext P; simp [eval_projReduce]

/-- For homogeneous polynomials $G_1, G_2$, the projective zero set of $G_1 G_2$ is
$V(G_1) \cup V(G_2)$. -/
theorem projZeroFinset_mul {F : Type*} [Field F] [Fintype F] {m d₁ d₂ : ℕ}
    {G₁ G₂ : MvPolynomial (Fin (m + 1)) F}
    (hG₁ : G₁.IsHomogeneous d₁) (hG₂ : G₂.IsHomogeneous d₂) :
    projZeroFinset (G₁ * G₂) = by classical exact projZeroFinset G₁ ∪ projZeroFinset G₂ := by
  classical
  ext P
  rw [mem_projZeroFinset_iff_eval_normRep (hG₁.mul hG₂), Finset.mem_union,
    mem_projZeroFinset_iff_eval_normRep hG₁, mem_projZeroFinset_iff_eval_normRep hG₂, map_mul,
    mul_eq_zero]

/-- Fundamental identity $|V(G)| + \mathrm{wt}(c_G) = p_m$ for any homogeneous polynomial $G$. -/
theorem card_projZeroFinset_add_hammingNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m d : ℕ} {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) :
    #(projZeroFinset G) + hammingNorm (codeword F G) = projCard (Fintype.card F) (m : ℤ) := by
  have heq : projZeroFinset G = Finset.univ.filter (fun P ↦ codeword F G P = 0) := by
    ext P; simp [mem_projZeroFinset_iff_codeword_eq_zero hG]
  rw [heq, hammingNorm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    fintypeCard_projectivization]

/-- The support $\{P \in \mathbb{P}^m(F) : c(P) \ne 0\}$ of a word $c$ on $\mathbb{P}^m(F)$. -/
noncomputable def codewordSupport {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : ℙ F (Fin (m + 1) → F) → F) : Finset (ℙ F (Fin (m + 1) → F)) := by
  classical exact Finset.univ.filter fun P ↦ c P ≠ 0

/-- Unfolding equation for `codewordSupport`. -/
theorem codewordSupport_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (c : ℙ F (Fin (m + 1) → F) → F) :
    codewordSupport c = by classical exact Finset.univ.filter fun P ↦ c P ≠ 0 := by rfl

/-- Membership criterion for `codewordSupport`. -/
@[simp, grind =]
theorem mem_codewordSupport_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {c : ℙ F (Fin (m + 1) → F) → F} {P : ℙ F (Fin (m + 1) → F)} :
    P ∈ codewordSupport c ↔ c P ≠ 0 := by classical simp [codewordSupport]

/-- The cardinality of `codewordSupport c` equals the Hamming weight `hammingNorm c`. -/
theorem card_codewordSupport_eq_hammingNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (c : ℙ F (Fin (m + 1) → F) → F) : #(codewordSupport c) = hammingNorm c := by
  rw [hammingNorm]; congr 1; ext P; simp

/-- Scaling a word by a nonzero scalar preserves its support. -/
theorem codewordSupport_smul {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {a : F} (ha : a ≠ 0) (c : ℙ F (Fin (m + 1) → F) → F) :
    codewordSupport (a • c) = codewordSupport c := by ext P; simp [ha]

/-- For a homogeneous polynomial $G$, the support of `codeword F G` is the complement
$\mathbb{P}^m(F) \setminus V(G)$. -/
theorem codewordSupport_codeword_eq_sdiff_projZeroFinset {F : Type*} [Field F] [Fintype F]
    {m d : ℕ} {G : MvPolynomial (Fin (m + 1)) F} (hG : G.IsHomogeneous d) :
    codewordSupport (codeword F G) = by classical exact Finset.univ \ projZeroFinset G := by
  classical ext P; simp [mem_projZeroFinset_iff_codeword_eq_zero hG]

/-- The finite set $Z(f) \subseteq F^m$ of affine zeros of a polynomial $f \in F[X_1, \dots, X_m]$
over a finite field $F$. -/
noncomputable def affZeroFinset {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) : Finset (Fin m → F) := by
  classical exact Finset.univ.filter fun x ↦ MvPolynomial.eval x f = 0

/-- Unfolding equation for `affZeroFinset`. -/
theorem affZeroFinset_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (f : MvPolynomial (Fin m) F) :
    affZeroFinset f = by classical exact Finset.univ.filter fun x ↦ MvPolynomial.eval x f = 0 := by
  rfl

/-- Membership criterion for `affZeroFinset`. -/
@[simp, grind =]
theorem mem_affZeroFinset_iff {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {f : MvPolynomial (Fin m) F} {x : Fin m → F} :
    x ∈ affZeroFinset f ↔ MvPolynomial.eval x f = 0 := by classical simp [affZeroFinset]

/-- Fundamental affine identity $|Z(f)| + \mathrm{wt}(\mathrm{ev}(f)) = q^m$. -/
theorem card_affZeroFinset_add_hammingNorm {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {m : ℕ} (f : MvPolynomial (Fin m) F) :
    #(affZeroFinset f) + hammingNorm (TauCeti.evalFuncLinearMap F m f) = Fintype.card F ^ m := by
  have heq : affZeroFinset f =
      Finset.univ.filter (fun x ↦ TauCeti.evalFuncLinearMap F m f x = 0) := by
    ext x; simp [TauCeti.evalFuncLinearMap_apply]
  rw [heq, hammingNorm, Finset.card_filter_add_card_filter_not, Finset.card_univ,
    Fintype.card_fun, Fintype.card_fin]

/-! ### 6. Injectivity on $C_q(d, m)$, projective zero bound, and high-degree surjectivity -/

private def slicePointVec {F : Type*} [Field F] {m : ℕ} (j : Fin (m + 1))
    (x : Fin j.1 → F) : Fin (m + 1) → F :=
  fun r ↦ if h : r.1 < j.1 then x ⟨r.1, h⟩ else if r = j then 1 else 0

private theorem slicePointVec_ne_zero {F : Type*} [Field F] {m : ℕ} (j : Fin (m + 1))
    (x : Fin j.1 → F) : slicePointVec j x ≠ 0 := by
  intro h
  have hj : slicePointVec j x j = 0 := congr_fun h j
  simp [slicePointVec] at hj

private theorem normRep_mk_slicePointVec {F : Type*} [Field F] {m : ℕ} (j : Fin (m + 1))
    (x : Fin j.1 → F) :
    normRep (Projectivization.mk F (slicePointVec j x) (slicePointVec_ne_zero j x)) =
      slicePointVec j x := by
  apply normRep_mk_of_isNormalized (j := j)
  · simp [slicePointVec]
  · intro k hk
    have hnotlt : ¬ k.1 < j.1 := not_lt_of_gt hk
    simp [slicePointVec, hnotlt, ne_of_gt hk]

private noncomputable def truncExp {m : ℕ} (j : Fin (m + 1)) (a : Fin (m + 1) →₀ ℕ) :
    Fin j.1 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i ↦ a ⟨i.1, Nat.lt_trans i.2 j.2⟩

private theorem truncExp_injOn_homogeneous_slice {m d : ℕ} (j : Fin (m + 1)) :
    Set.InjOn (truncExp j)
      {a : Fin (m + 1) →₀ ℕ | a.degree = d ∧ ∀ r : Fin (m + 1), j < r → a r = 0} := by
  rintro a₁ ⟨hd₁, hgt₁⟩ a₂ ⟨hd₂, hgt₂⟩ htr
  have hlt_eq : ∀ r : Fin (m + 1), r < j → a₁ r = a₂ r := by
    intro r hr
    simpa [truncExp] using congr_arg (fun b : Fin j.1 →₀ ℕ ↦ b ⟨r.1, hr⟩) htr
  have hdeg_eq : ∀ b : Fin (m + 1) →₀ ℕ,
      (∀ r : Fin (m + 1), j < r → b r = 0) →
        b.degree = (∑ r ∈ Finset.univ.filter (· < j), b r) + b j := by
    intro b hgt
    rw [Finsupp.degree_eq_sum, sum_univ_lt_eq_gt j b,
      Finset.sum_eq_zero (fun r hr ↦ hgt r (Finset.mem_filter.mp hr).2), add_zero]
  have hsum_lt : ∑ r ∈ Finset.univ.filter (· < j), a₁ r =
      ∑ r ∈ Finset.univ.filter (· < j), a₂ r :=
    Finset.sum_congr rfl fun r hr ↦ hlt_eq r (Finset.mem_filter.mp hr).2
  have hj_eq : a₁ j = a₂ j := by
    have h₁ := hdeg_eq a₁ hgt₁
    have h₂ := hdeg_eq a₂ hgt₂
    omega
  ext r
  rcases lt_trichotomy r j with hr | rfl | hr
  · exact hlt_eq r hr
  · exact hj_eq
  · rw [hgt₁ r hr, hgt₂ r hr]

/-- Projective evaluation vanishes on a projectively reduced homogeneous polynomial
$G \in C_q(d, m)$ if and only if $G = 0$. -/
theorem codeword_eq_zero_iff_of_mem_projReducedSubmodule {F : Type*} [Field F] [Fintype F]
    {d m : ℕ} {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) :
    codeword F G = 0 ↔ G = 0 := by
  refine ⟨fun hcw ↦ ?_, fun h0 ↦ by simp [h0]⟩
  obtain ⟨hG_hom, hG_red⟩ := mem_projReducedSubmodule_iff.mp hG
  rw [isProjectivelyReduced_iff] at hG_red
  by_cases hd0 : d = 0
  · subst hd0
    have hC : G = MvPolynomial.C (G.coeff 0) := by
      conv_lhs =>
        rw [← MvPolynomial.homogeneousComponent_eq_self hG_hom,
          MvPolynomial.homogeneousComponent_zero]
    obtain ⟨P₀⟩ := (inferInstance : Nonempty (ℙ F (Fin (m + 1) → F)))
    have h0 := congr_fun hcw P₀
    rw [hC, codeword_apply, MvPolynomial.eval_C, Pi.zero_apply] at h0
    rw [hC, h0, map_zero]
  · classical
    let S : Fin (m + 1) → Finset (Fin (m + 1) →₀ ℕ) :=
      fun j ↦ G.support.filter fun a ↦ a j ≠ 0 ∧ ∀ r : Fin (m + 1), j < r → a r = 0
    have hS_empty : ∀ k : ℕ, (hk : k < m + 1) → S ⟨k, hk⟩ = ∅ := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        intro hk
        set j : Fin (m + 1) := ⟨k, hk⟩
        have hprev : ∀ a ∈ G.support, a ∉ S j → ∃ ℓ : Fin (m + 1), j < ℓ ∧ a ℓ ≠ 0 := by
          intro a ha hnotS
          have ha_deg : a.degree = d := degree_eq_of_isHomogeneous hG_hom ha
          have ha_ne : a ≠ 0 := fun ha0 ↦ hd0 (by rw [ha0, map_zero] at ha_deg; exact ha_deg.symm)
          have ha_nonempty : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha_ne
          let ℓ := a.support.max' ha_nonempty
          have haℓ : a ℓ ≠ 0 := Finsupp.mem_support_iff.mp (Finset.max'_mem a.support ha_nonempty)
          have ha_in_Sℓ : a ∈ S ℓ := Finset.mem_filter.mpr ⟨ha, haℓ, fun r hr ↦ by
            by_contra hne
            exact not_le_of_gt hr
              (Finset.le_max' a.support r (Finsupp.mem_support_iff.mpr hne))⟩
          rcases lt_trichotomy ℓ j with hlt | heq | hgt
          · exfalso
            have hempty := ih ℓ.1 hlt ℓ.2
            rw [Fin.eta] at hempty
            rw [hempty] at ha_in_Sℓ
            exact Finset.notMem_empty a ha_in_Sℓ
          · exfalso
            rw [heq] at ha_in_Sℓ
            exact hnotS ha_in_Sℓ
          · exact ⟨ℓ, hgt, haℓ⟩
        let g : MvPolynomial (Fin j.1) F :=
          ∑ a ∈ S j, MvPolynomial.monomial (truncExp j a) (G.coeff a)
        have hg_red : g ∈ TauCeti.reducedMvPolySubmodule F j.1 := by
          refine Submodule.sum_mem _ fun a haS ↦ ?_
          rw [TauCeti.mem_reducedMvPolySubmodule_iff]
          intro b hb i
          have hb_eq : b = truncExp j a :=
            Finset.mem_singleton.mp (MvPolynomial.support_monomial_subset hb)
          obtain ⟨haG, haj, _⟩ := Finset.mem_filter.mp haS
          rw [hb_eq]
          simpa [truncExp] using hG_red a haG ⟨i.1, Nat.lt_trans i.2 j.2⟩ j i.2 haj
        have hg_eval : ∀ x : Fin j.1 → F, MvPolynomial.eval x g = 0 := by
          intro x
          let P := Projectivization.mk F (slicePointVec j x) (slicePointVec_ne_zero j x)
          have h0 : MvPolynomial.eval (slicePointVec j x) G = 0 := by
            have h := congr_fun hcw P
            rwa [codeword_apply, normRep_mk_slicePointVec, Pi.zero_apply] at h
          rw [← h0]
          conv_rhs => rw [G.as_sum]
          simp only [g, map_sum]
          have hsub : S j ⊆ G.support := Finset.filter_subset _ _
          rw [← Finset.sum_subset hsub]
          · refine Finset.sum_congr rfl fun a haS ↦ ?_
            obtain ⟨_, _, ha_gt⟩ := Finset.mem_filter.mp haS
            rw [MvPolynomial.eval_monomial, MvPolynomial.eval_monomial]
            congr 1
            rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              prod_univ_lt_eq_gt j (fun r ↦ slicePointVec j x r ^ a r)]
            have hgt_one : ∏ r ∈ Finset.univ.filter (j < ·), slicePointVec j x r ^ a r = 1 :=
              Finset.prod_eq_one fun r hr ↦ by rw [ha_gt r (Finset.mem_filter.mp hr).2, pow_zero]
            have hj_one : slicePointVec j x j ^ a j = 1 := by simp [slicePointVec]
            rw [hgt_one, hj_one, mul_one, mul_one]
            refine Finset.prod_bij
              (fun (i : Fin j.1) _ ↦ (⟨i.1, Nat.lt_trans i.2 j.2⟩ : Fin (m + 1)))
              (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
              (fun i₁ _ i₂ _ h ↦ Fin.ext (Fin.mk.inj h))
              (fun r hr ↦ ⟨⟨r.1, (Finset.mem_filter.mp hr).2⟩, Finset.mem_univ _, rfl⟩) ?_
            intro i _
            simp [slicePointVec, i.2, truncExp]
          · intro a haG hnotS
            obtain ⟨ℓ, hℓ_gt, haℓ⟩ := hprev a haG hnotS
            rw [MvPolynomial.eval_monomial, Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _),
              Finset.prod_eq_zero (Finset.mem_univ ℓ), mul_zero]
            have h0ℓ : slicePointVec j x ℓ = 0 := by
              have hnotlt : ¬ ℓ.1 < j.1 := not_lt_of_gt hℓ_gt
              simp [slicePointVec, hnotlt, ne_of_gt hℓ_gt]
            rw [h0ℓ, zero_pow haℓ]
        have hg_zero : g = 0 := by
          have heq : TauCeti.reducedMvPolyEvalEquiv F j.1 ⟨g, hg_red⟩ = 0 := by
            ext x; rw [TauCeti.reducedMvPolyEvalEquiv_apply, hg_eval x, Pi.zero_apply]
          exact congr_arg Subtype.val
            ((TauCeti.reducedMvPolyEvalEquiv F j.1).map_eq_zero_iff.mp heq)
        rw [Finset.eq_empty_iff_forall_notMem]
        intro a₀ ha₀
        have hinj := truncExp_injOn_homogeneous_slice (d := d) j
        have ha₀_set : a₀ ∈ {a : Fin (m + 1) →₀ ℕ | a.degree = d ∧ ∀ r, j < r → a r = 0} := by
          obtain ⟨ha₀G, _, ha₀_gt⟩ := Finset.mem_filter.mp ha₀
          exact ⟨degree_eq_of_isHomogeneous hG_hom ha₀G, ha₀_gt⟩
        have hcoeff : g.coeff (truncExp j a₀) = G.coeff a₀ := by
          simp only [g, MvPolynomial.coeff_sum, MvPolynomial.coeff_monomial]
          rw [Finset.sum_eq_single a₀]
          · simp
          · intro b hb hne
            obtain ⟨hbG, _, hb_gt⟩ := Finset.mem_filter.mp hb
            have hb_set : b ∈ {a : Fin (m + 1) →₀ ℕ | a.degree = d ∧ ∀ r, j < r → a r = 0} :=
              ⟨degree_eq_of_isHomogeneous hG_hom hbG, hb_gt⟩
            have htr_ne : truncExp j b ≠ truncExp j a₀ := fun h ↦ hne (hinj hb_set ha₀_set h)
            simp [htr_ne]
          · intro hnot; exact absurd ha₀ hnot
        have h0c : (0 : MvPolynomial (Fin j.1) F).coeff (truncExp j a₀) = 0 :=
          (MvPolynomial.lcoeff F (truncExp j a₀)).map_zero
        rw [hg_zero, h0c] at hcoeff
        exact (MvPolynomial.mem_support_iff.mp (Finset.mem_filter.mp ha₀).1) hcoeff.symm
    rw [← MvPolynomial.support_eq_empty, Finset.eq_empty_iff_forall_notMem]
    intro a ha
    have ha_deg : a.degree = d := degree_eq_of_isHomogeneous hG_hom ha
    have ha_ne : a ≠ 0 := fun ha0 ↦ hd0 (by rw [ha0, map_zero] at ha_deg; exact ha_deg.symm)
    have ha_nonempty : a.support.Nonempty := Finsupp.support_nonempty_iff.mpr ha_ne
    let ℓ := a.support.max' ha_nonempty
    have ha_mem : a ∈ S ℓ := Finset.mem_filter.mpr
      ⟨ha, Finsupp.mem_support_iff.mp (Finset.max'_mem a.support ha_nonempty), fun r hr ↦ by
        by_contra hne
        exact not_le_of_gt hr (Finset.le_max' a.support r (Finsupp.mem_support_iff.mpr hne))⟩
    have hempty := hS_empty ℓ.1 ℓ.2
    rw [Fin.eta] at hempty
    rw [hempty] at ha_mem
    exact Finset.notMem_empty a ha_mem

/-- Projective evaluation `codeword F` is injective on the subspace $C_q(d, m)$ of projectively
reduced homogeneous polynomials of degree $d$. -/
theorem projEval_injOn_projReducedSubmodule (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    Set.InjOn (codeword F (m := m)) (projReducedSubmodule F d m) := by
  intro G₁ hG₁ G₂ hG₂ h
  have hsub : G₁ - G₂ ∈ projReducedSubmodule F d m := (projReducedSubmodule F d m).sub_mem hG₁ hG₂
  have h0 : codeword F (G₁ - G₂) = 0 := by rw [codeword_sub, h, sub_self]
  exact sub_eq_zero.mp ((codeword_eq_zero_iff_of_mem_projReducedSubmodule hsub).mp h0)

/-- The image of $C_q(d, m)$ under projective evaluation equals the entire projective Reed-Muller
code $\mathsf{PRM}_F(d, m)$. -/
theorem map_projReducedSubmodule_eq_projectiveReedMullerCode
    (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    codeword F '' (projReducedSubmodule F d m : Set (MvPolynomial (Fin (m + 1)) F)) =
      (projectiveReedMullerCode F d m : Set (ℙ F (Fin (m + 1) → F) → F)) := by
  ext c
  simp only [Set.mem_image, SetLike.mem_coe, mem_projReducedSubmodule_iff,
    mem_projectiveReedMullerCode_iff]
  exact ⟨fun ⟨G, ⟨hG, _⟩, hcw⟩ ↦ ⟨G, hG, hcw⟩, fun ⟨G, hG, hcw⟩ ↦
    ⟨projReduce F m G, mem_projReducedSubmodule_iff.mp (projReduce_mem_projReducedSubmodule hG),
      (codeword_projReduce G).trans hcw⟩⟩

/-- The canonical $F$-linear isomorphism $C_q(d, m) \simeq_F \mathsf{PRM}_F(d, m)$ induced by
projective evaluation. -/
noncomputable def projReducedEvalEquiv (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    projReducedSubmodule F d m ≃ₗ[F] projectiveReedMullerCode F d m :=
  LinearEquiv.ofBijective
    { toFun := fun G ↦ ⟨codeword F G.1,
        codeword_mem_projectiveReedMullerCode (mem_projReducedSubmodule_iff.mp G.2).1⟩
      map_add' := fun G₁ G₂ ↦ Subtype.ext (codeword_add F G₁.1 G₂.1)
      map_smul' := fun c G ↦ Subtype.ext (codeword_smul F c G.1) }
    ⟨fun G₁ G₂ h ↦ Subtype.ext
      (projEval_injOn_projReducedSubmodule F d m G₁.2 G₂.2 (congr_arg Subtype.val h)),
      fun c ↦ by
        obtain ⟨G, hG, hcw⟩ := mem_projectiveReedMullerCode_iff.mp c.2
        exact ⟨⟨projReduce F m G, projReduce_mem_projReducedSubmodule hG⟩,
          Subtype.ext ((codeword_projReduce G).trans hcw)⟩⟩

/-- Underlying codeword action of `projReducedEvalEquiv`. -/
@[simp, grind =]
theorem coe_projReducedEvalEquiv_apply (F : Type*) [Field F] [Fintype F] (d m : ℕ)
    (G : projReducedSubmodule F d m) :
    ((projReducedEvalEquiv F d m G : projectiveReedMullerCode F d m) :
      ℙ F (Fin (m + 1) → F) → F) = codeword F G.1 := by
  rfl

/-- Evaluating `(projReducedEvalEquiv F d m).symm c` recovers the codeword `c`. -/
@[simp]
theorem codeword_projReducedEvalEquiv_symm (F : Type*) [Field F] [Fintype F] (d m : ℕ)
    (c : projectiveReedMullerCode F d m) :
    codeword F ((projReducedEvalEquiv F d m).symm c).1 = c.1 :=
  congr_arg Subtype.val ((projReducedEvalEquiv F d m).apply_symm_apply c)

/-- The dimension of $\mathsf{PRM}_F(d, m)$ equals the dimension of $C_q(d, m)$. -/
theorem finrank_projectiveReedMullerCode_eq_finrank_projReducedSubmodule
    (F : Type*) [Field F] [Fintype F] (d m : ℕ) :
    Module.finrank F (projectiveReedMullerCode F d m) =
      Module.finrank F (projReducedSubmodule F d m) :=
  (projReducedEvalEquiv F d m).symm.finrank_eq

/-- Every nonzero projectively reduced homogeneous polynomial $G \in C_q(d, m)$ vanishes at most
$p_m - 1$ points of $\mathbb{P}^m(F)$. -/
theorem card_projZeroFinset_le_projCard_sub_one {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    {G : MvPolynomial (Fin (m + 1)) F} (hG : G ∈ projReducedSubmodule F d m) (hG0 : G ≠ 0) :
    #(projZeroFinset G) ≤ projCard (Fintype.card F) (m : ℤ) - 1 := by
  classical
  have hcw : codeword F G ≠ 0 :=
    mt (codeword_eq_zero_iff_of_mem_projReducedSubmodule hG).mp hG0
  have hpos : 0 < hammingNorm (codeword F G) := hammingNorm_pos_iff.mpr hcw
  have hsum := card_projZeroFinset_add_hammingNorm (mem_projReducedSubmodule_iff.mp hG).1
  omega

/-- Homogeneous Lagrange indicator polynomial of degree $d \ge m(q - 1) + 1$ taking value $1$ at
the normalized representative of $P \in \mathbb{P}^m(F)$ and $0$ at the normalized representative
of every other projective point $Q \ne P$. -/
noncomputable def lagrangeHomogPoly {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (d : ℕ) (P : ℙ F (Fin (m + 1) → F)) : MvPolynomial (Fin (m + 1)) F :=
  let q := Fintype.card F
  let j := lastNonzeroIdx P
  let a := normRep P
  MvPolynomial.X j ^ (d - m * (q - 1)) *
    (∏ i ∈ Finset.univ.filter (· < j),
      (MvPolynomial.X j ^ (q - 1) -
        (MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X j) ^ (q - 1))) *
    (∏ k ∈ Finset.univ.filter (j < ·),
      (MvPolynomial.X j ^ (q - 1) - MvPolynomial.X k ^ (q - 1)))

/-- Unfolding equation for `lagrangeHomogPoly`. -/
theorem lagrangeHomogPoly_def {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (d : ℕ) (P : ℙ F (Fin (m + 1) → F)) :
    lagrangeHomogPoly d P =
      let q := Fintype.card F
      let j := lastNonzeroIdx P
      let a := normRep P
      MvPolynomial.X j ^ (d - m * (q - 1)) *
        (∏ i ∈ Finset.univ.filter (· < j),
          (MvPolynomial.X j ^ (q - 1) -
            (MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X j) ^ (q - 1))) *
        (∏ k ∈ Finset.univ.filter (j < ·),
          (MvPolynomial.X j ^ (q - 1) - MvPolynomial.X k ^ (q - 1))) := by
  rfl

/-- For $d \ge m(|F| - 1)$, `lagrangeHomogPoly d P` is homogeneous of degree $d$. -/
theorem isHomogeneous_lagrangeHomogPoly {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    (hd : m * (Fintype.card F - 1) ≤ d) (P : ℙ F (Fin (m + 1) → F)) :
    (lagrangeHomogPoly d P).IsHomogeneous d := by
  set q := Fintype.card F
  set j := lastNonzeroIdx P
  set a := normRep P
  have h1 : (MvPolynomial.X (R := F) j ^ (d - m * (q - 1))).IsHomogeneous (d - m * (q - 1)) :=
    MvPolynomial.isHomogeneous_X_pow j (d - m * (q - 1))
  have h2 : (∏ i ∈ Finset.univ.filter (· < j),
      (MvPolynomial.X j ^ (q - 1) -
        (MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X j) ^ (q - 1))).IsHomogeneous
      (∑ _i ∈ Finset.univ.filter (· < j), (q - 1)) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun i _ ↦ ?_
    apply (MvPolynomial.isHomogeneous_X_pow j (q - 1)).sub
    have hlin : (MvPolynomial.X i - MvPolynomial.C (a i) * MvPolynomial.X j).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X F i).sub (MvPolynomial.isHomogeneous_C_mul_X (a i) j)
    simpa only [one_mul] using hlin.pow (q - 1)
  have h3 : (∏ k ∈ Finset.univ.filter (j < ·),
      (MvPolynomial.X (R := F) j ^ (q - 1) - MvPolynomial.X k ^ (q - 1))).IsHomogeneous
      (∑ _k ∈ Finset.univ.filter (j < ·), (q - 1)) := by
    refine MvPolynomial.IsHomogeneous.prod _ _ _ fun k _ ↦ ?_
    exact (MvPolynomial.isHomogeneous_X_pow j (q - 1)).sub
      (MvPolynomial.isHomogeneous_X_pow k (q - 1))
  have hcard : #(Finset.univ.filter (· < j)) + #(Finset.univ.filter (j < ·)) = m := by
    have hsum1 := sum_univ_lt_eq_gt j (fun _ : Fin (m + 1) ↦ (1 : ℕ))
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one] at hsum1
    omega
  have hdeg : (d - m * (q - 1)) + (∑ _i ∈ Finset.univ.filter (· < j), (q - 1)) +
      (∑ _k ∈ Finset.univ.filter (j < ·), (q - 1)) = d := by
    simp only [Finset.sum_const, smul_eq_mul]
    rw [add_assoc, ← add_mul, hcard]
    omega
  have h123 := (h1.mul h2).mul h3
  rw [hdeg] at h123
  exact h123

/-- At `normRep P`, `lagrangeHomogPoly d P` evaluates to $1$. -/
@[simp]
theorem eval_normRep_lagrangeHomogPoly_self {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (d : ℕ) (P : ℙ F (Fin (m + 1) → F)) :
    MvPolynomial.eval (normRep P) (lagrangeHomogPoly d P) = 1 := by
  have hq0 : Fintype.card F - 1 ≠ 0 := by
    have h := Fintype.one_lt_card (α := F); omega
  simp only [lagrangeHomogPoly, map_mul, map_pow, map_prod, map_sub, eval_X, eval_C,
    normRep_lastNonzeroIdx, one_pow, mul_one, one_mul, sub_self, zero_pow hq0, sub_zero,
    Finset.prod_const_one]
  exact Finset.prod_eq_one fun k hk ↦ by
    rw [normRep_eq_zero_of_gt P (Finset.mem_filter.mp hk).2, zero_pow hq0, sub_zero]

/-- At `P` itself, the codeword of `lagrangeHomogPoly d P` takes value $1$. -/
theorem codeword_lagrangeHomogPoly_self {F : Type*} [Field F] [Fintype F] {m : ℕ}
    (d : ℕ) (P : ℙ F (Fin (m + 1) → F)) :
    codeword F (lagrangeHomogPoly d P) P = 1 := by
  simp

/-- For $d \ge m(|F| - 1) + 1$ and $Q \ne P$, `lagrangeHomogPoly d P` evaluates to $0$ at `Q`. -/
theorem codeword_lagrangeHomogPoly_of_ne {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    (hd : m * (Fintype.card F - 1) + 1 ≤ d) {P Q : ℙ F (Fin (m + 1) → F)} (hQP : Q ≠ P) :
    codeword F (lagrangeHomogPoly d P) Q = 0 := by
  set q := Fintype.card F
  set j := lastNonzeroIdx P
  set a := normRep P
  set b := normRep Q
  simp only [codeword_apply, lagrangeHomogPoly, map_mul, map_pow, map_prod, map_sub, eval_X, eval_C]
  by_cases hbj : b j = 0
  · have hpos : d - m * (q - 1) ≠ 0 := by omega
    rw [show normRep Q (lastNonzeroIdx P) = 0 from hbj, zero_pow hpos, zero_mul, zero_mul]
  · by_cases hgt : ∃ k : Fin (m + 1), j < k ∧ b k ≠ 0
    · obtain ⟨k, hjk, hbk⟩ := hgt
      have hfac : b j ^ (q - 1) - b k ^ (q - 1) = 0 := by
        rw [FiniteField.pow_card_sub_one_eq_one (b j) hbj,
          FiniteField.pow_card_sub_one_eq_one (b k) hbk, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ k, hjk⟩) hfac, mul_zero]
    · push Not at hgt
      have hr_eq : lastNonzeroIdx Q = j := by
        apply le_antisymm
        · by_contra hlt
          have h0 : b (lastNonzeroIdx Q) = 0 := hgt (lastNonzeroIdx Q) (lt_of_not_ge hlt)
          change normRep Q (lastNonzeroIdx Q) = 0 at h0
          rw [normRep_lastNonzeroIdx] at h0
          exact one_ne_zero h0
        · exact le_lastNonzeroIdx_of_normRep_ne_zero Q hbj
      have hbj1 : b j = 1 := by
        change normRep Q j = 1
        rw [← hr_eq, normRep_lastNonzeroIdx]
      have hba_ne : b ≠ a := fun h ↦ hQP (normRep_injective h)
      obtain ⟨i, hbi⟩ := Function.ne_iff.mp hba_ne
      have hij : i < j := by
        rcases lt_trichotomy i j with hij | rfl | hij
        · exact hij
        · exact absurd (hbj1.trans (normRep_lastNonzeroIdx P).symm) hbi
        · exact absurd ((hgt i hij).trans (normRep_eq_zero_of_gt P hij).symm) hbi
      have hdiff_ne : b i - a i * b j ≠ 0 := by
        rw [hbj1, mul_one]
        exact sub_ne_zero.mpr hbi
      have hfac : b j ^ (q - 1) - (b i - a i * b j) ^ (q - 1) = 0 := by
        rw [FiniteField.pow_card_sub_one_eq_one (b j) hbj,
          FiniteField.pow_card_sub_one_eq_one _ hdiff_ne, sub_self]
      rw [Finset.prod_eq_zero (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hij⟩) hfac,
        mul_zero, zero_mul]

/-- When $d \ge m(|F| - 1) + 1$, the projective Reed-Muller code $\mathsf{PRM}_F(d, m)$ is the full
space $F^{\mathbb{P}^m(F)}$. -/
theorem projectiveReedMullerCode_eq_top_of_ge {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    (hd : m * (Fintype.card F - 1) + 1 ≤ d) :
    projectiveReedMullerCode F d m = ⊤ := by
  rw [eq_top_iff]
  intro w _
  rw [mem_projectiveReedMullerCode_iff]
  refine ⟨∑ P : ℙ F (Fin (m + 1) → F), MvPolynomial.C (w P) * lagrangeHomogPoly d P, ?_, ?_⟩
  · refine MvPolynomial.IsHomogeneous.sum Finset.univ _ d fun P _ ↦ ?_
    exact (isHomogeneous_lagrangeHomogPoly (by omega) P).C_mul (w P)
  · ext Q
    rw [codeword_sum, Finset.sum_apply, Finset.sum_eq_single Q]
    · rw [codeword_C_mul, Pi.smul_apply, smul_eq_mul, codeword_lagrangeHomogPoly_self, mul_one]
    · intro P _ hPQ
      rw [codeword_C_mul, Pi.smul_apply, smul_eq_mul,
        codeword_lagrangeHomogPoly_of_ne hd hPQ.symm, mul_zero]
    · intro hnot
      exact absurd (Finset.mem_univ Q) hnot

/-- When $d \ge m(|F| - 1) + 1$, $\mathsf{PRM}_F(d, m)$ coincides with
$\mathsf{PRM}_F(m(|F| - 1) + 1, m)$. -/
theorem projectiveReedMullerCode_eq_of_ge {F : Type*} [Field F] [Fintype F] {d m : ℕ}
    (hd : m * (Fintype.card F - 1) + 1 ≤ d) :
    projectiveReedMullerCode F d m =
      projectiveReedMullerCode F (m * (Fintype.card F - 1) + 1) m := by
  rw [projectiveReedMullerCode_eq_top_of_ge hd,
    projectiveReedMullerCode_eq_top_of_ge le_rfl]

end Papers.arxiv_2309_10196
