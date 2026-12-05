module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mihai Prunescu, "Symmetric Functions over
   Finite Fields", arXiv:2309.13804 (v1), https://arxiv.org/abs/2309.13804, DOI:
   https://doi.org/10.4204/EPTCS.389.11. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Analysis.SpecificLimits.Normed
public import Mathlib.Data.Finsupp.WellFounded
public import Mathlib.Data.Multiset.Sort
public import Mathlib.Data.Sym.Card
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.RingTheory.MvPolynomial.Tower
public import Papers.arxiv_2309_13804.Defs

/-!
# The Number of Algebraic Relations (Section 3 of `arXiv:2309.13804v1`)

This module formalizes Section 3 ("The number of algebraic relations") of Mihai Prunescu,
*Symmetric Functions over Finite Fields* (`arXiv:2309.13804v1`):

- **Lemma 3.2** (`wmEquivSym`, `wm_eq_choose`, `finrank_symmetricFunSubalgebra_eq_wm`,
  `finrank_symmetricFunSubalgebra_eq_choose`):
  $\dim_{\mathbb{F}_q} \mathcal{S}(q, n) = \mathrm{wm}(q, n) = \binom{n+q-1}{n}$.
- **Lemma 3.4** (`lagrangeBasis1D`, `lagrangeBasisMv`, `lagrangeInterpolate`,
  `exists_mem_restrictDegree_esymmAlgHom_eq`, `phiRestricted_surjective`,
  `phiQuotient_surjective`):
  Lagrange interpolation over $\mathbb{F}_q^n$, degree-preserving symmetric reduction into
  $\mathbb{F}_q\{E_1, \dots, E_n\}$, and surjectivity of
  $\Phi : \mathbb{F}_q\{E_1, \dots, E_n\} \to \mathcal{S}(q, n)$.
- **Theorem 3.5** (`toMatrix_comp_phiRestricted_eq_evaluationMatrix`,
  `rank_evaluationMatrix_eq_wm`, `rank_evaluationMatrix_eq_choose`,
  `finrank_algebraicRelationSubmodule_eq_sub_wm`,
  `finrank_algebraicRelationSubmodule_eq_sub_choose`,
  `finrank_algebraicRelationIdeal_eq_sub_choose`):
  $\mathrm{rank}\, M(q, n) = \mathrm{wm}(q, n) = \binom{n+q-1}{n}$ and
  $\dim_{\mathbb{F}_q} \mathcal{I}(q, n) = q^n - \mathrm{wm}(q, n) = q^n - \binom{n+q-1}{n}$.
- **Remarks 3.6–3.8 & Corollary 3.9** (`tendsto_dim_ratio_atTop_n`, `tendsto_dim_ratio_atTop_q`,
  `tendsto_finrank_ratio_atTop_q`, `NM`, `not_monotone_iff_exists_lt`, `nm`, `nm_eq_pow_sub_wm`,
  `finrank_algebraicRelationSubmodule_eq_nm`, `gammaQuotient_bijective`, `gammaAlgEquiv`,
  `ker_psiQuotient_eq_algebraicRelationIdeal`,
  `range_psiQuotient_eq_comap_symmetricFunSubalgebra`, `finrank_range_psiQuotient_eq_wm`,
  `gammaQuotient_permActQuotient`, `SymmetricQuotientSubalgebra`,
  `range_psiQuotient_eq_symmetricQuotientSubalgebra`,
  `mem_symmetricQuotientSubalgebra_iff_exists_isSymmetric`).
-/

public section

namespace Papers.arxiv_2309_13804

open AddMonoidAlgebra Filter Finset MvPolynomial Topology
open scoped Papers.arxiv_2309_13804

noncomputable section

variable {Fq : Type*} {n : ℕ}

/-! ### Section 3, Lemma 3.2: $\dim_{\mathbb{F}_q} \mathcal{S}(q, n) = \mathrm{wm}(q, n)$ -/

/-- Sending a weakly monotone tuple $\vec \iota \in \mathrm{WM}(q, n)$ to its underlying multiset of
size $n$ in `Sym Fq n`. -/
def wmToSym [LinearOrder Fq] (ι : WM Fq n) : Sym Fq n := ⟨↑(List.ofFn ι.1), by simp⟩

theorem wmToSym_injective [LinearOrder Fq] :
    Function.Injective (wmToSym : WM Fq n → Sym Fq n) := fun ι₁ ι₂ h ↦
  have hperm : List.Perm (List.ofFn ι₁.1) (List.ofFn ι₂.1) :=
    Multiset.coe_eq_coe.mp (Subtype.ext_iff.mp h)
  Subtype.ext <| List.ofFn_injective <|
    hperm.eq_of_pairwise' ι₁.2.sortedLE_ofFn.pairwise ι₂.2.sortedLE_ofFn.pairwise

/-- Sorting a multiset of size $n$ in `Sym Fq n` into a weakly monotone tuple in
$\mathrm{WM}(q, n)$. -/
def symToWM [LinearOrder Fq] (s : Sym Fq n) : WM Fq n :=
  have hlen : n = (s.1.sort (· ≤ ·)).length := by rw [Multiset.length_sort, s.2]
  wmSort fun i : Fin n ↦ (s.1.sort (· ≤ ·)).get (i.cast hlen)

theorem wmToSym_symToWM [LinearOrder Fq] (s : Sym Fq n) : wmToSym (symToWM s) = s := by
  apply Subtype.ext
  have hlen : n = (s.1.sort (· ≤ ·)).length := by rw [Multiset.length_sort, s.2]
  let f : Fin n → Fq := fun i ↦ (s.1.sort (· ≤ ·)).get (i.cast hlen)
  change (↑(List.ofFn (f ∘ Tuple.sort f)) : Multiset Fq) = s.1
  have hperm : (↑(List.ofFn (f ∘ Tuple.sort f)) : Multiset Fq) = ↑(List.ofFn f) :=
    Quotient.sound ((Tuple.sort f).ofFn_comp_perm f)
  have hofFn : List.ofFn f = s.1.sort (· ≤ ·) := List.ext_getElem (by simp) fun i _ _ ↦ by
    simp only [List.getElem_ofFn, f, List.get_eq_getElem, Fin.val_cast]
  rw [hperm, hofFn, Multiset.sort_eq]

/-- Explicit equivalence between weakly monotone $n$-tuples $\mathrm{WM}(q, n)$ and multisets of
size $n$ (`Sym Fq n`), formalizing the stars-and-bars bijection of Lemma 3.2 (lines 204–210). -/
def wmEquivSym (Fq : Type*) [LinearOrder Fq] (n : ℕ) : WM Fq n ≃ Sym Fq n where
  toFun := wmToSym
  invFun := symToWM
  left_inv ι := wmToSym_injective (wmToSym_symToWM (wmToSym ι))
  right_inv := wmToSym_symToWM

/-- Lemma 3.2 (`\label{wm}`, second equality): $\mathrm{wm}(q, n) = \binom{n+q-1}{n}$. -/
theorem wm_eq_choose (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    wm Fq n = (n + Fintype.card Fq - 1).choose n := by
  rw [wm_def, Fintype.card_congr (wmEquivSym Fq n), Sym.card_sym_eq_choose, add_comm]

/-- Lemma 3.2 (`\label{wm}`, first equality):
$\dim_{\mathbb{F}_q} \mathcal{S}(q, n) = \mathrm{wm}(q, n)$. -/
theorem finrank_symmetricFunSubalgebra_eq_wm (Fq : Type*) [Field Fq] [Fintype Fq]
    [LinearOrder Fq] (n : ℕ) : Module.finrank Fq (SymmetricFunSubalgebra Fq n) = wm Fq n := by
  rw [(symmetricFunEquivWMFun Fq n).finrank_eq, Module.finrank_pi, wm_def]

/-- Lemma 3.2 (`\label{wm}`, combined):
$\dim_{\mathbb{F}_q} \mathcal{S}(q, n) = \binom{n+q-1}{n}$. -/
theorem finrank_symmetricFunSubalgebra_eq_choose (Fq : Type*) [Field Fq] [Fintype Fq]
    [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq (SymmetricFunSubalgebra Fq n) = (n + Fintype.card Fq - 1).choose n := by
  rw [finrank_symmetricFunSubalgebra_eq_wm, wm_eq_choose]

/-! ### Section 3, Lemma 3.4, Step 1: Lagrange interpolation of symmetric functions -/

/-- The univariate Lagrange basis polynomial
$h_a(X) = \prod_{\lambda \in \mathbb{F}_q \setminus \{a\}} \frac{X - \lambda}{a - \lambda}
\in \mathbb{F}_q[X]$ (Lemma 3.4, Step 1, line 235). -/
def lagrangeBasis1D [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fq) : Polynomial Fq :=
  ∏ b ∈ Finset.univ.erase a, Polynomial.C (a - b)⁻¹ * (Polynomial.X - Polynomial.C b)

@[simp]
theorem eval_lagrangeBasis1D_self [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fq) :
    (lagrangeBasis1D a).eval a = 1 := by
  rw [lagrangeBasis1D, Polynomial.eval_prod]
  refine Finset.prod_eq_one fun b hb ↦ ?_
  have hab : a - b ≠ 0 := sub_ne_zero.mpr (Finset.ne_of_mem_erase hb).symm; simp [hab]

theorem eval_lagrangeBasis1D_of_ne [Field Fq] [Fintype Fq] [DecidableEq Fq] {a b : Fq}
    (hba : b ≠ a) : (lagrangeBasis1D a).eval b = 0 := by
  rw [lagrangeBasis1D, Polynomial.eval_prod]
  exact Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hba, Finset.mem_univ b⟩) (by simp)

/-- The multivariate Lagrange basis polynomial
$h_{\vec a}(\vec X) = h_{a_1}(X_1) \cdots h_{a_n}(X_n) \in \mathbb{F}_q[X_1, \dots, X_n]$
(Lemma 3.4, Step 1, line 238). -/
def lagrangeBasisMv [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fin n → Fq) :
    MvPolynomial (Fin n) Fq :=
  ∏ i : Fin n, (lagrangeBasis1D (a i)).eval₂ MvPolynomial.C (MvPolynomial.X i)

theorem lagrangeBasis1D_eval₂_eq_prod [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a : Fq) (i : Fin n) :
    (lagrangeBasis1D a).eval₂ MvPolynomial.C (MvPolynomial.X i) =
      ∏ b ∈ Finset.univ.erase a,
        MvPolynomial.C (a - b)⁻¹ * (MvPolynomial.X i - MvPolynomial.C b) := by
  rw [lagrangeBasis1D, ← Polynomial.coe_eval₂RingHom, map_prod]
  exact Finset.prod_congr rfl fun b _ ↦ by simp

@[simp]
theorem eval_lagrangeBasisMv_self [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fin n → Fq) :
    eval a (lagrangeBasisMv a) = 1 := by
  rw [lagrangeBasisMv, map_prod]
  refine Finset.prod_eq_one fun i _ ↦ ?_
  rw [lagrangeBasis1D_eval₂_eq_prod, map_prod]
  have h := eval_lagrangeBasis1D_self (a i)
  rw [lagrangeBasis1D, Polynomial.eval_prod] at h; simpa using h

theorem eval_lagrangeBasisMv_of_ne [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {a b : Fin n → Fq} (hba : b ≠ a) : eval b (lagrangeBasisMv a) = 0 := by
  obtain ⟨i, hi⟩ : ∃ i, b i ≠ a i := by rwa [Ne, funext_iff, not_forall] at hba
  rw [lagrangeBasisMv, map_prod]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  rw [lagrangeBasis1D_eval₂_eq_prod, map_prod]
  have h := eval_lagrangeBasis1D_of_ne hi
  rw [lagrangeBasis1D, Polynomial.eval_prod] at h; simpa using h

theorem degrees_lagrangeBasisMv_le [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fin n → Fq) :
    (lagrangeBasisMv a).degrees ≤
      ∑ i : Fin n, (Fintype.card Fq - 1) • ({i} : Multiset (Fin n)) := by
  classical
  rw [lagrangeBasisMv]
  refine degrees_prod_le.trans <| Finset.sum_le_sum fun i _ ↦ ?_
  rw [lagrangeBasis1D_eval₂_eq_prod]; refine degrees_prod_le.trans ?_
  have hcard : #(Finset.univ.erase (a i)) = Fintype.card Fq - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
  rw [← hcard, ← Finset.sum_const]
  refine Finset.sum_le_sum fun b _ ↦ degrees_mul_le.trans ?_; rw [degrees_C, zero_add]
  exact degrees_sub_le.trans (by rw [degrees_C, Multiset.union_zero]; exact degrees_X' i)

theorem lagrangeBasisMv_mem_restrictDegree [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (a : Fin n → Fq) : lagrangeBasisMv a ∈ restrictDegree (Fin n) Fq (Fintype.card Fq - 1) := by
  classical
  rw [mem_restrictDegree_iff_sup]; intro i
  refine le_trans (Multiset.count_le_of_le _ (degrees_lagrangeBasisMv_le a)) (le_of_eq ?_)
  simp_rw [← Multiset.coe_countAddMonoidHom, map_sum, map_nsmul,
    Multiset.coe_countAddMonoidHom, nsmul_eq_mul, Nat.cast_id]
  rw [Finset.sum_eq_single i]
  · rw [Multiset.count_singleton_self, mul_one]
  · intro j _ hji; rw [Multiset.count_singleton, ite_eq_right hji.symm, mul_zero]
  · intro h; exact (h (Finset.mem_univ i)).elim

/-- The explicit product formula `lagrangeBasisMv a` coincides with Mathlib's Fermat-power
indicator polynomial `MvPolynomial.indicator a`. -/
theorem lagrangeBasisMv_eq_indicator [Field Fq] [Fintype Fq] [DecidableEq Fq] (a : Fin n → Fq) :
    lagrangeBasisMv a = MvPolynomial.indicator a := by
  have hinj : Function.Injective (restrictedEvalLinearMap Fq n) :=
    LinearMap.ker_eq_bot.mp (ker_restrictedEvalLinearMap Fq n)
  have hEq :
      (⟨lagrangeBasisMv a, lagrangeBasisMv_mem_restrictDegree a⟩ : RestrictedMvPolynomial Fq n) =
        ⟨MvPolynomial.indicator a, MvPolynomial.indicator_mem_restrictDegree a⟩ := by
    apply hinj; ext b; rw [restrictedEvalLinearMap_apply, restrictedEvalLinearMap_apply]
    by_cases hba : b = a
    · subst hba; rw [eval_lagrangeBasisMv_self, MvPolynomial.eval_indicator_apply_eq_one]
    · rw [eval_lagrangeBasisMv_of_ne hba, MvPolynomial.eval_indicator_apply_eq_zero b a hba]
  exact congr_arg Subtype.val hEq

/-- Permutation covariance of the multivariate Lagrange basis polynomial:
$(h_{\vec a})^\sigma = h_{\vec a \circ \sigma^{-1}}$ (Lemma 3.4, Step 1, line 242). -/
theorem permActPoly_lagrangeBasisMv [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (σ : Equiv.Perm (Fin n)) (a : Fin n → Fq) :
    permActPoly σ (lagrangeBasisMv a) = lagrangeBasisMv (a ∘ σ.symm) := by
  rw [permActPoly_def, lagrangeBasisMv, lagrangeBasisMv, map_prod]
  simp_rw [lagrangeBasis1D_eval₂_eq_prod, map_prod, map_mul, map_sub, rename_C, rename_X]
  exact Fintype.prod_equiv σ _ _ fun i ↦ by simp

theorem permActPoly_indicator [Field Fq] [Fintype Fq]
    (σ : Equiv.Perm (Fin n)) (a : Fin n → Fq) :
    permActPoly σ (MvPolynomial.indicator a) = MvPolynomial.indicator (a ∘ σ.symm) := by
  classical
  rw [← lagrangeBasisMv_eq_indicator, permActPoly_lagrangeBasisMv, lagrangeBasisMv_eq_indicator]

/-- The Lagrange interpolating polynomial
$H(\vec X) = \sum_{\vec a \in \mathbb{F}_q^n} f(\vec a) h_{\vec a}(\vec X)$
for $f : \mathbb{F}_q^n \to \mathbb{F}_q$ (Lemma 3.4, Step 1, line 240). -/
def lagrangeInterpolate [Field Fq] [Fintype Fq] [DecidableEq Fq] (f : FunSpace Fq n) :
    MvPolynomial (Fin n) Fq := ∑ a : Fin n → Fq, f a • lagrangeBasisMv a

/-- All exponents occurring in $H(\vec X)$ are strictly less than $q$ (Lemma 3.4, line 247). -/
theorem lagrangeInterpolate_mem_restrictDegree [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (f : FunSpace Fq n) :
    lagrangeInterpolate f ∈ restrictDegree (Fin n) Fq (Fintype.card Fq - 1) :=
  Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ (f a) (lagrangeBasisMv_mem_restrictDegree a)

/-- The polynomial $H(\vec X)$ interpolates $f$ at every point $\vec a \in \mathbb{F}_q^n$
(Lemma 3.4, Step 1, line 240). -/
@[simp]
theorem eval_lagrangeInterpolate [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (f : FunSpace Fq n) (a : Fin n → Fq) : eval a (lagrangeInterpolate f) = f a := by
  rw [lagrangeInterpolate, map_sum, Finset.sum_eq_single a]
  · rw [smul_eval, eval_lagrangeBasisMv_self, mul_one]
  · intro b _ hba; rw [smul_eval, eval_lagrangeBasisMv_of_ne hba.symm, mul_zero]
  · intro ha; exact (ha (Finset.mem_univ a)).elim

/-- If $f \in \mathcal{S}(q, n)$ is a symmetric function, then its Lagrange interpolating polynomial
$H(\vec X)$ is a symmetric polynomial (Lemma 3.4, Step 1, lines 243–246). -/
theorem isSymmetric_lagrangeInterpolate [Field Fq] [Fintype Fq] [DecidableEq Fq]
    {f : FunSpace Fq n} (hf : IsSymmetricFun f) : (lagrangeInterpolate f).IsSymmetric := by
  rw [isSymmetric_iff_forall_permActPoly]; intro σ
  rw [lagrangeInterpolate, permActPoly_def, map_sum]
  have hren : ∀ a : Fin n → Fq, rename σ (lagrangeBasisMv a) = lagrangeBasisMv (a ∘ σ.symm) := by
    intro a; rw [← permActPoly_def, permActPoly_lagrangeBasisMv]
  simp_rw [AlgHom.map_smul_of_tower, hren]
  have hsym : ∀ a : Fin n → Fq, f a = f (a ∘ σ.symm) := fun a ↦
    ((isSymmetricFun_iff f).mp hf σ.symm a).symm
  conv_lhs => arg 2; ext a; rw [hsym a]
  exact Fintype.sum_equiv (Equiv.arrowCongr σ (Equiv.refl Fq)) _ _ fun _ ↦ rfl

/-! ### Section 3, Lemma 3.4, Step 2: Degree-preserving elementary symmetric reduction -/

private lemma ofLex_apply_zero_mono {α : Type*} [Zero α] [LinearOrder α]
    {n : ℕ} (hn : 0 < n) {a b : Lex (Fin n →₀ α)} (hab : a ≤ b) :
    (ofLex a) ⟨0, hn⟩ ≤ (ofLex b) ⟨0, hn⟩ := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · obtain ⟨i, h_eq, h_lt⟩ := hlt
    rcases eq_or_lt_of_le (show (⟨0, hn⟩ : Fin n) ≤ i from Nat.zero_le i.1) with hi | hi
    · rw [hi]; exact h_lt.le
    · exact (h_eq ⟨0, hn⟩ hi).le

private lemma ofLex_supDegree_apply_zero_le {R : Type*} [CommSemiring R]
    {n d : ℕ} (hn : 0 < n) {p : MvPolynomial (Fin n) R}
    (hp : p ∈ restrictDegree (Fin n) R d) : (ofLex (p.supDegree toLex)) ⟨0, hn⟩ ≤ d := by
  obtain rfl | h0 := eq_or_ne p 0
  · rw [supDegree_zero]; exact Nat.zero_le d
  · obtain ⟨a, ha, he⟩ := exists_supDegree_mem_support toLex h0
    have ha_eq : ofLex (p.supDegree toLex) = a := by rw [he, ofLex_toLex]
    rw [ha_eq]; exact (mem_restrictDegree _ _ _).mp hp a ha ⟨0, hn⟩

private lemma exists_mem_restrictDegree_esymmAlgHom_of_supDegree_zero_le
    {R : Type*} [CommRing R] {n d : ℕ} (hn : 0 < n)
    (p : MvPolynomial (Fin n) R) (hp : p.IsSymmetric)
    (hdeg : (ofLex (p.supDegree toLex)) ⟨0, hn⟩ ≤ d) :
    ∃ F ∈ restrictDegree (Fin n) R d, esymmAlgHom (Fin n) R n F = ⟨p, hp⟩ := by
  obtain rfl | h0 := eq_or_ne p 0
  · exact ⟨0, Submodule.zero_mem _, map_zero _⟩
  induction he : p.supDegree toLex using WellFoundedLT.induction generalizing p with | _ δ ih
  subst he
  let γ : Fin n →₀ ℕ := ofLex (p.supDegree toLex)
  let t : Fin n →₀ ℕ := Finsupp.equivFunOnFinite.symm (Fin.invAccumulate n n γ)
  have ht_mem : monomial t (p.leadingCoeff toLex) ∈ restrictDegree (Fin n) R d := by
    rw [mem_restrictDegree]; intro s hs j
    have hst : s = t := Finset.mem_singleton.mp (support_monomial_subset hs)
    subst hst; change Fin.invAccumulate n n γ j ≤ d
    have hinv : Fin.invAccumulate n n γ j ≤ γ j := by simp [Fin.invAccumulate, j.2]
    exact (hinv.trans (hp.antitone_supDegree (show (⟨0, hn⟩ : Fin n) ≤ j from
      Nat.zero_le j.1))).trans hdeg
  have hd : (esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex)).supDegree toLex =
      p.supDegree toLex := by
    rw [← ofLex_inj, DFunLike.ext'_iff, supDegree_esymmAlgHomMonomial _ _ le_rfl]
    · exact Fin.accumulate_invAccumulate le_rfl hp.antitone_supDegree
    · rwa [Ne, leadingCoeff_eq_zero toLex.injective]
  obtain he | hne := eq_or_ne p (esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex))
  · refine ⟨monomial t (p.leadingCoeff toLex), ht_mem, ?_⟩; ext1; exact he.symm
  · have hlt : (p - esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex)).supDegree toLex <
        p.supDegree toLex := by
      refine (supDegree_sub_lt_of_leadingCoeff_eq toLex.injective hd.symm ?_).resolve_right hne
      rw [leadingCoeff_esymmAlgHomMonomial t le_rfl]
    have hp₁ : (p - esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex)).IsSymmetric :=
      hp.sub (isSymmetric_esymmAlgHomMonomial _ _)
    have hdeg₁ := (ofLex_apply_zero_mono hn hlt.le).trans hdeg
    obtain ⟨F₁, hF₁_mem, hF₁_eq⟩ := ih _ hlt _ hp₁ hdeg₁ (sub_ne_zero.mpr hne) rfl
    refine ⟨F₁ + monomial t (p.leadingCoeff toLex), Submodule.add_mem _ hF₁_mem ht_mem, ?_⟩
    ext1; rw [map_add, Subalgebra.coe_add, hF₁_eq]
    exact sub_add_cancel p (esymmAlgHomMonomial (Fin n) t (p.leadingCoeff toLex))

/-- **Lemma 3.4, Step 2** (lines 249–270): Every symmetric polynomial
$H \in \mathbb{F}_q[X_1, \dots, X_n]$ whose individual variable degrees are bounded by $d$ can be
written as $F(e_1(\vec X), \dots, e_n(\vec X))$ for a polynomial
$F \in \mathbb{F}_q[E_1, \dots, E_n]$ whose individual variable degrees are also bounded by $d$. -/
theorem exists_mem_restrictDegree_esymmAlgHom_eq {R : Type*} [CommRing R] {n d : ℕ}
    (H : MvPolynomial (Fin n) R) (hH : H.IsSymmetric) (hdeg : H ∈ restrictDegree (Fin n) R d) :
    ∃ F ∈ restrictDegree (Fin n) R d, esymmAlgHom (Fin n) R n F = ⟨H, hH⟩ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨F, hF⟩ := (esymmAlgHom_fin_bijective R 0).2 ⟨H, hH⟩
    exact ⟨F, (mem_restrictDegree _ _ _).mpr fun _ _ i ↦ Fin.elim0 i, hF⟩
  · exact exists_mem_restrictDegree_esymmAlgHom_of_supDegree_zero_le hn H hH
      (ofLex_supDegree_apply_zero_le hn hdeg)

/-- The unique elementary-symmetric preimage of a bounded-degree symmetric polynomial under
`MvPolynomial.esymmAlgEquiv` has the same individual degree bound $d$. -/
theorem esymmAlgEquiv_symm_mem_restrictDegree {R : Type*} [CommRing R] {n d : ℕ}
    (H : MvPolynomial (Fin n) R) (hH : H.IsSymmetric) (hdeg : H ∈ restrictDegree (Fin n) R d) :
    (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨H, hH⟩ ∈ restrictDegree (Fin n) R d := by
  obtain ⟨F, hF_mem, hF_eq⟩ := exists_mem_restrictDegree_esymmAlgHom_eq H hH hdeg
  have hEq : (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).symm ⟨H, hH⟩ = F := by
    apply (esymmAlgEquiv (Fin n) R (Fintype.card_fin n)).injective
    rw [AlgEquiv.apply_symm_apply]; exact hF_eq.symm
  rwa [hEq]

/-- **Lemma 3.4** (`\label{surj}`, lines 222–271) on `RestrictedMvPolynomial Fq n`:
$\Phi : \mathbb{F}_q\{E_1, \dots, E_n\} \to \mathcal{S}(q, n)$ is surjective. -/
theorem phiRestricted_surjective (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Function.Surjective (phiRestricted Fq n) := by
  classical
  intro f
  obtain ⟨F, hF_deg, hF_eq⟩ := exists_mem_restrictDegree_esymmAlgHom_eq
    (lagrangeInterpolate f.1) (isSymmetric_lagrangeInterpolate f.2)
    (lagrangeInterpolate_mem_restrictDegree f.1)
  refine ⟨⟨F, hF_deg⟩, ?_⟩; ext a
  rw [phiRestricted_apply, ← eval_esymmSubstAlgHom, esymmSubstAlgHom_eq_esymmAlgHom, hF_eq]
  exact eval_lagrangeInterpolate f.1 a

/-- **Lemma 3.4** (`\label{surj}`, lines 222–271) on `ReducedMvPolynomial Fq n`:
$\Phi : \mathbb{F}_q\{E_1, \dots, E_n\} \to \mathcal{S}(q, n)$ is surjective. -/
theorem phiQuotient_surjective (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Function.Surjective (phiQuotient Fq n) := fun f ↦
  let ⟨F, hF⟩ := phiRestricted_surjective Fq n f
  ⟨restrictedEquivQuotient Fq n F, hF⟩

/-! ### Section 3, Theorem 3.5: Rank of $M(q, n)$ and dimension of $\mathcal{I}(q, n)$ -/

/-- The evaluation matrix $M(q, n)$ is the matrix of
$\mathrm{symmetricFunEquivWMFun} \circ \Phi$ with respect to `monBasis` and `Pi.basisFun`. -/
theorem toMatrix_comp_phiRestricted_eq_evaluationMatrix
    (Fq : Type*) [CommRing Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    LinearMap.toMatrix (monBasis Fq n) (Pi.basisFun Fq (WM Fq n))
      ((symmetricFunEquivWMFun Fq n).toLinearMap.comp (phiRestricted Fq n)) =
        evaluationMatrix Fq n := by
  ext ι m
  rw [LinearMap.toMatrix_apply, Pi.basisFun_repr, LinearMap.comp_apply, monBasis_apply]; rfl

/-- **Theorem 3.5** (`\label{main}`, lines 274–276, first equality):
$\mathrm{rank}\, M(q, n) = \mathrm{wm}(q, n)$. -/
theorem rank_evaluationMatrix_eq_wm (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq]
    (n : ℕ) : (evaluationMatrix Fq n).rank = wm Fq n := by
  rw [Matrix.rank_eq_finrank_range_toLin (evaluationMatrix Fq n)
    (Pi.basisFun Fq (WM Fq n)) (monBasis Fq n)]
  rw [← toMatrix_comp_phiRestricted_eq_evaluationMatrix, Matrix.toLin_toMatrix]
  have hsurj : Function.Surjective
      ((symmetricFunEquivWMFun Fq n).toLinearMap.comp (phiRestricted Fq n)) :=
    (symmetricFunEquivWMFun Fq n).surjective.comp (phiRestricted_surjective Fq n)
  rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_pi, wm_def]

/-- **Theorem 3.5** (`\label{main}`, lines 274–276, second equality):
$\mathrm{rank}\, M(q, n) = \binom{n+q-1}{n}$. -/
theorem rank_evaluationMatrix_eq_choose (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq]
    (n : ℕ) : (evaluationMatrix Fq n).rank = (n + Fintype.card Fq - 1).choose n := by
  rw [rank_evaluationMatrix_eq_wm, wm_eq_choose]

/-- **Theorem 3.5** (`\label{main}`, lines 277–279, first equality):
$\dim_{\mathbb{F}_q} \mathcal{I}(q, n) = q^n - \mathrm{wm}(q, n)$. -/
theorem finrank_algebraicRelationSubmodule_eq_sub_wm
    (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq (algebraicRelationSubmodule Fq n) = (Fintype.card Fq) ^ n - wm Fq n := by
  have hrn := LinearMap.finrank_range_add_finrank_ker (phiRestricted Fq n)
  rw [LinearMap.range_eq_top.mpr (phiRestricted_surjective Fq n), finrank_top,
    finrank_symmetricFunSubalgebra_eq_wm, finrank_R_eq_pow] at hrn
  change wm Fq n + Module.finrank Fq (algebraicRelationSubmodule Fq n) =
    (Fintype.card Fq) ^ n at hrn; omega

/-- **Theorem 3.5** (`\label{main}`, lines 277–279, second equality):
$\dim_{\mathbb{F}_q} \mathcal{I}(q, n) = q^n - \binom{n+q-1}{n}$ on `RestrictedMvPolynomial`. -/
theorem finrank_algebraicRelationSubmodule_eq_sub_choose
    (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Module.finrank Fq (algebraicRelationSubmodule Fq n) =
      (Fintype.card Fq) ^ n - (n + Fintype.card Fq - 1).choose n := by
  let : LinearOrder Fq := LinearOrder.lift' (Fintype.equivFin Fq) (Fintype.equivFin Fq).injective
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, wm_eq_choose]

/-- **Theorem 3.5** (`\label{main}`, lines 277–279) on the ideal
$\mathcal{I}(q, n) \subset \mathbb{F}_q\{E_1, \dots, E_n\}$:
$\dim_{\mathbb{F}_q} \mathcal{I}(q, n) = q^n - \binom{n+q-1}{n}$. -/
theorem finrank_algebraicRelationIdeal_eq_sub_choose
    (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Module.finrank Fq (algebraicRelationIdeal Fq n) =
      (Fintype.card Fq) ^ n - (n + Fintype.card Fq - 1).choose n := by
  rw [← (algebraicRelationSubmoduleEquivIdeal Fq n).finrank_eq,
    finrank_algebraicRelationSubmodule_eq_sub_choose]

/-! ### Section 3, Remark 3.6: Asymptotic ratios as $n \to \infty$ and as $q \to \infty$ -/

private lemma choose_add_sub_one_le_pow (q n : ℕ) (hq : 1 ≤ q) :
    (n + q - 1).choose n ≤ (n + 1) ^ (q - 1) := by
  have hadd : n + q - 1 = n + (q - 1) := by omega
  rw [hadd, Nat.choose_symm_add]
  have h1 := Nat.ascFactorial_eq_factorial_mul_choose n (q - 1)
  have h2 := Nat.ascFactorial_le_factorial_mul_pow (n + 1) (q - 1)
  rw [h1] at h2; exact Nat.le_of_mul_le_mul_left h2 (Nat.factorial_pos _)

private lemma tendsto_choose_div_pow_atTop_n {q : ℕ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ ((n + q - 1).choose n : ℝ) / (q : ℝ) ^ n) atTop (𝓝 0) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have hq_one : (1 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have h_upper :
      Tendsto (fun n : ℕ ↦ (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (q - 1) / (q : ℝ) ^ (n + 1)))
        atTop (𝓝 0) := by
    simpa [mul_zero] using (tendsto_const_nhds (x := (q : ℝ))).mul
      ((tendsto_pow_const_div_const_pow_of_one_lt (q - 1) hq_one).comp
        (tendsto_add_atTop_nat 1))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h_upper
    (fun _ ↦ by positivity) fun n ↦ ?_
  have hle : ((n + q - 1).choose n : ℝ) ≤ ((n + 1 : ℕ) : ℝ) ^ (q - 1) := by
    exact_mod_cast choose_add_sub_one_le_pow q n hq.le
  calc ((n + q - 1).choose n : ℝ) / (q : ℝ) ^ n
      ≤ ((n + 1 : ℕ) : ℝ) ^ (q - 1) / (q : ℝ) ^ n := by gcongr
    _ = (q : ℝ) * (((n + 1 : ℕ) : ℝ) ^ (q - 1) / (q : ℝ) ^ (n + 1)) := by
        rw [pow_succ', ← div_div, ← mul_div_assoc, mul_div_cancel₀ _ hq_pos.ne']

/-- **Remark 3.6, first limit** (lines 287–288 and 295–296): for fixed $q > 1$, as $n \to \infty$,
$\frac{q^n - \binom{n+q-1}{n}}{q^n} \to 1$. -/
theorem tendsto_dim_ratio_atTop_n {q : ℕ} (hq : 1 < q) :
    Tendsto (fun n : ℕ ↦ ((q : ℝ) ^ n - ((n + q - 1).choose n : ℝ)) / (q : ℝ) ^ n)
      atTop (𝓝 1) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
  have h_eq : (fun n : ℕ ↦ ((q : ℝ) ^ n - ((n + q - 1).choose n : ℝ)) / (q : ℝ) ^ n) =
      fun n : ℕ ↦ 1 - ((n + q - 1).choose n : ℝ) / (q : ℝ) ^ n := by
    ext n; rw [sub_div, div_self (pow_ne_zero n hq_pos.ne')]
  simpa [h_eq] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (tendsto_choose_div_pow_atTop_n hq)

/-- **Remark 3.6, first limit** specialized to a finite field $\mathbb{F}_q$: as $n \to \infty$,
$\frac{\dim_{\mathbb{F}_q} \mathcal{I}(q, n)}{\dim_{\mathbb{F}_q} \mathbb{F}_q\{E_1, \dots, E_n\}}
\to 1$. -/
theorem tendsto_finrank_ratio_atTop_n (Fq : Type*) [Field Fq] [Fintype Fq] :
    Tendsto (fun n : ℕ ↦ (Module.finrank Fq (algebraicRelationSubmodule Fq n) : ℝ) /
      (Module.finrank Fq (RestrictedMvPolynomial Fq n) : ℝ)) atTop (𝓝 1) := by
  let : LinearOrder Fq := LinearOrder.lift' (Fintype.equivFin Fq) (Fintype.equivFin Fq).injective
  have h_eq : (fun n : ℕ ↦ (Module.finrank Fq (algebraicRelationSubmodule Fq n) : ℝ) /
      (Module.finrank Fq (RestrictedMvPolynomial Fq n) : ℝ)) =
      fun n : ℕ ↦ (((Fintype.card Fq : ℝ) ^ n - ((n + Fintype.card Fq - 1).choose n : ℝ)) /
        (Fintype.card Fq : ℝ) ^ n) := by
    ext n
    have hle : (n + Fintype.card Fq - 1).choose n ≤ (Fintype.card Fq) ^ n := by
      rw [← wm_eq_choose Fq n]
      have hcard := Fintype.card_subtype_le (fun a : Fin n → Fq ↦ Monotone a)
      change wm Fq n ≤ Fintype.card (Fin n → Fq) at hcard
      rwa [Fintype.card_fun, Fintype.card_fin] at hcard
    rw [finrank_algebraicRelationSubmodule_eq_sub_choose, finrank_R_eq_pow,
      Nat.cast_sub hle, Nat.cast_pow]
  rw [h_eq]; exact tendsto_dim_ratio_atTop_n Fintype.one_lt_card

private lemma tendsto_ascFactorial_div_pow_atTop_q (n : ℕ) :
    Tendsto (fun q : ℕ ↦ (q.ascFactorial n : ℝ) / (q : ℝ) ^ n) atTop (𝓝 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h_lin : Tendsto (fun q : ℕ ↦ 1 + (n : ℝ) / (q : ℝ)) atTop (𝓝 1) := by
      simpa using tendsto_const_nhds.add
        (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop (R := ℝ)))
    have h_prod :
        Tendsto (fun q : ℕ ↦ (1 + (n : ℝ) / (q : ℝ)) * ((q.ascFactorial n : ℝ) / (q : ℝ) ^ n))
          atTop (𝓝 1) := by simpa using h_lin.mul ih
    refine h_prod.congr' ?_
    filter_upwards [eventually_ge_atTop 1] with q hq
    have hq0 : (q : ℝ) ≠ 0 := by positivity
    rw [Nat.ascFactorial_succ, pow_succ', Nat.cast_mul, Nat.cast_add, mul_div_mul_comm,
      add_div, div_self hq0]

/-- **Remark 3.6, second limit** (lines 289–291 and 297–299): for fixed $n$, as $q \to \infty$,
$\frac{q^n - \binom{n+q-1}{n}}{q^n} \to 1 - \frac{1}{n!}$. -/
theorem tendsto_dim_ratio_atTop_q (n : ℕ) :
    Tendsto (fun q : ℕ ↦ ((q : ℝ) ^ n - ((n + q - 1).choose n : ℝ)) / (q : ℝ) ^ n)
      atTop (𝓝 (1 - 1 / (n.factorial : ℝ))) := by
  have h_choose : Tendsto (fun q : ℕ ↦ ((n + q - 1).choose n : ℝ) / (q : ℝ) ^ n)
      atTop (𝓝 (1 / (n.factorial : ℝ))) := by
    have h_mul :
        Tendsto (fun q : ℕ ↦ (1 / (n.factorial : ℝ)) * ((q.ascFactorial n : ℝ) / (q : ℝ) ^ n))
          atTop (𝓝 (1 / (n.factorial : ℝ))) := by
      simpa using (tendsto_const_nhds (x := 1 / (n.factorial : ℝ))).mul
        (tendsto_ascFactorial_div_pow_atTop_q n)
    refine h_mul.congr fun q ↦ ?_
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    have hid : (q.ascFactorial n : ℝ) = (n.factorial : ℝ) * ((n + q - 1).choose n : ℝ) := by
      have h := Nat.ascFactorial_eq_factorial_mul_choose' q n
      rw [add_comm q n] at h; exact_mod_cast h
    rw [hid, ← mul_div_assoc, ← mul_assoc, one_div_mul_cancel hfac, one_mul]
  refine (tendsto_const_nhds.sub h_choose).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with q hq
  have hq0 : (q : ℝ) ^ n ≠ 0 := pow_ne_zero n (by positivity)
  rw [sub_div, div_self hq0]

/-- **Remark 3.6, second limit** specialized to any family of finite fields $\mathbb{F}_{q_m}$
with $q_m \to \infty$:
$\frac{\dim_{\mathbb{F}_{q_m}} \mathcal{I}(q_m, n)}{\dim_{\mathbb{F}_{q_m}}
\mathbb{F}_{q_m}\{E_1, \dots, E_n\}} \to 1 - \frac{1}{n!}$. -/
theorem tendsto_finrank_ratio_atTop_q (K : ℕ → Type*) [∀ m, Field (K m)] [∀ m, Fintype (K m)]
    (hcard : Tendsto (fun m : ℕ ↦ Fintype.card (K m)) atTop atTop) (n : ℕ) :
    Tendsto (fun m : ℕ ↦ (Module.finrank (K m) (algebraicRelationSubmodule (K m) n) : ℝ) /
      (Module.finrank (K m) (RestrictedMvPolynomial (K m) n) : ℝ))
      atTop (𝓝 (1 - 1 / (n.factorial : ℝ))) := by
  have h_eq :
      (fun m : ℕ ↦ (Module.finrank (K m) (algebraicRelationSubmodule (K m) n) : ℝ) /
        (Module.finrank (K m) (RestrictedMvPolynomial (K m) n) : ℝ)) =
      fun m : ℕ ↦ (((Fintype.card (K m) : ℝ) ^ n -
        ((n + Fintype.card (K m) - 1).choose n : ℝ)) / (Fintype.card (K m) : ℝ) ^ n) := by
    ext m
    let : LinearOrder (K m) :=
      LinearOrder.lift' (Fintype.equivFin (K m)) (Fintype.equivFin (K m)).injective
    have hle : (n + Fintype.card (K m) - 1).choose n ≤ (Fintype.card (K m)) ^ n := by
      rw [← wm_eq_choose (K m) n]
      have hc := Fintype.card_subtype_le (fun a : Fin n → K m ↦ Monotone a)
      change wm (K m) n ≤ Fintype.card (Fin n → K m) at hc
      rwa [Fintype.card_fun, Fintype.card_fin] at hc
    rw [finrank_algebraicRelationSubmodule_eq_sub_choose, finrank_R_eq_pow,
      Nat.cast_sub hle, Nat.cast_pow]
  rw [h_eq]; exact (tendsto_dim_ratio_atTop_q n).comp hcard

/-! ### Section 3, Remark 3.7: Non-monotone tuples $\mathrm{NM}(q, n)$ and $\mathrm{nm}(q, n)$ -/

/-- The type $\mathrm{NM}(q, n)$ of non-monotone $n$-tuples $(a_1, \dots, a_n)$ in $\mathbb{F}_q$
with respect to a fixed linear order (Remark 3.7, lines 302–305). -/
@[expose] def NM (Fq : Type*) [LinearOrder Fq] (n : ℕ) : Type _ := {a : Fin n → Fq // ¬Monotone a}

instance instDecidableEqNM [LinearOrder Fq] : DecidableEq (NM Fq n) := Subtype.instDecidableEq

instance instFintypeNM [Fintype Fq] [LinearOrder Fq] : Fintype (NM Fq n) :=
  Subtype.fintype fun a : Fin n → Fq ↦ ¬Monotone a

/-- Characterization of non-monotone tuples by the existence of indices $i < j$ with $a_i > a_j$
(Remark 3.7, lines 303–304). -/
theorem not_monotone_iff_exists_lt [LinearOrder Fq] (a : Fin n → Fq) :
    ¬Monotone a ↔ ∃ i j : Fin n, i < j ∧ a j < a i := by
  rw [monotone_iff_forall_lt]; push Not; rfl

/-- The cardinality $\mathrm{nm}(q, n) = \#\mathrm{NM}(q, n)$ (Remark 3.7, line 305). -/
@[expose] def nm (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) : ℕ := Fintype.card (NM Fq n)

theorem wm_add_nm_eq_pow (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    wm Fq n + nm Fq n = (Fintype.card Fq) ^ n := by
  have h := Fintype.card_subtype_compl (fun a : Fin n → Fq ↦ Monotone a)
  have hle := Fintype.card_subtype_le (fun a : Fin n → Fq ↦ Monotone a)
  change nm Fq n = Fintype.card (Fin n → Fq) - wm Fq n at h
  change wm Fq n ≤ Fintype.card (Fin n → Fq) at hle
  rw [Fintype.card_fun, Fintype.card_fin] at h hle; omega

/-- The number of non-monotone tuples satisfies $\mathrm{nm}(q, n) = q^n - \mathrm{wm}(q, n)$
(Remark 3.7, lines 305–306). -/
theorem nm_eq_pow_sub_wm (Fq : Type*) [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    nm Fq n = (Fintype.card Fq) ^ n - wm Fq n := by have h := wm_add_nm_eq_pow Fq n; omega

/-- **Remark 3.7** (line 306): $\dim_{\mathbb{F}_q} \mathcal{I}(q, n) = \mathrm{nm}(q, n)$. -/
theorem finrank_algebraicRelationSubmodule_eq_nm
    (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq (algebraicRelationSubmodule Fq n) = nm Fq n := by
  rw [finrank_algebraicRelationSubmodule_eq_sub_wm, nm_eq_pow_sub_wm]

theorem finrank_algebraicRelationIdeal_eq_nm
    (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq (algebraicRelationIdeal Fq n) = nm Fq n := by
  rw [← (algebraicRelationSubmoduleEquivIdeal Fq n).finrank_eq,
    finrank_algebraicRelationSubmodule_eq_nm]

/-! ### Section 3, Remark 3.8 & Corollary 3.9: $\Gamma$, $\ker \Psi$, and $\mathrm{Im}\, \Psi$ -/

/-- **Remark 3.8** (lines 310–318): $\Gamma : \mathbb{F}_q\{X_1, \dots, X_n\} \to \mathcal{F}(q, n)$
is bijective. -/
theorem gammaQuotient_bijective (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Function.Bijective (gammaQuotient Fq n) := by
  have hcomp :
      (gammaQuotient Fq n) ∘ (restrictedEquivQuotient Fq n) = restrictedEvalLinearMap Fq n :=
    funext fun _ ↦ rfl
  have hbij_eval : Function.Bijective (restrictedEvalLinearMap Fq n) :=
    ⟨LinearMap.ker_eq_bot.mp (ker_restrictedEvalLinearMap Fq n),
      LinearMap.range_eq_top.mp (range_restrictedEvalLinearMap Fq n)⟩
  rw [← hcomp] at hbij_eval
  exact (Function.Bijective.of_comp_iff (gammaQuotient Fq n)
    (restrictedEquivQuotient Fq n).bijective).mp hbij_eval

/-- **Remark 3.8** (lines 310–318): $\Gamma : \mathbb{F}_q\{X_1, \dots, X_n\} \simeqₐ[\mathbb{F}_q]
\mathcal{F}(q, n)$ as an isomorphism of $\mathbb{F}_q$-algebras. -/
def gammaAlgEquiv (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    ReducedMvPolynomial Fq n ≃ₐ[Fq] FunSpace Fq n :=
  AlgEquiv.ofBijective (gammaQuotient Fq n) (gammaQuotient_bijective Fq n)

@[simp]
theorem gammaAlgEquiv_apply [Field Fq] [Fintype Fq] (q : ReducedMvPolynomial Fq n) :
    gammaAlgEquiv Fq n q = gammaQuotient Fq n q := by simp [gammaAlgEquiv]

/-- Finite-type structure on $\mathcal{F}(q, n) = (\mathbb{F}_q^n \to \mathbb{F}_q)$. -/
scoped instance instFintypeFunSpace [Fintype Fq] : Fintype (FunSpace Fq n) := by
  classical exact Pi.instFintype

/-- Finite-type structure on $\mathbb{F}_q\{X_1, \dots, X_n\}$ induced by $\Gamma^{-1}$. -/
scoped instance instFintypeReducedMvPolynomial [Field Fq] [Fintype Fq] :
    Fintype (ReducedMvPolynomial Fq n) :=
  Fintype.ofEquiv (FunSpace Fq n) (gammaAlgEquiv Fq n).symm.toEquiv

/-- **Remark 3.8** (line 317): $\#\mathcal{F}(q, n) = q^{q^n}$. -/
theorem card_funSpace (Fq : Type*) [Fintype Fq] (n : ℕ) :
    Fintype.card (FunSpace Fq n) = (Fintype.card Fq) ^ ((Fintype.card Fq) ^ n) := by
  classical
  rw [Fintype.card_congr (Equiv.refl _), Fintype.card_fun, Fintype.card_fun, Fintype.card_fin]

/-- **Remark 3.8** (line 317): $\#\mathbb{F}_q\{X_1, \dots, X_n\} = q^{q^n}$. -/
theorem card_reducedMvPolynomial (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    Fintype.card (ReducedMvPolynomial Fq n) = (Fintype.card Fq) ^ ((Fintype.card Fq) ^ n) := by
  rw [Fintype.card_congr (gammaAlgEquiv Fq n).toEquiv, card_funSpace]

/-- **Corollary 3.9** (`\label{kerpsi}`, line 321, first equality):
$\ker \Psi = \mathcal{I}(q, n)$. -/
theorem ker_psiQuotient_eq_algebraicRelationIdeal (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    RingHom.ker (psiQuotient Fq n).toRingHom = algebraicRelationIdeal Fq n := by
  ext q; rw [RingHom.mem_ker, mem_algebraicRelationIdeal]
  change psiQuotient Fq n q = 0 ↔ phiQuotient Fq n q = 0
  rw [← (gammaQuotient_bijective Fq n).1.eq_iff, map_zero, Subtype.ext_iff]
  have h := congr_arg (fun f : ReducedMvPolynomial Fq n →ₐ[Fq] FunSpace Fq n ↦ f q)
    (gamma_comp_psi_eq_phi Fq n)
  change gammaQuotient Fq n (psiQuotient Fq n q) = (phiQuotient Fq n q).1 at h; rw [h]; rfl

/-- **Corollary 3.9** (`\label{kerpsi}`, line 321, second equality):
$\mathrm{Im}\, \Psi = \Gamma^{-1}(\mathcal{S}(q, n))$. -/
theorem range_psiQuotient_eq_comap_symmetricFunSubalgebra
    (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (psiQuotient Fq n).range = (SymmetricFunSubalgebra Fq n).comap (gammaQuotient Fq n) := by
  ext y; rw [AlgHom.mem_range, Subalgebra.mem_comap]; constructor
  · rintro ⟨x, rfl⟩
    have h := congr_arg (fun f : ReducedMvPolynomial Fq n →ₐ[Fq] FunSpace Fq n ↦ f x)
      (gamma_comp_psi_eq_phi Fq n)
    change gammaQuotient Fq n (psiQuotient Fq n x) = (phiQuotient Fq n x).1 at h
    rw [h]; exact (phiQuotient Fq n x).2
  · intro hy
    obtain ⟨x, hx⟩ := phiQuotient_surjective Fq n ⟨gammaQuotient Fq n y, hy⟩
    refine ⟨x, (gammaQuotient_bijective Fq n).1 ?_⟩
    have h := congr_arg (fun f : ReducedMvPolynomial Fq n →ₐ[Fq] FunSpace Fq n ↦ f x)
      (gamma_comp_psi_eq_phi Fq n)
    change gammaQuotient Fq n (psiQuotient Fq n x) = (phiQuotient Fq n x).1 at h; rw [h, hx]

/-- The $\mathbb{F}_q$-algebra equivalence between $\mathrm{Im}\, \Psi =
\Gamma^{-1}(\mathcal{S}(q, n))$ and $\mathcal{S}(q, n)$ induced by $\Gamma$. -/
def rangePsiAlgEquivSymmetricFun (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (psiQuotient Fq n).range ≃ₐ[Fq] SymmetricFunSubalgebra Fq n where
  toFun y := ⟨gammaQuotient Fq n y.1,
    (SetLike.ext_iff.mp (range_psiQuotient_eq_comap_symmetricFunSubalgebra Fq n) y.1).mp y.2⟩
  invFun f := ⟨(gammaAlgEquiv Fq n).symm f.1, by
    refine (SetLike.ext_iff.mp (range_psiQuotient_eq_comap_symmetricFunSubalgebra Fq n) _).mpr ?_
    rw [Subalgebra.mem_comap]
    change gammaAlgEquiv Fq n ((gammaAlgEquiv Fq n).symm f.1) ∈ SymmetricFunSubalgebra Fq n
    rw [AlgEquiv.apply_symm_apply]; exact f.2⟩
  left_inv y := Subtype.ext <| (gammaAlgEquiv Fq n).symm_apply_apply y.1
  right_inv f := Subtype.ext <| (gammaAlgEquiv Fq n).apply_symm_apply f.1
  map_mul' _ _ := Subtype.ext <| map_mul (gammaQuotient Fq n) _ _
  map_add' _ _ := Subtype.ext <| map_add (gammaQuotient Fq n) _ _
  commutes' _ := Subtype.ext <| AlgHom.commutes (gammaQuotient Fq n) _

/-- **Corollary 3.9** (`\label{kerpsi}`, lines 321–323): the subring $\mathrm{Im}\, \Psi =
\Gamma^{-1}(\mathcal{S}(q, n))$ of symmetric polynomials in $\mathbb{F}_q\{X_1, \dots, X_n\}$ is a
vector space of dimension $\mathrm{wm}(q, n)$ over $\mathbb{F}_q$. -/
theorem finrank_range_psiQuotient_eq_wm
    (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq (psiQuotient Fq n).range = wm Fq n := by
  rw [(rangePsiAlgEquivSymmetricFun Fq n).toLinearEquiv.finrank_eq,
    finrank_symmetricFunSubalgebra_eq_wm]

theorem finrank_comap_symmetricFunSubalgebra_eq_wm
    (Fq : Type*) [Field Fq] [Fintype Fq] [LinearOrder Fq] (n : ℕ) :
    Module.finrank Fq ((SymmetricFunSubalgebra Fq n).comap (gammaQuotient Fq n)) = wm Fq n := by
  rw [← range_psiQuotient_eq_comap_symmetricFunSubalgebra, finrank_range_psiQuotient_eq_wm]

/-- $\Gamma : \mathbb{F}_q\{X_1, \dots, X_n\} \simeqₐ[\mathbb{F}_q] \mathcal{F}(q, n)$ is
$S_n$-equivariant (Section 1, lines 101–102). -/
theorem gammaQuotient_permActQuotient [Field Fq] [Fintype Fq] (σ : Equiv.Perm (Fin n))
    (q : ReducedMvPolynomial Fq n) :
    gammaQuotient Fq n (permActQuotient Fq n σ q) = permActFun σ (gammaQuotient Fq n q) := by
  obtain ⟨p, rfl⟩ := quotientHom_surjective Fq n q
  rw [permActQuotient_quotientHom, gammaQuotient_quotientHom, gammaQuotient_quotientHom,
    evalAlgHom_permActPoly]

/-- A class $q \in \mathbb{F}_q\{X_1, \dots, X_n\}$ is symmetric if it is fixed by $S_n$. -/
def IsSymmetricQuotient [CommRing Fq] [Fintype Fq] (q : ReducedMvPolynomial Fq n) : Prop :=
  ∀ σ : Equiv.Perm (Fin n), permActQuotient Fq n σ q = q

/-- The subalgebra of $S_n$-invariant classes in $\mathbb{F}_q\{X_1, \dots, X_n\}$
(Section 1, lines 101–102; Corollary 3.9). -/
def SymmetricQuotientSubalgebra (Fq : Type*) [CommRing Fq] [Fintype Fq] (n : ℕ) :
    Subalgebra Fq (ReducedMvPolynomial Fq n) where
  carrier := {q | IsSymmetricQuotient q}
  mul_mem' {a b} ha hb σ := by rw [map_mul, ha σ, hb σ]
  one_mem' _ := map_one _
  add_mem' {a b} ha hb σ := by rw [map_add, ha σ, hb σ]
  zero_mem' _ := map_zero _
  algebraMap_mem' c σ := AlgEquiv.commutes _ c

@[simp]
theorem mem_symmetricQuotientSubalgebra [CommRing Fq] [Fintype Fq]
    (q : ReducedMvPolynomial Fq n) :
    q ∈ SymmetricQuotientSubalgebra Fq n ↔ IsSymmetricQuotient q := Iff.rfl

/-- An element of $\mathbb{F}_q\{X_1, \dots, X_n\}$ lies in $\Gamma^{-1}(\mathcal{S}(q, n))$ if
and only if it is fixed by the $S_n$-action (Section 1, lines 101–102; Corollary 3.9). -/
theorem range_psiQuotient_eq_symmetricQuotientSubalgebra
    (Fq : Type*) [Field Fq] [Fintype Fq] (n : ℕ) :
    (psiQuotient Fq n).range = SymmetricQuotientSubalgebra Fq n := by
  rw [range_psiQuotient_eq_comap_symmetricFunSubalgebra]
  ext q; rw [Subalgebra.mem_comap, mem_symmetricFunSubalgebra, mem_symmetricQuotientSubalgebra]
  constructor
  · intro hq σ; apply (gammaQuotient_bijective Fq n).1
    rw [gammaQuotient_permActQuotient]; exact hq σ
  · intro hq σ; rw [← gammaQuotient_permActQuotient, hq σ]

/-- Every $S_n$-invariant class in $\mathbb{F}_q\{X_1, \dots, X_n\}$ is represented by a
symmetric polynomial in $\mathbb{F}_q[X_1, \dots, X_n]$ (Section 1, lines 101–102). -/
theorem mem_symmetricQuotientSubalgebra_iff_exists_isSymmetric
    [Field Fq] [Fintype Fq] (q : ReducedMvPolynomial Fq n) :
    q ∈ SymmetricQuotientSubalgebra Fq n ↔
      ∃ F : MvPolynomial (Fin n) Fq, F.IsSymmetric ∧ quotientHom Fq n F = q := by
  classical
  constructor
  · intro hq
    have hfun : IsSymmetricFun (gammaQuotient Fq n q) := fun σ ↦ by
      rw [← gammaQuotient_permActQuotient, hq σ]
    refine ⟨lagrangeInterpolate (gammaQuotient Fq n q), isSymmetric_lagrangeInterpolate hfun, ?_⟩
    apply (gammaQuotient_bijective Fq n).1; ext a; simp
  · rintro ⟨F, hF, rfl⟩ σ; rw [permActQuotient_quotientHom]; congr 1; exact hF σ

end

end Papers.arxiv_2309_13804
