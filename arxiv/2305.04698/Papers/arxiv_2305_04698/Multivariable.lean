module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abhishek Roy, Sudhan Majhi, "Direct
   Constructions of Multiple Shift Complementary Sets of Flexible Lengths", arXiv:2305.04698
   (v2), https://arxiv.org/abs/2305.04698. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Coding.ComplementarySeq.Basic
public import PaperLib.InformationTheory.Coding.ComplementarySeq.Kronecker
public import Mathlib.Algebra.BigOperators.Fin

/-!
# Multivariable Functions and Base-$p$ Vector Representations

Formalization of Section II-A (`Multivariable Function`) of `arXiv:2305.04698v2` ("Direct
Constructions of Multiple Shift Complementary Sets of Flexible Lengths" by Abhishek Roy and
Sudhan Majhi):

1. **Fixed-length base-$p$ vector representation**: defines
   `Papers.arxiv_2305_04698.radixVecEquiv` identifying `Fin (p ^ m)` with `Fin m → Fin p` via
   $i = \sum_{\gamma=1}^m p^{\gamma-1} i_\gamma$, proves low-digit congruence under divisibility
   by $p^k$ (`Papers.arxiv_2305_04698.radixVecEquiv_eq_of_sub_dvd_pow`), high-digit separation
   under $j - i > p^k$ (`Papers.arxiv_2305_04698.exists_ne_ge_of_pow_lt_sub`), and single-digit
   updates `Papers.arxiv_2305_04698.radixUpdate` with exact difference identities
   (`Papers.arxiv_2305_04698.intCast_radixUpdate_sub`,
   `Papers.arxiv_2305_04698.intCast_radixUpdate_sub_eq_of_digit_eq`).
2. **Multivariable functions and monomial order $A^r$**: defines the product domain
   `Papers.arxiv_2305_04698.MultivarDom`, exponent multi-indices
   `Papers.arxiv_2305_04698.MultivarMonomialDeg`, total degree
   `Papers.arxiv_2305_04698.monomialTotalDeg`, monomial evaluation
   `Papers.arxiv_2305_04698.evalMonomial` over `ZMod lam`, and the order-$r$ predicate
   `Papers.arxiv_2305_04698.IsMultivarOrder` together with linear-combination closure lemmas.
3. **Block-flattened sequences and Kronecker splitting**: defines the recursive mixed-radix
   equivalence `Papers.arxiv_2305_04698.multiBlockEquiv` and associated sequence
   `Papers.arxiv_2305_04698.multivarSeq`, and proves that additive splitting across the last
   block corresponds to `PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd`
   (`Papers.arxiv_2305_04698.multivarSeq_snoc_eq_zmodKroneckerAdd`) and
   `PaperLib.InformationTheory.ComplementarySeq.kroneckerProd` under
   `PaperLib.InformationTheory.ComplementarySeq.phaseCode`
   (`Papers.arxiv_2305_04698.phaseCode_multivarSeq_snoc_eq_kroneckerProd`).

## Main declarations

* `Papers.arxiv_2305_04698.radixVecEquiv`,
  `Papers.arxiv_2305_04698.val_radixVecEquiv_symm_apply`,
  `Papers.arxiv_2305_04698.val_radixVecEquiv_apply`,
  `Papers.arxiv_2305_04698.radixVecEquiv_eq_of_sub_dvd_pow`,
  `Papers.arxiv_2305_04698.exists_ne_ge_of_pow_lt_sub`,
  `Papers.arxiv_2305_04698.radixUpdate`,
  `Papers.arxiv_2305_04698.radixVecEquiv_radixUpdate`,
  `Papers.arxiv_2305_04698.intCast_radixUpdate_sub`,
  `Papers.arxiv_2305_04698.intCast_radixUpdate_sub_eq_of_digit_eq`,
  `Papers.arxiv_2305_04698.radixUpdate_add_eq_of_digit_eq`: base-$p$ vector encoding and
  digit-update calculus.
* `Papers.arxiv_2305_04698.MultivarDom`,
  `Papers.arxiv_2305_04698.MultivarMonomialDeg`,
  `Papers.arxiv_2305_04698.monomialTotalDeg`,
  `Papers.arxiv_2305_04698.evalMonomial`,
  `Papers.arxiv_2305_04698.IsMultivarOrder`: multivariable domains, monomials, and order-$r$
  functions over `ZMod lam`.
* `Papers.arxiv_2305_04698.prod_pow_pos`,
  `Papers.arxiv_2305_04698.multiBlockEquiv`,
  `Papers.arxiv_2305_04698.multivarSeq`,
  `Papers.arxiv_2305_04698.multivarSeq_snoc_add_eq_zmodKroneckerAdd`,
  `Papers.arxiv_2305_04698.multivarSeq_snoc_eq_zmodKroneckerAdd`,
  `Papers.arxiv_2305_04698.phaseCode_multivarSeq_snoc_add_eq_kroneckerProd`,
  `Papers.arxiv_2305_04698.phaseCode_multivarSeq_snoc_eq_kroneckerProd`: block-flattened
  sequences and Kronecker factorization.

## Source correspondence

Formalizes Section II-A (`Multivariable Function`) of `arXiv:2305.04698v2`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2305_04698

open PaperLib.InformationTheory

/-! ### Private Helpers -/

section PrivateHelpers

private lemma sum_pred_mul_pow_add_one {p : ℕ} (hp : 0 < p) (k : ℕ) :
    (∑ x ∈ Finset.range k, (p - 1) * p ^ x) + 1 = p ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have hadd : (∑ x ∈ Finset.range k, (p - 1) * p ^ x) + (p - 1) * p ^ k + 1 =
        ((∑ x ∈ Finset.range k, (p - 1) * p ^ x) + 1) + (p - 1) * p ^ k := by ring
    rw [hadd, ih, ← one_add_mul (p - 1) (p ^ k)]
    have hp1 : 1 + (p - 1) = p := by omega
    rw [hp1, pow_succ']

end PrivateHelpers

/-! ### Fixed-Length Base-$p$ Vector Representation -/

section BasePRepresentation

/-- Base-$p$ vector representation $\mathbf{u}_{p, i} = (i_0, \dots, i_{m-1}) \in \mathbb{Z}_p^m$
of $i \in \{0, \dots, p^m - 1\}$ with $i = \sum_{r=0}^{m-1} i_r p^r$. -/
def radixVecEquiv (p m : ℕ) [NeZero p] : Fin (p ^ m) ≃ (Fin m → Fin p) where
  toFun i r := ⟨(i.val / p ^ r.val) % p, Nat.mod_lt _ (NeZero.pos p)⟩
  invFun := (finFunctionFinEquiv : (Fin m → Fin p) ≃ Fin (p ^ m))
  left_inv i := (finFunctionFinEquiv : (Fin m → Fin p) ≃ Fin (p ^ m)).right_inv i
  right_inv v := (finFunctionFinEquiv : (Fin m → Fin p) ≃ Fin (p ^ m)).left_inv v

/-- Definitional identification of `radixVecEquiv p m` with `finFunctionFinEquiv.symm`. -/
theorem radixVecEquiv_eq_finFunctionFinEquiv_symm (p m : ℕ) [NeZero p] :
    radixVecEquiv p m = (finFunctionFinEquiv : (Fin m → Fin p) ≃ Fin (p ^ m)).symm := by
  ext i r
  rfl

/-- Reconstruction formula `((radixVecEquiv p m).symm v).val = ∑ r : Fin m, (v r).val * p ^ r.val`.
-/
@[simp]
theorem val_radixVecEquiv_symm_apply (p m : ℕ) [NeZero p] (v : Fin m → Fin p) :
    ((radixVecEquiv p m).symm v).val = ∑ r : Fin m, (v r).val * p ^ r.val := by
  rfl

/-- Digit extraction formula `((radixVecEquiv p m i) r).val = (i.val / p ^ r.val) % p`. -/
@[grind =]
theorem val_radixVecEquiv_apply (p m : ℕ) [NeZero p] (i : Fin (p ^ m)) (r : Fin m) :
    ((radixVecEquiv p m i) r).val = (i.val / p ^ r.val) % p := by
  rfl

/-- If `(p ^ k : ℤ) ∣ (j : ℤ) - (i : ℤ)`, then `i` and `j` agree in all base-$p$ coordinates
`r` with `r.val < k`. -/
theorem radixVecEquiv_eq_of_sub_dvd_pow {p m : ℕ} [NeZero p]
    {i j : Fin (p ^ m)} {k : ℕ} (hdvd : ((p ^ k : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ)) :
    ∀ r : Fin m, r.val < k → radixVecEquiv p m i r = radixVecEquiv p m j r := by
  intro r hr
  have hdvd_r : ((p ^ (r.val + 1) : ℕ) : ℤ) ∣ (j : ℤ) - (i : ℤ) :=
    dvd_trans (Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow p hr)) hdvd
  rcases hdvd_r with ⟨c, hc⟩
  have hj_eq : (j : ℤ) = (i : ℤ) + (c * (p : ℤ)) * ((p ^ r.val : ℕ) : ℤ) := by
    have hpow : ((p ^ (r.val + 1) : ℕ) : ℤ) = ((p ^ r.val : ℕ) : ℤ) * (p : ℤ) := by
      rw [pow_succ, Nat.cast_mul]
    rw [hpow] at hc
    linear_combination hc
  have hq_ne : ((p ^ r.val : ℕ) : ℤ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Nat.pow_pos (NeZero.pos p)))
  have hdiv : (j : ℤ) / ((p ^ r.val : ℕ) : ℤ) =
      (i : ℤ) / ((p ^ r.val : ℕ) : ℤ) + c * (p : ℤ) := by
    rw [hj_eq, Int.add_mul_ediv_right _ _ hq_ne]
  have hmod : ((j : ℤ) / ((p ^ r.val : ℕ) : ℤ)) % (p : ℤ) =
      ((i : ℤ) / ((p ^ r.val : ℕ) : ℤ)) % (p : ℤ) := by
    rw [hdiv, Int.add_mul_emod_self_right]
  ext
  rw [val_radixVecEquiv_apply, val_radixVecEquiv_apply]
  exact_mod_cast hmod.symm

/-- If `(p ^ k : ℤ) < (j : ℤ) - (i : ℤ)`, then `i` and `j` differ in at least one base-$p$
coordinate `r` with `k ≤ r.val`. -/
theorem exists_ne_ge_of_pow_lt_sub {p m : ℕ} [NeZero p]
    {i j : Fin (p ^ m)} {k : ℕ} (hlt : ((p ^ k : ℕ) : ℤ) < (j : ℤ) - (i : ℤ)) :
    ∃ r : Fin m, k ≤ r.val ∧ radixVecEquiv p m i r ≠ radixVecEquiv p m j r := by
  by_contra hno
  push Not at hno
  set vi : Fin m → Fin p := radixVecEquiv p m i
  set vj : Fin m → Fin p := radixVecEquiv p m j
  have hi_val : i.val = ∑ r : Fin m, (vi r).val * p ^ r.val := by
    have hi : i = (radixVecEquiv p m).symm vi := ((radixVecEquiv p m).symm_apply_apply i).symm
    conv_lhs => rw [hi, val_radixVecEquiv_symm_apply]
  have hj_val : j.val = ∑ r : Fin m, (vj r).val * p ^ r.val := by
    have hj : j = (radixVecEquiv p m).symm vj := ((radixVecEquiv p m).symm_apply_apply j).symm
    conv_lhs => rw [hj, val_radixVecEquiv_symm_apply]
  let low : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ r.val < k
  let high : Finset (Fin m) := Finset.univ.filter fun r : Fin m ↦ ¬ (r.val < k)
  have hhigh_eq : (∑ r ∈ high, (vi r).val * p ^ r.val) =
      ∑ r ∈ high, (vj r).val * p ^ r.val := by
    refine Finset.sum_congr rfl fun r hr ↦ ?_
    have hrk : k ≤ r.val := by
      simp only [high, Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hr
      exact hr
    rw [hno r hrk]
  have hi_split : i.val =
      (∑ r ∈ low, (vi r).val * p ^ r.val) + ∑ r ∈ high, (vi r).val * p ^ r.val := by
    rw [hi_val, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ r.val < k)]
  have hj_split : j.val =
      (∑ r ∈ low, (vj r).val * p ^ r.val) + ∑ r ∈ high, (vj r).val * p ^ r.val := by
    rw [hj_val, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun r : Fin m ↦ r.val < k)]
  set Li : ℕ := ∑ r ∈ low, (vi r).val * p ^ r.val
  set Lj : ℕ := ∑ r ∈ low, (vj r).val * p ^ r.val
  have hsub_le : (j : ℤ) - (i : ℤ) ≤ (Lj : ℤ) := by
    have hij_z : (j : ℤ) - (i : ℤ) = (Lj : ℤ) - (Li : ℤ) := by
      have h1 : (i : ℤ) = (Li : ℤ) + ((∑ r ∈ high, (vi r).val * p ^ r.val : ℕ) : ℤ) := by
        exact_mod_cast hi_split
      have h2 : (j : ℤ) = (Lj : ℤ) + ((∑ r ∈ high, (vj r).val * p ^ r.val : ℕ) : ℤ) := by
        exact_mod_cast hj_split
      rw [h1, h2, hhigh_eq]
      ring
    omega
  have hLj_le : Lj ≤ ∑ x ∈ Finset.range k, (p - 1) * p ^ x := by
    have hmap : Lj = ∑ x ∈ low.image Fin.val,
        (if hx : x < m then (vj ⟨x, hx⟩).val * p ^ x else 0) := by
      rw [Finset.sum_image (f := fun x ↦ if hx : x < m then (vj ⟨x, hx⟩).val * p ^ x else 0)
        (fun a _ b _ hab ↦ Fin.ext hab)]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp [r.isLt]
    rw [hmap]
    calc
      (∑ x ∈ low.image Fin.val, if hx : x < m then (vj ⟨x, hx⟩).val * p ^ x else 0)
        ≤ ∑ x ∈ low.image Fin.val, (p - 1) * p ^ x := by
          refine Finset.sum_le_sum fun x _ ↦ ?_
          split_ifs with hx
          · exact Nat.mul_le_mul_right _ (Nat.le_pred_of_lt (vj ⟨x, hx⟩).isLt)
          · exact Nat.zero_le _
      _ ≤ ∑ x ∈ Finset.range k, (p - 1) * p ^ x := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ ↦ Nat.zero_le _)
          intro x hx
          rcases Finset.mem_image.mp hx with ⟨r, hr, rfl⟩
          simp only [low, Finset.mem_filter, Finset.mem_univ, true_and] at hr
          exact Finset.mem_range.mpr hr
  have hLj_lt : Lj < p ^ k := by
    have hsum := sum_pred_mul_pow_add_one (NeZero.pos p) k
    omega
  omega

/-- Replace the `u`-th base-$p$ coordinate of `i : Fin (p ^ m)` by `d : Fin p`. -/
def radixUpdate (p m : ℕ) [NeZero p] (i : Fin (p ^ m)) (u : Fin m) (d : Fin p) :
    Fin (p ^ m) :=
  (radixVecEquiv p m).symm (Function.update (radixVecEquiv p m i) u d)

/-- Definitional unfolding equation for `radixUpdate`. -/
theorem radixUpdate_def (p m : ℕ) [NeZero p] (i : Fin (p ^ m)) (u : Fin m) (d : Fin p) :
    radixUpdate p m i u d =
      (radixVecEquiv p m).symm (Function.update (radixVecEquiv p m i) u d) := by
  rfl

/-- Base-$p$ coordinates of `radixUpdate p m i u d` equal
`Function.update (radixVecEquiv p m i) u d`. -/
@[simp, grind =]
theorem radixVecEquiv_radixUpdate (p m : ℕ) [NeZero p]
    (i : Fin (p ^ m)) (u : Fin m) (d : Fin p) :
    radixVecEquiv p m (radixUpdate p m i u d) = Function.update (radixVecEquiv p m i) u d :=
  (radixVecEquiv p m).apply_symm_apply _

/-- Exact signed difference between `radixUpdate p m i u d` and `i` in `ℤ`. -/
theorem intCast_radixUpdate_sub (p m : ℕ) [NeZero p] (i : Fin (p ^ m)) (u : Fin m) (d : Fin p) :
    ((radixUpdate p m i u d : ℕ) : ℤ) - (i : ℤ) =
      ((d : ℤ) - ((radixVecEquiv p m i u : ℕ) : ℤ)) * (p : ℤ) ^ u.val := by
  have hi : i = (radixVecEquiv p m).symm (radixVecEquiv p m i) :=
    ((radixVecEquiv p m).symm_apply_apply i).symm
  rw [radixUpdate_def]
  conv_lhs =>
    arg 2
    arg 1
    rw [hi]
  rw [val_radixVecEquiv_symm_apply, val_radixVecEquiv_symm_apply]
  push_cast
  have hsub :
      (∑ r : Fin m,
        ((Function.update (radixVecEquiv p m i) u d r : ℕ) : ℤ) * (p : ℤ) ^ r.val) -
      (∑ r : Fin m, ((radixVecEquiv p m i r : ℕ) : ℤ) * (p : ℤ) ^ r.val) =
      ∑ r : Fin m,
        (((Function.update (radixVecEquiv p m i) u d r : ℕ) : ℤ) -
          ((radixVecEquiv p m i r : ℕ) : ℤ)) * (p : ℤ) ^ r.val := by
    symm
    simp_rw [sub_mul]
    rw [Finset.sum_sub_distrib]
  rw [hsub]
  refine (Fintype.sum_eq_single u fun r hr ↦ ?_).trans (by simp)
  rw [Function.update_of_ne hr, sub_self, zero_mul]

/-- Updating two indices `i` and `j` that agree in coordinate `u` to the same digit `d` preserves
their difference `(j : ℤ) - (i : ℤ)`. -/
theorem intCast_radixUpdate_sub_eq_of_digit_eq {p m : ℕ} [NeZero p]
    {i j : Fin (p ^ m)} {u : Fin m} (h : radixVecEquiv p m i u = radixVecEquiv p m j u)
    (d : Fin p) :
    ((radixUpdate p m j u d : ℕ) : ℤ) - ((radixUpdate p m i u d : ℕ) : ℤ) =
      (j : ℤ) - (i : ℤ) := by
  have hi := intCast_radixUpdate_sub p m i u d
  have hj := intCast_radixUpdate_sub p m j u d
  rw [h] at hi
  linear_combination hj - hi

/-- Natural-number shift preservation under `radixUpdate`: if `radixVecEquiv p m i u =
radixVecEquiv p m j u` and `i.val + τ = j.val`, then `(radixUpdate p m i u d).val + τ =
(radixUpdate p m j u d).val`. -/
theorem radixUpdate_add_eq_of_digit_eq {p m : ℕ} [NeZero p]
    {i j : Fin (p ^ m)} {u : Fin m} (h : radixVecEquiv p m i u = radixVecEquiv p m j u)
    (d : Fin p) {τ : ℕ} (hτ : i.val + τ = j.val) :
    (radixUpdate p m i u d).val + τ = (radixUpdate p m j u d).val := by
  have hsub := intCast_radixUpdate_sub_eq_of_digit_eq h d
  omega

end BasePRepresentation

/-! ### Multivariable Functions and Monomial Order $A^r$ -/

section MultivariableFunctions

/-- Product domain $\mathbb{Z}_{p_1}^{m_1} \times \dots \times \mathbb{Z}_{p_k}^{m_k}$ of a
multivariable function with $k$ variable blocks of sizes `m α` and bases `p α`. -/
abbrev MultivarDom (k : ℕ) (p m : Fin k → ℕ) : Type :=
  ∀ α : Fin k, Fin (m α) → Fin (p α)

/-- Exponent multi-index `j α β : ℕ` for monomials on `MultivarDom k p m`. -/
abbrev MultivarMonomialDeg (k : ℕ) (m : Fin k → ℕ) : Type :=
  ∀ α : Fin k, Fin (m α) → ℕ

/-- Total degree $\sum_{\alpha=1}^k \sum_{\beta=1}^{m_\alpha} j_\beta^\alpha$ of a monomial
multi-index `j : MultivarMonomialDeg k m`. -/
def monomialTotalDeg {k : ℕ} {m : Fin k → ℕ} (j : MultivarMonomialDeg k m) : ℕ :=
  ∑ α : Fin k, ∑ β : Fin (m α), j α β

/-- Definitional unfolding equation for `monomialTotalDeg`. -/
theorem monomialTotalDeg_def {k : ℕ} {m : Fin k → ℕ} (j : MultivarMonomialDeg k m) :
    monomialTotalDeg j = ∑ α : Fin k, ∑ β : Fin (m α), j α β := by
  rfl

/-- Evaluation $\prod_{\alpha=1}^k \prod_{\beta=1}^{m_\alpha} v_{p_\alpha, \beta}^{j_\beta^\alpha}
\pmod{\lambda}$ of the monomial with exponent multi-index `j` at `v : MultivarDom k p m`. -/
def evalMonomial (lam : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (j : MultivarMonomialDeg k m) (v : MultivarDom k p m) : ZMod lam :=
  ∏ α : Fin k, ∏ β : Fin (m α), ((v α β : ℕ) : ZMod lam) ^ j α β

/-- Definitional unfolding equation for `evalMonomial`. -/
theorem evalMonomial_def (lam : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (j : MultivarMonomialDeg k m) (v : MultivarDom k p m) :
    evalMonomial lam j v =
      ∏ α : Fin k, ∏ β : Fin (m α), ((v α β : ℕ) : ZMod lam) ^ j α β := by
  rfl

/-- Pointwise evaluation formula for `evalMonomial`. -/
@[simp, grind =]
theorem evalMonomial_apply (lam : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (j : MultivarMonomialDeg k m) (v : MultivarDom k p m) :
    evalMonomial lam j v =
      ∏ α : Fin k, ∏ β : Fin (m α), ((v α β : ℕ) : ZMod lam) ^ j α β := by
  rfl

/-- A multivariable function `f : MultivarDom k p m → ZMod lam` has order `r` if it is a
`ZMod lam`-linear combination of monomials `evalMonomial lam j` with `monomialTotalDeg j ≤ r`. -/
def IsMultivarOrder (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (f : MultivarDom k p m → ZMod lam) : Prop :=
  ∃ (s : Finset (MultivarMonomialDeg k m)) (c : MultivarMonomialDeg k m → ZMod lam),
    (∀ j ∈ s, monomialTotalDeg j ≤ r) ∧
      ∀ v : MultivarDom k p m, f v = ∑ j ∈ s, c j * evalMonomial lam j v

/-- Definitional unfolding equation for `IsMultivarOrder`. -/
theorem isMultivarOrder_def (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (f : MultivarDom k p m → ZMod lam) :
    IsMultivarOrder lam r f =
      (∃ (s : Finset (MultivarMonomialDeg k m)) (c : MultivarMonomialDeg k m → ZMod lam),
        (∀ j ∈ s, monomialTotalDeg j ≤ r) ∧
          ∀ v : MultivarDom k p m, f v = ∑ j ∈ s, c j * evalMonomial lam j v) := by
  rfl

/-- Logical equivalence characterizing `IsMultivarOrder`. -/
@[grind =]
theorem isMultivarOrder_iff (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    (f : MultivarDom k p m → ZMod lam) :
    IsMultivarOrder lam r f ↔
      ∃ (s : Finset (MultivarMonomialDeg k m)) (c : MultivarMonomialDeg k m → ZMod lam),
        (∀ j ∈ s, monomialTotalDeg j ≤ r) ∧
          ∀ v : MultivarDom k p m, f v = ∑ j ∈ s, c j * evalMonomial lam j v := by
  rfl

/-- The zero function has multivariable order `r` for every `r : ℕ`. -/
theorem isMultivarOrder_zero (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ} :
    IsMultivarOrder lam r (fun _ : MultivarDom k p m ↦ (0 : ZMod lam)) := by
  refine ⟨∅, fun _ ↦ 0, fun _ h ↦ (Finset.notMem_empty _ h).elim, fun _ ↦ ?_⟩
  simp

/-- Every monomial `evalMonomial lam j` with `monomialTotalDeg j ≤ r` has multivariable order `r`.
-/
theorem isMultivarOrder_evalMonomial (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ}
    {j : MultivarMonomialDeg k m} (hj : monomialTotalDeg j ≤ r) :
    IsMultivarOrder lam r (evalMonomial lam j (p := p)) := by
  classical
  refine ⟨{j}, fun _ ↦ 1, fun j' hj' ↦ ?_, fun v ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hj']
    exact hj
  · simp

/-- Every constant function `fun _ ↦ a` has multivariable order `r` for every `r : ℕ`. -/
theorem isMultivarOrder_const (lam r : ℕ) {k : ℕ} {p m : Fin k → ℕ} (a : ZMod lam) :
    IsMultivarOrder lam r (fun _ : MultivarDom k p m ↦ a) := by
  classical
  let j₀ : MultivarMonomialDeg k m := fun _ _ ↦ 0
  have hj₀ : monomialTotalDeg j₀ ≤ r := by
    simp [monomialTotalDeg_def, j₀]
  refine ⟨{j₀}, fun _ ↦ a, fun j' hj' ↦ ?_, fun v ↦ ?_⟩
  · rw [Finset.mem_singleton.mp hj']
    exact hj₀
  · simp [evalMonomial_apply, j₀]

/-- Sum of two multivariable functions of order `r` has multivariable order `r`. -/
theorem isMultivarOrder_add {lam r : ℕ} {k : ℕ} {p m : Fin k → ℕ}
    {f g : MultivarDom k p m → ZMod lam}
    (hf : IsMultivarOrder lam r f) (hg : IsMultivarOrder lam r g) :
    IsMultivarOrder lam r (fun v ↦ f v + g v) := by
  classical
  rcases (isMultivarOrder_iff lam r f).mp hf with ⟨s₁, c₁, hs₁, hf_eq⟩
  rcases (isMultivarOrder_iff lam r g).mp hg with ⟨s₂, c₂, hs₂, hg_eq⟩
  refine ⟨s₁ ∪ s₂, fun j ↦ (if j ∈ s₁ then c₁ j else 0) + (if j ∈ s₂ then c₂ j else 0),
    fun j hj ↦ ?_, fun v ↦ ?_⟩
  · rcases Finset.mem_union.mp hj with h1 | h2
    · exact hs₁ j h1
    · exact hs₂ j h2
  · simp_rw [add_mul, Finset.sum_add_distrib]
    have h1 : (∑ j ∈ s₁ ∪ s₂, (if j ∈ s₁ then c₁ j else 0) * evalMonomial lam j v) =
        ∑ j ∈ s₁, c₁ j * evalMonomial lam j v := by
      have hite : ∀ j, (if j ∈ s₁ then c₁ j else 0) * evalMonomial lam j v =
          if j ∈ s₁ then c₁ j * evalMonomial lam j v else 0 := fun j ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.union_inter_cancel_left]
    have h2 : (∑ j ∈ s₁ ∪ s₂, (if j ∈ s₂ then c₂ j else 0) * evalMonomial lam j v) =
        ∑ j ∈ s₂, c₂ j * evalMonomial lam j v := by
      have hite : ∀ j, (if j ∈ s₂ then c₂ j else 0) * evalMonomial lam j v =
          if j ∈ s₂ then c₂ j * evalMonomial lam j v else 0 := fun j ↦ by split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter, Finset.filter_mem_eq_inter,
        Finset.union_inter_cancel_right]
    rw [h1, h2, hf_eq, hg_eq]

/-- Scalar multiple of a multivariable function of order `r` has multivariable order `r`. -/
theorem isMultivarOrder_smul {lam r : ℕ} {k : ℕ} {p m : Fin k → ℕ} (a : ZMod lam)
    {f : MultivarDom k p m → ZMod lam} (hf : IsMultivarOrder lam r f) :
    IsMultivarOrder lam r (fun v ↦ a * f v) := by
  rcases (isMultivarOrder_iff lam r f).mp hf with ⟨s, c, hs, hf_eq⟩
  refine ⟨s, fun j ↦ a * c j, hs, fun v ↦ ?_⟩
  dsimp only
  rw [hf_eq, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Finite sum of multivariable functions of order `r` has multivariable order `r`. -/
theorem isMultivarOrder_sum {ι : Type*} (t : Finset ι) {lam r : ℕ} {k : ℕ} {p m : Fin k → ℕ}
    (F : ι → MultivarDom k p m → ZMod lam) (hF : ∀ i ∈ t, IsMultivarOrder lam r (F i)) :
    IsMultivarOrder lam r (fun v ↦ ∑ i ∈ t, F i v) := by
  classical
  induction t using Finset.induction with
  | empty =>
    simpa using isMultivarOrder_zero lam r (p := p) (m := m)
  | insert a t ha ih =>
    have ha_ord : IsMultivarOrder lam r (F a) := hF a (Finset.mem_insert_self a t)
    have ht_ord : IsMultivarOrder lam r (fun v ↦ ∑ i ∈ t, F i v) :=
      ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi)
    simpa [Finset.sum_insert ha] using isMultivarOrder_add ha_ord ht_ord

/-- Monotonicity of `IsMultivarOrder` in the degree bound `r`. -/
theorem isMultivarOrder_mono {lam r₁ r₂ : ℕ} (hr : r₁ ≤ r₂) {k : ℕ} {p m : Fin k → ℕ}
    {f : MultivarDom k p m → ZMod lam} (hf : IsMultivarOrder lam r₁ f) :
    IsMultivarOrder lam r₂ f := by
  rcases (isMultivarOrder_iff lam r₁ f).mp hf with ⟨s, c, hs, hf_eq⟩
  exact ⟨s, c, fun j hj ↦ le_trans (hs j hj) hr, hf_eq⟩

end MultivariableFunctions

/-! ### Block-Flattened Sequences and Kronecker Splitting -/

section BlockFlattening

/-- Positivity of the total sequence length `∏ α : Fin k, p α ^ m α` when `[∀ α, NeZero (p α)]`.
-/
theorem prod_pow_pos {k : ℕ} (p m : Fin k → ℕ) [∀ α, NeZero (p α)] :
    0 < ∏ α : Fin k, p α ^ m α :=
  Finset.prod_pos fun α _ ↦ Nat.pow_pos (NeZero.pos (p α))

/-- Recursive mixed-radix equivalence between `Fin (∏ α : Fin k, p α ^ m α)` and
`MultivarDom k p m`, splitting `k + 1` into outer block `p ⟨k, ...⟩ ^ m ⟨k, ...⟩` and inner
product `∏ α : Fin k, p α.castSucc ^ m α.castSucc`. -/
@[expose] def multiBlockEquiv :
    (k : ℕ) → (p m : Fin k → ℕ) → [∀ α, NeZero (p α)] →
      Fin (∏ α : Fin k, p α ^ m α) ≃ MultivarDom k p m
  | 0, p, m, _ =>
    { toFun := fun _ α ↦ α.elim0
      invFun := fun _ ↦ ⟨0, by simp⟩
      left_inv := fun idx ↦ by
        refine Fin.ext ?_
        dsimp only
        have h : idx.val < 1 := idx.isLt.trans_eq (Fin.prod_univ_zero _)
        omega
      right_inv := fun v ↦ by
        ext α
        exact α.elim0 }
  | k + 1, p, m, _ =>
    let p' : Fin k → ℕ := fun α ↦ p α.castSucc
    let m' : Fin k → ℕ := fun α ↦ m α.castSucc
    let pLast : ℕ := p ⟨k, Nat.lt_succ_self k⟩
    let mLast : ℕ := m ⟨k, Nat.lt_succ_self k⟩
    have hcard : (∏ α : Fin (k + 1), p α ^ m α) =
        pLast ^ mLast * ∏ α : Fin k, p' α ^ m' α :=
      (Fin.prod_univ_castSucc (fun α ↦ p α ^ m α)).trans (mul_comm _ _)
    let snocEquiv :
        (Fin mLast → Fin pLast) × MultivarDom k p' m' ≃ MultivarDom (k + 1) p m :=
      { toFun := fun qr ↦ Fin.snoc (α := fun α ↦ Fin (m α) → Fin (p α)) qr.2 qr.1
        invFun := fun v ↦ (v ⟨k, Nat.lt_succ_self k⟩, fun α ↦ v α.castSucc)
        left_inv := fun qr ↦ Prod.ext
          (Fin.snoc_last (α := fun α ↦ Fin (m α) → Fin (p α)) qr.1 qr.2)
          (funext fun α ↦
            Fin.snoc_castSucc (α := fun α ↦ Fin (m α) → Fin (p α)) qr.1 qr.2 α)
        right_inv := fun v ↦ by
          funext α
          refine Fin.lastCases ?_ ?_ α
          · exact Fin.snoc_last (α := fun α ↦ Fin (m α) → Fin (p α))
              (v ⟨k, Nat.lt_succ_self k⟩) (fun α ↦ v α.castSucc)
          · intro α₀
            exact Fin.snoc_castSucc (α := fun α ↦ Fin (m α) → Fin (p α))
              (v ⟨k, Nat.lt_succ_self k⟩) (fun α ↦ v α.castSucc) α₀ }
    ((finCongr hcard).trans finProdFinEquiv.symm).trans
      ((Equiv.prodCongr (radixVecEquiv pLast mLast) (multiBlockEquiv k p' m')).trans
        snocEquiv)

/-- Evaluation of `multiBlockEquiv` at `k = 0`. -/
@[simp]
theorem multiBlockEquiv_zero (p m : Fin 0 → ℕ) [∀ α, NeZero (p α)]
    (idx : Fin (∏ α : Fin 0, p α ^ m α)) :
    multiBlockEquiv 0 p m idx = fun α ↦ α.elim0 :=
  rfl

/-- Evaluation of `multiBlockEquiv` at `k + 1` in terms of quotient/remainder division by
`∏ α : Fin k, p α.castSucc ^ m α.castSucc`. -/
theorem multiBlockEquiv_succ {k : ℕ} (p m : Fin (k + 1) → ℕ) [∀ α, NeZero (p α)]
    (idx : Fin (∏ α : Fin (k + 1), p α ^ m α)) :
    multiBlockEquiv (k + 1) p m idx =
      Fin.snoc (α := fun α ↦ Fin (m α) → Fin (p α))
        (multiBlockEquiv k (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc)
          ⟨idx.val % (∏ α : Fin k, p α.castSucc ^ m α.castSucc),
            Nat.mod_lt _ (prod_pow_pos _ _)⟩)
        (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩)
          ⟨idx.val / (∏ α : Fin k, p α.castSucc ^ m α.castSucc),
            Nat.div_lt_of_lt_mul (idx.isLt.trans_eq (Fin.prod_univ_castSucc _))⟩) := by
  rfl

/-- Evaluation of `multiBlockEquiv` at `k = 1`. -/
theorem multiBlockEquiv_one (p m : Fin 1 → ℕ) [∀ α, NeZero (p α)]
    (idx : Fin (∏ α : Fin 1, p α ^ m α)) :
    multiBlockEquiv 1 p m idx 0 =
      radixVecEquiv (p 0) (m 0) (idx.cast (Fin.prod_univ_one _)) := by
  rw [multiBlockEquiv_succ p m]
  refine (Fin.snoc_last (α := fun α : Fin 1 ↦ Fin (m α) → Fin (p α)) _ _).trans ?_
  congr 1
  ext
  simp

/-- Mixed-radix evaluation of `multiBlockEquiv (k + 1) p m` at `q * L₂ + r`. -/
@[simp]
theorem multiBlockEquiv_mul_add {k : ℕ} (p m : Fin (k + 1) → ℕ) [∀ α, NeZero (p α)]
    (q : Fin (p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩))
    (r : Fin (∏ α : Fin k, p α.castSucc ^ m α.castSucc))
    {hqr : q.val * (∏ α : Fin k, p α.castSucc ^ m α.castSucc) + r.val <
      ∏ α : Fin (k + 1), p α ^ m α} :
    multiBlockEquiv (k + 1) p m
        ⟨q.val * (∏ α : Fin k, p α.castSucc ^ m α.castSucc) + r.val, hqr⟩ =
      Fin.snoc (α := fun α ↦ Fin (m α) → Fin (p α))
        (multiBlockEquiv k (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc) r)
        (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩) q) := by
  have hL₂ : 0 < ∏ α : Fin k, p α.castSucc ^ m α.castSucc := prod_pow_pos _ _
  have hmod :
      (⟨(q.val * (∏ α : Fin k, p α.castSucc ^ m α.castSucc) + r.val) %
        (∏ α : Fin k, p α.castSucc ^ m α.castSucc),
        Nat.mod_lt _ hL₂⟩ :
        Fin (∏ α : Fin k, p α.castSucc ^ m α.castSucc)) = r := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.isLt]
  have hdiv :
      (⟨(q.val * (∏ α : Fin k, p α.castSucc ^ m α.castSucc) + r.val) /
        (∏ α : Fin k, p α.castSucc ^ m α.castSucc),
        Nat.div_lt_of_lt_mul (hqr.trans_eq (Fin.prod_univ_castSucc _))⟩ :
        Fin (p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩)) = q := by
    ext
    simp only
    rw [add_comm, Nat.add_mul_div_right _ _ hL₂, Nat.div_eq_of_lt r.isLt, zero_add]
  rw [multiBlockEquiv_succ p m, hmod, hdiv]

/-- Block-flattened `ZMod lam`-valued sequence of length `∏ α : Fin k, p α ^ m α` associated to
a multivariable function `f : MultivarDom k p m → ZMod lam`. -/
def multivarSeq (lam : ℕ) {k : ℕ} (p m : Fin k → ℕ) [∀ α, NeZero (p α)]
    (f : MultivarDom k p m → ZMod lam) : Fin (∏ α : Fin k, p α ^ m α) → ZMod lam :=
  fun idx ↦ f (multiBlockEquiv k p m idx)

/-- Definitional unfolding equation for `multivarSeq`. -/
theorem multivarSeq_def (lam : ℕ) {k : ℕ} (p m : Fin k → ℕ) [∀ α, NeZero (p α)]
    (f : MultivarDom k p m → ZMod lam) :
    multivarSeq lam p m f = fun idx ↦ f (multiBlockEquiv k p m idx) := by
  rfl

/-- Pointwise evaluation formula for `multivarSeq`. -/
@[simp, grind =]
theorem multivarSeq_apply (lam : ℕ) {k : ℕ} (p m : Fin k → ℕ) [∀ α, NeZero (p α)]
    (f : MultivarDom k p m → ZMod lam) (idx : Fin (∏ α : Fin k, p α ^ m α)) :
    multivarSeq lam p m f idx = f (multiBlockEquiv k p m idx) := by
  rfl

/-- For `k = 1`, `multivarSeq lam p m f` reduces to base-`p 0` evaluation via `radixVecEquiv`. -/
theorem multivarSeq_one (lam : ℕ) (p m : Fin 1 → ℕ) [∀ α, NeZero (p α)]
    (f : MultivarDom 1 p m → ZMod lam) :
    multivarSeq lam p m f =
      (fun i : Fin (p 0 ^ m 0) ↦
        f (Fin.cases (motive := fun α : Fin 1 ↦ Fin (m α) → Fin (p α))
          (radixVecEquiv (p 0) (m 0) i) (fun j ↦ j.elim0))) ∘
        Fin.cast (Fin.prod_univ_one _) := by
  ext idx
  rw [multivarSeq_apply, Function.comp_apply]
  congr 1
  funext α
  refine Fin.cases ?_ (fun j ↦ j.elim0) α
  exact multiBlockEquiv_one p m idx

/-- General block-splitting theorem: if `f : MultivarDom (k + 1) p m → ZMod lam` splits as
`f_init (fun α ↦ v α.castSucc) + f_last (v ⟨k, ...⟩)`, then `multivarSeq lam p m f` equals
`PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd` of the `f_last` sequence and
`multivarSeq lam ... f_init` composed with `Fin.cast hL`. -/
theorem multivarSeq_snoc_add_eq_zmodKroneckerAdd (lam : ℕ) {k : ℕ}
    {p m : Fin (k + 1) → ℕ} [∀ α, NeZero (p α)]
    (f : MultivarDom (k + 1) p m → ZMod lam)
    {f_init : MultivarDom k (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc) → ZMod lam}
    {f_last : (Fin (m ⟨k, Nat.lt_succ_self k⟩) → Fin (p ⟨k, Nat.lt_succ_self k⟩)) → ZMod lam}
    (hf : ∀ v : MultivarDom (k + 1) p m,
      f v = f_init (fun α ↦ v α.castSucc) + f_last (v ⟨k, Nat.lt_succ_self k⟩))
    (hL : (∏ α : Fin (k + 1), p α ^ m α) =
      p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩ *
        ∏ α : Fin k, p α.castSucc ^ m α.castSucc) :
    multivarSeq lam p m f =
      (ComplementarySeq.zmodKroneckerAdd lam
        (fun q ↦ f_last (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩) q))
        (multivarSeq lam (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc) f_init)) ∘
        Fin.cast hL := by
  ext idx
  have hL₂ : 0 < ∏ α : Fin k, p α.castSucc ^ m α.castSucc := prod_pow_pos _ _
  rw [multivarSeq_apply, multiBlockEquiv_succ p m idx, hf, Function.comp_apply,
    ComplementarySeq.zmodKroneckerAdd_apply lam hL₂, multivarSeq_apply]
  simp only [Fin.snoc_castSucc, Fin.val_cast]
  rw [add_comm]
  congr 1
  exact congrArg f_last (Fin.snoc_last (α := fun α ↦ Fin (m α) → Fin (p α)) _ _)

/-- Additive block-splitting theorem: when `f : MultivarDom (k + 1) p m → ZMod lam` splits as
`(∑ α : Fin k, f₀ α (v α.castSucc)) + f_last (v ⟨k, ...⟩)`, `multivarSeq lam p m f` equals
`PaperLib.InformationTheory.ComplementarySeq.zmodKroneckerAdd` of the `f_last` sequence and the
inner `multivarSeq` composed with `Fin.cast hL`. -/
theorem multivarSeq_snoc_eq_zmodKroneckerAdd (lam : ℕ) {k : ℕ}
    {p m : Fin (k + 1) → ℕ} [∀ α, NeZero (p α)]
    (f : MultivarDom (k + 1) p m → ZMod lam)
    {f₀ : ∀ α : Fin k, (Fin (m α.castSucc) → Fin (p α.castSucc)) → ZMod lam}
    {f_last : (Fin (m ⟨k, Nat.lt_succ_self k⟩) → Fin (p ⟨k, Nat.lt_succ_self k⟩)) → ZMod lam}
    (hf : ∀ v : MultivarDom (k + 1) p m,
      f v = (∑ α : Fin k, f₀ α (v α.castSucc)) + f_last (v ⟨k, Nat.lt_succ_self k⟩))
    (hL : (∏ α : Fin (k + 1), p α ^ m α) =
      p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩ *
        ∏ α : Fin k, p α.castSucc ^ m α.castSucc) :
    multivarSeq lam p m f =
      (ComplementarySeq.zmodKroneckerAdd lam
        (fun q ↦ f_last (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩) q))
        (multivarSeq lam (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc)
          (fun v' ↦ ∑ α : Fin k, f₀ α (v' α)))) ∘
        Fin.cast hL :=
  multivarSeq_snoc_add_eq_zmodKroneckerAdd lam f
    (f_init := fun v' ↦ ∑ α : Fin k, f₀ α (v' α)) (f_last := f_last) hf hL

/-- Phase-code Kronecker product factorization for general block-split multivariable functions. -/
theorem phaseCode_multivarSeq_snoc_add_eq_kroneckerProd (lam : ℕ) [NeZero lam] {k : ℕ}
    {p m : Fin (k + 1) → ℕ} [∀ α, NeZero (p α)]
    (f : MultivarDom (k + 1) p m → ZMod lam)
    {f_init : MultivarDom k (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc) → ZMod lam}
    {f_last : (Fin (m ⟨k, Nat.lt_succ_self k⟩) → Fin (p ⟨k, Nat.lt_succ_self k⟩)) → ZMod lam}
    (hf : ∀ v : MultivarDom (k + 1) p m,
      f v = f_init (fun α ↦ v α.castSucc) + f_last (v ⟨k, Nat.lt_succ_self k⟩))
    (hL : (∏ α : Fin (k + 1), p α ^ m α) =
      p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩ *
        ∏ α : Fin k, p α.castSucc ^ m α.castSucc) :
    ComplementarySeq.phaseCode lam (multivarSeq lam p m f) =
      (ComplementarySeq.kroneckerProd
        (ComplementarySeq.phaseCode lam
          (fun q ↦
            f_last (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩) q)))
        (ComplementarySeq.phaseCode lam
          (multivarSeq lam (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc) f_init))) ∘
        Fin.cast hL := by
  rw [multivarSeq_snoc_add_eq_zmodKroneckerAdd lam f hf hL]
  ext idx
  simp only [Function.comp_apply, ComplementarySeq.phaseCode_apply]
  rw [← ComplementarySeq.phaseCode_apply, ← ComplementarySeq.phaseCode_zmodKroneckerAdd]

/-- Phase-code Kronecker product factorization for additively split multivariable functions:
$\psi_\lambda(\mathbf{f}) = \psi_\lambda(\mathbf{f}_{\mathrm{last}}) \otimes
\psi_\lambda(\mathbf{f}_{\mathrm{init}})$. -/
theorem phaseCode_multivarSeq_snoc_eq_kroneckerProd (lam : ℕ) [NeZero lam] {k : ℕ}
    {p m : Fin (k + 1) → ℕ} [∀ α, NeZero (p α)]
    (f : MultivarDom (k + 1) p m → ZMod lam)
    {f₀ : ∀ α : Fin k, (Fin (m α.castSucc) → Fin (p α.castSucc)) → ZMod lam}
    {f_last : (Fin (m ⟨k, Nat.lt_succ_self k⟩) → Fin (p ⟨k, Nat.lt_succ_self k⟩)) → ZMod lam}
    (hf : ∀ v : MultivarDom (k + 1) p m,
      f v = (∑ α : Fin k, f₀ α (v α.castSucc)) + f_last (v ⟨k, Nat.lt_succ_self k⟩))
    (hL : (∏ α : Fin (k + 1), p α ^ m α) =
      p ⟨k, Nat.lt_succ_self k⟩ ^ m ⟨k, Nat.lt_succ_self k⟩ *
        ∏ α : Fin k, p α.castSucc ^ m α.castSucc) :
    ComplementarySeq.phaseCode lam (multivarSeq lam p m f) =
      (ComplementarySeq.kroneckerProd
        (ComplementarySeq.phaseCode lam
          (fun q ↦
            f_last (radixVecEquiv (p ⟨k, Nat.lt_succ_self k⟩) (m ⟨k, Nat.lt_succ_self k⟩) q)))
        (ComplementarySeq.phaseCode lam
          (multivarSeq lam (fun α ↦ p α.castSucc) (fun α ↦ m α.castSucc)
            (fun v' ↦ ∑ α : Fin k, f₀ α (v' α))))) ∘
        Fin.cast hL :=
  phaseCode_multivarSeq_snoc_add_eq_kroneckerProd lam f
    (f_init := fun v' ↦ ∑ α : Fin k, f₀ α (v' α)) (f_last := f_last) hf hL

end BlockFlattening

end Papers.arxiv_2305_04698
