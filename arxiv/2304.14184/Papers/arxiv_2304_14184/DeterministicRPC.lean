module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Bilò, Keerti Choudhary, Sarel Cohen,
   Tobias Friedrich, Simon Krogmann, Martin Schirneck, "Compact Distance Oracles with Large
   Sensitivity and Low Stretch", arXiv:2304.14184, https://arxiv.org/abs/2304.14184. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Nat.Log
public import Mathlib.FieldTheory.Finite.GaloisField
public import Papers.arxiv_2304_14184.RandomizedRPC

import CslibFrontier.Foundations.Data.Code.ReedSolomon
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Nat.Bitwise
import Mathlib.LinearAlgebra.Dimension.Free
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Deterministic Replacement Path Coverings via Additive-FFT Reed–Solomon Codes

Self-contained formalization of the deterministic $(L, f)$-replacement path covering of Karthik and
Parter (2021) combined with the novel-polynomial-basis additive FFT Reed–Solomon encoder of Lin,
Al-Naffouri, Han, and Chung (2016) over binary extension fields $\mathbb{F}_{2^r}$
(`main.tex:640-735`):

1. **Novel polynomial basis & subspace vanishing polynomials** (`sPoly`, `sHatPoly`, `novelBasis`):
   over $\mathbb{F}_{2^r} = \mathrm{GaloisField}\ 2\ r$, recursively constructs the monic
   $\mathbb{F}_2$-linear subspace vanishing polynomials $s_i$ ($\deg s_i = 2^i$), their
   normalizations $\hat{s}_i$ ($\hat{s}_i(b_i) = 1$), and the degree-exact basis $X_j(X)$.
2. **Executable step-counted additive FFT** (`lchButterflyTimed`, `lchEncodeTimed`): evaluates
   $\sum_{j < p} c_j X_j(X)$ on all $q = 2^r$ field elements in at most
   $(2 \lceil \log_2 p \rceil + 3) q = O(\ell \log p)$ field operations, proved exact via
   `lchEncodeTimed_correct` and coupled to `CslibFrontier`'s Reed–Solomon distance bound
   (`Cslib.Code.card_filter_eval_eq_eval_le`).
3. **Karthik–Parter deterministic $(L, f)$-RPC** (`detRPCSubgraph`, `detRPCQueryIndices`):
   constructs a family of at most $q (q + 1)^f = O((f L \log_L n)^{f+1})$ subgraphs indexed by
   $(j, S)$ with $|S| \le f$, such that for any failure set $F$ ($|F| \le f$) the $\ell = q$
   relevant indices $\mathcal{G}_F$ are computed on the fly by encoding only the edges of $F$ in
   $O(f \ell \log p) = O(f^2 L (\log_L n) \log\log n)$ operations.

## Main definitions

* `Papers.arxiv_2304_14184.BinField`: binary extension field `GaloisField 2 r`.
* `Papers.arxiv_2304_14184.lchEncodeTimed`: step-counted additive-FFT Reed–Solomon encoder.
* `Papers.arxiv_2304_14184.detRPCFieldExp`, `detRPCAlphabet`, `detRPCMsgLen`: field exponent
  $r$, alphabet/block size $q = \ell = 2^r$, and message length $p$.
* `Papers.arxiv_2304_14184.DetRPCIdx`, `detRPCSubgraph`, `detRPCQueryIndices`,
  `detRPCQueryGenCost`: deterministic RPC index space, subgraph family, on-the-fly query-subfamily
  selector, and exact encoding operation count.

## Main results

* `Papers.arxiv_2304_14184.lchEncodeTimed_correct`, `lchEncodeTimed_steps_le`,
  `lchEncodeTimed_agree_le`: exact evaluation, $O(\ell \log p)$ operation count, and Reed–Solomon
  collision bound $\le p - 1$.
* `Papers.arxiv_2304_14184.detRPC_queryIndices_sound`, `detRPC_isRPC`: exact locality and
  `(L, f)`-RPC soundness.
* `Papers.arxiv_2304_14184.detRPCAlphabet_le`, `card_detRPCIdx_le`, `detRPCQueryGenCost_le`:
  explicit finite-$n$ bounds on $\ell = q$, $|\mathcal{G}|$, and query index generation time.
-/

public section

open scoped NNReal ENNReal Polynomial

namespace Papers.arxiv_2304_14184

universe u

/-! ### Binary extension field `𝔽_{2^r}` and `𝔽_2`-basis -/

/-- Binary extension field $\mathbb{F}_{2^r}$ (`GaloisField 2 r`). -/
abbrev BinField (r : ℕ) : Type := GaloisField 2 r

section AdditiveFFT

private noncomputable local instance instFintypeBinField (r : ℕ) : Fintype (BinField r) :=
  Fintype.ofFinite _

private noncomputable local instance instDecidableEqBinField (r : ℕ) :
    DecidableEq (BinField r) :=
  Classical.decEq _

private theorem two_eq_zero_binField (r : ℕ) : (2 : BinField r) = 0 := by
  have h : algebraMap (ZMod 2) (BinField r) (2 : ZMod 2) =
      algebraMap (ZMod 2) (BinField r) 0 := congrArg _ (by decide)
  rw [map_ofNat, map_zero] at h
  exact h

private theorem add_self_binField {r : ℕ} (x : BinField r) : x + x = 0 := by
  rw [← two_mul, two_eq_zero_binField, zero_mul]

private theorem add_sq_binField {r : ℕ} (x y : BinField r) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  calc (x + y) ^ 2 = x ^ 2 + 2 * (x * y) + y ^ 2 := by ring
    _ = x ^ 2 + y ^ 2 := by rw [two_eq_zero_binField, zero_mul, add_zero]

/-- Cardinality of `BinField r` is `2 ^ r` for `1 ≤ r`. -/
theorem card_binField {r : ℕ} (hr : 1 ≤ r) : Nat.card (BinField r) = 2 ^ r :=
  GaloisField.card 2 r (by omega)

private theorem finrank_binField {r : ℕ} (hr : 1 ≤ r) :
    Module.finrank (ZMod 2) (BinField r) = r := by
  have hpow : 2 ^ Module.finrank (ZMod 2) (BinField r) = Nat.card (BinField r) :=
    FiniteField.pow_finrank_eq_natCard 2 (BinField r)
  rw [card_binField hr] at hpow
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hpow

/-- Canonical $\mathbb{F}_2$-basis of `BinField r` for `1 ≤ r`. -/
noncomputable def binBasis {r : ℕ} (hr : 1 ≤ r) : Module.Basis (Fin r) (ZMod 2) (BinField r) :=
  Module.finBasisOfFinrankEq (ZMod 2) (BinField r) (finrank_binField hr)

private noncomputable def bExt {r : ℕ} (hr : 1 ≤ r) (i : ℕ) : BinField r :=
  if h : i < r then binBasis hr ⟨i, h⟩ else 0

/-- Linear combination of the first `m` basis vectors according to the bits of `u`. -/
noncomputable def evalBits {r : ℕ} (hr : 1 ≤ r) (m : ℕ) (u : ℕ) : BinField r :=
  ∑ i : Fin m, if u.testBit i.1 then bExt hr i.1 else 0

private theorem evalBits_zero {r : ℕ} (hr : 1 ≤ r) (u : ℕ) : evalBits hr 0 u = 0 := by
  simp [evalBits]

private theorem evalBits_succ {r : ℕ} (hr : 1 ≤ r) (m u : ℕ) :
    evalBits hr (m + 1) u = evalBits hr m u + (if u.testBit m then bExt hr m else 0) := by
  unfold evalBits
  rw [Fin.sum_univ_castSucc]
  rfl

private theorem testBit_add_two_pow_lt {u m i : ℕ} (hi : i < m) :
    (u + 2 ^ m).testBit i = u.testBit i := by
  have hpow : 2 ^ m = 2 ^ i * 2 ^ (m - i) := by rw [← pow_add]; congr 1; omega
  have heven : 2 ∣ 2 ^ (m - i) := dvd_pow_self 2 (by omega)
  rw [Nat.testBit, Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, hpow,
    Nat.add_mul_div_left _ _ (by positivity)]
  obtain ⟨q, hq⟩ := heven
  rw [hq]
  simp

private theorem testBit_add_two_pow_self {u m : ℕ} (hu : u < 2 ^ m) :
    (u + 2 ^ m).testBit m = true := by
  rw [Nat.testBit, Nat.shiftRight_eq_div_pow, Nat.add_div_right _ (by positivity),
    Nat.div_eq_of_lt hu]
  simp

private theorem testBit_add_two_pow_gt {u m i : ℕ} (hu : u < 2 ^ m) (hi : m < i) :
    (u + 2 ^ m).testBit i = false := by
  have hlt : u + 2 ^ m < 2 ^ i := by
    have hpow : 2 ^ (m + 1) ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hi
    have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
    omega
  exact Nat.testBit_eq_false_of_lt hlt

private theorem evalBits_low {r : ℕ} (hr : 1 ≤ r) {m u : ℕ} (hu : u < 2 ^ m) :
    evalBits hr (m + 1) u = evalBits hr m u := by
  rw [evalBits_succ, Nat.testBit_eq_false_of_lt hu]
  simp

private theorem evalBits_high {r : ℕ} (hr : 1 ≤ r) {m u : ℕ} (hu : u < 2 ^ m) :
    evalBits hr (m + 1) (u + 2 ^ m) = evalBits hr m u + bExt hr m := by
  rw [evalBits_succ, testBit_add_two_pow_self hu]
  have hlow : evalBits hr m (u + 2 ^ m) = evalBits hr m u := by
    unfold evalBits
    refine Finset.sum_congr rfl fun i _ ↦ by rw [testBit_add_two_pow_lt i.2]
  rw [hlow]; simp

private theorem evalBits_as_basis_sum {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ r) (u : ℕ) :
    evalBits hr m u =
      ∑ i : Fin r, (if i.1 < m ∧ u.testBit i.1 then (1 : ZMod 2) else 0) • binBasis hr i := by
  unfold evalBits
  have h1 : ∑ i : Fin m, (if u.testBit i.1 then bExt hr i.1 else 0) =
      ∑ i ∈ (Finset.univ : Finset (Fin r)).filter (fun i ↦ i.1 < m),
        if u.testBit i.1 then binBasis hr i else 0 := by
    refine Finset.sum_bij (fun (i : Fin m) _ ↦ (⟨i.1, lt_of_lt_of_le i.2 hm⟩ : Fin r))
      (fun i _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
      (fun j hj ↦ ⟨⟨j.1, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, Fin.ext rfl⟩)
      (fun i _ ↦ by
        have hir : i.1 < r := lt_of_lt_of_le i.2 hm
        by_cases hb : u.testBit i.1 <;> simp [bExt, hir, hb])
  rw [h1, Finset.sum_filter]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases him : i.1 < m <;> by_cases hb : u.testBit i.1 <;> simp [him, hb]

private theorem finsupp_finset_sum_apply {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (g : α → α →₀ β) (i : α) :
    (∑ x ∈ s, g x) i = ∑ x ∈ s, g x i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha _ => simp [Finset.sum_insert ha]

private theorem repr_sum_binBasis {r : ℕ} (hr : 1 ≤ r) (f : Fin r → ZMod 2) (i : Fin r) :
    (binBasis hr).repr (∑ c : Fin r, f c • binBasis hr c) i = f i := by
  rw [map_sum, finsupp_finset_sum_apply]
  simp [map_smul, Module.Basis.repr_self, Finsupp.single_apply]

private theorem evalBits_injective {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : m ≤ r) :
    Function.Injective (fun u : Fin (2 ^ m) ↦ evalBits hr m u.1) := by
  intro u v huv
  dsimp only at huv
  rw [evalBits_as_basis_sum hr hm u.1, evalBits_as_basis_sum hr hm v.1] at huv
  have hcoord : ∀ i : Fin r,
      (if i.1 < m ∧ u.1.testBit i.1 then (1 : ZMod 2) else 0) =
      (if i.1 < m ∧ v.1.testBit i.1 then (1 : ZMod 2) else 0) := by
    intro i
    have h := congrArg (fun x ↦ (binBasis hr).repr x i) huv
    simpa only [repr_sum_binBasis] using h
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hkm : k < m
  · have hkr : k < r := lt_of_lt_of_le hkm hm
    have hc := hcoord ⟨k, hkr⟩
    simp only [hkm, true_and] at hc
    cases hu : u.1.testBit k <;> cases hv : v.1.testBit k <;> simp_all
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le u.2 (Nat.pow_le_pow_right (by norm_num)
          (le_of_not_gt hkm))),
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le v.2 (Nat.pow_le_pow_right (by norm_num)
          (le_of_not_gt hkm)))]

private theorem basis_not_mem_evalBits {r : ℕ} (hr : 1 ≤ r) {m : ℕ} (hm : m < r) (u : ℕ) :
    evalBits hr m u ≠ bExt hr m := by
  intro heq
  rw [evalBits_as_basis_sum hr (le_of_lt hm) u] at heq
  have hre := congrArg (fun x ↦ (binBasis hr).repr x ⟨m, hm⟩) heq
  rw [repr_sum_binBasis] at hre
  simp only [bExt, hm, ↓reduceDIte, Module.Basis.repr_self, Finsupp.single_eq_same,
    lt_self_iff_false, false_and, ↓reduceIte] at hre
  exact zero_ne_one hre

/-! ### Subspace vanishing polynomials `s_i`, normalizations `ŝ_i`, and novel basis `X_j` -/

private noncomputable def sPoly {r : ℕ} (hr : 1 ≤ r) : ℕ → (BinField r)[X]
  | 0 => Polynomial.X
  | i + 1 => sPoly hr i * (sPoly hr i + Polynomial.C ((sPoly hr i).eval (bExt hr i)))

private theorem sPoly_monic_and_natDegree {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    (sPoly hr i).Monic ∧ (sPoly hr i).natDegree = 2 ^ i := by
  induction i with
  | zero => exact ⟨Polynomial.monic_X, Polynomial.natDegree_X⟩
  | succ i ih =>
    obtain ⟨hm, hd⟩ := ih
    set c := (sPoly hr i).eval (bExt hr i)
    have hdeg_lt : (Polynomial.C c).degree < (sPoly hr i).degree := by
      have hpos : 0 < (sPoly hr i).natDegree := by rw [hd]; positivity
      calc (Polynomial.C c).degree ≤ (0 : WithBot ℕ) := Polynomial.degree_C_le
        _ < (sPoly hr i).degree := by
            rw [Polynomial.degree_eq_natDegree hm.ne_zero]
            exact_mod_cast hpos
    have hm_add : (sPoly hr i + Polynomial.C c).Monic := hm.add_of_left hdeg_lt
    have hd_add : (sPoly hr i + Polynomial.C c).natDegree = 2 ^ i := by
      rw [Polynomial.natDegree_add_eq_left_of_degree_lt hdeg_lt, hd]
    refine ⟨hm.mul hm_add, ?_⟩
    unfold sPoly
    rw [hm.natDegree_mul hm_add, hd, hd_add]
    ring

private theorem sPoly_eval_add {r : ℕ} (hr : 1 ≤ r) (i : ℕ) (x y : BinField r) :
    (sPoly hr i).eval (x + y) = (sPoly hr i).eval x + (sPoly hr i).eval y := by
  induction i with
  | zero => simp [sPoly]
  | succ i ih =>
    simp only [sPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C, ih]
    set a := (sPoly hr i).eval x
    set b := (sPoly hr i).eval y
    set c := (sPoly hr i).eval (bExt hr i)
    calc (a + b) * (a + b + c) = (a + b) ^ 2 + c * (a + b) := by ring
      _ = (a ^ 2 + b ^ 2) + c * (a + b) := by rw [add_sq_binField]
      _ = a * (a + c) + b * (b + c) := by ring

private theorem sPoly_eval_zero {r : ℕ} (hr : 1 ≤ r) (i : ℕ) :
    (sPoly hr i).eval 0 = 0 := by
  induction i with
  | zero => simp [sPoly]
  | succ i ih => simp [sPoly, ih]

private theorem sPoly_eval_bExt_lt {r : ℕ} (hr : 1 ≤ r) {j i : ℕ} (hji : j < i) :
    (sPoly hr i).eval (bExt hr j) = 0 := by
  induction i with
  | zero => omega
  | succ i ih =>
    simp only [sPoly, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_C]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hji with hlt | rfl
    · rw [ih hlt, zero_mul]
    · rw [add_self_binField, mul_zero]

private theorem sPoly_eval_evalBits {r : ℕ} (hr : 1 ≤ r) {m i : ℕ} (hmi : m ≤ i) (u : ℕ) :
    (sPoly hr i).eval (evalBits hr m u) = 0 := by
  induction m with
  | zero => rw [evalBits_zero, sPoly_eval_zero]
  | succ m ih =>
    rw [evalBits_succ, sPoly_eval_add, ih (by omega), zero_add]
    split_ifs
    · exact sPoly_eval_bExt_lt hr (by omega)
    · exact sPoly_eval_zero hr i

private theorem sPoly_eval_bExt_ne_zero {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : i < r) :
    (sPoly hr i).eval (bExt hr i) ≠ 0 := by
  classical
  intro hzero
  set P := sPoly hr i
  have hPne : P ≠ 0 := (sPoly_monic_and_natDegree hr i).1.ne_zero
  have hPdeg : P.natDegree = 2 ^ i := (sPoly_monic_and_natDegree hr i).2
  let S : Finset (BinField r) :=
    (Finset.univ : Finset (Fin (2 ^ i))).image (fun u ↦ evalBits hr i u.1)
  have hScard : S.card = 2 ^ i := by
    rw [Finset.card_image_of_injective _ (evalBits_injective hr (le_of_lt hi)), Finset.card_fin]
  have hnotmem : bExt hr i ∉ S := by
    intro hmem
    obtain ⟨u, _, hu⟩ := Finset.mem_image.mp hmem
    exact basis_not_mem_evalBits hr hi u.1 hu
  let S' := insert (bExt hr i) S
  have hS'card : S'.card = 2 ^ i + 1 := by
    rw [Finset.card_insert_of_notMem hnotmem, hScard]
  have hsub : S'.val ⊆ P.roots := by
    intro x hx
    rw [Polynomial.mem_roots hPne, Polynomial.IsRoot]
    rcases Finset.mem_insert.mp (Finset.mem_val.mp hx) with rfl | hxS
    · exact hzero
    · obtain ⟨u, _, rfl⟩ := Finset.mem_image.mp hxS
      exact sPoly_eval_evalBits hr le_rfl u.1
  have hle : S'.card ≤ P.natDegree := by
    calc S'.card = Multiset.card S'.val := rfl
      _ ≤ Multiset.card P.roots :=
          Multiset.card_le_card ((Multiset.le_iff_subset S'.nodup).mpr hsub)
      _ ≤ P.natDegree := Polynomial.card_roots' P
  omega

/-- Normalized subspace polynomial $\hat{s}_i(X) = s_i(b_i)^{-1} s_i(X)$ satisfying
$\hat{s}_i(b_i) = 1$ and $\hat{s}_i(W_i) = \{0\}$. -/
private noncomputable def sHatPoly {r : ℕ} (hr : 1 ≤ r) (i : ℕ) : (BinField r)[X] :=
  Polynomial.C (((sPoly hr i).eval (bExt hr i))⁻¹) * sPoly hr i

private theorem sHatPoly_ne_zero {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : i < r) :
    sHatPoly hr i ≠ 0 := by
  unfold sHatPoly
  exact mul_ne_zero (Polynomial.C_ne_zero.mpr (inv_ne_zero (sPoly_eval_bExt_ne_zero hr hi)))
    (sPoly_monic_and_natDegree hr i).1.ne_zero

private theorem sHatPoly_natDegree {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : i < r) :
    (sHatPoly hr i).natDegree = 2 ^ i := by
  unfold sHatPoly
  rw [Polynomial.natDegree_C_mul (inv_ne_zero (sPoly_eval_bExt_ne_zero hr hi)),
    (sPoly_monic_and_natDegree hr i).2]

private theorem sHatPoly_eval_add {r : ℕ} (hr : 1 ≤ r) (i : ℕ) (x y : BinField r) :
    (sHatPoly hr i).eval (x + y) = (sHatPoly hr i).eval x + (sHatPoly hr i).eval y := by
  simp only [sHatPoly, Polynomial.eval_mul, Polynomial.eval_C, sPoly_eval_add]
  ring

private theorem sHatPoly_eval_evalBits {r : ℕ} (hr : 1 ≤ r) {m i : ℕ} (hmi : m ≤ i) (u : ℕ) :
    (sHatPoly hr i).eval (evalBits hr m u) = 0 := by
  simp [sHatPoly, sPoly_eval_evalBits hr hmi u]

private theorem sHatPoly_eval_bExt_self {r : ℕ} (hr : 1 ≤ r) {i : ℕ} (hi : i < r) :
    (sHatPoly hr i).eval (bExt hr i) = 1 := by
  simp only [sHatPoly, Polynomial.eval_mul, Polynomial.eval_C]
  exact inv_mul_cancel₀ (sPoly_eval_bExt_ne_zero hr hi)

/-- Novel polynomial basis element $X_j(X) = \prod_{\text{bit } i(j)=1} \hat{s}_i(X)$ of exact
degree $j$ (for $j < 2^r$). -/
private noncomputable def novelBasis {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : (BinField r)[X] :=
  ∏ i : Fin r, if j.testBit i.1 then sHatPoly hr i.1 else 1

private theorem novelBasis_ne_zero {r : ℕ} (hr : 1 ≤ r) (j : ℕ) : novelBasis hr j ≠ 0 := by
  unfold novelBasis
  refine Finset.prod_ne_zero_iff.mpr fun i _ ↦ ?_
  split_ifs
  · exact sHatPoly_ne_zero hr i.2
  · exact one_ne_zero

private theorem sum_testBit_two_pow : ∀ (m j : ℕ), j < 2 ^ m →
    ∑ i : Fin m, (if j.testBit i.1 then 2 ^ i.1 else 0) = j := by
  intro m
  induction m with
  | zero => intro j hj; simp at hj; simp [hj]
  | succ m ih =>
    intro j hj
    rw [Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    by_cases hlt : j < 2 ^ m
    · rw [ih j hlt, Nat.testBit_eq_false_of_lt hlt]; simp
    · push Not at hlt
      have hsub : j - 2 ^ m < 2 ^ m := by
        have h2 : 2 ^ (m + 1) = 2 ^ m + 2 ^ m := by ring
        omega
      have hj_eq : j = (j - 2 ^ m) + 2 ^ m := by omega
      have hlow : ∑ i : Fin m, (if j.testBit i.1 then 2 ^ i.1 else 0) =
          ∑ i : Fin m, (if (j - 2 ^ m).testBit i.1 then 2 ^ i.1 else 0) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        conv_lhs => rw [hj_eq]
        rw [testBit_add_two_pow_lt i.2]
      have hbitm : j.testBit m = true := by
        rw [hj_eq]; exact testBit_add_two_pow_self hsub
      rw [hlow, ih (j - 2 ^ m) hsub, hbitm]
      simp [← hj_eq]

private theorem novelBasis_natDegree {r : ℕ} (hr : 1 ≤ r) {j : ℕ} (hj : j < 2 ^ r) :
    (novelBasis hr j).natDegree = j := by
  unfold novelBasis
  rw [Polynomial.natDegree_prod _ _ (fun i _ ↦ by
    split_ifs
    · exact sHatPoly_ne_zero hr i.2
    · exact one_ne_zero)]
  have hterm : ∑ i : Fin r, (if j.testBit i.1 then sHatPoly hr i.1 else 1).natDegree =
      ∑ i : Fin r, if j.testBit i.1 then 2 ^ i.1 else 0 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    split_ifs
    · exact sHatPoly_natDegree hr i.2
    · simp
  rw [hterm]
  exact sum_testBit_two_pow r j hj

private theorem novelBasis_zero {r : ℕ} (hr : 1 ≤ r) : novelBasis hr 0 = 1 := by
  unfold novelBasis
  exact Finset.prod_eq_one fun i _ ↦ by simp

private theorem novelBasis_add_two_pow {r : ℕ} (hr : 1 ≤ r) {t j : ℕ}
    (ht : t < r) (hj : j < 2 ^ t) :
    novelBasis hr (j + 2 ^ t) = sHatPoly hr t * novelBasis hr j := by
  unfold novelBasis
  have hbit_j : j.testBit t = false := Nat.testBit_eq_false_of_lt hj
  have hbit_add : (j + 2 ^ t).testBit t = true := testBit_add_two_pow_self hj
  rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ (⟨t, ht⟩ : Fin r))]
  rw [← Finset.mul_prod_erase Finset.univ
    (fun i : Fin r ↦ if j.testBit i.1 then sHatPoly hr i.1 else 1)
    (Finset.mem_univ (⟨t, ht⟩ : Fin r))]
  simp only [hbit_add, ↓reduceIte, hbit_j, Bool.false_eq_true, one_mul]
  congr 1
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  have hne : i.1 ≠ t := fun h ↦ (Finset.mem_erase.mp hi).1 (Fin.ext h)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · rw [testBit_add_two_pow_lt hlt]
  · have hlt_i : j < 2 ^ i.1 :=
      lt_of_lt_of_le hj (Nat.pow_le_pow_right (by norm_num) (le_of_lt hgt))
    rw [testBit_add_two_pow_gt hj hgt, Nat.testBit_eq_false_of_lt hlt_i]

/-- Novel-basis encoding polynomial $P_c(X) = \sum_{j < p} c_j X_j(X)$ of degree $< p$. -/
noncomputable def encodePoly {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (c : Fin p → BinField r) :
    (BinField r)[X] :=
  ∑ j : Fin p, Polynomial.C (c j) * novelBasis hr j.1

private theorem encodePoly_natDegree_le {r : ℕ} (hr : 1 ≤ r) {p : ℕ} (hp : p ≤ 2 ^ r)
    (c : Fin p → BinField r) : (encodePoly hr p c).natDegree ≤ p - 1 := by
  unfold encodePoly
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j _ ↦ ?_
  by_cases h0 : c j = 0
  · simp [h0]
  · rw [Polynomial.natDegree_C_mul h0, novelBasis_natDegree hr (lt_of_lt_of_le j.2 hp)]
    omega

private theorem encodePoly_injective {r : ℕ} (hr : 1 ≤ r) {p : ℕ} (hp : p ≤ 2 ^ r) :
    Function.Injective (encodePoly hr p) := by
  classical
  intro c₁ c₂ heq
  by_contra hne
  have hex : ∃ j : Fin p, c₁ j ≠ c₂ j := by
    by_contra hall; push Not at hall; exact hne (funext hall)
  let S : Finset (Fin p) := Finset.univ.filter fun j ↦ c₁ j ≠ c₂ j
  have hSne : S.Nonempty := by
    obtain ⟨j, hj⟩ := hex; exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩⟩
  let jm := S.max' hSne
  have hjm_mem : jm ∈ S := Finset.max'_mem S hSne
  have hjm_ne : c₁ jm - c₂ jm ≠ 0 := sub_ne_zero.mpr (Finset.mem_filter.mp hjm_mem).2
  have hdiff : encodePoly hr p c₁ - encodePoly hr p c₂ =
      Polynomial.C (c₁ jm - c₂ jm) * novelBasis hr jm.1 +
        ∑ j ∈ S.erase jm, Polynomial.C (c₁ j - c₂ j) * novelBasis hr j.1 := by
    unfold encodePoly
    rw [← Finset.sum_sub_distrib]
    have h1 : ∑ j : Fin p, (Polynomial.C (c₁ j) * novelBasis hr j.1 -
          Polynomial.C (c₂ j) * novelBasis hr j.1) =
        ∑ j ∈ S, Polynomial.C (c₁ j - c₂ j) * novelBasis hr j.1 := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      split_ifs with hj
      · rw [map_sub]; ring
      · push Not at hj; simp [hj]
    rw [h1, ← Finset.add_sum_erase S _ hjm_mem]
  have hlead_deg : (Polynomial.C (c₁ jm - c₂ jm) * novelBasis hr jm.1).natDegree = jm.1 := by
    rw [Polynomial.natDegree_C_mul hjm_ne, novelBasis_natDegree hr (lt_of_lt_of_le jm.2 hp)]
  have hlead_ne : Polynomial.C (c₁ jm - c₂ jm) * novelBasis hr jm.1 ≠ 0 :=
    mul_ne_zero (Polynomial.C_ne_zero.mpr hjm_ne) (novelBasis_ne_zero hr jm.1)
  have hrest_lt : (∑ j ∈ S.erase jm, Polynomial.C (c₁ j - c₂ j) * novelBasis hr j.1).degree <
      (Polynomial.C (c₁ jm - c₂ jm) * novelBasis hr jm.1).degree := by
    rw [Polynomial.degree_eq_natDegree hlead_ne, hlead_deg]
    refine (Polynomial.degree_sum_le _ _).trans_lt ?_
    refine (Finset.sup_lt_iff (WithBot.bot_lt_coe jm.1)).mpr fun j hj ↦ ?_
    have hj_ne_jm : j ≠ jm := (Finset.mem_erase.mp hj).1
    have hj_le_jm : j ≤ jm := Finset.le_max' S j (Finset.mem_erase.mp hj).2
    have hj_lt : j.1 < jm.1 := lt_of_le_of_ne hj_le_jm (fun h ↦ hj_ne_jm (Fin.ext h))
    have hcj_ne : c₁ j - c₂ j ≠ 0 :=
      sub_ne_zero.mpr (Finset.mem_filter.mp (Finset.mem_erase.mp hj).2).2
    have hterm_ne : Polynomial.C (c₁ j - c₂ j) * novelBasis hr j.1 ≠ 0 :=
      mul_ne_zero (Polynomial.C_ne_zero.mpr hcj_ne) (novelBasis_ne_zero hr j.1)
    rw [Polynomial.degree_eq_natDegree hterm_ne, Polynomial.natDegree_C_mul hcj_ne,
      novelBasis_natDegree hr (lt_of_lt_of_le j.2 hp)]
    exact WithBot.coe_lt_coe.mpr hj_lt
  have hdiff_ne : encodePoly hr p c₁ - encodePoly hr p c₂ ≠ 0 := by
    rw [hdiff]
    intro h0
    have hdeg_eq := Polynomial.degree_add_eq_left_of_degree_lt hrest_lt
    rw [h0, Polynomial.degree_zero] at hdeg_eq
    exact Polynomial.degree_ne_bot.mpr hlead_ne hdeg_eq.symm
  exact hdiff_ne (sub_eq_zero.mpr heq)

/-! ### Executable step-counted Lin–Al-Naffouri–Han–Chung additive FFT -/

/-- Recursive size-$2^t$ novel-polynomial-basis additive FFT butterfly with exact operation count.
Given coefficients `coeffs : Fin (2 ^ t) → BinField r` and precomputed shift evaluations
`γ i = ŝ_i(β)`, evaluates `∑ j < 2^t, coeffs j * X_j` at `β + evalBits hr t u` for all
`u : Fin (2 ^ t)`. -/
private noncomputable def lchButterflyTimed {r : ℕ} (hr : 1 ≤ r) :
    ∀ (t : ℕ), t ≤ r → (Fin (2 ^ t) → BinField r) → (Fin t → BinField r) →
      (Fin (2 ^ t) → BinField r) × ℕ
  | 0, _, coeffs, _ => (coeffs, 1)
  | t + 1, ht, coeffs, γ =>
    let γTop := γ (Fin.last t)
    let g0 : Fin (2 ^ t) → BinField r := fun j ↦
      coeffs ⟨j.1, lt_of_lt_of_le j.2 (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))⟩ +
        γTop * coeffs ⟨j.1 + 2 ^ t, by
          have := j.2
          have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
          omega⟩
    let g1 : Fin (2 ^ t) → BinField r := fun j ↦
      g0 j + coeffs ⟨j.1 + 2 ^ t, by
        have := j.2
        have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
        omega⟩
    let γL : Fin t → BinField r := fun i ↦ γ i.castSucc
    let γR : Fin t → BinField r := fun i ↦ γ i.castSucc + (sHatPoly hr i.1).eval (bExt hr t)
    let resL := lchButterflyTimed hr t (by omega) g0 γL
    let resR := lchButterflyTimed hr t (by omega) g1 γR
    let out : Fin (2 ^ (t + 1)) → BinField r := fun u ↦
      if h : u.1 < 2 ^ t then resL.1 ⟨u.1, h⟩
      else resR.1 ⟨u.1 - 2 ^ t, by
        have := u.2
        have h2 : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
        omega⟩
    (out, resL.2 + resR.2 + 2 * 2 ^ t + t)

private theorem lchButterflyTimed_steps_le {r : ℕ} (hr : 1 ≤ r) (t : ℕ) (ht : t ≤ r)
    (coeffs : Fin (2 ^ t) → BinField r) (γ : Fin t → BinField r) :
    (lchButterflyTimed hr t ht coeffs γ).2 ≤ (2 * t + 2) * 2 ^ t := by
  induction t with
  | zero => simp [lchButterflyTimed]
  | succ t ih =>
    unfold lchButterflyTimed
    dsimp only
    have ht_le : t ≤ 2 ^ t := le_of_lt Nat.lt_two_pow_self
    have hpow : 2 ^ (t + 1) = 2 * 2 ^ t := by ring
    refine le_trans (Nat.add_le_add_right
      (Nat.add_le_add_right (Nat.add_le_add (ih (by omega) _ _) (ih (by omega) _ _)) _) _) ?_
    nlinarith

private theorem eval_fin_sum_binField {r n : ℕ} (f : Fin n → (BinField r)[X]) (x : BinField r) :
    (∑ j : Fin n, f j).eval x = ∑ j : Fin n, (f j).eval x :=
  map_sum (Polynomial.evalRingHom x) f Finset.univ

private theorem lchButterflyTimed_correct {r : ℕ} (hr : 1 ≤ r) (t : ℕ) (ht : t ≤ r)
    (coeffs : Fin (2 ^ t) → BinField r) (β : BinField r) (γ : Fin t → BinField r)
    (hγ : ∀ i : Fin t, γ i = (sHatPoly hr i.1).eval β) (u : Fin (2 ^ t)) :
    (lchButterflyTimed hr t ht coeffs γ).1 u =
      (∑ j : Fin (2 ^ t), Polynomial.C (coeffs j) * novelBasis hr j.1).eval
        (β + evalBits hr t u.1) := by
  induction t generalizing β with
  | zero =>
    have hu : u = 0 := Fin.ext (by omega)
    subst hu
    simp [lchButterflyTimed, evalBits_zero, novelBasis_zero]
  | succ t ih =>
    unfold lchButterflyTimed
    dsimp only
    set γTop := γ (Fin.last t)
    have hγTop : γTop = (sHatPoly hr t).eval β := hγ (Fin.last t)
    have h2t_eq : 2 ^ (t + 1) = 2 ^ t + 2 ^ t := by ring
    have hsum_split : ∀ x : BinField r,
        (∑ j : Fin (2 ^ (t + 1)), Polynomial.C (coeffs j) * novelBasis hr j.1).eval x =
        (∑ j : Fin (2 ^ t), Polynomial.C (coeffs ⟨j.1, lt_of_lt_of_le j.2
            (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ t))⟩) * novelBasis hr j.1).eval x +
        (sHatPoly hr t).eval x *
          (∑ j : Fin (2 ^ t), Polynomial.C (coeffs ⟨j.1 + 2 ^ t, by have := j.2; omega⟩) *
            novelBasis hr j.1).eval x := by
      intro x
      simp only [eval_fin_sum_binField, Polynomial.eval_mul, Polynomial.eval_C]
      let e : Fin (2 ^ t) ⊕ Fin (2 ^ t) ≃ Fin (2 ^ (t + 1)) :=
        finSumFinEquiv.trans (finCongr h2t_eq.symm)
      rw [← Equiv.sum_comp e, Fintype.sum_sum_type, Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      have heval : (e (Sum.inr j)).1 = j.1 + 2 ^ t := by simp [e]
      have hfin : e (Sum.inr j) = ⟨j.1 + 2 ^ t, by have := j.2; omega⟩ := Fin.ext heval
      rw [hfin, novelBasis_add_two_pow hr (by omega) j.2, Polynomial.eval_mul]
      ring
    split_ifs with hu_lt
    · rw [ih (by omega) _ β _ (fun i ↦ hγ i.castSucc) ⟨u.1, hu_lt⟩]
      rw [evalBits_low hr hu_lt, hsum_split]
      have hs_val : (sHatPoly hr t).eval (β + evalBits hr t u.1) = γTop := by
        rw [sHatPoly_eval_add, sHatPoly_eval_evalBits hr le_rfl u.1, add_zero, hγTop]
      rw [hs_val]
      simp only [eval_fin_sum_binField, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    · have hu_sub : u.1 - 2 ^ t < 2 ^ t := by have := u.2; omega
      have hu_eq : u.1 = (u.1 - 2 ^ t) + 2 ^ t := by omega
      have hγR : ∀ i : Fin t,
          γ i.castSucc + (sHatPoly hr i.1).eval (bExt hr t) =
            (sHatPoly hr i.1).eval (β + bExt hr t) := fun i ↦ by
        rw [sHatPoly_eval_add, hγ i.castSucc]
        simp only [Fin.val_castSucc]
      rw [ih (by omega) _ (β + bExt hr t) _ hγR ⟨u.1 - 2 ^ t, hu_sub⟩]
      have hx_eq : β + evalBits hr (t + 1) u.1 = (β + bExt hr t) + evalBits hr t (u.1 - 2 ^ t) := by
        conv_lhs => rw [hu_eq, evalBits_high hr hu_sub]
        ring
      rw [hx_eq, hsum_split]
      have hs_val : (sHatPoly hr t).eval ((β + bExt hr t) + evalBits hr t (u.1 - 2 ^ t)) =
          γTop + 1 := by
        rw [sHatPoly_eval_add, sHatPoly_eval_evalBits hr le_rfl, add_zero,
          sHatPoly_eval_add, hγTop, sHatPoly_eval_bExt_self hr (by omega)]
      rw [hs_val]
      simp only [eval_fin_sum_binField, Polynomial.eval_mul, Polynomial.eval_C,
        Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring

/-- Outer coset loop running `lchButterflyTimed` on all `2 ^ d` cosets of `W_t` in `W_{t + d}`,
tracking `γ : Fin t → BinField r` in `t` additions per split. -/
private noncomputable def lchCosetLoop {r : ℕ} (hr : 1 ≤ r) (t : ℕ) :
    ∀ (d : ℕ), t + d ≤ r → (Fin (2 ^ t) → BinField r) → (Fin t → BinField r) →
      (Fin (2 ^ (t + d)) → BinField r) × ℕ
  | 0, ht, coeffs, γ => lchButterflyTimed hr t ht coeffs γ
  | d + 1, htd, coeffs, γ =>
    let γR : Fin t → BinField r := fun i ↦ γ i + (sHatPoly hr i.1).eval (bExt hr (t + d))
    let resL := lchCosetLoop hr t d (by omega) coeffs γ
    let resR := lchCosetLoop hr t d (by omega) coeffs γR
    let out : Fin (2 ^ (t + (d + 1))) → BinField r := fun u ↦
      if h : u.1 < 2 ^ (t + d) then resL.1 ⟨u.1, h⟩
      else resR.1 ⟨u.1 - 2 ^ (t + d), by
        have := u.2
        have h2 : 2 ^ (t + (d + 1)) = 2 ^ (t + d) + 2 ^ (t + d) := by
          rw [← Nat.add_assoc]; ring
        omega⟩
    (out, resL.2 + resR.2 + t)

private theorem lchCosetLoop_steps_le {r : ℕ} (hr : 1 ≤ r) (t d : ℕ) (htd : t + d ≤ r)
    (coeffs : Fin (2 ^ t) → BinField r) (γ : Fin t → BinField r) :
    (lchCosetLoop hr t d htd coeffs γ).2 + t ≤ (2 * t + 3) * 2 ^ (t + d) := by
  induction d generalizing γ with
  | zero =>
    simp only [lchCosetLoop, Nat.add_zero]
    have h1 := lchButterflyTimed_steps_le hr t htd coeffs γ
    have ht_le : t ≤ 2 ^ t := le_of_lt Nat.lt_two_pow_self
    nlinarith
  | succ d ih =>
    unfold lchCosetLoop
    dsimp only
    have hL := ih (by omega) γ
    have hR := ih (by omega) (fun i ↦ γ i + (sHatPoly hr i.1).eval (bExt hr (t + d)))
    have hpow : 2 ^ (t + (d + 1)) = 2 ^ (t + d) + 2 ^ (t + d) := by
      rw [← Nat.add_assoc]; ring
    nlinarith

private theorem lchCosetLoop_correct {r : ℕ} (hr : 1 ≤ r) (t d : ℕ) (htd : t + d ≤ r)
    (coeffs : Fin (2 ^ t) → BinField r) (β : BinField r) (γ : Fin t → BinField r)
    (hγ : ∀ i : Fin t, γ i = (sHatPoly hr i.1).eval β) (u : Fin (2 ^ (t + d))) :
    (lchCosetLoop hr t d htd coeffs γ).1 u =
      (∑ j : Fin (2 ^ t), Polynomial.C (coeffs j) * novelBasis hr j.1).eval
        (β + evalBits hr (t + d) u.1) := by
  induction d generalizing β γ with
  | zero =>
    exact lchButterflyTimed_correct hr t htd coeffs β γ hγ u
  | succ d ih =>
    unfold lchCosetLoop
    dsimp only
    have hidx : t + (d + 1) = (t + d) + 1 := by omega
    split_ifs with hu_lt
    · rw [ih (by omega) β γ hγ ⟨u.1, hu_lt⟩]
      have heq : evalBits hr (t + (d + 1)) u.1 = evalBits hr (t + d) u.1 := by
        calc evalBits hr (t + (d + 1)) u.1
            = evalBits hr ((t + d) + 1) u.1 := congrArg (fun k ↦ evalBits hr k u.1) hidx
          _ = evalBits hr (t + d) u.1 := evalBits_low hr hu_lt
      rw [heq]
    · have h2td : 2 ^ (t + (d + 1)) = 2 ^ (t + d) + 2 ^ (t + d) := by
        rw [← Nat.add_assoc]; ring
      have hu_sub : u.1 - 2 ^ (t + d) < 2 ^ (t + d) := by have := u.2; omega
      have hu_eq : u.1 = (u.1 - 2 ^ (t + d)) + 2 ^ (t + d) := by omega
      have hγR : ∀ i : Fin t,
          γ i + (sHatPoly hr i.1).eval (bExt hr (t + d)) =
            (sHatPoly hr i.1).eval (β + bExt hr (t + d)) := fun i ↦ by
        rw [sHatPoly_eval_add, hγ i]
      rw [ih (by omega) (β + bExt hr (t + d)) _ hγR ⟨u.1 - 2 ^ (t + d), hu_sub⟩]
      have heq : β + evalBits hr (t + (d + 1)) u.1 =
          (β + bExt hr (t + d)) + evalBits hr (t + d) (u.1 - 2 ^ (t + d)) := by
        have hstep : evalBits hr (t + (d + 1)) u.1 =
            evalBits hr (t + d) (u.1 - 2 ^ (t + d)) + bExt hr (t + d) := by
          calc evalBits hr (t + (d + 1)) u.1
              = evalBits hr ((t + d) + 1) ((u.1 - 2 ^ (t + d)) + 2 ^ (t + d)) := by
                rw [← hu_eq]; exact congrArg (fun k ↦ evalBits hr k u.1) hidx
            _ = evalBits hr (t + d) (u.1 - 2 ^ (t + d)) + bExt hr (t + d) := evalBits_high hr hu_sub
        rw [hstep]; ring
      rw [heq]

/-- **Lin–Al-Naffouri–Han–Chung (2016) Additive-FFT Reed–Solomon Encoder** (`main.tex:705-708`):
Given a message `c : Fin p → BinField r` (`p ≤ 2 ^ r`), evaluates its degree-`< p` novel-basis
polynomial `encodePoly hr p c` at all `q = 2 ^ r` elements of `BinField r`, returning
`(codeword, field_op_count)`. -/
noncomputable def lchEncodeTimed {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (hp : p ≤ 2 ^ r)
    (c : Fin p → BinField r) : (Fin (2 ^ r) → BinField r) × ℕ :=
  let t := Nat.clog 2 p
  have ht_le : t ≤ r := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hp
  let coeffs : Fin (2 ^ t) → BinField r := fun j ↦
    if h : j.1 < p then c ⟨j.1, h⟩ else 0
  let res := lchCosetLoop hr t (r - t) (by omega) coeffs (fun _ ↦ 0)
  (fun u ↦ res.1 (u.cast (by congr 1; omega)), res.2)

/-- Exactness of `lchEncodeTimed`: coordinate `u` equals
`(encodePoly hr p c).eval (evalBits hr r u)`. -/
theorem lchEncodeTimed_correct {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (hp : p ≤ 2 ^ r)
    (c : Fin p → BinField r) (u : Fin (2 ^ r)) :
    (lchEncodeTimed hr p hp c).1 u = (encodePoly hr p c).eval (evalBits hr r u.1) := by
  unfold lchEncodeTimed
  dsimp only
  set t := Nat.clog 2 p
  have ht_le : t ≤ r := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hp
  have hp_le_2t : p ≤ 2 ^ t := Nat.le_pow_clog (by norm_num : 1 < 2) p
  have hγ0 : ∀ i : Fin t, (0 : BinField r) = (sHatPoly hr i.1).eval 0 := fun i ↦ by
    simp [sHatPoly, sPoly_eval_zero]
  rw [lchCosetLoop_correct hr t (r - t) (by omega) _ 0 (fun _ ↦ 0) hγ0]
  have hr_eq : t + (r - t) = r := by omega
  simp only [Fin.val_cast, zero_add]
  have heval_eq : evalBits hr (t + (r - t)) u.1 = evalBits hr r u.1 :=
    congrArg (fun k ↦ evalBits hr k u.1) hr_eq
  rw [heval_eq]
  congr 1
  unfold encodePoly
  have hsplit : ∑ j : Fin (2 ^ t), Polynomial.C (if h : j.1 < p then c ⟨j.1, h⟩ else 0) *
        novelBasis hr j.1 =
      ∑ j ∈ (Finset.univ : Finset (Fin (2 ^ t))).filter (fun j ↦ j.1 < p),
        Polynomial.C (if h : j.1 < p then c ⟨j.1, h⟩ else 0) * novelBasis hr j.1 := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    by_cases hj : j.1 < p <;> simp [hj]
  rw [hsplit]
  refine Finset.sum_bij (fun (j : Fin (2 ^ t)) hj ↦ (⟨j.1, (Finset.mem_filter.mp hj).2⟩ : Fin p))
    (fun _ _ ↦ Finset.mem_univ _)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun j _ ↦ ⟨⟨j.1, lt_of_lt_of_le j.2 hp_le_2t⟩,
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.2⟩, Fin.ext rfl⟩)
    (fun j hj ↦ by simp [(Finset.mem_filter.mp hj).2])

/-- Operation-count bound for `lchEncodeTimed`: at most `(2 * Nat.clog 2 p + 3) * 2 ^ r` field
operations (`O(ℓ log p)`). -/
theorem lchEncodeTimed_steps_le {r : ℕ} (hr : 1 ≤ r) (p : ℕ) (hp : p ≤ 2 ^ r)
    (c : Fin p → BinField r) :
    (lchEncodeTimed hr p hp c).2 ≤ (2 * Nat.clog 2 p + 3) * 2 ^ r := by
  unfold lchEncodeTimed
  dsimp only
  set t := Nat.clog 2 p
  have ht_le : t ≤ r := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hp
  have h := lchCosetLoop_steps_le hr t (r - t) (by omega)
    (fun j : Fin (2 ^ t) ↦ if h : j.1 < p then c ⟨j.1, h⟩ else 0) (fun _ ↦ 0)
  have hpow : 2 ^ (t + (r - t)) = 2 ^ r := by congr 1; omega
  exact (Nat.le_add_right _ t).trans (h.trans_eq (by rw [hpow]))

/-- Reed–Solomon distance guarantee (via `Cslib.Code.card_filter_eval_eq_eval_le`):
any two distinct messages `c₁ ≠ c₂ : Fin p → BinField r` produce codewords agreeing in at most
`p - 1` coordinates. -/
theorem lchEncodeTimed_agree_le {r : ℕ} (hr : 1 ≤ r) {p : ℕ} (hp : p ≤ 2 ^ r)
    {c₁ c₂ : Fin p → BinField r} (hne : c₁ ≠ c₂) [DecidableEq (BinField r)] :
    (Finset.univ.filter fun u : Fin (2 ^ r) ↦
      (lchEncodeTimed hr p hp c₁).1 u = (lchEncodeTimed hr p hp c₂).1 u).card ≤ p - 1 := by
  have hfilt : Finset.univ.filter (fun u : Fin (2 ^ r) ↦
        (lchEncodeTimed hr p hp c₁).1 u = (lchEncodeTimed hr p hp c₂).1 u) =
      Finset.univ.filter (fun u : Fin (2 ^ r) ↦
        (encodePoly hr p c₁).eval (evalBits hr r u.1) =
          (encodePoly hr p c₂).eval (evalBits hr r u.1)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, lchEncodeTimed_correct]
  rw [hfilt]
  exact Cslib.Code.card_filter_eval_eq_eval_le (evalBits_injective hr le_rfl)
    (encodePoly_natDegree_le hr hp c₁) (encodePoly_natDegree_le hr hp c₂)
    (fun h ↦ hne (encodePoly_injective hr hp h))

end AdditiveFFT

/-! ### Karthik–Parter (2021) Deterministic `(L, f)`-RPC -/

section DeterministicRPC

/-- Field exponent `r` for the deterministic `(L, f)`-RPC on an `m`-edge graph
(`main.tex:674-682`). -/
def detRPCFieldExp (m L f : ℕ) : ℕ :=
  let logL := max 1 (Nat.log 2 L)
  let logM := Nat.clog 2 (m + 1)
  max 1 (max logL (Nat.clog 2 ((f * L * logM) / logL + 2)))

/-- `1 ≤ detRPCFieldExp m L f`. -/
theorem one_le_detRPCFieldExp (m L f : ℕ) : 1 ≤ detRPCFieldExp m L f :=
  le_max_left _ _

/-- Alphabet and block length `q = ℓ = 2 ^ detRPCFieldExp m L f`. -/
def detRPCAlphabet (m L f : ℕ) : ℕ :=
  2 ^ detRPCFieldExp m L f

/-- Characterization `detRPCAlphabet m L f = 2 ^ detRPCFieldExp m L f`. -/
theorem detRPCAlphabet_eq_pow (m L f : ℕ) :
    detRPCAlphabet m L f = 2 ^ detRPCFieldExp m L f := by
  rfl

/-- Message length `p = max 1 ⌈⌈log₂(m + 1)⌉ / r⌉` over `BinField r`. -/
def detRPCMsgLen (m L f : ℕ) : ℕ :=
  let r := detRPCFieldExp m L f
  max 1 ((Nat.clog 2 (m + 1) + r - 1) / r)

/-- `1 ≤ detRPCMsgLen m L f`. -/
theorem one_le_detRPCMsgLen (m L f : ℕ) : 1 ≤ detRPCMsgLen m L f :=
  le_max_left _ _

/-- Message capacity: `m < q ^ p`. -/
theorem lt_detRPCAlphabet_pow_msgLen (m L f : ℕ) :
    m < detRPCAlphabet m L f ^ detRPCMsgLen m L f := by
  set r := detRPCFieldExp m L f
  set p := detRPCMsgLen m L f
  have hr : 1 ≤ r := one_le_detRPCFieldExp m L f
  have h1 : Nat.clog 2 (m + 1) ≤ r * p := by
    have hdiv : (Nat.clog 2 (m + 1) + r - 1) / r ≤ p := le_max_right 1 _
    have hq : Nat.clog 2 (m + 1) ≤ r * ((Nat.clog 2 (m + 1) + r - 1) / r) := by
      have hmod := Nat.div_add_mod (Nat.clog 2 (m + 1) + r - 1) r
      have hrem : (Nat.clog 2 (m + 1) + r - 1) % r < r := Nat.mod_lt _ hr
      omega
    exact hq.trans (Nat.mul_le_mul_left r hdiv)
  have h2 : m + 1 ≤ 2 ^ Nat.clog 2 (m + 1) := Nat.le_pow_clog (by norm_num : 1 < 2) (m + 1)
  have h3 : 2 ^ Nat.clog 2 (m + 1) ≤ (2 ^ r) ^ p := by
    rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) h1
  unfold detRPCAlphabet
  exact lt_of_lt_of_le (Nat.lt_of_succ_le h2) h3

/-- Key Karthik–Parter separation inequality: `f * L * (p - 1) < q`. -/
theorem detRPC_separation (m L f : ℕ) :
    f * L * (detRPCMsgLen m L f - 1) < detRPCAlphabet m L f := by
  set r := detRPCFieldExp m L f
  set p := detRPCMsgLen m L f
  set logL := max 1 (Nat.log 2 L)
  set logM := Nat.clog 2 (m + 1)
  have hr : 1 ≤ r := one_le_detRPCFieldExp m L f
  have hlogL_pos : 1 ≤ logL := le_max_left 1 _
  have hlogL_le_r : logL ≤ r := (le_max_left _ _).trans (le_max_right _ _)
  have hq_ge : (f * L * logM) / logL + 2 ≤ detRPCAlphabet m L f := by
    have h1 : (f * L * logM) / logL + 2 ≤ 2 ^ Nat.clog 2 ((f * L * logM) / logL + 2) :=
      Nat.le_pow_clog (by norm_num : 1 < 2) _
    have h2 : Nat.clog 2 ((f * L * logM) / logL + 2) ≤ r :=
      (le_max_right _ _).trans (le_max_right _ _)
    exact h1.trans (Nat.pow_le_pow_right (by norm_num) h2)
  have hmul_p : r * (p - 1) ≤ logM := by
    have hp_def : p = max 1 ((logM + r - 1) / r) := rfl
    rw [hp_def]
    by_cases h0 : (logM + r - 1) / r ≤ 1
    · rw [max_eq_left h0]; simp
    · push Not at h0
      rw [max_eq_right (by omega)]
      have hle : r * ((logM + r - 1) / r) ≤ logM + r - 1 := Nat.mul_div_le _ _
      have hsub : r * ((logM + r - 1) / r - 1) + r = r * ((logM + r - 1) / r) := by
        rw [Nat.mul_sub_left_distrib, Nat.mul_one]
        have : r ≤ r * ((logM + r - 1) / r) := Nat.le_mul_of_pos_right r (by omega)
        omega
      omega
  have hlogL_mul : logL * (f * L * (p - 1)) ≤ f * L * logM := by
    calc logL * (f * L * (p - 1))
        = f * L * (logL * (p - 1)) := by ring
      _ ≤ f * L * (r * (p - 1)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hlogL_le_r)
      _ ≤ f * L * logM := Nat.mul_le_mul_left _ hmul_p
  have hdiv_lt : f * L * (p - 1) < (f * L * logM) / logL + 2 := by
    have h1 : f * L * (p - 1) ≤ (f * L * logM) / logL :=
      (Nat.le_div_iff_mul_le hlogL_pos).mpr (by simpa [mul_comm] using hlogL_mul)
    omega
  exact lt_of_lt_of_le hdiv_lt hq_ge

/-- Message length is always at most `detRPCAlphabet m L f` (so `lchEncodeTimed` applies). -/
theorem detRPCMsgLen_le_alphabet {m L f : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L) :
    detRPCMsgLen m L f ≤ detRPCAlphabet m L f := by
  have hsep := detRPC_separation m L f
  have h1 : detRPCMsgLen m L f - 1 ≤ f * L * (detRPCMsgLen m L f - 1) := by
    have hfl : 1 ≤ f * L := Nat.mul_pos hf (by omega)
    exact Nat.le_mul_of_pos_left _ hfl
  omega

/-- Message length is at most `2 ^ detRPCFieldExp m L f`. -/
theorem detRPCMsgLen_le_pow {m L f : ℕ} (hf : 1 ≤ f) (hL : 2 ≤ L) :
    detRPCMsgLen m L f ≤ 2 ^ detRPCFieldExp m L f := by
  rw [← detRPCAlphabet_eq_pow]
  exact detRPCMsgLen_le_alphabet hf hL

/-- Upper bound `detRPCMsgLen m L f ≤ Nat.clog 2 (m + 1) + 1`. -/
theorem detRPCMsgLen_le_clog (m L f : ℕ) :
    detRPCMsgLen m L f ≤ Nat.clog 2 (m + 1) + 1 := by
  unfold detRPCMsgLen
  set r := detRPCFieldExp m L f
  have hr : 1 ≤ r := one_le_detRPCFieldExp m L f
  refine max_le (by omega) ?_
  rw [Nat.div_le_iff_le_mul_add_pred hr]
  have h1 : Nat.clog 2 (m + 1) ≤ r * Nat.clog 2 (m + 1) := Nat.le_mul_of_pos_left _ hr
  have hmul : r * (Nat.clog 2 (m + 1) + 1) = r * Nat.clog 2 (m + 1) + r := by ring
  omega

/-- Asymptotic upper bound on the alphabet/block length `q = ℓ = O(f L log_L n)`
(`main.tex:680`): for `2 ≤ n`, `m < n ^ 2`, `1 ≤ f`, `2 ≤ L`:
`(detRPCAlphabet m L f : ℝ) ≤ 16 * f * L * (log n / log L) + 4 * L + 6`. -/
theorem detRPCAlphabet_le {n m L f : ℕ} (hn : 2 ≤ n) (hm : m < n ^ 2)
    (hf : 1 ≤ f) (hL : 2 ≤ L) :
    (detRPCAlphabet m L f : ℝ) ≤
      16 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) + 4 * (L : ℝ) + 6 := by
  set logL := max 1 (Nat.log 2 L)
  set logM := Nat.clog 2 (m + 1)
  set A := (f * L * logM) / logL + 2
  have hlogL_eq : logL = Nat.log 2 L := max_eq_right (Nat.log_pos (by norm_num) hL)
  have hpow_max : detRPCAlphabet m L f ≤ max (max 2 L) (2 * A) := by
    unfold detRPCAlphabet detRPCFieldExp
    have h1 : 2 ^ max 1 (max logL (Nat.clog 2 A)) =
        max (2 ^ 1) (max (2 ^ logL) (2 ^ Nat.clog 2 A)) := by
      have hmono : Monotone (fun x : ℕ ↦ 2 ^ x) := fun _ _ h ↦ Nat.pow_le_pow_right (by norm_num) h
      rw [hmono.map_max, hmono.map_max]
    rw [h1]
    have hlogL_le : 2 ^ logL ≤ L := by
      rw [hlogL_eq]; exact Nat.pow_log_le_self 2 (by omega)
    have hclog_le : 2 ^ Nat.clog 2 A ≤ 2 * A := by
      have hA2 : 2 ≤ A := Nat.le_add_left 2 _
      have hpos : 0 < Nat.clog 2 A := Nat.clog_pos (by norm_num) (by omega)
      have hlt : 2 ^ (Nat.clog 2 A - 1) < A := by
        by_contra hle
        push Not at hle
        have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
        omega
      have hpow : 2 ^ Nat.clog 2 A = 2 * 2 ^ (Nat.clog 2 A - 1) := by
        conv_lhs => rw [show Nat.clog 2 A = (Nat.clog 2 A - 1) + 1 by omega, pow_succ]
        ring
      omega
    omega
  -- Bound `logM` by `4 * log_2 n` and `logL` from below by `(1/2) * log_2 L`
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlogL_pos_r : 0 < Real.log (L : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < L))
  have hlogn_pos_r : 0 < Real.log (n : ℝ) :=
    Real.log_pos (by exact_mod_cast (by omega : 1 < n))
  have hlogL_lower : Real.log (L : ℝ) / (2 * Real.log 2) ≤ (logL : ℝ) := by
    have hlt_pow : L < 2 ^ (Nat.log 2 L + 1) := Nat.lt_pow_succ_log_self (by norm_num) L
    have hlt_r : (L : ℝ) < (2 : ℝ) ^ (logL + 1) := by
      rw [hlogL_eq]; exact_mod_cast hlt_pow
    have hlog_lt : Real.log (L : ℝ) < ((logL + 1 : ℕ) : ℝ) * Real.log 2 := by
      have := Real.log_lt_log (by exact_mod_cast (by omega : 0 < L)) hlt_r
      rwa [Real.log_pow] at this
    have hlogL_ge1 : (1 : ℝ) ≤ (logL : ℝ) := by exact_mod_cast (le_max_left 1 (Nat.log 2 L))
    have h2 : ((logL + 1 : ℕ) : ℝ) ≤ 2 * (logL : ℝ) := by push_cast; linarith
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  have hlogM_upper : (logM : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) := by
    have hle_n2 : m + 1 ≤ n ^ 2 := hm
    have hclog_n2 : logM ≤ Nat.clog 2 (n ^ 2) := Nat.clog_mono_right 2 hle_n2
    have h2n : 2 ≤ n ^ 2 := by nlinarith
    have hclog_pos : 1 ≤ Nat.clog 2 (n ^ 2) := Nat.clog_pos (by norm_num) (by omega)
    have hpow_lt : 2 ^ (Nat.clog 2 (n ^ 2) - 1) < n ^ 2 := by
      by_contra hle
      push Not at hle
      have := (Nat.clog_le_iff_le_pow (by norm_num : 1 < 2)).mpr hle
      omega
    have hpow_r : (2 : ℝ) ^ (Nat.clog 2 (n ^ 2) - 1) < (n : ℝ) ^ 2 := by exact_mod_cast hpow_lt
    have hlog_lt : ((Nat.clog 2 (n ^ 2) - 1 : ℕ) : ℝ) * Real.log 2 < 2 * Real.log (n : ℝ) := by
      have := Real.log_lt_log (by positivity) hpow_r
      rw [Real.log_pow, Real.log_pow] at this
      simpa using this
    have hlogn_ge : Real.log 2 ≤ Real.log (n : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hn)
    have hcast : ((Nat.clog 2 (n ^ 2) : ℕ) : ℝ) = ((Nat.clog 2 (n ^ 2) - 1 : ℕ) : ℝ) + 1 := by
      rw [Nat.cast_sub hclog_pos, Nat.cast_one]; ring
    have hlogM_r : (logM : ℝ) ≤ (Nat.clog 2 (n ^ 2) : ℝ) := by exact_mod_cast hclog_n2
    have hbound : (Nat.clog 2 (n ^ 2) : ℝ) * Real.log 2 ≤ 4 * Real.log (n : ℝ) := by
      rw [hcast]; nlinarith
    rw [mul_div_assoc', le_div_iff₀ hlog2_pos]
    nlinarith
  have hA_bound : (2 * A : ℝ) ≤
      16 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) + 4 := by
    have hdiv_r : (((f * L * logM) / logL : ℕ) : ℝ) ≤
        ((f : ℝ) * (L : ℝ) * (logM : ℝ)) / (logL : ℝ) := by
      have h1 : (((f * L * logM) / logL : ℕ) : ℝ) * (logL : ℝ) ≤
          (f : ℝ) * (L : ℝ) * (logM : ℝ) := by
        exact_mod_cast Nat.div_mul_le_self (f * L * logM) logL
      exact (le_div_iff₀ (by exact_mod_cast (le_max_left 1 (Nat.log 2 L)))).mpr h1
    have hratio : (logM : ℝ) / (logL : ℝ) ≤ 8 * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
      rw [div_le_iff₀ (by exact_mod_cast (le_max_left 1 (Nat.log 2 L)))]
      calc (logM : ℝ) ≤ 4 * (Real.log (n : ℝ) / Real.log 2) := hlogM_upper
        _ = 8 * (Real.log (n : ℝ) / Real.log (L : ℝ)) *
              (Real.log (L : ℝ) / (2 * Real.log 2)) := by field_simp; ring
        _ ≤ 8 * (Real.log (n : ℝ) / Real.log (L : ℝ)) * (logL : ℝ) :=
            mul_le_mul_of_nonneg_left hlogL_lower (by positivity)
    have hA_eq : (2 * A : ℝ) = 2 * (((f * L * logM) / logL : ℕ) : ℝ) + 4 := by
      simp only [A]; push_cast; ring
    rw [hA_eq]
    have hmul : ((f : ℝ) * (L : ℝ) * (logM : ℝ)) / (logL : ℝ) =
        (f : ℝ) * (L : ℝ) * ((logM : ℝ) / (logL : ℝ)) := by ring
    have hfl0 : 0 ≤ (f : ℝ) * (L : ℝ) := by positivity
    have hstep := mul_le_mul_of_nonneg_left hratio hfl0
    linarith
  have hcast : (detRPCAlphabet m L f : ℝ) ≤ max (max 2 (L : ℝ)) (2 * A : ℝ) := by
    exact_mod_cast hpow_max
  have hterm_nonneg : 0 ≤ 16 * (f : ℝ) * (L : ℝ) * (Real.log (n : ℝ) / Real.log (L : ℝ)) := by
    positivity
  have hL_nonneg : (0 : ℝ) ≤ (L : ℝ) := Nat.cast_nonneg L
  exact hcast.trans (max_le (max_le (by linarith) (by linarith)) (by linarith))

/-! ### Base-`q` edge encoding, hash family, and deterministic `(L, f)`-RPC subgraphs -/

variable {V : Type u} [Fintype V]

private noncomputable local instance instFintypeEdgeTypeDet (G : SimpleGraph V) :
    Fintype (EdgeType G) := by
  classical exact Subtype.fintype (· ∈ G.edgeSet)

private noncomputable def edgeIdx (G : SimpleGraph V) : EdgeType G ≃ Fin (edgeCard G) := by
  classical
  have hcard : Fintype.card (EdgeType G) = edgeCard G := by
    rw [Fintype.card_subtype, edgeCard_eq]
    congr 1; ext e; simp [SimpleGraph.mem_edgeFinset]
  exact Fintype.equivFinOfCardEq hcard

/-- Base-`q` digit extraction mapping a natural number `x` to `Fin p → Fin q`. -/
private def baseQDigits {q : ℕ} (hq : 0 < q) (p x : ℕ) (i : Fin p) : Fin q :=
  ⟨(x / q ^ i.1) % q, Nat.mod_lt _ hq⟩

private theorem baseQDigits_injective {q p : ℕ} (hq : 0 < q) :
    Set.InjOn (baseQDigits hq p) {x : ℕ | x < q ^ p} := by
  have hrec : ∀ (p x y : ℕ), x < q ^ p → y < q ^ p →
      (∀ i : Fin p, (x / q ^ i.1) % q = (y / q ^ i.1) % q) → x = y := by
    intro p'
    induction p' with
    | zero => intro x y hx hy _; simp at hx hy; omega
    | succ p' ih =>
      intro x y hx hy hdig
      have h0 : x % q = y % q := by simpa using hdig 0
      have hdiv_lt_x : x / q < q ^ p' := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hx
      have hdiv_lt_y : y / q < q ^ p' := by
        rw [Nat.div_lt_iff_lt_mul hq, ← pow_succ]; exact hy
      have hdiv_eq : x / q = y / q := ih (x / q) (y / q) hdiv_lt_x hdiv_lt_y fun i ↦ by
        have hi := hdig i.succ
        simp only [Fin.val_succ, pow_succ', ← Nat.div_div_eq_div_mul] at hi
        exact hi
      calc x = q * (x / q) + x % q := (Nat.div_add_mod x q).symm
        _ = q * (y / q) + y % q := by rw [hdiv_eq, h0]
        _ = y := Nat.div_add_mod y q
  intro x hx y hy hfun
  refine hrec p x y hx hy fun i ↦ ?_
  exact congrArg (fun f ↦ (f i).1) hfun

/-- Encode an edge `e : EdgeType G` as a message `Fin p → BinField r` via its base-`q`
digits and the bijection `evalBits hr r`. -/
noncomputable def detRPCEdgeMsg (G : SimpleGraph V) (L f : ℕ) (e : EdgeType G) :
    Fin (detRPCMsgLen (edgeCard G) L f) → BinField (detRPCFieldExp (edgeCard G) L f) :=
  let r := detRPCFieldExp (edgeCard G) L f
  let p := detRPCMsgLen (edgeCard G) L f
  let hr := one_le_detRPCFieldExp (edgeCard G) L f
  let hq : 0 < detRPCAlphabet (edgeCard G) L f :=
    Nat.pos_of_ne_zero (by unfold detRPCAlphabet; positivity)
  fun i ↦ evalBits hr r (baseQDigits hq p (edgeIdx G e).1 i).1

private theorem detRPCEdgeMsg_injective (G : SimpleGraph V) (L f : ℕ) :
    Function.Injective (detRPCEdgeMsg G L f) := by
  intro e₁ e₂ hmsg
  set r := detRPCFieldExp (edgeCard G) L f
  set q := detRPCAlphabet (edgeCard G) L f
  set p := detRPCMsgLen (edgeCard G) L f
  have hr := one_le_detRPCFieldExp (edgeCard G) L f
  have hq : 0 < q := by unfold q detRPCAlphabet; positivity
  have hdig : baseQDigits hq p (edgeIdx G e₁).1 = baseQDigits hq p (edgeIdx G e₂).1 := by
    funext i
    have hi := congrFun hmsg i
    exact evalBits_injective hr le_rfl hi
  have hlt1 : (edgeIdx G e₁).1 < q ^ p :=
    lt_trans (edgeIdx G e₁).2 (lt_detRPCAlphabet_pow_msgLen (edgeCard G) L f)
  have hlt2 : (edgeIdx G e₂).1 < q ^ p :=
    lt_trans (edgeIdx G e₂).2 (lt_detRPCAlphabet_pow_msgLen (edgeCard G) L f)
  exact (edgeIdx G).injective (Fin.ext (baseQDigits_injective hq hlt1 hlt2 hdig))

/-- Hash family `{h_j : EdgeType G → BinField r}_{j : Fin q}` computed by the additive-FFT
Reed–Solomon encoder `lchEncodeTimed`. -/
noncomputable def detRPCHash (G : SimpleGraph V) (L f : ℕ)
    (hf : 1 ≤ f) (hL : 2 ≤ L) (e : EdgeType G) (j : Fin (detRPCAlphabet (edgeCard G) L f)) :
    BinField (detRPCFieldExp (edgeCard G) L f) :=
  (lchEncodeTimed (one_le_detRPCFieldExp (edgeCard G) L f)
    (detRPCMsgLen (edgeCard G) L f) (detRPCMsgLen_le_alphabet hf hL)
    (detRPCEdgeMsg G L f e)).1 j

/-- Index type for Karthik–Parter's deterministic `(L, f)`-RPC: pairs `(j, S)` where
`j : Fin q` is a codeword coordinate and `S ⊆ BinField r` has `|S| ≤ f`. -/
abbrev DetRPCIdx (m L f : ℕ) : Type :=
  Fin (detRPCAlphabet m L f) × {S : Finset (BinField (detRPCFieldExp m L f)) // S.card ≤ f}

/-- Cardinality bound `|DetRPCIdx m L f| ≤ q * (q + 1) ^ f`. -/
theorem card_detRPCIdx_le (m L f : ℕ) :
    Nat.card (DetRPCIdx m L f) ≤
      detRPCAlphabet m L f * (detRPCAlphabet m L f + 1) ^ f := by
  classical
  let _ : Fintype (BinField (detRPCFieldExp m L f)) := Fintype.ofFinite _
  set r := detRPCFieldExp m L f
  set q := detRPCAlphabet m L f
  have hr : 1 ≤ r := one_le_detRPCFieldExp m L f
  rw [Nat.card_eq_fintype_card, Fintype.card_prod, Fintype.card_fin]
  refine Nat.mul_le_mul_left q ?_
  let decode : (Fin f → Option (BinField r)) → Finset (BinField r) :=
    fun g ↦ Finset.univ.biUnion fun i ↦ match g i with | none => ∅ | some x => {x}
  have hcard_sub : Fintype.card {S : Finset (BinField r) // S.card ≤ f} =
      ((Finset.univ : Finset (BinField r)).powerset.filter (fun S ↦ S.card ≤ f)).card := by
    rw [Fintype.card_subtype, Finset.powerset_univ]
  rw [hcard_sub]
  have hsurj : (Finset.univ : Finset (BinField r)).powerset.filter (fun S ↦ S.card ≤ f) ⊆
      Finset.univ.image decode := by
    intro S hS
    have hcard : S.card ≤ f := (Finset.mem_filter.mp hS).2
    let eS : Fin S.card ≃ S := (Fintype.equivFinOfCardEq (Fintype.card_coe S)).symm
    let g : Fin f → Option (BinField r) := fun i ↦
      if h : i.1 < S.card then some (eS ⟨i.1, h⟩).1 else none
    refine Finset.mem_image.mpr ⟨g, Finset.mem_univ _, ?_⟩
    ext x
    simp only [decode, Finset.mem_biUnion, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨i, hi⟩
      dsimp only [g] at hi
      split_ifs at hi with hlt
      · simp only [Finset.mem_singleton] at hi
        rw [hi]; exact (eS ⟨i.1, hlt⟩).2
      · simp at hi
    · intro hxS
      let idx := eS.symm ⟨x, hxS⟩
      refine ⟨⟨idx.1, lt_of_lt_of_le idx.2 hcard⟩, ?_⟩
      dsimp only [g]
      have hlt : idx.1 < S.card := idx.2
      simp only [hlt, ↓reduceDIte, Finset.mem_singleton]
      have heq : (eS ⟨idx.1, hlt⟩).1 = x := by
        have : (⟨idx.1, hlt⟩ : Fin S.card) = idx := Fin.ext rfl
        rw [this]
        exact congrArg Subtype.val (eS.apply_symm_apply ⟨x, hxS⟩)
      exact heq.symm
  calc ((Finset.univ : Finset (BinField r)).powerset.filter (fun S ↦ S.card ≤ f)).card
      ≤ (Finset.univ.image decode).card := Finset.card_le_card hsurj
    _ ≤ (Finset.univ : Finset (Fin f → Option (BinField r))).card := Finset.card_image_le
    _ = (q + 1) ^ f := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_option, Fintype.card_fin,
          ← Nat.card_eq_fintype_card, card_binField hr]
        rfl

/-- Subgraph `G_{(j, S)}` of the deterministic `(L, f)`-RPC: deletes edge `e` iff
`detRPCHash G L f hf hL e j ∈ S`. -/
noncomputable def detRPCSubgraph (G : SimpleGraph V) (L f : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (idx : DetRPCIdx (edgeCard G) L f) : SimpleGraph V :=
  G.deleteEdges {e : Sym2 V | ∃ h : e ∈ G.edgeSet, detRPCHash G L f hf hL ⟨e, h⟩ idx.1 ∈ idx.2.1}

/-- `detRPCSubgraph G L f hf hL idx ≤ G`. -/
theorem detRPCSubgraph_le (G : SimpleGraph V) (L f : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (idx : DetRPCIdx (edgeCard G) L f) :
    detRPCSubgraph G L f hf hL idx ≤ G :=
  SimpleGraph.deleteEdges_le _

/-- On-the-fly query-subfamily selector `𝒢_F` (`main.tex:688-691`): for a failure set `F` with
`|F| ≤ f`, produces the `ℓ = q` indices `(j, {h_j(e) | e ∈ F ∩ E(G)})` by encoding only the
edges of `F`. -/
noncomputable def detRPCQueryIndices (G : SimpleGraph V) (L f : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    Fin (detRPCAlphabet (edgeCard G) L f) → DetRPCIdx (edgeCard G) L f := by
  classical
  exact fun j ↦
    let F_in : Finset (EdgeType G) := Finset.univ.filter fun e ↦ e.1 ∈ F
    let S : Finset (BinField (detRPCFieldExp (edgeCard G) L f)) :=
      F_in.image fun e ↦ detRPCHash G L f hf hL e j
    ⟨j, ⟨S, by
      have hFin_le : F_in.card ≤ F.card := by
        have hsub : F_in.image Subtype.val ⊆ F := fun x hx ↦ by
          obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
          exact (Finset.mem_filter.mp he).2
        calc F_in.card = (F_in.image Subtype.val).card :=
              (Finset.card_image_of_injective _ Subtype.val_injective).symm
          _ ≤ F.card := Finset.card_le_card hsub
      exact Finset.card_image_le.trans (hFin_le.trans hF)⟩⟩

/-- Exact operation count for computing `detRPCQueryIndices G L f hf hL F hF`:
running `lchEncodeTimed` on each failing edge `e ∈ F ∩ E(G)` plus assembling the `ℓ = q`
subsets of size `≤ |F|`. -/
noncomputable def detRPCQueryGenCost (G : SimpleGraph V) (L f : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L)
    (F : Finset (Sym2 V)) : ℕ := by
  classical
  exact (∑ e ∈ (Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F),
      (lchEncodeTimed (one_le_detRPCFieldExp (edgeCard G) L f)
        (detRPCMsgLen (edgeCard G) L f) (detRPCMsgLen_le_alphabet hf hL)
        (detRPCEdgeMsg G L f e)).2) +
    detRPCAlphabet (edgeCard G) L f * (F.card + 1)

/-- Query index-generation cost bound `O(f * q * (log p + 1))` (`main.tex:713`). -/
theorem detRPCQueryGenCost_le (G : SimpleGraph V) (L f : ℕ) (hf : 1 ≤ f) (hL : 2 ≤ L)
    {F : Finset (Sym2 V)} (hF : F.card ≤ f) :
    detRPCQueryGenCost G L f hf hL F ≤
      f * (2 * Nat.clog 2 (Nat.clog 2 (edgeCard G + 1) + 1) + 5) *
        detRPCAlphabet (edgeCard G) L f := by
  classical
  set m := edgeCard G
  set q := detRPCAlphabet m L f
  set p := detRPCMsgLen m L f
  have hclog_p : Nat.clog 2 p ≤ Nat.clog 2 (Nat.clog 2 (m + 1) + 1) :=
    Nat.clog_mono_right 2 (detRPCMsgLen_le_clog m L f)
  have hFin_le : ((Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F)).card ≤ f := by
    have hsub : ((Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F)).image Subtype.val ⊆
        F := fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2
    calc ((Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F)).card
        = (((Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F)).image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ F.card := Finset.card_le_card hsub
      _ ≤ f := hF
  unfold detRPCQueryGenCost
  have hsum : ∑ e ∈ (Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F),
        (lchEncodeTimed (one_le_detRPCFieldExp m L f) p (detRPCMsgLen_le_alphabet hf hL)
          (detRPCEdgeMsg G L f e)).2 ≤
      f * ((2 * Nat.clog 2 (Nat.clog 2 (m + 1) + 1) + 3) * q) := by
    calc _ ≤ ∑ _e ∈ (Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F),
              (2 * Nat.clog 2 p + 3) * q :=
            Finset.sum_le_sum fun e _ ↦
              lchEncodeTimed_steps_le (one_le_detRPCFieldExp m L f) p _ _
      _ = ((Finset.univ : Finset (EdgeType G)).filter (fun e ↦ e.1 ∈ F)).card *
            ((2 * Nat.clog 2 p + 3) * q) := by
            simp only [Finset.sum_const, smul_eq_mul]
      _ ≤ f * ((2 * Nat.clog 2 (Nat.clog 2 (m + 1) + 1) + 3) * q) :=
            Nat.mul_le_mul hFin_le (Nat.mul_le_mul_right q (by omega))
  have h2 : q * (F.card + 1) ≤ f * (2 * q) := by
    have : F.card + 1 ≤ 2 * f := by omega
    calc q * (F.card + 1) ≤ q * (2 * f) := Nat.mul_le_mul_left q this
      _ = f * (2 * q) := by ring
  calc _ ≤ f * ((2 * Nat.clog 2 (Nat.clog 2 (m + 1) + 1) + 3) * q) + f * (2 * q) :=
        Nat.add_le_add hsum h2
    _ = f * (2 * Nat.clog 2 (Nat.clog 2 (m + 1) + 1) + 5) * q := by ring

omit [Fintype V] in
private def liftWalkDet {H₁ H₂ : SimpleGraph V} {a b : V} :
    ∀ (p : H₁.Walk a b), (∀ e ∈ p.edges, e ∈ H₂.edgeSet) → H₂.Walk a b
  | .nil, _ => .nil
  | .cons (u := u) (v := v) _ p', hp =>
    SimpleGraph.Walk.cons (show H₂.Adj u v from hp s(u, v) List.mem_cons_self)
      (liftWalkDet p' fun e he ↦ hp e (List.mem_cons_of_mem _ he))

omit [Fintype V] in
private theorem walkWeight_liftWalkDet {H₁ H₂ : SimpleGraph V} (w : V → V → ℝ≥0) {a b : V}
    (p : H₁.Walk a b) (hp : ∀ e ∈ p.edges, e ∈ H₂.edgeSet) :
    walkWeight w (liftWalkDet p hp) = walkWeight w p := by
  induction p with
  | nil => rfl
  | cons _ p' ih =>
    dsimp only [liftWalkDet]
    rw [walkWeight_cons, walkWeight_cons, ih]

/-- **Locality & Soundness of Karthik–Parter's Query Subfamily `𝒢_F`** (`main.tex:688-697`):
1. Every subgraph `G_{idx}` for `idx ∈ range (detRPCQueryIndices G L f hf hL F hF)` avoids all
   edges of `F`.
2. Whenever `(s, t, F)` has a replacement path on at most `L` edges, some `j : Fin q` satisfies
   `wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w s t =
      rdist G w s t F`. -/
theorem detRPC_queryIndices_sound (G : SimpleGraph V) (w : V → V → ℝ≥0) {L f : ℕ}
    (hf : 1 ≤ f) (hL : 2 ≤ L) (F : Finset (Sym2 V)) (hF : F.card ≤ f) :
    (∀ j : Fin (detRPCAlphabet (edgeCard G) L f),
      ∀ e ∈ F, e ∉ (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)).edgeSet) ∧
    (∀ s t : V,
      (∃ path : (deleteEdgeSet G F).Walk s t, IsReplacementPath G w F path ∧ path.length ≤ L) →
      ∃ j : Fin (detRPCAlphabet (edgeCard G) L f),
        wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w s t =
          rdist G w s t F) := by
  classical
  set m := edgeCard G
  set r := detRPCFieldExp m L f
  set q := detRPCAlphabet m L f
  set p := detRPCMsgLen m L f
  have hr : 1 ≤ r := one_le_detRPCFieldExp m L f
  have havoid : ∀ j : Fin q, ∀ e ∈ F,
      e ∉ (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)).edgeSet := by
    intro j e heF heSub
    rw [detRPCSubgraph, SimpleGraph.edgeSet_deleteEdges] at heSub
    obtain ⟨heG, hnot⟩ := heSub
    apply hnot
    refine ⟨heG, ?_⟩
    simp only [detRPCQueryIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨⟨e, heG⟩, heF, rfl⟩
  refine ⟨havoid, fun s t ⟨path, hrep, hlen⟩ ↦ ?_⟩
  let A : Finset (EdgeType G) := Finset.univ.filter fun e ↦ e.1 ∈ path.edges
  let B : Finset (EdgeType G) := Finset.univ.filter fun e ↦ e.1 ∈ F
  have hA_card : A.card ≤ L := by
    have hsub : A.image Subtype.val ⊆ path.edges.toFinset := fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact List.mem_toFinset.mpr (Finset.mem_filter.mp he).2
    calc A.card = (A.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ path.edges.toFinset.card := Finset.card_le_card hsub
      _ ≤ path.edges.length := List.toFinset_card_le _
      _ = path.length := SimpleGraph.Walk.length_edges path
      _ ≤ L := hlen
  have hB_card : B.card ≤ f := by
    have hsub : B.image Subtype.val ⊆ F := fun x hx ↦ by
      obtain ⟨e, he, rfl⟩ := Finset.mem_image.mp hx
      exact (Finset.mem_filter.mp he).2
    calc B.card = (B.image Subtype.val).card :=
          (Finset.card_image_of_injective _ Subtype.val_injective).symm
      _ ≤ F.card := Finset.card_le_card hsub
      _ ≤ f := hF
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro e heA heB
    have he_del : e.1 ∈ (deleteEdgeSet G F).edgeSet :=
      SimpleGraph.Walk.edges_subset_edgeSet path (Finset.mem_filter.mp heA).2
    have heF : e.1 ∈ F := (Finset.mem_filter.mp heB).2
    generalize e.1 = eVal at he_del heF
    induction eVal using Sym2.ind with
    | _ a b => exact (deleteEdgeSet_adj.mp he_del).2 heF
  -- Bad coordinates where some `e₁ ∈ A` collides with some `e₂ ∈ B`
  let badJ : Finset (Fin q) :=
    (A.product B).biUnion fun ab ↦
      Finset.univ.filter fun j : Fin q ↦
        detRPCHash G L f hf hL ab.1 j = detRPCHash G L f hf hL ab.2 j
  have hbad_lt : badJ.card < q := by
    have hpair_le : ∀ ab ∈ A.product B,
        (Finset.univ.filter fun j : Fin q ↦
          detRPCHash G L f hf hL ab.1 j = detRPCHash G L f hf hL ab.2 j).card ≤ p - 1 := by
      intro ab hab
      obtain ⟨ha, hb⟩ := Finset.mem_product.mp hab
      have hne_e : ab.1 ≠ ab.2 := fun heq ↦ Finset.disjoint_left.mp hdisj ha (heq ▸ hb)
      have hne_msg : detRPCEdgeMsg G L f ab.1 ≠ detRPCEdgeMsg G L f ab.2 :=
        fun h ↦ hne_e (detRPCEdgeMsg_injective G L f h)
      exact lchEncodeTimed_agree_le hr (detRPCMsgLen_le_alphabet hf hL) hne_msg
    calc badJ.card
        ≤ ∑ ab ∈ A.product B,
            (Finset.univ.filter fun j : Fin q ↦
              detRPCHash G L f hf hL ab.1 j = detRPCHash G L f hf hL ab.2 j).card :=
          Finset.card_biUnion_le
      _ ≤ ∑ _ab ∈ A.product B, (p - 1) := Finset.sum_le_sum hpair_le
      _ = A.card * B.card * (p - 1) := by simp [Finset.card_product]
      _ ≤ L * f * (p - 1) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul hA_card hB_card)
      _ = f * L * (p - 1) := by ring
      _ < q := detRPC_separation m L f
  have hex_good : ∃ j : Fin q, j ∉ badJ := by
    by_contra hall
    push Not at hall
    have hcard : q ≤ badJ.card := by
      have : (Finset.univ : Finset (Fin q)) ⊆ badJ := fun j _ ↦ hall j
      simpa using Finset.card_le_card this
    omega
  obtain ⟨j, hj_good⟩ := hex_good
  refine ⟨j, le_antisymm ?_
    (rdist_le_wdist_of_disjoint (detRPCSubgraph_le G L f hf hL _) (havoid j) s t)⟩
  have hwalk_in : ∀ e ∈ path.edges,
      e ∈ (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)).edgeSet := by
    intro e he
    have heG : e ∈ G.edgeSet :=
      SimpleGraph.edgeSet_mono (deleteEdgeSet_le G F)
        (SimpleGraph.Walk.edges_subset_edgeSet path he)
    rw [detRPCSubgraph, SimpleGraph.edgeSet_deleteEdges]
    refine ⟨heG, ?_⟩
    rintro ⟨_, hmemS⟩
    simp only [detRPCQueryIndices, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmemS
    obtain ⟨e₂, he₂F, hcoll⟩ := hmemS
    apply hj_good
    refine Finset.mem_biUnion.mpr ⟨(⟨e, heG⟩, e₂), Finset.mem_product.mpr
      ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he₂F⟩⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hcoll.symm⟩
  let path' : (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)).Walk s t :=
    liftWalkDet path hwalk_in
  calc wdist (detRPCSubgraph G L f hf hL (detRPCQueryIndices G L f hf hL F hF j)) w s t
      ≤ (walkWeight w path' : ℝ≥0∞) := wdist_le_walkWeight w path'
    _ = (walkWeight w path : ℝ≥0∞) := by rw [walkWeight_liftWalkDet]
    _ = rdist G w s t F :=
        (isShortestPath_iff.mp (isReplacementPath_iff.mp hrep)).trans
          (rdist_eq_wdist G w s t F).symm

/-- **Karthik–Parter (2021) Deterministic `(L, f)`-RPC Theorem** (`main.tex:683-687`):
`detRPCSubgraph G L f hf hL` is an `(L, f)`-replacement path covering of `(G, w)`. -/
theorem detRPC_isRPC (G : SimpleGraph V) (w : V → V → ℝ≥0) {L f : ℕ}
    (hf : 1 ≤ f) (hL : 2 ≤ L) :
    IsRPC G w L f (detRPCSubgraph G L f hf hL) := by
  rw [isRPC_iff]
  refine ⟨fun idx ↦ detRPCSubgraph_le G L f hf hL idx, fun s t F hF hshort ↦ ?_⟩
  obtain ⟨havoid, hcov⟩ := detRPC_queryIndices_sound G w hf hL F hF
  obtain ⟨j, hj⟩ := hcov s t hshort
  exact ⟨detRPCQueryIndices G L f hf hL F hF j, havoid j, hj⟩

end DeterministicRPC

end Papers.arxiv_2304_14184
