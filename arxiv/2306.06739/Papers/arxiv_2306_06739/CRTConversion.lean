module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ehud Aharoni, Nir Drucker, Eyal Kushnir,
   Ramy Masalha, Hayim Shaul, "Generating One-Hot Maps under Encryption", arXiv:2306.06739,
   https://arxiv.org/abs/2306.06739, DOI: https://doi.org/10.1007/978-3-031-34671-2_8. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_06739.Circuits
public import Papers.arxiv_2306_06739.Defs
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Nat.GCD.Basic
public import Mathlib.Data.Nat.Sqrt

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# One-Hot ↔ Numeric, Flat CRT, and Hierarchical CRT Conversions

This module formalizes Sections 3, 4.1, 4.2, 7 (CRT configurations), and Appendix B
(Example `ex:hier`) of Aharoni, Drucker, Kushnir, Masalha, and Shaul,
*Generating One-Hot Maps under Encryption* (`arXiv:2306.06739`):

* **Section 4.1 (One-hot to numeric)**: recovering `c a` via dot product `⟨c, o_a⟩` and its
  explicit `Cslib.Circuits.Circuit` with `n` multiplications and multiplicative depth `≤ 1`.
* **Section 4.2 (Flat CRT to one-hot)**: duplicating `k` pairwise-coprime sub-maps and taking
  their slot-wise product recovers `oneHot a` (including zero-padded embeddings `n ≤ ∏ m_j`),
  together with an explicit multiplication-tree circuit of `n * (k - 1)` multiplications and
  multiplicative depth `≤ Nat.clog 2 k`.
* **Sections 3 & 4.2 (Hierarchical CRT)**: recursive `⌈√n⌉` vs `⌈√n⌉ + 1` coprime splitting,
  general `HierCRTTree` encoding and decoding correctness (`HierCRTTree.decode_encode`), and
  full verification of the paper's examples (`n = 30, a = 17`; `n = 100`; `n = 10,000, a = 5,678`
  in Appendix B Example `ex:hier`, noting the `a₁₂`/`a₂₁` display swap in `main.tex:861-862`).
-/

public section

namespace Papers.arxiv_2306_06739

open Cslib.Circuits

/-! ### Section 4.1: From one-hot to numeric representation -/

/-- Converting a one-hot map `o` for category values `cat : Fin n → R` to its numeric value
via the dot product `⟨cat, o⟩` (Section 4.1, `main.tex:416-417`). -/
def oneHotToNumeric {R : Type*} [AddCommMonoid R] [Mul R] {n : ℕ}
    (cat : Fin n → R) (o : Fin n → R) : R :=
  dotProduct cat o

/-- `oneHotToNumeric` recovers `cat a` from `oneHot a`. -/
theorem oneHotToNumeric_oneHot {R : Type*} [Semiring R] {n : ℕ}
    (cat : Fin n → R) (a : Fin n) :
    oneHotToNumeric cat (oneHot a) = cat a :=
  dotProduct_oneHot_right cat a

/-- For canonical indices `cat i = i`, `oneHotToNumeric` recovers `(a : R)`. -/
theorem oneHotToNumeric_index {R : Type*} [Semiring R] {n : ℕ} (a : Fin n) :
    oneHotToNumeric (fun i : Fin n => (i.val : R)) (oneHot a) = (a.val : R) :=
  dotProduct_oneHot_right (fun i : Fin n => (i.val : R)) a

/-- Arithmetic circuit for Section 4.1 (`oneHotToNumeric`), taking encrypted category values `cat`
and one-hot map `o` (`n + n` inputs, `1` output): uses `n` multiplications and multiplicative
depth `≤ 1`. -/
def oneHotToNumericCircuit (F : Type*) [Zero F] (n : ℕ) :
    Circuit (arithSignature F) (n + n) 1 :=
  dotProductCircuit F n

/-- `oneHotToNumericCircuit` evaluates to `oneHotToNumeric cat o`. -/
theorem oneHotToNumericCircuit_eval {F : Type*} [CommSemiring F] (n : ℕ)
    (cat o : Fin n → F) (j : Fin 1) :
    (oneHotToNumericCircuit F n).eval (arithInterpretation F) (Fin.append cat o) j =
      oneHotToNumeric cat o :=
  dotProductCircuit_eval n cat o j

/-- `oneHotToNumericCircuit` uses `n` multiplications (`main.tex:417`). -/
theorem mulCount_oneHotToNumericCircuit (F : Type*) [Zero F] (n : ℕ) :
    mulCount (oneHotToNumericCircuit F n) = n :=
  mulCount_dotProductCircuit F n

/-- `oneHotToNumericCircuit` has multiplicative depth `≤ 1` (`main.tex:417`). -/
theorem mulDepth_oneHotToNumericCircuit_le (F : Type*) [Zero F] (n : ℕ) :
    mulDepth (oneHotToNumericCircuit F n) ≤ 1 :=
  mulDepth_dotProductCircuit_le F n

/-- Exact HE correctness of `oneHotToNumericCircuit`: decrypting the homomorphic evaluation on
encrypted `cat` and encrypted `oneHot a` yields `cat a`. -/
theorem oneHotToNumericCircuit_exactHE {R₁ R₂ : Type*} [CommSemiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) {n : ℕ} (cat : Fin n → R₁) (a : Fin n) (j : Fin 1) :
    he.dec ((oneHotToNumericCircuit R₁ n).eval (arithInterpretationWith R₁ he.enc)
      (he.enc ∘ Fin.append cat (oneHot a)) j) = cat a := by
  have h := congrFun (he.dec_eval_circuit (oneHotToNumericCircuit R₁ n)
    (Fin.append cat (oneHot a))) j
  simp only [Function.comp_apply, oneHotToNumericCircuit_eval, oneHotToNumeric_oneHot] at h
  exact h

/-! ### Section 4.2: From CRT representation to one-hot maps -/

/-- The `j`-th CRT one-hot sub-map `o_{a, j}` of length `m j`, having `1` at `a % m j`
(Section 3, `main.tex:402`). -/
def crtSubMap {R : Type*} [Zero R] [One R] {k : ℕ}
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (a : ℕ) (j : Fin k) : Fin (m j) → R :=
  oneHot ⟨a % m j, Nat.mod_lt a (hm j)⟩

/-- Evaluation formula for `crtSubMap`. -/
theorem crtSubMap_eq_oneHot {R : Type*} [Zero R] [One R] {k : ℕ}
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (a : ℕ) (j : Fin k) :
    crtSubMap (R := R) m hm a j = oneHot ⟨a % m j, Nat.mod_lt a (hm j)⟩ := by
  rfl

/-- Periodic duplication of a length-`mj` sub-map to `n` slots: `o^d[i] = sub[i % mj]`
(Section 4.2, `main.tex:420`). -/
def crtDuplicate {R : Type*} (n mj : ℕ) (hmj : 0 < mj) (sub : Fin mj → R) : Fin n → R :=
  fun i => sub ⟨i.val % mj, Nat.mod_lt i.val hmj⟩

/-- Slot evaluation formula for `crtDuplicate`. -/
theorem crtDuplicate_apply {R : Type*} (n mj : ℕ) (hmj : 0 < mj) (sub : Fin mj → R) (i : Fin n) :
    crtDuplicate n mj hmj sub i = sub ⟨i.val % mj, Nat.mod_lt i.val hmj⟩ := by
  rfl

/-- Slot-wise product of duplicated CRT sub-maps: `o[i] = ∏_{j} o^d_j[i]`
(Section 4.2, `main.tex:421-423`). -/
def crtToOneHot {R : Type*} [CommMonoid R] {k : ℕ} (n : ℕ)
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (subs : (j : Fin k) → Fin (m j) → R) : Fin n → R :=
  fun i => ∏ j : Fin k, crtDuplicate n (m j) (hm j) (subs j) i

/-- Slot evaluation formula for `crtToOneHot`. -/
theorem crtToOneHot_apply {R : Type*} [CommMonoid R] {k : ℕ} (n : ℕ)
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j) (subs : (j : Fin k) → Fin (m j) → R) (i : Fin n) :
    crtToOneHot n m hm subs i = ∏ j : Fin k, crtDuplicate n (m j) (hm j) (subs j) i := by
  rfl

/-- Total number of CRT sub-map slots `∑_j m j` (Section 3, `main.tex:402`). -/
def crtSlotCount {k : ℕ} (m : Fin k → ℕ) : ℕ :=
  ∑ j : Fin k, m j

private theorem coprime_prod_right {ι : Type*} (s : Finset ι) (m : ι → ℕ) (x : ℕ)
    (h : ∀ j ∈ s, x.Coprime (m j)) : x.Coprime (∏ j ∈ s, m j) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.prod_empty]
    exact Nat.coprime_one_right x
  | insert y s hy ih =>
    rw [Finset.prod_insert hy]
    exact (h y (Finset.mem_insert_self y s)).mul_right
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

/-- Pairwise coprime Chinese Remainder congruence lemma over a `Finset`: if `a ≡ b [MOD m j]`
for every `j ∈ s` and the moduli are pairwise coprime on `s`, then `a ≡ b [MOD ∏ j ∈ s, m j]`. -/
theorem modEq_prod_of_pairwise_coprime {ι : Type*}
    (s : Finset ι) (m : ι → ℕ)
    (hcop : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j))
    {a b : ℕ} (hmod : ∀ j ∈ s, a ≡ b [MOD m j]) :
    a ≡ b [MOD ∏ j ∈ s, m j] := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    exact Nat.modEq_one
  | insert x s hx ih =>
    rw [Finset.prod_insert hx]
    have hcop_s : (s : Set ι).Pairwise fun i j => (m i).Coprime (m j) :=
      hcop.mono (by intro y hy; exact Finset.mem_insert_of_mem hy)
    have hmod_s : a ≡ b [MOD ∏ j ∈ s, m j] :=
      ih hcop_s fun j hj => hmod j (Finset.mem_insert_of_mem hj)
    have hmod_x : a ≡ b [MOD m x] := hmod x (Finset.mem_insert_self x s)
    have hcop_x : (m x).Coprime (∏ j ∈ s, m j) :=
      coprime_prod_right s m (m x) fun j hj =>
        hcop (Finset.mem_insert_self x s) (Finset.mem_insert_of_mem hj) (fun heq => hx (heq ▸ hj))
    exact (Nat.modEq_and_modEq_iff_modEq_mul hcop_x).mp ⟨hmod_x, hmod_s⟩

/-- CRT uniqueness on `[0, ∏ m_j)`: if `a, b < ∏ m_j` have identical remainders modulo every
pairwise-coprime modulus `m j`, then `a = b`. -/
theorem eq_of_mod_eq_pairwise_coprime {k : ℕ} (m : Fin k → ℕ)
    (hcop : Pairwise fun i j => (m i).Coprime (m j))
    {a b : ℕ} (ha : a < ∏ j : Fin k, m j) (hb : b < ∏ j : Fin k, m j)
    (hmod : ∀ j : Fin k, a % m j = b % m j) : a = b := by
  have hM : a ≡ b [MOD ∏ j : Fin k, m j] :=
    modEq_prod_of_pairwise_coprime Finset.univ m
      (fun i _ j _ hij => hcop hij) (fun j _ => hmod j)
  rw [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hM
  exact hM

/-- Main correctness theorem for Section 4.2 (`main.tex:419-424`): given pairwise coprime positive
moduli `m : Fin k → ℕ` with `n ≤ ∏ j, m j`, duplicating each CRT sub-map `crtSubMap m hm a`
to length `n` and multiplying slot-wise recovers `oneHot a` over any `CommSemiring R`. -/
theorem crtToOneHot_eq_oneHot {R : Type*} [CommSemiring R] {k n : ℕ}
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j)
    (hcop : Pairwise fun i j => (m i).Coprime (m j))
    (hn : n ≤ ∏ j : Fin k, m j) (a : Fin n) :
    crtToOneHot (R := R) n m hm (crtSubMap m hm a.val) = oneHot a := by
  funext i
  rw [crtToOneHot, oneHot_apply]
  by_cases hia : i = a
  · simp only [hia, ↓reduceIte]
    refine Finset.prod_eq_one fun j _ => ?_
    simp only [crtDuplicate, crtSubMap, oneHot_self]
  · simp only [hia, ↓reduceIte]
    have hneq_val : i.val ≠ a.val := fun h => hia (Fin.ext h)
    have hex : ∃ j : Fin k, i.val % m j ≠ a.val % m j := by
      by_contra hall
      push Not at hall
      exact hneq_val (eq_of_mod_eq_pairwise_coprime m hcop
        (lt_of_lt_of_le i.isLt hn) (lt_of_lt_of_le a.isLt hn) hall)
    rcases hex with ⟨j₀, hj₀⟩
    refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
    simp only [crtDuplicate, crtSubMap]
    refine oneHot_ne ?_
    intro heq
    exact hj₀ (congrArg Fin.val heq)

/-- Zero-padded CRT embedding (Section 3, `main.tex:404`): when `n < M = ∏ m_j` and `a < n`,
constructing the `M`-slot CRT product map puts `1` at `a` and `0` in every extra slot
`n ≤ i < M`. -/
theorem crtToOneHot_embed_extra_zero {R : Type*} [CommSemiring R] {k n : ℕ}
    (m : Fin k → ℕ) (hm : ∀ j, 0 < m j)
    (hcop : Pairwise fun i j => (m i).Coprime (m j))
    (hn : n ≤ ∏ j : Fin k, m j) (a : Fin n)
    (i : Fin (∏ j : Fin k, m j)) (hi : n ≤ i.val) :
    crtToOneHot (R := R) (∏ j : Fin k, m j) m hm (crtSubMap m hm a.val) i = 0 := by
  let a' : Fin (∏ j : Fin k, m j) := ⟨a.val, lt_of_lt_of_le a.isLt hn⟩
  have h := congrFun (crtToOneHot_eq_oneHot (R := R) m hm hcop le_rfl a') i
  rw [h]
  refine oneHot_ne ?_
  intro heq
  have hv := congrArg Fin.val heq
  dsimp only [a'] at hv
  omega

/-- Arithmetic circuit for Section 4.2 (`crtToOneHot`), taking `n * k` inputs representing the `k`
duplicated `n`-slot vectors (slot `i`, factor `j` at input index `i * k + j`) and outputting the
`n`-slot product map using `n` parallel balanced multiplication trees. -/
def crtToOneHotCircuit (F : Type*) [One F] (n k : ℕ) :
    Circuit (arithSignature F) (n * k) n :=
  let rec go : (r : ℕ) → r ≤ n → Circuit (arithSignature F) (n * k) r
    | 0, _ => Circuit.wiring (arithSignature F) Fin.elim0
    | r + 1, hr =>
      let prev := go r (Nat.le_of_succ_le hr)
      let one := (prodTreeCircuit F k).mapInputs fun j : Fin k =>
        ⟨r * k + j.val, by
          have h1 : (r + 1) * k ≤ n * k := Nat.mul_le_mul_right k hr
          have h2 : r * k + j.val < (r + 1) * k := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1⟩
      prev.append one
  go n le_rfl

/-- Evaluation of `crtToOneHotCircuit`: slot `i` outputs `∏ j : Fin k, dup i j`. -/
theorem crtToOneHotCircuit_eval {F : Type*} [CommSemiring F] (n k : ℕ)
    (x : Fin (n * k) → F) (i : Fin n) :
    (crtToOneHotCircuit F n k).eval (arithInterpretation F) x i =
      ∏ j : Fin k, x ⟨i.val * k + j.val, by
        have h1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k i.isLt
        have h2 : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.add_mul, one_mul]; omega
        exact lt_of_lt_of_le h2 h1⟩ := by
  suffices ∀ (r : ℕ) (hr : r ≤ n) (i : Fin r),
      (crtToOneHotCircuit.go F n k r hr).eval (arithInterpretation F) x i =
        ∏ j : Fin k, x ⟨i.val * k + j.val, by
          have h1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k (lt_of_lt_of_le i.isLt hr)
          have h2 : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1⟩ from
    this n le_rfl i
  intro r
  induction r with
  | zero => intro _ i; exact Fin.elim0 i
  | succ r ih =>
    intro hr i
    simp only [crtToOneHotCircuit.go, Circuit.eval_append, Circuit.eval_mapInputs]
    refine Fin.lastCases ?_ (fun i' => ?_) i
    · have h1 : (Fin.last r : Fin (r + 1)) = Fin.natAdd r (0 : Fin 1) := by ext; simp
      rw [h1, Fin.append_right, prodTreeCircuit_eval]
      simp only [Function.comp_apply, Fin.val_natAdd, Fin.val_zero, add_zero]
    · have h2 : i'.castSucc = Fin.castAdd 1 i' := rfl
      rw [h2, Fin.append_left]
      exact ih (Nat.le_of_succ_le hr) i'

/-- Exact multiplication count of `crtToOneHotCircuit F n k`: `n * (k - 1)` (hence `≤ n * k`,
matching Section 4.2, `main.tex:424`). -/
theorem mulCount_crtToOneHotCircuit (F : Type*) [One F] (n k : ℕ) :
    mulCount (crtToOneHotCircuit F n k) = n * (k - 1) := by
  suffices ∀ (r : ℕ) (hr : r ≤ n), mulCount (crtToOneHotCircuit.go F n k r hr) = r * (k - 1) from
    this n le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    simp only [crtToOneHotCircuit.go, mulCount_wiring, zero_mul]
  | succ r ih =>
    intro hr
    simp only [crtToOneHotCircuit.go, mulCount_append, mulCount_mapInputs,
      mulCount_prodTreeCircuit, ih (Nat.le_of_succ_le hr), Nat.add_mul, one_mul]

/-- Upper bound `mulCount (crtToOneHotCircuit F n k) ≤ n * k` (`main.tex:424`). -/
theorem mulCount_crtToOneHotCircuit_le (F : Type*) [One F] (n k : ℕ) :
    mulCount (crtToOneHotCircuit F n k) ≤ n * k := by
  rw [mulCount_crtToOneHotCircuit]
  exact Nat.mul_le_mul_left n (Nat.sub_le k 1)

/-- Multiplicative depth of `crtToOneHotCircuit F n k` is at most `Nat.clog 2 k`
(Section 4.2, `main.tex:424`). -/
theorem mulDepth_crtToOneHotCircuit_le (F : Type*) [One F] (n k : ℕ) :
    mulDepth (crtToOneHotCircuit F n k) ≤ Nat.clog 2 k := by
  suffices ∀ (r : ℕ) (hr : r ≤ n),
      mulDepth (crtToOneHotCircuit.go F n k r hr) ≤ Nat.clog 2 k from
    this n le_rfl
  intro r
  induction r with
  | zero =>
    intro _
    simp only [crtToOneHotCircuit.go, mulDepth_wiring, Nat.zero_le]
  | succ r ih =>
    intro hr
    rw [crtToOneHotCircuit.go]
    have h1 := mulDepth_append_le (crtToOneHotCircuit.go F n k r (Nat.le_of_succ_le hr))
      ((prodTreeCircuit F k).mapInputs fun j : Fin k =>
        ⟨r * k + j.val, by
          have h1 : (r + 1) * k ≤ n * k := Nat.mul_le_mul_right k hr
          have h2 : r * k + j.val < (r + 1) * k := by rw [Nat.add_mul, one_mul]; omega
          exact lt_of_lt_of_le h2 h1⟩)
    rw [mulDepth_mapInputs] at h1
    exact h1.trans (max_le (ih (Nat.le_of_succ_le hr)) (mulDepth_prodTreeCircuit_le F k))

/-- Exact HE correctness of `crtToOneHotCircuit`: evaluating homomorphically on encrypted
duplicated CRT sub-maps and decrypting recovers `oneHot a`. -/
theorem crtToOneHotCircuit_exactHE {R₁ R₂ : Type*} [CommSemiring R₁] [Semiring R₂]
    (he : ExactHE R₁ R₂) {k n : ℕ} (m : Fin k → ℕ) (hm : ∀ j, 0 < m j)
    (hcop : Pairwise fun i j => (m i).Coprime (m j))
    (hn : n ≤ ∏ j : Fin k, m j) (a : Fin n) (hk : 0 < k) :
    let dupFlat : Fin (n * k) → R₁ := fun idx =>
      crtDuplicate n (m ⟨idx.val % k, Nat.mod_lt _ hk⟩) (hm _)
        (crtSubMap m hm a.val ⟨idx.val % k, Nat.mod_lt _ hk⟩)
        ⟨idx.val / k, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (mul_comm n k))⟩
    he.dec ∘ (crtToOneHotCircuit R₁ n k).eval (arithInterpretationWith R₁ he.enc)
      (he.enc ∘ dupFlat) = oneHot a := by
  intro dupFlat
  rw [he.dec_eval_circuit]
  funext i
  rw [crtToOneHotCircuit_eval]
  have hcrt := congrFun (crtToOneHot_eq_oneHot (R := R₁) m hm hcop hn a) i
  rw [← hcrt, crtToOneHot]
  refine Finset.prod_congr rfl fun j _ => ?_
  have hmod : (i.val * k + j.val) % k = j.val := Nat.mul_add_mod_of_lt j.isLt
  have hdiv : (i.val * k + j.val) / k = i.val := by
    rw [mul_comm i.val k, Nat.mul_add_div hk, Nat.div_eq_of_lt j.isLt, add_zero]
  have hj_eq : (⟨(i.val * k + j.val) % k, Nat.mod_lt _ hk⟩ : Fin k) = j := Fin.ext hmod
  have hlt_nk : i.val * k + j.val < n * k := by
    have h1 : (i.val + 1) * k ≤ n * k := Nat.mul_le_mul_right k i.isLt
    have h2 : i.val * k + j.val < (i.val + 1) * k := by rw [Nat.add_mul, one_mul]; omega
    exact lt_of_lt_of_le h2 h1
  have hi_eq : (⟨(i.val * k + j.val) / k,
      Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq hlt_nk (mul_comm n k))⟩ : Fin n) = i :=
    Fin.ext hdiv
  dsimp only [dupFlat]
  rw [hi_eq]
  exact congrArg (fun j' : Fin k => crtDuplicate n (m j') (hm j') (crtSubMap m hm a.val j') i) hj_eq

/-! ### Sections 3 & 4.2: Hierarchical CRT representation -/

/-- Exact integer ceiling square root `⌈√n⌉` on `ℕ` (Section 3, `main.tex:406`):
`0` for `n = 0`, and `Nat.sqrt (n - 1) + 1` for `n ≥ 1`. -/
def ceilSqrt (n : ℕ) : ℕ :=
  if n = 0 then 0 else Nat.sqrt (n - 1) + 1

/-- For `n ≥ 1`, `n ≤ (ceilSqrt n) ^ 2` and `(ceilSqrt n - 1) ^ 2 < n`. -/
theorem ceilSqrt_spec {n : ℕ} (hn : 0 < n) :
    (ceilSqrt n - 1) * (ceilSqrt n - 1) < n ∧ n ≤ ceilSqrt n * ceilSqrt n := by
  have hne : n ≠ 0 := Nat.ne_of_gt hn
  simp only [ceilSqrt, hne, ↓reduceIte, Nat.add_sub_cancel]
  constructor
  · have h1 : Nat.sqrt (n - 1) * Nat.sqrt (n - 1) ≤ n - 1 := Nat.sqrt_le (n - 1)
    omega
  · have h2 : n - 1 < (Nat.sqrt (n - 1) + 1) * (Nat.sqrt (n - 1) + 1) :=
      Nat.lt_succ_sqrt (n - 1)
    omega

/-- `ceilSqrt n` is positive whenever `n > 0`. -/
theorem ceilSqrt_pos {n : ℕ} (hn : 0 < n) : 0 < ceilSqrt n := by
  simp only [ceilSqrt, Nat.ne_of_gt hn, ↓reduceIte]
  exact Nat.succ_pos _

/-- For every `n`, `n ≤ ceilSqrt n * (ceilSqrt n + 1)` (`main.tex:406`). -/
theorem le_ceilSqrt_mul_succ (n : ℕ) : n ≤ ceilSqrt n * (ceilSqrt n + 1) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact Nat.zero_le _
  · have h := (ceilSqrt_spec hn).2
    exact h.trans (Nat.mul_le_mul_left _ (Nat.le_succ _))

/-- Characterization of `ceilSqrt n = k` for `n > 0` via `(k - 1)^2 < n ≤ k^2`. -/
theorem ceilSqrt_eq_of_sq {n k : ℕ} (hk : 0 < k)
    (hlo : (k - 1) * (k - 1) < n) (hhi : n ≤ k * k) : ceilSqrt n = k := by
  have hn : 0 < n := lt_of_le_of_lt (Nat.zero_le _) hlo
  have hspec := ceilSqrt_spec hn
  have h1 : ceilSqrt n ≤ k := by
    by_contra hgt
    push Not at hgt
    have hle : k ≤ ceilSqrt n - 1 := by omega
    have hsq : k * k ≤ (ceilSqrt n - 1) * (ceilSqrt n - 1) := Nat.mul_le_mul hle hle
    omega
  have h2 : k ≤ ceilSqrt n := by
    by_contra hlt
    push Not at hlt
    have hle : ceilSqrt n ≤ k - 1 := by omega
    have hsq : ceilSqrt n * ceilSqrt n ≤ (k - 1) * (k - 1) := Nat.mul_le_mul hle hle
    omega
  omega

/-- Consecutive integers `ceilSqrt n` and `ceilSqrt n + 1` are always coprime
("Clearly, `n₁` and `n₂` are coprime", Section 3, `main.tex:406`). -/
theorem coprime_ceilSqrt_succ (n : ℕ) : (ceilSqrt n).Coprime (ceilSqrt n + 1) :=
  Nat.coprime_self_add_right.mpr (Nat.coprime_one_right _)

/-- A hierarchical CRT decomposition tree (Sections 3 & 4.2, `main.tex:406,448`): each leaf
stores a base modulus and each internal node splits a range `bound` across two coprime child
trees. -/
inductive HierCRTTree : Type
  /-- Base leaf encoding categories in `[bound]` directly as a one-hot map. -/
  | leaf (bound : ℕ)
  /-- Internal CRT split node combining two coprime child trees. -/
  | node (bound : ℕ) (left right : HierCRTTree)

/-- The top-level range `n` represented by a `HierCRTTree`. -/
def HierCRTTree.bound : HierCRTTree → ℕ
  | .leaf n => n
  | .node n _ _ => n

/-- Validity of a `HierCRTTree`: all bounds are positive and every internal split has coprime
child bounds whose product covers the parent bound. -/
def HierCRTTree.Valid : HierCRTTree → Prop
  | .leaf n => 0 < n
  | .node n l r =>
      0 < n ∧ l.Valid ∧ r.Valid ∧ l.bound.Coprime r.bound ∧ n ≤ l.bound * r.bound

/-- Every valid `HierCRTTree` has positive top-level bound. -/
theorem HierCRTTree.Valid.bound_pos {t : HierCRTTree} (hv : t.Valid) : 0 < t.bound := by
  cases t with
  | leaf n => exact hv
  | node n l r => exact hv.1

/-- Total number of transmitted one-hot slots (sum of all leaf bounds). -/
def HierCRTTree.slotCount : HierCRTTree → ℕ
  | .leaf n => n
  | .node _ l r => l.slotCount + r.slotCount

/-- The client-side hierarchical CRT payload type: a binary tree of leaf one-hot maps. -/
@[expose] def HierCRTTree.Payload (R : Type*) : HierCRTTree → Type _
  | .leaf n => Fin n → R
  | .node _ l r => l.Payload R × r.Payload R

/-- Client encoding of `a : ℕ` into leaf one-hot maps along a valid `HierCRTTree`. -/
def HierCRTTree.encode {R : Type*} [Zero R] [One R] :
    (t : HierCRTTree) → t.Valid → ℕ → t.Payload R
  | .leaf n, hv, a => oneHot ⟨a % n, Nat.mod_lt a hv⟩
  | .node _ l r, hv, a =>
      (l.encode hv.2.1 (a % l.bound), r.encode hv.2.2.1 (a % r.bound))

/-- Server decoding of a hierarchical CRT payload back into an `n`-slot one-hot map by
recursively duplicating and multiplying child one-hot maps (`main.tex:448`). -/
def HierCRTTree.decode {R : Type*} [Mul R] :
    (t : HierCRTTree) → t.Valid → t.Payload R → Fin t.bound → R
  | .leaf _, _, o => o
  | .node n l r, hv, (pl, pr) =>
      let ol := l.decode hv.2.1 pl
      let or_ := r.decode hv.2.2.1 pr
      fun i =>
        crtDuplicate n l.bound hv.2.1.bound_pos ol i *
          crtDuplicate n r.bound hv.2.2.1.bound_pos or_ i

/-- Main correctness theorem for Hierarchical CRT (`main.tex:406,448`): for every valid
`HierCRTTree` `t` and every `a : Fin t.bound`, recursive CRT expansion `t.decode (t.encode a)`
recovers `oneHot a` exactly over any `CommSemiring R`. -/
theorem HierCRTTree.decode_encode {R : Type*} [CommSemiring R] :
    ∀ (t : HierCRTTree) (hv : t.Valid) (a : Fin t.bound),
      t.decode hv (t.encode (R := R) hv a.val) = oneHot a
  | .leaf n, hv, a => by
    simp only [HierCRTTree.decode, HierCRTTree.encode]
    have hmod : (⟨a.val % n, Nat.mod_lt a.val hv⟩ : Fin n) = a := Fin.ext (Nat.mod_eq_of_lt a.isLt)
    rw [hmod]
    rfl
  | .node n l r, hv, a => by
    have ihl := HierCRTTree.decode_encode (R := R) l hv.2.1
      ⟨a.val % l.bound, Nat.mod_lt a.val hv.2.1.bound_pos⟩
    have ihr := HierCRTTree.decode_encode (R := R) r hv.2.2.1
      ⟨a.val % r.bound, Nat.mod_lt a.val hv.2.2.1.bound_pos⟩
    funext i
    simp only [HierCRTTree.decode, HierCRTTree.encode, ihl, ihr, crtDuplicate, oneHot_apply]
    by_cases hia : i = a
    · subst hia
      simp only [↓reduceIte, mul_one]
    · simp only [hia, ↓reduceIte]
      have hne_val : i.val ≠ a.val := fun h => hia (Fin.ext h)
      have hcop : l.bound.Coprime r.bound := hv.2.2.2.1
      have hle : n ≤ l.bound * r.bound := hv.2.2.2.2
      by_cases h1 : (⟨i.val % l.bound, Nat.mod_lt i.val hv.2.1.bound_pos⟩ : Fin l.bound) =
          ⟨a.val % l.bound, Nat.mod_lt a.val hv.2.1.bound_pos⟩
      · by_cases h2 : (⟨i.val % r.bound, Nat.mod_lt i.val hv.2.2.1.bound_pos⟩ : Fin r.bound) =
            ⟨a.val % r.bound, Nat.mod_lt a.val hv.2.2.1.bound_pos⟩
        · exfalso
          have hm1 : i.val ≡ a.val [MOD l.bound] := congrArg Fin.val h1
          have hm2 : i.val ≡ a.val [MOD r.bound] := congrArg Fin.val h2
          have hprod : i.val ≡ a.val [MOD l.bound * r.bound] :=
            (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
          rw [Nat.ModEq, Nat.mod_eq_of_lt (lt_of_lt_of_le i.isLt hle),
            Nat.mod_eq_of_lt (lt_of_lt_of_le a.isLt hle)] at hprod
          exact hne_val hprod
        · simp only [h1, h2, ↓reduceIte, mul_zero]
      · simp only [h1, ↓reduceIte, zero_mul]

/-- Canonical `⌈√n⌉` vs `⌈√n⌉ + 1` recursive hierarchical CRT tree of depth `levels`
(Section 3, `main.tex:406`). -/
def HierCRTTree.ofCeilSqrt : ℕ → ℕ → HierCRTTree
  | 0, n => .leaf n
  | levels + 1, n =>
      .node n (ofCeilSqrt levels (ceilSqrt n)) (ofCeilSqrt levels (ceilSqrt n + 1))

/-- The top-level bound of `HierCRTTree.ofCeilSqrt levels n` is `n`. -/
@[simp] theorem HierCRTTree.bound_ofCeilSqrt (levels n : ℕ) :
    (HierCRTTree.ofCeilSqrt levels n).bound = n := by
  cases levels <;> rfl

/-- `HierCRTTree.ofCeilSqrt levels n` is valid for every `n > 0` and every depth `levels`. -/
theorem HierCRTTree.valid_ofCeilSqrt :
    ∀ (levels n : ℕ), 0 < n → (HierCRTTree.ofCeilSqrt levels n).Valid
  | 0, n, hn => hn
  | levels + 1, n, hn => by
    refine ⟨hn, valid_ofCeilSqrt levels (ceilSqrt n) (ceilSqrt_pos hn),
      valid_ofCeilSqrt levels (ceilSqrt n + 1) (Nat.succ_pos _), ?_, ?_⟩
    · rw [bound_ofCeilSqrt, bound_ofCeilSqrt]
      exact coprime_ceilSqrt_succ n
    · rw [bound_ofCeilSqrt, bound_ofCeilSqrt]
      exact le_ceilSqrt_mul_succ n

/-! ### Concrete paper examples (Sections 4.2, 7, and Appendix B) -/

/-- Section 4.2 Example (`main.tex:426-446`): `n = 2 * 3 * 5 = 30`, `a = 17`, `slotCount = 10`,
sub-maps `(0, 1)`, `(0, 0, 1)`, `(0, 0, 1, 0, 0)`, and exact reconstruction of `oneHot 17`. -/
theorem example_crt_30_17 :
    let m : Fin 3 → ℕ := ![2, 3, 5]
    let hm : ∀ j, 0 < m j := fun j => by fin_cases j <;> decide
    crtSlotCount m = 10 ∧
      (∏ j : Fin 3, m j) = 30 ∧
      crtSubMap (R := ℕ) m hm 17 0 = ![0, 1] ∧
      crtSubMap (R := ℕ) m hm 17 1 = ![0, 0, 1] ∧
      crtSubMap (R := ℕ) m hm 17 2 = ![0, 0, 1, 0, 0] ∧
      crtToOneHot (R := ℕ) 30 m hm (crtSubMap m hm 17) = oneHot ⟨17, by decide⟩ := by
  intro m hm
  have hcop : Pairwise fun i j : Fin 3 => (m i).Coprime (m j) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  have hprod : (∏ j : Fin 3, m j) = 30 := by decide
  refine ⟨by decide, hprod, ?_, ?_, ?_, ?_⟩
  · funext i; change oneHot (R := ℕ) ⟨17 % 2, by decide⟩ i = ![0, 1] i
    fin_cases i <;> simp only [oneHot_apply] <;> decide
  · funext i; change oneHot (R := ℕ) ⟨17 % 3, by decide⟩ i = ![0, 0, 1] i
    fin_cases i <;> simp only [oneHot_apply] <;> decide
  · funext i; change oneHot (R := ℕ) ⟨17 % 5, by decide⟩ i = ![0, 0, 1, 0, 0] i
    fin_cases i <;> simp only [oneHot_apply] <;> decide
  · exact crtToOneHot_eq_oneHot (R := ℕ) m hm hcop (le_of_eq hprod.symm) ⟨17, by decide⟩

/-- Section 3 & Section 7 CRT embeddings (`main.tex:404,674`):
`100 ≤ 3 * 5 * 7 = 105` (15 slots) and `10000 ≤ 2 * 5 * 7 * 11 * 13 = 10010` (38 slots),
both pairwise coprime with exact recovery of `oneHot a`. -/
theorem example_crt_100_and_10000 :
    let m100 : Fin 3 → ℕ := ![3, 5, 7]
    let m10k : Fin 5 → ℕ := ![2, 5, 7, 11, 13]
    crtSlotCount m100 = 15 ∧ 100 ≤ ∏ j : Fin 3, m100 j ∧
      (Pairwise fun i j : Fin 3 => (m100 i).Coprime (m100 j)) ∧
      crtSlotCount m10k = 38 ∧ 10000 ≤ ∏ j : Fin 5, m10k j ∧
      (Pairwise fun i j : Fin 5 => (m10k i).Coprime (m10k j)) := by
  intro m100 m10k
  refine ⟨by decide, by decide, ?_, by decide, by decide, ?_⟩
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide
  · intro i j hij; fin_cases i <;> fin_cases j <;> first | exact absurd rfl hij | decide

/-- Appendix B Example `ex:hier` (`main.tex:850-871`): `n = 10,000`, `a = 5,678`, 3-level
`ceilSqrt` hierarchy has `m₁ = 201`, `m₂ = 44`, `m₃ = 36 < 38` slots, exact intermediate residues
`a₁ = 78`, `a₂ = 22`, `a₁₁ = 8`, `a₁₂ = 78 % 11 = 1`, `a₂₁ = 22 % 11 = 0`, `a₂₂ = 10` (noting
that `main.tex:861-862` swaps the display of `a₁₂` and `a₂₁` while keeping the correct leaf
residues `[0, 3, 1, 1]` and `[0, 0, 2, 0]`), and exact reconstruction `decode (encode 5678) =
oneHot 5678`. -/
theorem example_hier_10000_5678 :
    let t := HierCRTTree.ofCeilSqrt 3 10000
    have hv : t.Valid := HierCRTTree.valid_ofCeilSqrt 3 10000 (by decide)
    t.slotCount = 36 ∧
      (HierCRTTree.ofCeilSqrt 1 10000).slotCount = 201 ∧
      (HierCRTTree.ofCeilSqrt 2 10000).slotCount = 44 ∧
      5678 % 100 = 78 ∧ 5678 % 101 = 22 ∧
      78 % 10 = 8 ∧ 78 % 11 = 1 ∧ 22 % 11 = 0 ∧ 22 % 12 = 10 ∧
      8 % 4 = 0 ∧ 8 % 5 = 3 ∧ 1 % 4 = 1 ∧ 1 % 5 = 1 ∧
      0 % 4 = 0 ∧ 0 % 5 = 0 ∧ 10 % 4 = 2 ∧ 10 % 5 = 0 ∧
      t.decode hv (t.encode (R := ℕ) hv 5678) = oneHot ⟨5678, by decide⟩ := by
  intro t hv
  have hc10000 : ceilSqrt 10000 = 100 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hc100 : ceilSqrt 100 = 10 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hc101 : ceilSqrt 101 = 11 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hc10 : ceilSqrt 10 = 4 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hc11 : ceilSqrt 11 = 4 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hc12 : ceilSqrt 12 = 4 :=
    ceilSqrt_eq_of_sq (by decide) (by decide) (by decide)
  have hs1 : (HierCRTTree.ofCeilSqrt 1 10000).slotCount = 201 := by
    simp only [HierCRTTree.ofCeilSqrt, HierCRTTree.slotCount, hc10000]
  have hs2 : (HierCRTTree.ofCeilSqrt 2 10000).slotCount = 44 := by
    simp only [HierCRTTree.ofCeilSqrt, HierCRTTree.slotCount, hc10000, hc100, hc101]
  have hs3 : t.slotCount = 36 := by
    simp only [t, HierCRTTree.ofCeilSqrt, HierCRTTree.slotCount, hc10000, hc100, hc101,
      hc10, hc11, hc12]
  refine ⟨hs3, hs1, hs2, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  exact HierCRTTree.decode_encode (R := ℕ) t hv ⟨5678, by decide⟩

/-- Section 7 hierarchical CRT configurations (`main.tex:676-679`): `[3, 4, 3, 4]` covers
`n = 100` in `14` slots, and eight `[3, 4]` leaves cover `n = 10,000` in `28` slots. -/
theorem example_hier_experiments_100_and_10000 :
    let leaf34 (b : ℕ) : HierCRTTree := .node b (.leaf 3) (.leaf 4)
    let t100 : HierCRTTree := .node 100 (leaf34 10) (leaf34 11)
    let t10k : HierCRTTree :=
      .node 10000
        (.node 100 (leaf34 10) (leaf34 11))
        (.node 101 (leaf34 11) (leaf34 12))
    t100.Valid ∧ t100.slotCount = 14 ∧ t10k.Valid ∧ t10k.slotCount = 28 := by
  intro leaf34 t100 t10k
  have hleaf : ∀ b, 0 < b → b ≤ 12 → (leaf34 b).Valid := fun b hb1 hb2 => by
    simp only [leaf34, HierCRTTree.Valid, HierCRTTree.bound]
    exact ⟨hb1, by decide, by decide, by decide, hb2⟩
  refine ⟨?_, by decide, ?_, by decide⟩
  · exact ⟨by decide, hleaf 10 (by decide) (by decide), hleaf 11 (by decide) (by decide),
      by decide, by decide⟩
  · exact ⟨by decide,
      ⟨by decide, hleaf 10 (by decide) (by decide), hleaf 11 (by decide) (by decide),
        by decide, by decide⟩,
      ⟨by decide, hleaf 11 (by decide) (by decide), hleaf 12 (by decide) (by decide),
        by decide, by decide⟩,
      by decide, by decide⟩

end Papers.arxiv_2306_06739
