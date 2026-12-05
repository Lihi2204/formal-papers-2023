module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Domenico Cantone, Simone Faro, Arianna
   Pavone, Caterina Viola, "Longest Common Substring and Longest Palindromic Substring in
   $\tilde{\mathcal{O}}(\sqrt{n})$ Time", arXiv:2309.01250, https://arxiv.org/abs/2309.01250.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_01250.CircuitPrimitives
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Reversible Arithmetic, Comparators, Multiplexers, and the Run-Length Monoid

This module constructs the low-depth reversible classical building blocks over `LayeredCircuit`
(`Papers.arxiv_2309_01250.QuantumCircuits` and `CircuitPrimitives`) needed for the elementary
gate implementations of `ROT`, `FPM`, and `SFC` (`arXiv:2309.01250`, Section 4, Table 2):

- Register embedding combinators (`embSlice`, `embRow`, `embCons`) for disjoint ancilla allocation.
- Binary integer encoding `decodeBits` / `encodeBits` and big-endian equivalence `decodeBitsBE`
  (`main.tex:191-193`).
- `majGadget`: 3-Toffoli majority gate (depth `3`, zero scratch ancillas).
- `addCircuit`: read-only `q`-bit ripple-carry adder (depth `≤ 6 * q`).
- `leCircuit`: read-only `q`-bit comparator via `MAJ(!a_i, b_i, c_i)` (depth `≤ 5 * q + 1`).
- `ltConstCircuit`: read-only `q`-bit `<`-comparator against a fixed constant `c` (depth `≤ 3 * q`).
- `muxCircuit` and `maxCircuit`: read-only `q`-bit multiplexer (depth `≤ 2 ⌈log₂(q+1)⌉ + 4`) and
  maximum (depth `≤ 5 * q + 2 ⌈log₂(q+1)⌉ + 5`).
- `eqBitsCircuit`: read-only `w`-bit character equality circuit (depth `≤ ⌈log₂ w⌉ + 3`).
- `RunStats`: associative run-length monoid `(all1, pref, suff, best)` characterizing the longest
  contiguous `true`-run in a Boolean list and circular runs in the doubled array.
-/

namespace Papers.arxiv_2309_01250

open Cslib.Quantum

public section

/-! ### Wire-Register Embedding Combinators -/

/-- Elements of two embeddings with disjoint images are always distinct. -/
theorem ne_of_disjoint_image {α β m : ℕ} {e₁ : Fin α ↪ Fin m} {e₂ : Fin β ↪ Fin m}
    (hd : Disjoint (Finset.univ.image e₁) (Finset.univ.image e₂)) (i : Fin α) (j : Fin β) :
    e₁ i ≠ e₂ j := fun h ↦
  Finset.disjoint_left.mp hd (Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩)
    (Finset.mem_image.mpr ⟨j, Finset.mem_univ _, h.symm⟩)

/-- Slice a sub-register of length `B` starting at offset `off` from `e : Fin A ↪ Fin m`. -/
@[expose] def embSlice {A B m : ℕ} (e : Fin A ↪ Fin m) (off : ℕ) (h : off + B ≤ A) :
    Fin B ↪ Fin m where
  toFun i := e ⟨off + i.val, by omega⟩
  inj' a b heq := by
    have := Fin.mk.inj (e.injective heq)
    exact Fin.ext (by omega)

@[simp] theorem embSlice_apply {A B m : ℕ} (e : Fin A ↪ Fin m) (off : ℕ) (h : off + B ≤ A)
    (i : Fin B) : embSlice e off h i = e ⟨off + i.val, by omega⟩ := rfl

theorem image_embSlice_subset {A B m : ℕ} (e : Fin A ↪ Fin m) (off : ℕ) (h : off + B ≤ A) :
    Finset.univ.image (embSlice e off h) ⊆ Finset.univ.image e := by
  intro j hj
  rcases Finset.mem_image.mp hj with ⟨i, _, rfl⟩
  exact Finset.mem_image.mpr ⟨⟨off + i.val, by omega⟩, Finset.mem_univ _, rfl⟩

theorem disjoint_embSlice {A B₁ B₂ m : ℕ} (e : Fin A ↪ Fin m) {off₁ off₂ : ℕ}
    (h₁ : off₁ + B₁ ≤ A) (h₂ : off₂ + B₂ ≤ A) (hsep : off₁ + B₁ ≤ off₂) :
    Disjoint (Finset.univ.image (embSlice e off₁ h₁))
      (Finset.univ.image (embSlice e off₂ h₂)) := by
  refine Finset.disjoint_left.mpr fun j hj₁ hj₂ ↦ ?_
  rcases Finset.mem_image.mp hj₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hj₂ with ⟨b, _, hb⟩
  have := Fin.mk.inj (e.injective hb)
  omega

/-- Row `i` of a flattened `A × B` wire pool `e : Fin (A * B) ↪ Fin m`. -/
@[expose] def embRow {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (i : Fin A) : Fin B ↪ Fin m where
  toFun j := e ⟨i.val * B + j.val, by
    have hi : i.val + 1 ≤ A := i.isLt
    have hmul : (i.val + 1) * B ≤ A * B := Nat.mul_le_mul_right B hi
    have hj := j.isLt
    linarith⟩
  inj' a b heq := by
    have := Fin.mk.inj (e.injective heq)
    exact Fin.ext (by omega)

theorem image_embRow_subset {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) (i : Fin A) :
    Finset.univ.image (embRow e i) ⊆ Finset.univ.image e := by
  intro w hw
  rcases Finset.mem_image.mp hw with ⟨j, _, rfl⟩
  exact Finset.mem_image.mpr ⟨_, Finset.mem_univ _, rfl⟩

theorem disjoint_embRow {A B m : ℕ} (e : Fin (A * B) ↪ Fin m) {i₁ i₂ : Fin A} (hne : i₁ ≠ i₂) :
    Disjoint (Finset.univ.image (embRow e i₁)) (Finset.univ.image (embRow e i₂)) := by
  refine Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ ?_
  rcases Finset.mem_image.mp hw₁ with ⟨a, _, rfl⟩
  rcases Finset.mem_image.mp hw₂ with ⟨b, _, hb⟩
  have hval := Fin.mk.inj (e.injective hb)
  have ha := a.isLt
  have hb' := b.isLt
  have hdiv : i₁.val = i₂.val := by
    by_contra h
    rcases lt_or_gt_of_ne h with hlt | hgt
    · have : (i₁.val + 1) * B ≤ i₂.val * B := Nat.mul_le_mul_right B hlt
      linarith
    · have : (i₂.val + 1) * B ≤ i₁.val * B := Nat.mul_le_mul_right B hgt
      linarith
  exact hne (Fin.ext hdiv)

/-- Prepend a single fresh wire `a` (not in `image e`) to an embedding `e : Fin k ↪ Fin m`. -/
@[expose] def embCons {k m : ℕ} (a : Fin m) (e : Fin k ↪ Fin m)
    (ha : a ∉ Finset.univ.image e) : Fin (k + 1) ↪ Fin m where
  toFun i := if h0 : i.val = 0 then a else e ⟨i.val - 1, by omega⟩
  inj' u v heq := by
    dsimp only at heq
    split_ifs at heq with hu hv hv
    · exact Fin.ext (by omega)
    · exfalso; exact ha (Finset.mem_image.mpr ⟨⟨v.val - 1, by omega⟩, Finset.mem_univ _, heq.symm⟩)
    · exfalso; exact ha (Finset.mem_image.mpr ⟨⟨u.val - 1, by omega⟩, Finset.mem_univ _, heq⟩)
    · have := Fin.mk.inj (e.injective heq); exact Fin.ext (by omega)

theorem embCons_apply {k m : ℕ} (a : Fin m) (e : Fin k ↪ Fin m)
    (ha : a ∉ Finset.univ.image e) (i : Fin (k + 1)) :
    embCons a e ha i = if h0 : i.val = 0 then a else e ⟨i.val - 1, by omega⟩ := rfl

theorem embCons_zero {k m : ℕ} (a : Fin m) (e : Fin k ↪ Fin m)
    (ha : a ∉ Finset.univ.image e) : embCons a e ha ⟨0, Nat.zero_lt_succ k⟩ = a := by
  simp [embCons_apply]

theorem embCons_succ {k m : ℕ} (a : Fin m) (e : Fin k ↪ Fin m)
    (ha : a ∉ Finset.univ.image e) (i : Fin k) : embCons a e ha i.succ = e i := by
  simp [embCons_apply]

theorem image_embCons {k m : ℕ} (a : Fin m) (e : Fin k ↪ Fin m)
    (ha : a ∉ Finset.univ.image e) :
    Finset.univ.image (embCons a e ha) = insert a (Finset.univ.image e) := by
  ext w
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert]
  constructor
  · rintro ⟨i, rfl⟩
    by_cases h0 : i.val = 0
    · left; simp [embCons_apply, h0]
    · right; exact ⟨⟨i.val - 1, by omega⟩, by simp [embCons_apply, h0]⟩
  · rintro (h | ⟨i, h⟩)
    · subst w; exact ⟨⟨0, Nat.zero_lt_succ k⟩, embCons_zero a e ha⟩
    · subst w; exact ⟨i.succ, embCons_succ a e ha i⟩

/-! ### Binary Integer Encoding on Qubit Registers -/

/-- Little-endian binary decoding of a `q`-bit register `bits : Fin q → Bool`. -/
@[expose] def decodeBits {q : ℕ} (bits : Fin q → Bool) : ℕ :=
  ∑ i : Fin q, if bits i then 2 ^ i.val else 0

/-- Little-endian binary encoding of a natural number `n` into `q` bits. -/
@[expose] def encodeBits (q : ℕ) (n : ℕ) : Fin q → Bool :=
  fun i ↦ Nat.testBit n i.val

/-- Encoding `0` produces the all-`false` bit vector. -/
@[simp] theorem encodeBits_zero (q : ℕ) (i : Fin q) : encodeBits q 0 i = false := by
  simp [encodeBits]

/-- Splitting the highest bit off a `(q + 1)`-bit little-endian register. -/
theorem decodeBits_succ {q : ℕ} (bits : Fin (q + 1) → Bool) :
    decodeBits bits =
      decodeBits (fun i : Fin q ↦ bits i.castSucc) + if bits (Fin.last q) then 2 ^ q else 0 := by
  simp [decodeBits, Fin.sum_univ_castSucc]

/-- A register whose bits above position `0` are all `false` decodes to its lowest bit. -/
theorem decodeBits_single_zero {q : ℕ} (hq : 1 ≤ q) (f : Fin q → Bool)
    (hrest : ∀ i : Fin q, i.val ≠ 0 → f i = false) :
    decodeBits f = (f ⟨0, hq⟩).toNat := by
  rw [decodeBits, Finset.sum_eq_single ⟨0, hq⟩]
  · cases f ⟨0, hq⟩ <;> simp
  · intro i _ hne
    have hval : i.val ≠ 0 := fun h ↦ hne (Fin.ext h)
    simp [hrest i hval]
  · intro h; exact absurd (Finset.mem_univ _) h

/-- Big-endian binary decoding matching `main.tex:191-193` (`|k⟩ = |k_{q-1} … k_0⟩`). -/
@[expose] def decodeBitsBE {q : ℕ} (bits : Fin q → Bool) : ℕ :=
  ∑ i : Fin q, if bits i then 2 ^ (q - 1 - i.val) else 0

/-- Big-endian decoding equals little-endian decoding under wire reversal `Fin.rev`. -/
theorem decodeBitsBE_eq_decodeBits_rev {q : ℕ} (bits : Fin q → Bool) :
    decodeBitsBE bits = decodeBits (bits ∘ Fin.rev) := by
  unfold decodeBitsBE decodeBits
  exact Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ by
    simp [Fin.val_rev, Nat.sub_sub, add_comm]

/-- Prefix decoding of the lowest `k ≤ q` bits of a register. -/
def decodeBitsPrefix {q : ℕ} (bits : Fin q → Bool) : (k : ℕ) → k ≤ q → ℕ
  | 0, _ => 0
  | k + 1, hk =>
      decodeBitsPrefix bits k (by omega) + (if bits ⟨k, hk⟩ then 2 ^ k else 0)

@[simp] theorem decodeBitsPrefix_zero {q : ℕ} (bits : Fin q → Bool) (h : 0 ≤ q) :
    decodeBitsPrefix bits 0 h = 0 := by rw [decodeBitsPrefix]

@[simp] theorem decodeBitsPrefix_succ {q : ℕ} (bits : Fin q → Bool) (k : ℕ) (hk : k + 1 ≤ q) :
    decodeBitsPrefix bits (k + 1) hk =
      decodeBitsPrefix bits k (by omega) + (if bits ⟨k, hk⟩ then 2 ^ k else 0) := by
  rw [decodeBitsPrefix]

theorem decodeBitsPrefix_lt {q : ℕ} (bits : Fin q → Bool) (k : ℕ) (hk : k ≤ q) :
    decodeBitsPrefix bits k hk < 2 ^ k := by
  induction k with
  | zero => simp [decodeBitsPrefix]
  | succ k ih =>
    simp only [decodeBitsPrefix]
    have hlt := ih (by omega)
    have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
    cases bits ⟨k, hk⟩ <;> simp <;> omega

theorem decodeBitsPrefix_eq_sum {q : ℕ} (bits : Fin q → Bool) (k : ℕ) (hk : k ≤ q) :
    decodeBitsPrefix bits k hk =
      ∑ i : Fin k, if bits ⟨i.val, by omega⟩ then 2 ^ i.val else 0 := by
  induction k with
  | zero => simp [decodeBitsPrefix]
  | succ k ih =>
    rw [decodeBitsPrefix, ih (by omega), Fin.sum_univ_castSucc]
    rfl

theorem decodeBitsPrefix_full {q : ℕ} (bits : Fin q → Bool) :
    decodeBitsPrefix bits q le_rfl = decodeBits bits := by
  rw [decodeBitsPrefix_eq_sum]
  rfl

theorem decodeBits_lt {q : ℕ} (bits : Fin q → Bool) : decodeBits bits < 2 ^ q := by
  rw [← decodeBitsPrefix_full]
  exact decodeBitsPrefix_lt bits q le_rfl

theorem decodeBitsPrefix_encodeBits {q : ℕ} (n : ℕ) (k : ℕ) (hk : k ≤ q) :
    decodeBitsPrefix (encodeBits q n) k hk = n % 2 ^ k := by
  induction k with
  | zero => simp [decodeBitsPrefix, pow_zero, Nat.mod_one]
  | succ k ih =>
    rw [decodeBitsPrefix, ih (by omega), encodeBits]
    have hbit : Nat.testBit n k = decide ((n / 2 ^ k) % 2 = 1) := by
      apply Bool.eq_iff_iff.mpr
      simp [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [hbit]
    have hmod : n % 2 ^ (k + 1) = n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) := by
      have h1 : n = 2 ^ k * (n / 2 ^ k) + n % 2 ^ k := (Nat.div_add_mod n (2 ^ k)).symm
      have h2 : n / 2 ^ k = 2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2 :=
        (Nat.div_add_mod (n / 2 ^ k) 2).symm
      have hdiv : n = 2 ^ (k + 1) * (n / 2 ^ k / 2) +
          (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
        calc
          n = 2 ^ k * (2 * (n / 2 ^ k / 2) + (n / 2 ^ k) % 2) + n % 2 ^ k := by rw [← h2, ← h1]
          _ = 2 ^ (k + 1) * (n / 2 ^ k / 2) + (n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2)) := by
              rw [pow_succ]; ring
      have hlt : n % 2 ^ k + 2 ^ k * ((n / 2 ^ k) % 2) < 2 ^ (k + 1) := by
        have ha : n % 2 ^ k < 2 ^ k := Nat.mod_lt n (by positivity)
        have hb : (n / 2 ^ k) % 2 ≤ 1 := by omega
        have hpow : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hb with h | h <;> simp [h] <;> omega
      conv_lhs => rw [hdiv]
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt]
    rw [hmod]
    have hb : (n / 2 ^ k) % 2 = 0 ∨ (n / 2 ^ k) % 2 = 1 := by omega
    rcases hb with h | h <;> simp [h]

theorem decodeBits_encodeBits {q : ℕ} (n : ℕ) (hn : n < 2 ^ q) :
    decodeBits (encodeBits q n) = n := by
  rw [← decodeBitsPrefix_full, decodeBitsPrefix_encodeBits n q le_rfl, Nat.mod_eq_of_lt hn]

theorem decodeBits_encodeBits_mod {q : ℕ} (n : ℕ) :
    decodeBits (encodeBits q n) = n % 2 ^ q := by
  rw [← decodeBitsPrefix_full, decodeBitsPrefix_encodeBits n q le_rfl]

theorem decodeBits_inj {q : ℕ} {a b : Fin q → Bool} (h : decodeBits a = decodeBits b) : a = b := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      decodeBitsPrefix a k hk = decodeBitsPrefix b k hk →
      ∀ i : Fin k, a ⟨i.val, by omega⟩ = b ⟨i.val, by omega⟩ := by
    intro k
    induction k with
    | zero => intro _ _ i; exact Fin.elim0 i
    | succ k ih =>
      intro hk heq i
      simp only [decodeBitsPrefix] at heq
      have ha_lt := decodeBitsPrefix_lt a k (by omega)
      have hb_lt := decodeBitsPrefix_lt b k (by omega)
      have htop : a ⟨k, hk⟩ = b ⟨k, hk⟩ := by
        cases ha : a ⟨k, hk⟩ <;> cases hb : b ⟨k, hk⟩ <;> simp [ha, hb] at heq ⊢ <;> omega
      have hlow : decodeBitsPrefix a k (by omega) = decodeBitsPrefix b k (by omega) := by
        rw [htop] at heq; omega
      by_cases hik : i.val = k
      · have hfin : (⟨i.val, by omega⟩ : Fin q) = ⟨k, hk⟩ := Fin.ext hik
        rwa [hfin]
      · exact ih (by omega) hlow ⟨i.val, by omega⟩
  funext i
  rw [← decodeBitsPrefix_full, ← decodeBitsPrefix_full] at h
  exact hpre q le_rfl h i

theorem encodeBits_decodeBits {q : ℕ} (bits : Fin q → Bool) :
    encodeBits q (decodeBits bits) = bits :=
  decodeBits_inj (decodeBits_encodeBits (decodeBits bits) (decodeBits_lt bits))

/-! ### 3-Toffoli Majority Gadget (`MAJ`) -/

/-- Boolean majority function of 3 bits: `true` iff at least two inputs are `true`. -/
@[expose] def majBool (a b c : Bool) : Bool :=
  (a && b) ^^ (a && c) ^^ (b && c)

theorem majBool_spec (a b c : Bool) :
    majBool a b c = decide (2 ≤ a.toNat + b.toNat + c.toNat) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Three-Toffoli reversible majority gadget (depth `3`, zero extra ancillas): XORs
`majBool (x a) (x b) (x c)` into wire `t`, leaving `a, b, c` unchanged. -/
noncomputable def majGadget {m : ℕ} (a b c t : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) :
    LayeredCircuit m :=
  LayeredCircuit.seq (toffoliGate a b t hab hat hbt)
    (LayeredCircuit.seq (toffoliGate a c t hac hat hct) (toffoliGate b c t hbc hbt hct))

@[simp] theorem depth_majGadget {m : ℕ} (a b c t : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) :
    (majGadget a b c t hab hac hbc hat hbt hct).depth = 3 := by
  simp [majGadget]

theorem wireSet_majGadget {m : ℕ} (a b c t : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t) :
    (majGadget a b c t hab hac hbc hat hbt hct).wireSet = {a, b, c, t} := by
  ext j
  simp only [majGadget, LayeredCircuit.wireSet_seq, wireSet_toffoliGate, Finset.mem_union,
    Finset.mem_insert, Finset.mem_singleton]
  tauto

theorem eval_majGadget_ket {m : ℕ} (a b c t : Fin m)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (hat : a ≠ t) (hbt : b ≠ t) (hct : c ≠ t)
    (x : Fin m → Bool) :
    (majGadget a b c t hab hac hbc hat hbt hct).eval (ket x) =
      ket (Function.update x t (x t ^^ majBool (x a) (x b) (x c))) := by
  simp only [majGadget, LayeredCircuit.eval_seq, eval_toffoliGate_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst j
    simp only [Function.update_self, Function.update_of_ne hat, Function.update_of_ne hbt,
      Function.update_of_ne hct, majBool]
    cases x t <;> cases x a <;> cases x b <;> cases x c <;> rfl
  · simp [Function.update_of_ne hjt]

/-! ### Read-Only `q`-Bit Ripple-Carry Adder (`depth ≤ 6 * q`) -/

/-- Single full-adder step at bit position `i`: writes `a_i ^^ b_i ^^ c_i` into clean `sum_i`
and `majBool a_i b_i c_i` into clean `c_{i+1}`. -/
private noncomputable def fullAdderStep {m : ℕ} (ai bi ci si cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (has : ai ≠ si) (hbs : bi ≠ si) (hcs : ci ≠ si)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) : LayeredCircuit m :=
  LayeredCircuit.seq
    (LayeredCircuit.seq (cnotGate ai si has)
      (LayeredCircuit.seq (cnotGate bi si hbs) (cnotGate ci si hcs)))
    (majGadget ai bi ci cnext hab hac hbc han hbn hcn)

private theorem depth_fullAdderStep {m : ℕ} (ai bi ci si cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (has : ai ≠ si) (hbs : bi ≠ si) (hcs : ci ≠ si)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) :
    (fullAdderStep ai bi ci si cnext hab hac hbc has hbs hcs han hbn hcn).depth = 6 := by
  simp [fullAdderStep]

private theorem wireSet_fullAdderStep {m : ℕ} (ai bi ci si cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (has : ai ≠ si) (hbs : bi ≠ si) (hcs : ci ≠ si)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) :
    (fullAdderStep ai bi ci si cnext hab hac hbc has hbs hcs han hbn hcn).wireSet =
      {ai, bi, ci, si, cnext} := by
  ext j
  simp only [fullAdderStep, LayeredCircuit.wireSet_seq, wireSet_cnotGate, wireSet_majGadget,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_fullAdderStep_ket {m : ℕ} (ai bi ci si cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (has : ai ≠ si) (hbs : bi ≠ si) (hcs : ci ≠ si)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) (hsn : si ≠ cnext)
    (x : Fin m → Bool) :
    (fullAdderStep ai bi ci si cnext hab hac hbc has hbs hcs han hbn hcn).eval (ket x) =
      ket (Function.update
        (Function.update x si (x si ^^ x ai ^^ x bi ^^ x ci))
        cnext (x cnext ^^ majBool (x ai) (x bi) (x ci))) := by
  simp only [fullAdderStep, LayeredCircuit.eval_seq, eval_cnotGate_ket, eval_majGadget_ket]
  congr 1
  funext j
  by_cases hjn : j = cnext
  · subst hjn
    simp [Function.update_of_ne hsn.symm, Function.update_of_ne has, Function.update_of_ne hbs,
      Function.update_of_ne hcs]
  · by_cases hjs : j = si
    · subst hjs
      simp [Function.update_of_ne hjn, Function.update_of_ne has, Function.update_of_ne hbs,
        Function.update_of_ne hcs]
    · simp [Function.update_of_ne hjn, Function.update_of_ne hjs]

/-- Read-only `q`-bit ripple-carry adder on inputs `a, b`, clean output `sum`, and `q + 1` clean
carry wires `carry` (prefix `k ≤ q` helper). -/
private noncomputable def addCircuitPrefix {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry)) :
    (k : ℕ) → k ≤ q → LayeredCircuit m
  | 0, _ => LayeredCircuit.empty m
  | k + 1, hk =>
    let step := fullAdderStep (a ⟨k, hk⟩) (b ⟨k, hk⟩) (carry ⟨k, by omega⟩) (sum ⟨k, hk⟩)
      (carry ⟨k + 1, by omega⟩)
      (ne_of_disjoint_image hab _ _) (ne_of_disjoint_image hac _ _)
      (ne_of_disjoint_image hbc _ _) (ne_of_disjoint_image has _ _)
      (ne_of_disjoint_image hbs _ _) (ne_of_disjoint_image hsc _ _).symm
      (ne_of_disjoint_image hac _ _) (ne_of_disjoint_image hbc _ _)
      (fun h ↦ by have := Fin.mk.inj (carry.injective h); omega)
    LayeredCircuit.seq (addCircuitPrefix a b sum carry hab has hac hbs hbc hsc k (by omega)) step

/-- Read-only `q`-bit ripple-carry adder (`depth = 6 * q`): computes `a + b` into clean `sum`
using `q + 1` clean carry wires `carry`, leaving `a`, `b`, and all external wires unchanged. -/
noncomputable def addCircuit {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry)) : LayeredCircuit m :=
  addCircuitPrefix a b sum carry hab has hac hbs hbc hsc q le_rfl

theorem depth_addCircuit {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry)) :
    (addCircuit a b sum carry hab has hac hbs hbc hsc).depth = 6 * q := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      (addCircuitPrefix a b sum carry hab has hac hbs hbc hsc k hk).depth = 6 * k := by
    intro k
    induction k with
    | zero => intro _; simp [addCircuitPrefix]
    | succ k ih =>
      intro hk
      simp only [addCircuitPrefix, LayeredCircuit.depth_seq, ih (by omega), depth_fullAdderStep]
      omega
  exact hpre q le_rfl

theorem wireSet_addCircuit_subset {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry)) :
    (addCircuit a b sum carry hab has hac hbs hbc hsc).wireSet ⊆
      Finset.univ.image a ∪ Finset.univ.image b ∪
        Finset.univ.image sum ∪ Finset.univ.image carry := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      (addCircuitPrefix a b sum carry hab has hac hbs hbc hsc k hk).wireSet ⊆
        Finset.univ.image a ∪ Finset.univ.image b ∪
          Finset.univ.image sum ∪ Finset.univ.image carry := by
    intro k
    induction k with
    | zero => intro _; simp [addCircuitPrefix]
    | succ k ih =>
      intro hk j hj
      simp only [addCircuitPrefix, LayeredCircuit.wireSet_seq, wireSet_fullAdderStep,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | (rfl | rfl | rfl | rfl | rfl)
      · exact ih (by omega) hj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      · exact Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _))))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact hpre q le_rfl

/-- Exact basis action of `addCircuit`: writes `(a + b) mod 2^q` into `sum` with top carry
`carry q`, leaving every wire outside `sum ∪ carry` unchanged. -/
theorem eval_addCircuit_ket {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry))
    (x : Fin m → Bool)
    (hcleanS : ∀ i : Fin q, x (sum i) = false)
    (hcleanC : ∀ i : Fin (q + 1), x (carry i) = false) :
    ∃ y : Fin m → Bool,
      (addCircuit a b sum carry hab has hac hbs hbc hsc).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image sum → j ∉ Finset.univ.image carry → y j = x j) ∧
      decodeBits (y ∘ sum) + (if y (carry ⟨q, Nat.lt_succ_self q⟩) then 2 ^ q else 0) =
        decodeBits (x ∘ a) + decodeBits (x ∘ b) := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      ∃ y : Fin m → Bool,
        (addCircuitPrefix a b sum carry hab has hac hbs hbc hsc k hk).eval (ket x) = ket y ∧
        (∀ j, j ∉ Finset.univ.image sum → j ∉ Finset.univ.image carry → y j = x j) ∧
        (∀ i : Fin q, k ≤ i.val → y (sum i) = false) ∧
        (∀ i : Fin (q + 1), k < i.val → y (carry i) = false) ∧
        decodeBitsPrefix (y ∘ sum) k hk + (if y (carry ⟨k, by omega⟩) then 2 ^ k else 0) =
          decodeBitsPrefix (x ∘ a) k hk + decodeBitsPrefix (x ∘ b) k hk := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨x, by simp [addCircuitPrefix], fun _ _ _ ↦ rfl, fun i _ ↦ hcleanS i,
        fun i _ ↦ hcleanC i, ?_⟩
      simp [decodeBitsPrefix, hcleanC 0]
    | succ k ih =>
      intro hk
      obtain ⟨y, hy_eval, hy_off, hy_s, hy_c, hy_sum⟩ := ih (by omega)
      have hsn : sum ⟨k, hk⟩ ≠ carry ⟨k + 1, by omega⟩ := ne_of_disjoint_image hsc _ _
      have hy_a : y (a ⟨k, hk⟩) = x (a ⟨k, hk⟩) := hy_off _
        (fun hm ↦ Finset.disjoint_left.mp has (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        (fun hm ↦ Finset.disjoint_left.mp hac (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
      have hy_b : y (b ⟨k, hk⟩) = x (b ⟨k, hk⟩) := hy_off _
        (fun hm ↦ Finset.disjoint_left.mp hbs (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
        (fun hm ↦ Finset.disjoint_left.mp hbc (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm)
      have hy_sk : y (sum ⟨k, hk⟩) = false := hy_s ⟨k, hk⟩ le_rfl
      have hy_cn : y (carry ⟨k + 1, by omega⟩) = false :=
        hy_c ⟨k + 1, by omega⟩ (show k < k + 1 by omega)
      set z := Function.update
        (Function.update y (sum ⟨k, hk⟩)
          (y (sum ⟨k, hk⟩) ^^ y (a ⟨k, hk⟩) ^^ y (b ⟨k, hk⟩) ^^ y (carry ⟨k, by omega⟩)))
        (carry ⟨k + 1, by omega⟩)
        (y (carry ⟨k + 1, by omega⟩) ^^ majBool (y (a ⟨k, hk⟩)) (y (b ⟨k, hk⟩))
          (y (carry ⟨k, by omega⟩)))
      refine ⟨z, ?_, ?_, ?_, ?_, ?_⟩
      · simp only [addCircuitPrefix, LayeredCircuit.eval_seq, hy_eval]
        exact eval_fullAdderStep_ket _ _ _ _ _ _ _ _ _ _ _ _ _ _ hsn y
      · intro j hjs hjc
        have hj1 : j ≠ carry ⟨k + 1, by omega⟩ := fun h ↦
          hjc (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, h.symm⟩)
        have hj2 : j ≠ sum ⟨k, hk⟩ := fun h ↦
          hjs (Finset.mem_image.mpr ⟨⟨k, hk⟩, Finset.mem_univ _, h.symm⟩)
        simp only [z, Function.update_of_ne hj1, Function.update_of_ne hj2]
        exact hy_off j hjs hjc
      · intro i hi
        have hj1 : sum i ≠ carry ⟨k + 1, by omega⟩ := ne_of_disjoint_image hsc _ _
        have hj2 : sum i ≠ sum ⟨k, hk⟩ := fun h ↦ by
          have := Fin.mk.inj (sum.injective h); omega
        simp only [z, Function.update_of_ne hj1, Function.update_of_ne hj2]
        exact hy_s i (by omega)
      · intro i hi
        have hj1 : carry i ≠ carry ⟨k + 1, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (carry.injective h); omega
        have hj2 : carry i ≠ sum ⟨k, hk⟩ := (ne_of_disjoint_image hsc _ _).symm
        simp only [z, Function.update_of_ne hj1, Function.update_of_ne hj2]
        exact hy_c i (by omega)
      · have hz_pre : decodeBitsPrefix (z ∘ sum) k (by omega) =
            decodeBitsPrefix (y ∘ sum) k (by omega) := by
          rw [decodeBitsPrefix_eq_sum, decodeBitsPrefix_eq_sum]
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have h1 : sum ⟨i.val, by omega⟩ ≠ carry ⟨k + 1, by omega⟩ := ne_of_disjoint_image hsc _ _
          have h2 : sum ⟨i.val, by omega⟩ ≠ sum ⟨k, hk⟩ := fun h ↦ by
            have := Fin.mk.inj (sum.injective h); omega
          simp [z, Function.update_of_ne h1, Function.update_of_ne h2]
        have hz_sk : z (sum ⟨k, hk⟩) =
            (x (a ⟨k, hk⟩) ^^ x (b ⟨k, hk⟩) ^^ y (carry ⟨k, by omega⟩)) := by
          simp [z, Function.update_of_ne hsn, hy_sk, hy_a, hy_b]
        have hz_cn : z (carry ⟨k + 1, by omega⟩) =
            majBool (x (a ⟨k, hk⟩)) (x (b ⟨k, hk⟩)) (y (carry ⟨k, by omega⟩)) := by
          simp [z, hy_cn, hy_a, hy_b]
        have hbit :
            (if x (a ⟨k, hk⟩) ^^ x (b ⟨k, hk⟩) ^^ y (carry ⟨k, by omega⟩) then 2 ^ k else 0) +
              (if majBool (x (a ⟨k, hk⟩)) (x (b ⟨k, hk⟩)) (y (carry ⟨k, by omega⟩))
                then 2 ^ (k + 1) else 0) =
            (if x (a ⟨k, hk⟩) then 2 ^ k else 0) +
              (if x (b ⟨k, hk⟩) then 2 ^ k else 0) +
              (if y (carry ⟨k, by omega⟩) then 2 ^ k else 0) := by
          have h2 : 2 ^ (k + 1) = 2 ^ k + 2 ^ k := by rw [pow_succ]; omega
          cases x (a ⟨k, hk⟩) <;> cases x (b ⟨k, hk⟩) <;> cases y (carry ⟨k, by omega⟩) <;>
            simp [majBool, h2] ; omega
        simp only [decodeBitsPrefix, Function.comp_apply, hz_pre, hz_sk, hz_cn]
        omega
  obtain ⟨y, h1, h2, _, _, h5⟩ := hpre q le_rfl
  rw [decodeBitsPrefix_full, decodeBitsPrefix_full, decodeBitsPrefix_full] at h5
  exact ⟨y, h1, h2, h5⟩

/-- When `a + b < 2^q`, `addCircuit` computes the exact sum `a + b` in `sum` with zero overflow. -/
theorem eval_addCircuit_ket_of_lt {m q : ℕ} (a b sum : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (has : Disjoint (Finset.univ.image a) (Finset.univ.image sum))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbs : Disjoint (Finset.univ.image b) (Finset.univ.image sum))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (hsc : Disjoint (Finset.univ.image sum) (Finset.univ.image carry))
    (x : Fin m → Bool)
    (hcleanS : ∀ i : Fin q, x (sum i) = false)
    (hcleanC : ∀ i : Fin (q + 1), x (carry i) = false)
    (hlt : decodeBits (x ∘ a) + decodeBits (x ∘ b) < 2 ^ q) :
    ∃ y : Fin m → Bool,
      (addCircuit a b sum carry hab has hac hbs hbc hsc).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image sum → j ∉ Finset.univ.image carry → y j = x j) ∧
      decodeBits (y ∘ sum) = decodeBits (x ∘ a) + decodeBits (x ∘ b) := by
  obtain ⟨y, h1, h2, h3⟩ := eval_addCircuit_ket a b sum carry hab has hac hbs hbc hsc x
    hcleanS hcleanC
  refine ⟨y, h1, h2, ?_⟩
  cases hc : y (carry ⟨q, Nat.lt_succ_self q⟩)
  · rw [hc] at h3; simp only [Bool.false_eq_true, ↓reduceIte, add_zero] at h3; exact h3
  · rw [hc] at h3; simp only [↓reduceIte] at h3; omega

/-! ### Read-Only `q`-Bit Comparator `a ≤ b` (`depth = 5 * q + 1`) -/

/-- Single bit step of `leCircuit`: computes `MAJ(!a_i, b_i, c_i)` into clean `c_{i+1}`,
restoring `a_i` immediately (`depth = 5`). -/
private noncomputable def leStep {m : ℕ} (ai bi ci cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) : LayeredCircuit m :=
  LayeredCircuit.seq (xGate ai)
    (LayeredCircuit.seq (majGadget ai bi ci cnext hab hac hbc han hbn hcn) (xGate ai))

private theorem depth_leStep {m : ℕ} (ai bi ci cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) :
    (leStep ai bi ci cnext hab hac hbc han hbn hcn).depth = 5 := by
  simp [leStep]

private theorem wireSet_leStep {m : ℕ} (ai bi ci cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) :
    (leStep ai bi ci cnext hab hac hbc han hbn hcn).wireSet = {ai, bi, ci, cnext} := by
  ext j
  simp only [leStep, LayeredCircuit.wireSet_seq, wireSet_xGate, wireSet_majGadget,
    Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_leStep_ket {m : ℕ} (ai bi ci cnext : Fin m)
    (hab : ai ≠ bi) (hac : ai ≠ ci) (hbc : bi ≠ ci)
    (han : ai ≠ cnext) (hbn : bi ≠ cnext) (hcn : ci ≠ cnext) (x : Fin m → Bool) :
    (leStep ai bi ci cnext hab hac hbc han hbn hcn).eval (ket x) =
      ket (Function.update x cnext (x cnext ^^ majBool (!x ai) (x bi) (x ci))) := by
  simp only [leStep, LayeredCircuit.eval_seq, eval_xGate_ket, eval_majGadget_ket]
  congr 1
  funext j
  by_cases hja : j = ai
  · subst hja
    simp [Function.update_of_ne han, Function.update_of_ne han.symm]
  · by_cases hjn : j = cnext
    · subst hjn
      simp [Function.update_of_ne han.symm, Function.update_of_ne hab.symm,
        Function.update_of_ne hac.symm]
    · simp [Function.update_of_ne hja, Function.update_of_ne hjn]

private noncomputable def leCircuitPrefix {m q : ℕ} (a b : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry)) :
    (k : ℕ) → k ≤ q → LayeredCircuit m
  | 0, _ => xGate (carry ⟨0, Nat.zero_lt_succ q⟩)
  | k + 1, hk =>
    let step := leStep (a ⟨k, hk⟩) (b ⟨k, hk⟩) (carry ⟨k, by omega⟩) (carry ⟨k + 1, by omega⟩)
      (ne_of_disjoint_image hab _ _) (ne_of_disjoint_image hac _ _)
      (ne_of_disjoint_image hbc _ _) (ne_of_disjoint_image hac _ _)
      (ne_of_disjoint_image hbc _ _) (fun h ↦ by have := Fin.mk.inj (carry.injective h); omega)
    LayeredCircuit.seq (leCircuitPrefix a b carry hab hac hbc k (by omega)) step

/-- Read-only `q`-bit comparator `decodeBits a ≤ decodeBits b` (`depth = 5 * q + 1`): writes the
comparison result into `carry ⟨q, _⟩`, leaving `a`, `b`, and all external wires unchanged. -/
noncomputable def leCircuit {m q : ℕ} (a b : Fin q ↪ Fin m) (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry)) : LayeredCircuit m :=
  leCircuitPrefix a b carry hab hac hbc q le_rfl

theorem depth_leCircuit {m q : ℕ} (a b : Fin q ↪ Fin m) (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry)) :
    (leCircuit a b carry hab hac hbc).depth = 5 * q + 1 := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      (leCircuitPrefix a b carry hab hac hbc k hk).depth = 5 * k + 1 := by
    intro k
    induction k with
    | zero => intro _; simp [leCircuitPrefix]
    | succ k ih =>
      intro hk
      simp only [leCircuitPrefix, LayeredCircuit.depth_seq, ih (by omega), depth_leStep]
      omega
  exact hpre q le_rfl

theorem wireSet_leCircuit_subset {m q : ℕ} (a b : Fin q ↪ Fin m) (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry)) :
    (leCircuit a b carry hab hac hbc).wireSet ⊆
      Finset.univ.image a ∪ Finset.univ.image b ∪ Finset.univ.image carry := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      (leCircuitPrefix a b carry hab hac hbc k hk).wireSet ⊆
        Finset.univ.image a ∪ Finset.univ.image b ∪ Finset.univ.image carry := by
    intro k
    induction k with
    | zero =>
      intro _ j hj
      simp only [leCircuitPrefix, wireSet_xGate, Finset.mem_singleton] at hj
      subst hj
      exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
    | succ k ih =>
      intro hk j hj
      simp only [leCircuitPrefix, LayeredCircuit.wireSet_seq, wireSet_leStep, Finset.mem_union,
        Finset.mem_insert, Finset.mem_singleton] at hj
      rcases hj with hj | (rfl | rfl | rfl | rfl)
      · exact ih (by omega) hj
      · exact Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
      · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact hpre q le_rfl

/-- Exact basis action of `leCircuit`: `carry q` receives `decide (decodeBits a ≤ decodeBits b)`
while all wires outside `carry` are preserved. -/
theorem eval_leCircuit_ket {m q : ℕ} (a b : Fin q ↪ Fin m) (carry : Fin (q + 1) ↪ Fin m)
    (hab : Disjoint (Finset.univ.image a) (Finset.univ.image b))
    (hac : Disjoint (Finset.univ.image a) (Finset.univ.image carry))
    (hbc : Disjoint (Finset.univ.image b) (Finset.univ.image carry))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (q + 1), x (carry i) = false) :
    ∃ y : Fin m → Bool,
      (leCircuit a b carry hab hac hbc).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image carry → y j = x j) ∧
      y (carry ⟨q, Nat.lt_succ_self q⟩) = decide (decodeBits (x ∘ a) ≤ decodeBits (x ∘ b)) := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      ∃ y : Fin m → Bool,
        (leCircuitPrefix a b carry hab hac hbc k hk).eval (ket x) = ket y ∧
        (∀ j, j ∉ Finset.univ.image carry → y j = x j) ∧
        (∀ i : Fin (q + 1), k < i.val → y (carry i) = false) ∧
        y (carry ⟨k, by omega⟩) =
          decide (decodeBitsPrefix (x ∘ a) k hk ≤ decodeBitsPrefix (x ∘ b) k hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨Function.update x (carry 0) (!x (carry 0)),
        by simp [leCircuitPrefix, eval_xGate_ket], ?_, ?_, ?_⟩
      · intro j hj
        have hne : j ≠ carry 0 := fun h ↦
          hj (Finset.mem_image.mpr ⟨0, Finset.mem_univ _, h.symm⟩)
        exact Function.update_of_ne hne _ x
      · intro i hi
        have hne : carry i ≠ carry 0 := fun h ↦ by
          have h0 := carry.injective h; rw [h0] at hi; exact lt_irrefl 0 hi
        rw [Function.update_of_ne hne, hclean i]
      · have h0 : (⟨0, Nat.zero_lt_succ q⟩ : Fin (q + 1)) = 0 := rfl
        simp only [h0, Function.update_self, hclean 0, Bool.not_false, decodeBitsPrefix]
        rfl
    | succ k ih =>
      intro hk
      obtain ⟨y, hy_eval, hy_off, hy_c, hy_le⟩ := ih (by omega)
      have hy_a : y (a ⟨k, hk⟩) = x (a ⟨k, hk⟩) := hy_off _ fun hm ↦
        Finset.disjoint_left.mp hac (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
      have hy_b : y (b ⟨k, hk⟩) = x (b ⟨k, hk⟩) := hy_off _ fun hm ↦
        Finset.disjoint_left.mp hbc (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
      have hy_cn : y (carry ⟨k + 1, by omega⟩) = false :=
        hy_c ⟨k + 1, by omega⟩ (show k < k + 1 by omega)
      set z := Function.update y (carry ⟨k + 1, by omega⟩)
        (y (carry ⟨k + 1, by omega⟩) ^^ majBool (!y (a ⟨k, hk⟩)) (y (b ⟨k, hk⟩))
          (y (carry ⟨k, by omega⟩)))
      refine ⟨z, ?_, ?_, ?_, ?_⟩
      · simp only [leCircuitPrefix, LayeredCircuit.eval_seq, hy_eval]
        exact eval_leStep_ket _ _ _ _ _ _ _ _ _ _ y
      · intro j hj
        have hne : j ≠ carry ⟨k + 1, by omega⟩ := fun h ↦
          hj (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, h.symm⟩)
        simp only [z, Function.update_of_ne hne]
        exact hy_off j hj
      · intro i hi
        have hne : carry i ≠ carry ⟨k + 1, by omega⟩ := fun h ↦ by
          have := Fin.mk.inj (carry.injective h); omega
        simp only [z, Function.update_of_ne hne]
        exact hy_c i (by omega)
      · simp only [z, Function.update_self, hy_cn, Bool.false_xor, hy_a, hy_b, hy_le,
          decodeBitsPrefix, Function.comp_apply]
        have ha_lt := decodeBitsPrefix_lt (x ∘ a) k (by omega)
        have hb_lt := decodeBitsPrefix_lt (x ∘ b) k (by omega)
        by_cases ha : x (a ⟨k, hk⟩) = true <;> by_cases hb : x (b ⟨k, hk⟩) = true
        · simp only [ha, hb, majBool, Bool.not_true, Bool.false_and, Bool.and_true, Bool.true_and,
            Bool.false_xor, Bool.xor_self, ↓reduceIte]
          apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
        · simp only [ha, Bool.eq_false_iff.mpr hb, majBool, Bool.not_true, Bool.false_and,
            Bool.and_false, Bool.false_xor, Bool.false_eq_true, ↓reduceIte, add_zero]
          exact (decide_eq_false (by omega)).symm
        · simp only [Bool.eq_false_iff.mpr ha, hb, majBool, Bool.not_false, Bool.true_and,
            Bool.and_true, Bool.true_xor, Bool.false_eq_true, ↓reduceIte, add_zero]
          have htrue : decide (decodeBitsPrefix (x ∘ a) k (by omega) ≤
              decodeBitsPrefix (x ∘ b) k (by omega) + 2 ^ k) = true := decide_eq_true (by omega)
          rw [htrue]
          cases decide (decodeBitsPrefix (x ∘ a) k (by omega) ≤
            decodeBitsPrefix (x ∘ b) k (by omega)) <;> rfl
        · simp only [Bool.eq_false_iff.mpr ha, Bool.eq_false_iff.mpr hb, majBool, Bool.not_false,
            Bool.true_and, Bool.false_and, Bool.and_false, Bool.false_xor, Bool.xor_false,
            Bool.false_eq_true, ↓reduceIte, add_zero]
  obtain ⟨y, h1, h2, _, h4⟩ := hpre q le_rfl
  rw [decodeBitsPrefix_full, decodeBitsPrefix_full] at h4
  exact ⟨y, h1, h2, h4⟩

/-! ### Read-Only `q`-Bit Constant `<`-Comparator (`depth ≤ 3 * q`) -/

/-- Single OR step into a clean target wire (`t := a || b`, restoring `a` and `b`, `depth = 3`). -/
private noncomputable def orStep {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) : LayeredCircuit m :=
  have h1 : Disjoint (xGate a).wireSet (xGate b).wireSet := by
    simp [wireSet_xGate, hab]
  have h2 : Disjoint (LayeredCircuit.par (xGate a) (xGate b) h1).wireSet (xGate t).wireSet := by
    simp [LayeredCircuit.wireSet_par, wireSet_xGate, hat.symm, hbt.symm]
  LayeredCircuit.seq (LayeredCircuit.par (xGate a) (xGate b) h1)
    (LayeredCircuit.seq (toffoliGate a b t hab hat hbt)
      (LayeredCircuit.par (LayeredCircuit.par (xGate a) (xGate b) h1) (xGate t) h2))

private theorem depth_orStep {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (orStep a b t hab hat hbt).depth = 3 := by
  simp [orStep, LayeredCircuit.depth_par]

private theorem wireSet_orStep {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) :
    (orStep a b t hab hat hbt).wireSet = {a, b, t} := by
  ext j
  simp only [orStep, LayeredCircuit.wireSet_seq, LayeredCircuit.wireSet_par, wireSet_xGate,
    wireSet_toffoliGate, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
  tauto

private theorem eval_orStep_ket {m : ℕ} (a b t : Fin m)
    (hab : a ≠ b) (hat : a ≠ t) (hbt : b ≠ t) (x : Fin m → Bool) (ht : x t = false) :
    (orStep a b t hab hat hbt).eval (ket x) = ket (Function.update x t (x a || x b)) := by
  simp only [orStep, LayeredCircuit.eval_seq, LayeredCircuit.eval_par, eval_xGate_ket,
    eval_toffoliGate_ket]
  congr 1
  funext j
  by_cases hjt : j = t
  · subst j
    simp only [Function.update_self, Function.update_of_ne hab, Function.update_of_ne hab.symm,
      Function.update_of_ne hat, Function.update_of_ne hbt,
      Function.update_of_ne hat.symm, Function.update_of_ne hbt.symm, ht]
    cases x a <;> cases x b <;> rfl
  · by_cases hja : j = a
    · subst j
      simp [Function.update_of_ne hab, Function.update_of_ne hat]
    · by_cases hjb : j = b
      · subst j
        simp [Function.update_of_ne hab.symm, Function.update_of_ne hbt]
      · simp [Function.update_of_ne hja, Function.update_of_ne hjb, Function.update_of_ne hjt]

private noncomputable def ltConstPrefix {m q : ℕ} (c : ℕ) (d : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hdc : Disjoint (Finset.univ.image d) (Finset.univ.image carry)) :
    (k : ℕ) → k ≤ q → LayeredCircuit m
  | 0, _ => LayeredCircuit.empty m
  | k + 1, hk =>
    have hdk_ck : d ⟨k, hk⟩ ≠ carry ⟨k, by omega⟩ := ne_of_disjoint_image hdc _ _
    have hdk_cn : d ⟨k, hk⟩ ≠ carry ⟨k + 1, by omega⟩ := ne_of_disjoint_image hdc _ _
    have hck_cn : carry ⟨k, by omega⟩ ≠ carry ⟨k + 1, by omega⟩ :=
      fun h ↦ by have := Fin.mk.inj (carry.injective h); omega
    let step := if Nat.testBit c k then
      toffoliGate (d ⟨k, hk⟩) (carry ⟨k, by omega⟩) (carry ⟨k + 1, by omega⟩) hdk_ck hdk_cn hck_cn
    else orStep (d ⟨k, hk⟩) (carry ⟨k, by omega⟩) (carry ⟨k + 1, by omega⟩) hdk_ck hdk_cn hck_cn
    LayeredCircuit.seq (ltConstPrefix c d carry hdc k (by omega)) step

/-- Read-only `q`-bit `<`-comparator against a fixed constant `c` (`depth ≤ 3 * q`): writes
`decide (c % 2^q < decodeBits d)` into `carry ⟨q, _⟩`, leaving `d` and external wires unchanged. -/
noncomputable def ltConstCircuit {m q : ℕ} (c : ℕ) (d : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hdc : Disjoint (Finset.univ.image d) (Finset.univ.image carry)) : LayeredCircuit m :=
  ltConstPrefix c d carry hdc q le_rfl

theorem depth_ltConstCircuit_le {m q : ℕ} (c : ℕ) (d : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hdc : Disjoint (Finset.univ.image d) (Finset.univ.image carry)) :
    (ltConstCircuit c d carry hdc).depth ≤ 3 * q := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q), (ltConstPrefix c d carry hdc k hk).depth ≤ 3 * k := by
    intro k
    induction k with
    | zero => intro _; simp [ltConstPrefix]
    | succ k ih =>
      intro hk
      simp only [ltConstPrefix, LayeredCircuit.depth_seq]
      have hih := ih (by omega)
      cases Nat.testBit c k <;> simp [depth_orStep] <;> omega
  exact hpre q le_rfl

theorem wireSet_ltConstCircuit_subset {m q : ℕ} (c : ℕ) (d : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hdc : Disjoint (Finset.univ.image d) (Finset.univ.image carry)) :
    (ltConstCircuit c d carry hdc).wireSet ⊆ Finset.univ.image d ∪ Finset.univ.image carry := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      (ltConstPrefix c d carry hdc k hk).wireSet ⊆
        Finset.univ.image d ∪ Finset.univ.image carry := by
    intro k
    induction k with
    | zero => intro _; simp [ltConstPrefix]
    | succ k ih =>
      intro hk j hj
      simp only [ltConstPrefix, LayeredCircuit.wireSet_seq, Finset.mem_union] at hj
      rcases hj with hj | hj
      · exact ih (by omega) hj
      · cases hb : Nat.testBit c k
        · simp only [hb, Bool.false_eq_true, ↓reduceIte, wireSet_orStep, Finset.mem_insert,
            Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
        · simp only [hb, ↓reduceIte, wireSet_toffoliGate, Finset.mem_insert,
            Finset.mem_singleton] at hj
          rcases hj with rfl | rfl | rfl
          · exact Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
          · exact Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ _))
  exact hpre q le_rfl

/-- Exact basis action of `ltConstCircuit`: writes `decide (c % 2^q < decodeBits d)` into
`carry q`, leaving all wires outside `carry` unchanged. -/
theorem eval_ltConstCircuit_ket {m q : ℕ} (c : ℕ) (d : Fin q ↪ Fin m)
    (carry : Fin (q + 1) ↪ Fin m)
    (hdc : Disjoint (Finset.univ.image d) (Finset.univ.image carry))
    (x : Fin m → Bool) (hclean : ∀ i : Fin (q + 1), x (carry i) = false) :
    ∃ y : Fin m → Bool,
      (ltConstCircuit c d carry hdc).eval (ket x) = ket y ∧
      (∀ j, j ∉ Finset.univ.image carry → y j = x j) ∧
      y (carry ⟨q, Nat.lt_succ_self q⟩) = decide (c % 2 ^ q < decodeBits (x ∘ d)) := by
  have hpre : ∀ (k : ℕ) (hk : k ≤ q),
      ∃ y : Fin m → Bool,
        (ltConstPrefix c d carry hdc k hk).eval (ket x) = ket y ∧
        (∀ j, j ∉ Finset.univ.image carry → y j = x j) ∧
        (∀ i : Fin (q + 1), k < i.val → y (carry i) = false) ∧
        y (carry ⟨k, by omega⟩) = decide (c % 2 ^ k < decodeBitsPrefix (x ∘ d) k hk) := by
    intro k
    induction k with
    | zero =>
      intro _
      refine ⟨x, by simp [ltConstPrefix], fun _ _ ↦ rfl, fun i _ ↦ hclean i, ?_⟩
      simp [hclean 0, decodeBitsPrefix]
    | succ k ih =>
      intro hk
      obtain ⟨y, hy_eval, hy_off, hy_c, hy_lt⟩ := ih (by omega)
      have hy_d : y (d ⟨k, hk⟩) = x (d ⟨k, hk⟩) := hy_off _ fun hm ↦
        Finset.disjoint_left.mp hdc (Finset.mem_image_of_mem _ (Finset.mem_univ _)) hm
      have hy_cn : y (carry ⟨k + 1, by omega⟩) = false :=
        hy_c ⟨k + 1, by omega⟩ (show k < k + 1 by omega)
      have hc_eq : c % 2 ^ (k + 1) = c % 2 ^ k + (if Nat.testBit c k then 2 ^ k else 0) := by
        rw [← decodeBitsPrefix_encodeBits (q := k + 1) c (k + 1) le_rfl]
        simp only [decodeBitsPrefix, encodeBits,
          decodeBitsPrefix_encodeBits (q := k + 1) c k (by omega)]
        rfl
      have hd_lt := decodeBitsPrefix_lt (x ∘ d) k (by omega)
      have hc_lt : c % 2 ^ k < 2 ^ k := Nat.mod_lt c (by positivity)
      cases hbit : Nat.testBit c k
      · set z := Function.update y (carry ⟨k + 1, by omega⟩)
          (y (d ⟨k, hk⟩) || y (carry ⟨k, by omega⟩))
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · simp only [ltConstPrefix, LayeredCircuit.eval_seq, hy_eval, hbit, Bool.false_eq_true,
            ↓reduceIte]
          exact eval_orStep_ket _ _ _ _ _ _ y hy_cn
        · intro j hj
          have hne : j ≠ carry ⟨k + 1, by omega⟩ := fun h ↦
            hj (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, h.symm⟩)
          simp only [z, Function.update_of_ne hne]
          exact hy_off j hj
        · intro i hi
          have hne : carry i ≠ carry ⟨k + 1, by omega⟩ := fun h ↦ by
            have := Fin.mk.inj (carry.injective h); omega
          simp only [z, Function.update_of_ne hne]
          exact hy_c i (by omega)
        · simp only [z, Function.update_self, hy_d, hy_lt, hc_eq, hbit, Bool.false_eq_true,
            ↓reduceIte, add_zero, decodeBitsPrefix, Function.comp_apply]
          by_cases hx : x (d ⟨k, hk⟩) = true
          · simp only [hx, Bool.true_or, ↓reduceIte]
            exact (decide_eq_true (by omega)).symm
          · simp only [Bool.eq_false_iff.mpr hx, Bool.false_or, Bool.false_eq_true, ↓reduceIte,
              add_zero]
      · set z := Function.update y (carry ⟨k + 1, by omega⟩)
          (y (carry ⟨k + 1, by omega⟩) ^^ (y (d ⟨k, hk⟩) && y (carry ⟨k, by omega⟩)))
        refine ⟨z, ?_, ?_, ?_, ?_⟩
        · simp only [ltConstPrefix, LayeredCircuit.eval_seq, hy_eval, hbit, ↓reduceIte]
          exact eval_toffoliGate_ket _ _ _ _ _ _ y
        · intro j hj
          have hne : j ≠ carry ⟨k + 1, by omega⟩ := fun h ↦
            hj (Finset.mem_image.mpr ⟨⟨k + 1, by omega⟩, Finset.mem_univ _, h.symm⟩)
          simp only [z, Function.update_of_ne hne]
          exact hy_off j hj
        · intro i hi
          have hne : carry i ≠ carry ⟨k + 1, by omega⟩ := fun h ↦ by
            have := Fin.mk.inj (carry.injective h); omega
          simp only [z, Function.update_of_ne hne]
          exact hy_c i (by omega)
        · simp only [z, Function.update_self, hy_cn, Bool.false_xor, hy_d, hy_lt, hc_eq, hbit,
            ↓reduceIte, decodeBitsPrefix, Function.comp_apply]
          by_cases hx : x (d ⟨k, hk⟩) = true
          · simp only [hx, Bool.true_and, ↓reduceIte]
            apply Bool.eq_iff_iff.mpr; simp only [decide_eq_true_eq]; omega
          · simp only [Bool.eq_false_iff.mpr hx, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
              add_zero]
            exact (decide_eq_false (by omega)).symm
  obtain ⟨y, h1, h2, _, h4⟩ := hpre q le_rfl
  rw [decodeBitsPrefix_full] at h4
  exact ⟨y, h1, h2, h4⟩

end

end Papers.arxiv_2309_01250
