/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bianca Sosnovski, "Cryptanalysis of a
   Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field",
   arXiv:2308.15765 (v3), https://arxiv.org/abs/2308.15765. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2308_15765.CayleyHash
import Mathlib.Tactic.LinearCombination

/-!
# The Ghaffari–Mostaghim Hash Function and Monico's Modular Subset-Sum Attack

This module formalizes Section 3.2 and Section 4 of Bianca Sosnovski,
*Cryptanalysis of a Cayley Hash Function Based on Affine Maps in one Variable over a Finite Field*
(`arXiv:2308.15765v3`).

## Main definitions and results

* `bitvecXor`, `xorPad`, `ssHash2`:
  bitwise XOR padding `H(m) ⊕ c_rnd` and the two-pass Shpilrain–Sosnovski hash
  `H₂(m) = H(m ‖ (H(m) ⊕ c_rnd))` (Section 3.2, line 208).
* `IsGMParam`, `isGMParam_ssGen0_mul_ssGen1`, `gmStepFactor`, `gmHashShift`, `gmHash`,
  `gmHash_eq_fin_prod`, `gmHash2`:
  the Ghaffari–Mostaghim periodic perturbation hash `Ĥ(m) = ∏_{i=1}^l C_i` with
  `C_i = f_{m_i}` if `t ∤ i` and `C_i = f_{m_i} g` if `t ∣ i`, and its two-pass variant
  `Ĥ₂(m) = Ĥ(m ‖ (Ĥ(m) ⊕ c_rnd))` (Section 3.2, lines 210–217).
* `gmHashShift_append`, `gmHashShift_eq_of_mod_eq`, `gmHash_append_of_dvd`,
  `gmHash_eq_ssGroupHash_of_lt`, `gmHash_eq_ssGroupHash_mul_of_length_eq`,
  `gmExtraMulCount_eq_div`:
  structural decomposition laws for `Ĥ`, including the `t`-divisible prefix homomorphism law
  `Ĥ(m₁ ‖ m₂) = Ĥ(m₁) Ĥ(m₂)` when `t ∣ |m₁|`, evaluation on a single `t`-bit block
  `Ĥ(B) = H(B) g`, and the operation-count identity showing `⌊l / t⌋` extra multiplications by `g`
  (Section 3.2, line 219).
* `countZeros`, `countOnes`, `affineLinear_ssGroupHash`, `monicoPairBits`, `monicoPrefixWord`,
  `monicoBasePrefix`, `monicoBaseWord`, `modularSubsetSum`, `modularSubsetSumSix`,
  `modularSubsetSum_eq_sum`, `monico_subsetSum_soundness`:
  the algebraic identities of Monico's attack in Section 4 (`r = 2^a 3^b`, `L = a + b`, and the
  `AB ↔ BA` generator-swap reduction to `∑_{j=0}^{n-1} x_j 6^j ≡ s - u (mod p)`).
-/

public section

namespace Papers.arxiv_2308_15765

open Matrix TauCeti

/-! ## Section 3.2: Bit-String XOR Padding and Two-Pass Hash Constructions -/

/-- Componentwise XOR `x ⊕ y` of two bit strings (Section 3.2, lines 208 and 217). -/
def bitvecXor (x y : List Bool) : List Bool :=
  List.zipWith Bool.xor x y

@[simp]
theorem bitvecXor_apply (x y : List Bool) :
    bitvecXor x y = List.zipWith Bool.xor x y := by
  rfl

/-- Encoding a group element `z ∈ G` as a bit string and XORing with a constant bit string
`c_rnd` to form `z ⊕ c_rnd` (Section 3.2, lines 208 and 217). -/
def xorPad {G : Type*} (encode : G → List Bool) (c_rnd : List Bool) (z : G) : List Bool :=
  bitvecXor (encode z) c_rnd

@[simp]
theorem xorPad_apply {G : Type*} (encode : G → List Bool) (c_rnd : List Bool) (z : G) :
    xorPad encode c_rnd z = List.zipWith Bool.xor (encode z) c_rnd := by
  rfl

/-- The two-pass Shpilrain–Sosnovski hash `H₂(m) = H(m ‖ (H(m) ⊕ c_rnd))`
(Section 3.2, line 208). -/
def ssHash2 (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    (m : List Bool) : TauCeti.AffineGroup (ZMod p) :=
  ssGroupHash p hp (m ++ xorPad encode c_rnd (ssGroupHash p hp m))

theorem ssHash2_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    (m : List Bool) :
    ssHash2 p hp encode c_rnd m =
      ssGroupHash p hp (m ++ xorPad encode c_rnd (ssGroupHash p hp m)) := by
  rfl

/-! ## Section 3.2: The Ghaffari–Mostaghim Hash Function `Ĥ` and `Ĥ₂` -/

/-- Standing parameter requirements for the Ghaffari–Mostaghim hash (Section 3.2, lines 210–211):
`t > 1` and `g ∈ G \ {e, f₀, f₁}` where `G = ⟨f₀, f₁⟩`. -/
def IsGMParam (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) : Prop :=
  1 < t ∧ g ∈ ssSubgroup p hp ∧ g ≠ 1 ∧ g ≠ ssGen0 p hp ∧ g ≠ ssGen1 p hp

@[simp]
theorem isGMParam_iff (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) :
    IsGMParam p hp t g ↔
      1 < t ∧ g ∈ ssSubgroup p hp ∧ g ≠ 1 ∧ g ≠ ssGen0 p hp ∧ g ≠ ssGen1 p hp :=
  Iff.rfl

/-- Standing-parameter non-vacuity: for every prime `p > 3` and every integer `t > 1`, the
product `g = f₀ f₁` belongs to `G \ {e, f₀, f₁}` and satisfies `IsGMParam p hp t (f₀ * f₁)`. -/
theorem isGMParam_ssGen0_mul_ssGen1 (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 1 < t) :
    IsGMParam p hp t (ssGen0 p hp * ssGen1 p hp) := by
  rw [isGMParam_iff]
  refine ⟨ht, Subgroup.mul_mem _ (ssGen0_mem_ssSubgroup p hp) (ssGen1_mem_ssSubgroup p hp),
    ?_, ?_, ?_⟩
  · intro h
    have htr := congrArg affineTranslation h
    simp only [affineTranslation_mul, affineTranslation_ssGen0, affineLinear_ssGen0,
      affineTranslation_ssGen1, affineTranslation_one] at htr
    have h3 : (3 : ZMod p) = 0 := by linear_combination htr
    exact three_ne_zero_zmod hp h3
  · intro h
    have htr := congrArg affineTranslation h
    simp only [affineTranslation_mul, affineTranslation_ssGen0, affineLinear_ssGen0,
      affineTranslation_ssGen1] at htr
    have h2 : (2 : ZMod p) = 0 := by linear_combination htr
    exact two_ne_zero_zmod hp h2
  · intro h
    have htr := congrArg affineTranslation h
    simp only [affineTranslation_mul, affineTranslation_ssGen0, affineLinear_ssGen0,
      affineTranslation_ssGen1] at htr
    have h2 : (2 : ZMod p) = 0 := by linear_combination htr
    exact two_ne_zero_zmod hp h2

/-- The 1-indexed step factor `C_i` in the Ghaffari–Mostaghim hash (Section 3.2, lines 214–216):
`C_i = f_{m_i}` if `t ∤ i`, and `C_i = f_{m_i} g` if `t ∣ i`. -/
def gmStepFactor (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (i : ℕ) (b : Bool) :
    TauCeti.AffineGroup (ZMod p) :=
  if t ∣ i then ssGen p hp b * g else ssGen p hp b

theorem gmStepFactor_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (i : ℕ) (b : Bool) :
    gmStepFactor p hp t g i b = if t ∣ i then ssGen p hp b * g else ssGen p hp b := by
  rfl

@[simp]
theorem gmStepFactor_of_dvd (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {i : ℕ} (hi : t ∣ i) (b : Bool) :
    gmStepFactor p hp t g i b = ssGen p hp b * g := by
  simp [gmStepFactor, hi]

@[simp]
theorem gmStepFactor_of_not_dvd (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {i : ℕ} (hi : ¬ t ∣ i) (b : Bool) :
    gmStepFactor p hp t g i b = ssGen p hp b := by
  simp [gmStepFactor, hi]

/-- Phase-shifted Ghaffari–Mostaghim product starting after `offset` preceding bits, so that
the next bit of `m` is at 1-indexed position `offset + 1`. -/
def gmHashShift (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) :
    ℕ → List Bool → TauCeti.AffineGroup (ZMod p)
  | _, [] => 1
  | offset, b :: rest =>
      gmStepFactor p hp t g (offset + 1) b * gmHashShift p hp t g (offset + 1) rest

@[simp]
theorem gmHashShift_nil (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (offset : ℕ) :
    gmHashShift p hp t g offset [] = 1 := by
  rfl

@[simp]
theorem gmHashShift_cons (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (offset : ℕ) (b : Bool) (rest : List Bool) :
    gmHashShift p hp t g offset (b :: rest) =
      gmStepFactor p hp t g (offset + 1) b * gmHashShift p hp t g (offset + 1) rest := by
  rfl

/-- Concatenation law for the phase-shifted Ghaffari–Mostaghim product:
`gmHashShift offset (m₁ ++ m₂) = gmHashShift offset m₁ * gmHashShift (offset + |m₁|) m₂`. -/
theorem gmHashShift_append (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (offset : ℕ) (m₁ m₂ : List Bool) :
    gmHashShift p hp t g offset (m₁ ++ m₂) =
      gmHashShift p hp t g offset m₁ * gmHashShift p hp t g (offset + m₁.length) m₂ := by
  induction m₁ generalizing offset with
  | nil => simp
  | cons b rest ih =>
    have hlen : offset + 1 + rest.length = offset + (b :: rest).length := by
      simp
      omega
    rw [List.cons_append, gmHashShift_cons, gmHashShift_cons, ih (offset + 1), hlen, mul_assoc]

private theorem dvd_add_one_iff_of_mod_eq {t offset₁ offset₂ : ℕ}
    (hmod : offset₁ % t = offset₂ % t) :
    t ∣ (offset₁ + 1) ↔ t ∣ (offset₂ + 1) := by
  rw [Nat.dvd_iff_mod_eq_zero, Nat.dvd_iff_mod_eq_zero,
    Nat.add_mod, hmod, ← Nat.add_mod]

/-- The phase-shifted Ghaffari–Mostaghim product depends on `offset` only through `offset % t`. -/
theorem gmHashShift_eq_of_mod_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {offset₁ offset₂ : ℕ}
    (hmod : offset₁ % t = offset₂ % t) (m : List Bool) :
    gmHashShift p hp t g offset₁ m = gmHashShift p hp t g offset₂ m := by
  induction m generalizing offset₁ offset₂ with
  | nil => rfl
  | cons b rest ih =>
    simp only [gmHashShift_cons]
    have hdvd : t ∣ (offset₁ + 1) ↔ t ∣ (offset₂ + 1) :=
      dvd_add_one_iff_of_mod_eq hmod
    have hstep : gmStepFactor p hp t g (offset₁ + 1) b =
        gmStepFactor p hp t g (offset₂ + 1) b := by
      simp only [gmStepFactor, hdvd]
    have hmod' : (offset₁ + 1) % t = (offset₂ + 1) % t := by
      rw [Nat.add_mod, hmod, ← Nat.add_mod]
    rw [hstep, ih hmod']

/-- The Ghaffari–Mostaghim hash function `Ĥ : {0, 1}* → G` defined by
`Ĥ(m) = ∏_{i=1}^l C_i` (Section 3.2, lines 213–216). -/
def gmHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (m : List Bool) :
    TauCeti.AffineGroup (ZMod p) :=
  gmHashShift p hp t g 0 m

theorem gmHash_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (m : List Bool) :
    gmHash p hp t g m = gmHashShift p hp t g 0 m := by
  rfl

@[simp]
theorem gmHash_nil (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) :
    gmHash p hp t g [] = 1 := by
  rfl

private theorem gmHashShift_eq_fin_prod (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (offset : ℕ) (m : List Bool) :
    gmHashShift p hp t g offset m =
      (List.ofFn fun i : Fin m.length ↦
        gmStepFactor p hp t g (offset + i.val + 1) (m.get i)).prod := by
  induction m generalizing offset with
  | nil => simp
  | cons b rest ih =>
    simp only [gmHashShift_cons, List.length_cons, List.ofFn_succ, List.prod_cons,
      Fin.val_zero, add_zero, List.get_eq_getElem, List.getElem_cons_zero]
    congr 1
    simpa only [Fin.val_succ, List.get_eq_getElem, List.getElem_cons_succ,
      Nat.add_assoc, Nat.add_comm 1] using ih (offset + 1)

/-- Exact 1-indexed product formula `Ĥ(m) = ∏_{i=1}^l C_i` (Section 3.2, lines 213–216):
for `m = b₁ ⋯ b_l`, `gmHash` equals the ordered product over `i : Fin m.length` of
`gmStepFactor p hp t g (i.val + 1) (m.get i)`. -/
theorem gmHash_eq_fin_prod (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (m : List Bool) :
    gmHash p hp t g m =
      (List.ofFn fun i : Fin m.length ↦
        gmStepFactor p hp t g (i.val + 1) (m.get i)).prod := by
  simpa [gmHash] using gmHashShift_eq_fin_prod p hp t g 0 m

/-- Concatenation formula for `Ĥ(m₁ ‖ m₂)`: the suffix `m₂` is evaluated with phase shift
`|m₁|` (and therefore phase shift `|m₁| % t`). -/
theorem gmHash_append (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (m₁ m₂ : List Bool) :
    gmHash p hp t g (m₁ ++ m₂) =
      gmHash p hp t g m₁ * gmHashShift p hp t g m₁.length m₂ := by
  simpa [gmHash] using gmHashShift_append p hp t g 0 m₁ m₂

/-- When `t ∣ |m₁|`, `Ĥ` acts as a multiplicative homomorphism across `m₁ ‖ m₂`:
`Ĥ(m₁ ‖ m₂) = Ĥ(m₁) * Ĥ(m₂)`. -/
theorem gmHash_append_of_dvd (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {m₁ : List Bool} (m₂ : List Bool)
    (hdvd : t ∣ m₁.length) :
    gmHash p hp t g (m₁ ++ m₂) = gmHash p hp t g m₁ * gmHash p hp t g m₂ := by
  rw [gmHash_append]
  have hmod : m₁.length % t = 0 % t := by
    rw [Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_mod]
  rw [gmHashShift_eq_of_mod_eq p hp t g hmod m₂]
  rfl

/-- When `offset + m.length < t`, no step index in `[offset + 1, offset + m.length]` is
divisible by `t`, so `gmHashShift` coincides with the unperturbed Shpilrain–Sosnovski hash
`ssGroupHash`. -/
theorem gmHashShift_eq_ssGroupHash_of_lt (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) (offset : ℕ) (m : List Bool)
    (hlt : offset + m.length < t) :
    gmHashShift p hp t g offset m = ssGroupHash p hp m := by
  induction m generalizing offset with
  | nil => simp
  | cons b rest ih =>
    simp only [List.length_cons] at hlt
    have hnotdvd : ¬ t ∣ (offset + 1) := by
      apply Nat.not_dvd_of_pos_of_lt (by omega) (by omega)
    rw [gmHashShift_cons, ssGroupHash_cons, gmStepFactor_of_not_dvd p hp t g hnotdvd,
      ih (offset + 1) (by omega)]

/-- On any message `m` of length strictly less than `t`, `Ĥ(m) = H(m)`. -/
theorem gmHash_eq_ssGroupHash_of_lt (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p)) {m : List Bool} (hlt : m.length < t) :
    gmHash p hp t g m = ssGroupHash p hp m :=
  gmHashShift_eq_ssGroupHash_of_lt p hp t g 0 m (by simpa using hlt)

/-- On any block `B` of length `t > 0`, `Ĥ(B) = H(B) * g`, since `t` divides only the final
1-indexed bit position `t` of `B` (Section 3.2, lines 213–216). -/
theorem gmHash_eq_ssGroupHash_mul_of_length_eq (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {t : ℕ} (ht : 0 < t) (g : TauCeti.AffineGroup (ZMod p)) {B : List Bool}
    (hB : B.length = t) :
    gmHash p hp t g B = ssGroupHash p hp B * g := by
  have hne : B ≠ [] := by
    intro hnil
    simp [hnil] at hB
    omega
  rw [← List.dropLast_append_getLast hne]
  have hlen_init : B.dropLast.length = t - 1 := by
    rw [List.length_dropLast, hB]
  rw [gmHash_append, ssGroupHash_append]
  have hinit : gmHash p hp t g B.dropLast = ssGroupHash p hp B.dropLast :=
    gmHash_eq_ssGroupHash_of_lt p hp t g (by omega)
  rw [hinit, hlen_init]
  have hlast : gmHashShift p hp t g (t - 1) [B.getLast hne] =
      ssGen p hp (B.getLast hne) * g := by
    have h1 : t - 1 + 1 = t := Nat.sub_add_cancel ht
    simp [gmHashShift, h1]
  rw [hlast, ssGroupHash_singleton, mul_assoc]

/-- The number of 1-indexed positions `i ∈ {1, ..., l}` where `t ∣ i` (i.e. the number of
extra multiplications by `g` performed by `Ĥ` on an input of length `l` compared to `H`,
Section 3.2, line 219). -/
def gmExtraMulCount (t l : ℕ) : ℕ :=
  ((List.range l).filter (fun i ↦ decide (t ∣ (i + 1)))).length

theorem gmExtraMulCount_apply (t l : ℕ) :
    gmExtraMulCount t l = ((List.range l).filter (fun i ↦ decide (t ∣ (i + 1)))).length := by
  rfl

theorem gmExtraMulCount_zero_left (l : ℕ) : gmExtraMulCount 0 l = 0 := by
  simp [gmExtraMulCount]

theorem gmExtraMulCount_zero_right (t : ℕ) : gmExtraMulCount t 0 = 0 := by
  rfl

/-- The number of extra multiplications by `g` performed by `Ĥ` on a bit string of
length `l` is `⌊l / t⌋ = l / t` (Section 3.2, line 219). -/
theorem gmExtraMulCount_eq_div (t l : ℕ) :
    gmExtraMulCount t l = l / t := by
  induction l with
  | zero =>
    simp [gmExtraMulCount]
  | succ l ih =>
    unfold gmExtraMulCount at ih ⊢
    rw [List.range_succ, List.filter_append, List.length_append, ih, Nat.succ_div]
    by_cases hd : t ∣ (l + 1) <;> simp [hd]

/-- The two-pass Ghaffari–Mostaghim hash function `Ĥ₂(m) = Ĥ(m ‖ (Ĥ(m) ⊕ c_rnd))`
(Section 3.2, line 217). -/
def gmHash2 (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    (m : List Bool) : TauCeti.AffineGroup (ZMod p) :=
  gmHash p hp t g (m ++ xorPad encode c_rnd (gmHash p hp t g m))

theorem gmHash2_apply (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (t : ℕ) (g : TauCeti.AffineGroup (ZMod p))
    (encode : TauCeti.AffineGroup (ZMod p) → List Bool) (c_rnd : List Bool)
    (m : List Bool) :
    gmHash2 p hp t g encode c_rnd m =
      gmHash p hp t g (m ++ xorPad encode c_rnd (gmHash p hp t g m)) := by
  rfl

/-! ## Section 4: Monico's Algorithm and the Modular Subset-Sum Reduction -/

/-- Number of `0` bits (`false`) in a bit string `m` (denoted `a` in Section 4, line 227). -/
def countZeros (m : List Bool) : ℕ :=
  m.count false

theorem countZeros_apply (m : List Bool) : countZeros m = m.count false := by
  rfl

/-- Number of `1` bits (`true`) in a bit string `m` (denoted `b` in Section 4, line 227). -/
def countOnes (m : List Bool) : ℕ :=
  m.count true

theorem countOnes_apply (m : List Bool) : countOnes m = m.count true := by
  rfl

@[simp]
theorem countZeros_nil : countZeros [] = 0 := by
  rfl

@[simp]
theorem countOnes_nil : countOnes [] = 0 := by
  rfl

@[simp]
theorem countZeros_cons (b : Bool) (m : List Bool) :
    countZeros (b :: m) = (if b then 0 else 1) + countZeros m := by
  cases b
  · simp [countZeros, Nat.add_comm]
  · simp [countZeros]

@[simp]
theorem countOnes_cons (b : Bool) (m : List Bool) :
    countOnes (b :: m) = (if b then 1 else 0) + countOnes m := by
  cases b
  · simp [countOnes]
  · simp [countOnes, Nat.add_comm]

@[simp]
theorem countZeros_append (m₁ m₂ : List Bool) :
    countZeros (m₁ ++ m₂) = countZeros m₁ + countZeros m₂ :=
  List.count_append

@[simp]
theorem countOnes_append (m₁ m₂ : List Bool) :
    countOnes (m₁ ++ m₂) = countOnes m₁ + countOnes m₂ :=
  List.count_append

@[simp]
theorem countZeros_replicate_false (n : ℕ) :
    countZeros (List.replicate n false) = n := by
  simp [countZeros]

@[simp]
theorem countOnes_replicate_false (n : ℕ) :
    countOnes (List.replicate n false) = 0 := by
  simp [countOnes, List.count_replicate]

/-- For every bit string `m` of length `L`, `L = a + b` where `a` is the number of zeros and
`b` is the number of ones (Section 4, line 227). -/
theorem length_eq_countZeros_add_countOnes (m : List Bool) :
    m.length = countZeros m + countOnes m := by
  induction m with
  | nil => rfl
  | cons b rest ih =>
    cases b <;> simp [countZeros, countOnes] at ih ⊢ <;> omega

/-- The linear coefficient `r` of `H(m) = f_{m₁} ⋯ f_{m_L}` satisfies `r = 2^a 3^b` in `ZMod p`,
where `a = countZeros m` and `b = countOnes m` (Section 4, line 227). -/
theorem affineLinear_ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p) (m : List Bool) :
    affineLinear (ssGroupHash p hp m) =
      (2 : ZMod p) ^ countZeros m * (3 : ZMod p) ^ countOnes m := by
  induction m with
  | nil => simp
  | cons b rest ih =>
    cases b <;> simp [countZeros, countOnes, ih] <;> ring

/-- Monico's exponent-recovery identity (Section 4, line 227): multiplying the linear
coefficient `r = affineLinear (H(m))` by `3^{-b}` recovers `2^a` in `ZMod p`. -/
theorem three_inv_pow_mul_affineLinear_ssGroupHash (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (m : List Bool) :
    ((3 : ZMod p)⁻¹) ^ countOnes m * affineLinear (ssGroupHash p hp m) =
      (2 : ZMod p) ^ countZeros m := by
  rw [affineLinear_ssGroupHash]
  have h3 : (3 : ZMod p) ≠ 0 := three_ne_zero_zmod hp
  calc
    ((3 : ZMod p)⁻¹) ^ countOnes m *
        ((2 : ZMod p) ^ countZeros m * (3 : ZMod p) ^ countOnes m) =
        (2 : ZMod p) ^ countZeros m *
          (((3 : ZMod p)⁻¹) ^ countOnes m * (3 : ZMod p) ^ countOnes m) := by
      ring
    _ = (2 : ZMod p) ^ countZeros m := by
      rw [← mul_pow, inv_mul_cancel₀ h3, one_pow, mul_one]

/-- The 2-bit pair `[false, true]` corresponding to `AB = f₀ f₁` for `x_j = 0` (`false`) and
`[true, false]` corresponding to `BA = f₁ f₀` for `x_j = 1` (`true`) in Monico's swap attack
(Section 4, line 239). -/
def monicoPairBits (b : Bool) : List Bool :=
  if b then [true, false] else [false, true]

@[simp]
theorem monicoPairBits_false : monicoPairBits false = [false, true] := by
  rfl

@[simp]
theorem monicoPairBits_true : monicoPairBits true = [true, false] := by
  rfl

@[simp]
theorem affineLinear_ssGroupHash_monicoPairBits (p : ℕ) [Fact p.Prime] (hp : 3 < p) (b : Bool) :
    affineLinear (ssGroupHash p hp (monicoPairBits b)) = 6 := by
  cases b <;> simp [monicoPairBits] <;> ring

@[simp]
theorem affineTranslation_ssGroupHash_monicoPairBits (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (b : Bool) :
    affineTranslation (ssGroupHash p hp (monicoPairBits b)) =
      3 + if b then 1 else 0 := by
  cases b <;> simp [monicoPairBits] <;> ring

/-- The `2n`-bit prefix word obtained by concatenating `AB` (`[false, true]`) where `x_j = false`
and `BA` (`[true, false]`) where `x_j = true` across `x : List Bool` (Section 4, line 239). -/
def monicoPrefixWord (x : List Bool) : List Bool :=
  x.flatMap monicoPairBits

theorem monicoPrefixWord_apply (x : List Bool) :
    monicoPrefixWord x = x.flatMap monicoPairBits := by
  rfl

@[simp]
theorem monicoPrefixWord_nil : monicoPrefixWord [] = [] := by
  rfl

@[simp]
theorem monicoPrefixWord_cons (b : Bool) (rest : List Bool) :
    monicoPrefixWord (b :: rest) = monicoPairBits b ++ monicoPrefixWord rest := by
  simp [monicoPrefixWord]

@[simp]
theorem monicoPrefixWord_append (x y : List Bool) :
    monicoPrefixWord (x ++ y) = monicoPrefixWord x ++ monicoPrefixWord y := by
  simp [monicoPrefixWord, List.flatMap_append]

/-- The unswapped `2n`-bit prefix `(AB)^n` corresponding to `x = 0^n` (Section 4, line 239). -/
def monicoBasePrefix (n : ℕ) : List Bool :=
  monicoPrefixWord (List.replicate n false)

theorem monicoBasePrefix_apply (n : ℕ) :
    monicoBasePrefix n = monicoPrefixWord (List.replicate n false) := by
  rfl

@[simp]
theorem monicoBasePrefix_zero : monicoBasePrefix 0 = [] := by
  rfl

theorem monicoBasePrefix_succ (n : ℕ) :
    monicoBasePrefix (n + 1) = [false, true] ++ monicoBasePrefix n := by
  simp [monicoBasePrefix, List.replicate_succ]

@[simp]
theorem countZeros_monicoPrefixWord (x : List Bool) :
    countZeros (monicoPrefixWord x) = x.length := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
    cases b <;>
      simp [monicoPrefixWord, monicoPairBits, countZeros] at ih ⊢ <;>
      omega

@[simp]
theorem countOnes_monicoPrefixWord (x : List Bool) :
    countOnes (monicoPrefixWord x) = x.length := by
  induction x with
  | nil => rfl
  | cons b rest ih =>
    cases b <;>
      simp [monicoPrefixWord, monicoPairBits, countOnes] at ih ⊢ <;>
      omega

@[simp]
theorem affineLinear_ssGroupHash_monicoPrefixWord (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (x : List Bool) :
    affineLinear (ssGroupHash p hp (monicoPrefixWord x)) = (6 : ZMod p) ^ x.length := by
  induction x with
  | nil => simp
  | cons b rest ih =>
    simp only [monicoPrefixWord, List.flatMap_cons, ssGroupHash_append, affineLinear_mul,
      affineLinear_ssGroupHash_monicoPairBits, List.length_cons, pow_succ']
    rw [← ih]
    rfl

/-- The general modular subset-sum value `∑_{j=0}^{n-1} x_j r^j (mod p)` in Horner form. -/
def modularSubsetSum (p : ℕ) (r : ZMod p) : List Bool → ZMod p
  | [] => 0
  | b :: rest => (if b then 1 else 0) + r * modularSubsetSum p r rest

@[simp]
theorem modularSubsetSum_nil (p : ℕ) (r : ZMod p) : modularSubsetSum p r [] = 0 := by
  rfl

@[simp]
theorem modularSubsetSum_cons (p : ℕ) (r : ZMod p) (b : Bool) (rest : List Bool) :
    modularSubsetSum p r (b :: rest) =
      (if b then 1 else 0) + r * modularSubsetSum p r rest := by
  rfl

@[simp]
theorem modularSubsetSum_replicate_false (p : ℕ) (r : ZMod p) (n : ℕ) :
    modularSubsetSum p r (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

/-- Exact finite-sum form of `modularSubsetSum`:
`modularSubsetSum p r x = ∑_{j=0}^{n-1} x_j r^j` in `ZMod p` (Section 4, line 239). -/
theorem modularSubsetSum_eq_sum (p : ℕ) (r : ZMod p) (x : List Bool) :
    modularSubsetSum p r x =
      ∑ j : Fin x.length, (if x.get j then (1 : ZMod p) else 0) * r ^ j.val := by
  induction x with
  | nil => simp
  | cons b rest ih =>
    rw [modularSubsetSum_cons, ih]
    change _ = ∑ j : Fin (rest.length + 1),
      (if (b :: rest).get j then (1 : ZMod p) else 0) * r ^ j.val
    rw [Fin.sum_univ_succ]
    simp only [Fin.val_zero, pow_zero, mul_one, List.get_eq_getElem, List.getElem_cons_zero,
      Fin.val_succ, List.getElem_cons_succ, Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    rw [pow_succ']
    ring

/-- The modular subset-sum value `∑_{j=0}^{n-1} x_j 6^j (mod p)` in Monico's attack
(Section 4, line 239). -/
def modularSubsetSumSix (p : ℕ) : List Bool → ZMod p :=
  modularSubsetSum p 6

theorem modularSubsetSumSix_apply (p : ℕ) (x : List Bool) :
    modularSubsetSumSix p x = modularSubsetSum p 6 x := by
  rfl

@[simp]
theorem modularSubsetSumSix_nil (p : ℕ) : modularSubsetSumSix p [] = 0 := by
  rfl

@[simp]
theorem modularSubsetSumSix_cons (p : ℕ) (b : Bool) (rest : List Bool) :
    modularSubsetSumSix p (b :: rest) =
      (if b then 1 else 0) + 6 * modularSubsetSumSix p rest := by
  rfl

@[simp]
theorem modularSubsetSumSix_replicate_false (p : ℕ) (n : ℕ) :
    modularSubsetSumSix p (List.replicate n false) = 0 :=
  modularSubsetSum_replicate_false p 6 n

/-- Exact finite-sum form of `modularSubsetSumSix` (`∑_{j=0}^{n-1} x_j 6^j mod p`,
Section 4, line 239). -/
theorem modularSubsetSumSix_eq_sum (p : ℕ) (x : List Bool) :
    modularSubsetSumSix p x =
      ∑ j : Fin x.length, (if x.get j then (1 : ZMod p) else 0) * (6 : ZMod p) ^ j.val :=
  modularSubsetSum_eq_sum p 6 x

/-- Replacing `(AB)^n` by `∏_{j=0}^{n-1} P(x_j)` shifts the translation coefficient in
`ZMod p` by exactly `∑_{j=0}^{n-1} x_j 6^j` (Section 4, line 239). -/
theorem affineTranslation_monicoPrefixWord_sub_base (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (x : List Bool) :
    affineTranslation (ssGroupHash p hp (monicoPrefixWord x)) -
      affineTranslation (ssGroupHash p hp (monicoBasePrefix x.length)) =
      modularSubsetSumSix p x := by
  induction x with
  | nil =>
    simp
  | cons b rest ih =>
    simp only [monicoPrefixWord, monicoBasePrefix, List.length_cons, List.replicate_succ,
      List.flatMap_cons, ssGroupHash_append, affineTranslation_mul,
      affineTranslation_ssGroupHash_monicoPairBits,
      affineLinear_ssGroupHash_monicoPairBits, modularSubsetSumSix_cons,
      Bool.false_eq_true, ↓reduceIte]
    have ih' :
        affineTranslation (ssGroupHash p hp (rest.flatMap monicoPairBits)) -
          affineTranslation
            (ssGroupHash p hp ((List.replicate rest.length false).flatMap monicoPairBits)) =
          modularSubsetSumSix p rest := ih
    linear_combination 6 * ih'

/-- **Algebraic soundness of Monico's modular subset-sum reduction** (Section 4, lines 229–240):
For any base factorization `U = H((AB)^n ‖ tail)` with matrix `![![r, u], ![0, 1]]` and any target
`Y` with the same linear coefficient `r = 2^a 3^b` and translation `s`, replacing the prefix
`(AB)^n` according to `x ∈ {0, 1}^n` yields `H(monicoPrefixWord x ‖ tail) = Y` if and only if
`∑_{j=0}^{n-1} x_j 6^j = s - u` in `ZMod p`. -/
theorem monico_subsetSum_soundness (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    (x : List Bool) (tail : List Bool) (Y : TauCeti.AffineGroup (ZMod p))
    (hr : affineLinear Y =
      affineLinear (ssGroupHash p hp (monicoBasePrefix x.length ++ tail))) :
    ssGroupHash p hp (monicoPrefixWord x ++ tail) = Y ↔
      modularSubsetSumSix p x =
        affineTranslation Y -
          affineTranslation (ssGroupHash p hp (monicoBasePrefix x.length ++ tail)) := by
  rw [affineGroup_ext_iff]
  have hlin :
      affineLinear (ssGroupHash p hp (monicoPrefixWord x ++ tail)) =
        affineLinear (ssGroupHash p hp (monicoBasePrefix x.length ++ tail)) := by
    simp [monicoBasePrefix]
  have htr :
      affineTranslation (ssGroupHash p hp (monicoPrefixWord x ++ tail)) -
        affineTranslation (ssGroupHash p hp (monicoBasePrefix x.length ++ tail)) =
        modularSubsetSumSix p x := by
    simp only [ssGroupHash_append, affineTranslation_mul,
      affineLinear_ssGroupHash_monicoPrefixWord, monicoBasePrefix, List.length_replicate]
    have hpre := affineTranslation_monicoPrefixWord_sub_base p hp x
    simp only [monicoBasePrefix] at hpre
    linear_combination hpre
  constructor
  · rintro ⟨_, hts⟩
    rw [← htr, hts]
  · intro hsum
    exact ⟨hlin.trans hr.symm, sub_left_inj.mp (htr.trans hsum)⟩

/-- Canonical base word `(AB)^{\min(a, b)} A^{a - \min(a, b)} B^{b - \min(a, b)}` of Monico's
attack having exactly `a` zeros, `b` ones, and leading `(AB)^n` prefix with `n = min a b`
(Section 4, lines 229–237). -/
def monicoBaseTail (a b : ℕ) : List Bool :=
  List.replicate (a - min a b) false ++ List.replicate (b - min a b) true

theorem monicoBaseTail_apply (a b : ℕ) :
    monicoBaseTail a b =
      List.replicate (a - min a b) false ++ List.replicate (b - min a b) true := by
  rfl

@[simp]
theorem monicoBaseTail_self (n : ℕ) : monicoBaseTail n n = [] := by
  simp [monicoBaseTail]

/-- Full canonical Monico base word `U` determined by `(a, b)`. -/
def monicoBaseWord (a b : ℕ) : List Bool :=
  monicoBasePrefix (min a b) ++ monicoBaseTail a b

theorem monicoBaseWord_apply (a b : ℕ) :
    monicoBaseWord a b = monicoBasePrefix (min a b) ++ monicoBaseTail a b := by
  rfl

theorem monicoBaseWord_self (n : ℕ) : monicoBaseWord n n = monicoBasePrefix n := by
  simp [monicoBaseWord]

theorem countZeros_monicoBaseWord (a b : ℕ) :
    countZeros (monicoBaseWord a b) = a := by
  rw [monicoBaseWord, monicoBasePrefix, monicoBaseTail, countZeros_append, countZeros_append,
    countZeros_monicoPrefixWord, List.length_replicate]
  simp [countZeros, List.count_replicate]

theorem countOnes_monicoBaseWord (a b : ℕ) :
    countOnes (monicoBaseWord a b) = b := by
  rw [monicoBaseWord, monicoBasePrefix, monicoBaseTail, countOnes_append, countOnes_append,
    countOnes_monicoPrefixWord, List.length_replicate]
  simp [countOnes, List.count_replicate]

theorem affineLinear_ssGroupHash_monicoBaseWord (p : ℕ) [Fact p.Prime] (hp : 3 < p) (a b : ℕ) :
    affineLinear (ssGroupHash p hp (monicoBaseWord a b)) =
      (2 : ZMod p) ^ a * (3 : ZMod p) ^ b := by
  rw [affineLinear_ssGroupHash, countZeros_monicoBaseWord, countOnes_monicoBaseWord]

/-- Instantiation of Monico's reduction on the canonical base word `monicoBaseWord a b` with
`n = min a b` and linear slope `r = 2^a 3^b` (Section 4, lines 227–240). -/
theorem monico_subsetSum_soundness_baseWord (p : ℕ) [Fact p.Prime] (hp : 3 < p)
    {a b : ℕ} {x : List Bool} (hx : x.length = min a b)
    (Y : TauCeti.AffineGroup (ZMod p))
    (hr : affineLinear Y = (2 : ZMod p) ^ a * (3 : ZMod p) ^ b) :
    ssGroupHash p hp (monicoPrefixWord x ++ monicoBaseTail a b) = Y ↔
      modularSubsetSumSix p x =
        affineTranslation Y - affineTranslation (ssGroupHash p hp (monicoBaseWord a b)) := by
  have hr' : affineLinear Y =
      affineLinear (ssGroupHash p hp (monicoBasePrefix x.length ++ monicoBaseTail a b)) := by
    rw [hr, hx, ← monicoBaseWord, affineLinear_ssGroupHash_monicoBaseWord]
  simpa [hx, monicoBaseWord] using
    monico_subsetSum_soundness p hp x (monicoBaseTail a b) Y hr'

end Papers.arxiv_2308_15765
