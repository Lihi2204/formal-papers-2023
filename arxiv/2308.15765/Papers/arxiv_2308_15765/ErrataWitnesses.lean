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

public import Papers.arxiv_2308_15765.Cryptanalysis

/-!
# Concrete `𝔽₅` Witnesses and Section 5 Counterexamples

This module collects concrete finite-field witnesses on `TauCeti.AffineGroup (ZMod 5)` for the
three Section 5 formalization notes documented in `Papers/arxiv-2308.15765/README.md`
(`arXiv:2308.15765v3`) together with end-to-end positive collision witnesses for both the
block-splicing reduction (`spliceEvery`) and the direct Monico subset-sum reduction (`gmSwapWord`).

## Main results

* `five_gt_three`, `ssGen0_five_pow_four`, `isGMParam_five_two_f0_cube`, `f5CanonicalEncode`,
  `f5CanonicalEncode_injective`, `f5CanonicalEncode_length`:
  concrete `𝔽₅` parameter witnesses (`p = 5 > 3`, `f₀⁴ = 1`, `IsGMParam 5 _ 2 f₀³`) and an
  injective 6-bit binary encoding of `TauCeti.AffineGroup (ZMod 5)`.
* `lemma1_unconditioned_counterexample_of_nonempty`, `lemma1_unconditioned_counterexample`:
  **Note 1** — counterexamples to unconditioned Lemma 1 (`main.tex`, lines 267–284) over
  `𝔽₅`, `t = 2`, `g = f₀³`, both for every non-empty encoding `encode` (choosing a matching-length
  `c_rnd`) and specifically for the injective 6-bit encoding `f5CanonicalEncode`.
* `theorem_proof_raw_H_preimage_counterexample`:
  **Note 2** — counterexample over `𝔽₅`, `t = 2`, `g = f₀²` showing that a raw `H`-preimage
  `H(b') = g⁻¹` does not in general satisfy `Ĥ(spliceEvery t b' m) = H(m)` (`main.tex`,
  lines 313–329).
* `spliceEvery_preimage_nonexistence_counterexample`:
  **Note 3** — counterexample over `𝔽₅`, `t = 3`, `g = f₀ f₁² ∈ G \ {1, f₀, f₁}` showing that
  a valid Ghaffari–Mostaghim parameter triple need not admit any `t`-divisible `Ĥ`-preimage `b'`
  of `g⁻¹`, and hence admits no `b'` making `Ĥ(spliceEvery t b' m) = H(m)` for all `m`.
* `f5_end_to_end_splice_collision`, `f5_t3_direct_swap_collision`:
  concrete simultaneous `Ĥ`- and `Ĥ₂`-collision witnesses over `𝔽₅`, including an explicit 6-bit
  collision via `gmSwapWord` at the exact `(p = 5, t = 3, g = f₀ f₁²)` instance where splicing
  fails.
-/

public section

namespace Papers.arxiv_2308_15765

open TauCeti

local instance instFactPrimeFive : Fact (Nat.Prime 5) := ⟨by decide⟩

/-! ## Concrete `𝔽₅` Helpers and Canonical 6-Bit Encoding -/

/-- `5 > 3`, the smallest valid prime modulus `p > 3` for the Shpilrain–Sosnovski and
Ghaffari–Mostaghim hash functions. -/
theorem five_gt_three : 3 < 5 := by decide

/-- Over `𝔽₅`, `f₀(x) = 2x + 1` has order `4`, so `f₀⁴ = 1`. -/
theorem ssGen0_five_pow_four : (ssGen0 5 five_gt_three) ^ 4 = 1 := by
  rw [affineGroup_ext_iff]
  simp only [pow_succ, pow_zero, one_mul, affineLinear_mul, affineTranslation_mul,
    affineLinear_ssGen0, affineTranslation_ssGen0, affineLinear_one, affineTranslation_one]
  decide

/-- Over `𝔽₅`, `t = 2` and `g = f₀³` satisfy all Ghaffari–Mostaghim parameter conditions
(`t > 1` and `g ∈ G \ {1, f₀, f₁}`). -/
theorem isGMParam_five_two_f0_cube :
    IsGMParam 5 five_gt_three 2 (ssGen0 5 five_gt_three ^ 3) := by
  rw [isGMParam_iff]
  refine ⟨by decide, Subgroup.pow_mem _ (ssGen0_mem_ssSubgroup 5 five_gt_three) 3, ?_, ?_, ?_⟩ <;>
    intro h <;> rw [affineGroup_ext_iff] at h <;>
    simp only [pow_succ, pow_zero, one_mul, affineLinear_mul, affineTranslation_mul,
      affineLinear_ssGen0, affineTranslation_ssGen0, affineLinear_ssGen1,
      affineTranslation_ssGen1, affineLinear_one, affineTranslation_one] at h <;>
    revert h <;> decide

private def natTo3Bits (n : ℕ) : List Bool :=
  [n % 2 == 1, (n / 2) % 2 == 1, (n / 4) % 2 == 1]

private theorem natTo3Bits_injective_of_lt_five {a b : ℕ} (ha : a < 5) (hb : b < 5)
    (h : natTo3Bits a = natTo3Bits b) : a = b := by
  have hcase : ∀ x y : Fin 5, natTo3Bits x.val = natTo3Bits y.val → x.val = y.val := by
    decide
  exact hcase ⟨a, ha⟩ ⟨b, hb⟩ h

/-- An injective 6-bit binary encoding of `TauCeti.AffineGroup (ZMod 5)`, encoding the canonical
representatives of `(affineLinear g, affineTranslation g) ∈ (ZMod 5)²` in 3 + 3 bits. -/
def f5CanonicalEncode (g : TauCeti.AffineGroup (ZMod 5)) : List Bool :=
  natTo3Bits (affineLinear g).val ++ natTo3Bits (affineTranslation g).val

/-- Explicit 6-bit expansion of `f5CanonicalEncode`. -/
theorem f5CanonicalEncode_apply (g : TauCeti.AffineGroup (ZMod 5)) :
    f5CanonicalEncode g =
      [(affineLinear g).val % 2 == 1, ((affineLinear g).val / 2) % 2 == 1,
        ((affineLinear g).val / 4) % 2 == 1, (affineTranslation g).val % 2 == 1,
        ((affineTranslation g).val / 2) % 2 == 1,
        ((affineTranslation g).val / 4) % 2 == 1] := by
  rfl

/-- `f5CanonicalEncode` always produces a 6-bit string. -/
theorem f5CanonicalEncode_length (g : TauCeti.AffineGroup (ZMod 5)) :
    (f5CanonicalEncode g).length = 6 := by
  simp [f5CanonicalEncode, natTo3Bits]

/-- `f5CanonicalEncode` is injective on `TauCeti.AffineGroup (ZMod 5)`. -/
theorem f5CanonicalEncode_injective : Function.Injective f5CanonicalEncode := by
  intro g₁ g₂ h
  simp only [f5CanonicalEncode] at h
  have hlen : (natTo3Bits (affineLinear g₁).val).length =
      (natTo3Bits (affineLinear g₂).val).length := by
    simp [natTo3Bits]
  have hlin_bits := List.append_inj_left h hlen
  have htr_bits := List.append_inj_right h hlen
  have hlin_val : (affineLinear g₁).val = (affineLinear g₂).val :=
    natTo3Bits_injective_of_lt_five (ZMod.val_lt _) (ZMod.val_lt _) hlin_bits
  have htr_val : (affineTranslation g₁).val = (affineTranslation g₂).val :=
    natTo3Bits_injective_of_lt_five (ZMod.val_lt _) (ZMod.val_lt _) htr_bits
  rw [affineGroup_ext_iff]
  exact ⟨ZMod.val_injective 5 hlin_val, ZMod.val_injective 5 htr_val⟩

/-! ## Note 1: Counterexample to Unconditioned Lemma 1 (`main.tex`, lines 267–284) -/

private theorem bitvecXor_self_left :
    ∀ u s : List Bool, u.length = s.length → bitvecXor u (bitvecXor u s) = s
  | [], [], _ => by simp
  | a :: u, b :: s, h => by
    simp only [List.length_cons, Nat.add_right_cancel_iff] at h
    simp only [bitvecXor_apply, List.zipWith_cons_cons]
    congr 1
    · cases a <;> cases b <;> decide
    · simpa only [bitvecXor_apply] using bitvecXor_self_left u s h

private theorem length_bitvecXor_eq {u s : List Bool} (h : u.length = s.length) :
    (bitvecXor u s).length = u.length := by
  simp [bitvecXor_apply, h]

private theorem gmHash_f5_t2_f0_cube_replicate_false (q : ℕ) :
    gmHash 5 five_gt_three 2 (ssGen0 5 five_gt_three ^ 3) (List.replicate (2 * q) false) =
      (ssGen0 5 five_gt_three) ^ q := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hrep : List.replicate (2 * (q + 1)) false =
        [false, false] ++ List.replicate (2 * q) false := by
      rw [show 2 * (q + 1) = 2 + 2 * q by omega, List.replicate_add]
      rfl
    have h2 : gmHash 5 five_gt_three 2 (ssGen0 5 five_gt_three ^ 3) [false, false] =
        ssGen0 5 five_gt_three := by
      rw [gmHash_eq_ssGroupHash_mul_of_length_eq 5 five_gt_three (by decide) _
        (by decide : [false, false].length = 2)]
      simp only [ssGroupHash_cons, ssGroupHash_nil, ssGen_false, mul_one]
      have h5 : ssGen0 5 five_gt_three * ssGen0 5 five_gt_three *
          ssGen0 5 five_gt_three ^ 3 =
          (ssGen0 5 five_gt_three) ^ 4 * ssGen0 5 five_gt_three := by
        group
      rw [h5, ssGen0_five_pow_four, one_mul]
    rw [hrep, gmHash_append_of_dvd 5 five_gt_three 2 _ _ (by decide : 2 ∣ [false, false].length),
      h2, ih, pow_succ']

/-- **Note 1 (general encoding counterexample to unconditioned Lemma 1)**
(`main.tex`, lines 267–284):
Over `𝔽₅` with valid Ghaffari–Mostaghim parameters `t = 2`, `g = f₀³`, the messages
`m = [false]` and `m' = [false, false]` form a collision for `Ĥ`, yet for **every** encoding
`encode` assigning a non-empty bit string to `f₀ = Ĥ(m)` there exists a same-length random mask
`c_rnd` such that `Ĥ₂(m) ≠ Ĥ₂(m')`. -/
theorem lemma1_unconditioned_counterexample_of_nonempty
    (encode : TauCeti.AffineGroup (ZMod 5) → List Bool)
    (henc : 0 < (encode (ssGen0 5 five_gt_three)).length) :
    ∃ (g : TauCeti.AffineGroup (ZMod 5)) (c_rnd m m' : List Bool),
      IsGMParam 5 five_gt_three 2 g ∧
      c_rnd.length = (encode (ssGen0 5 five_gt_three)).length ∧
      IsCollision (gmHash 5 five_gt_three 2 g) m m' ∧
      gmHash2 5 five_gt_three 2 g encode c_rnd m ≠
        gmHash2 5 five_gt_three 2 g encode c_rnd m' := by
  let g : TauCeti.AffineGroup (ZMod 5) := ssGen0 5 five_gt_three ^ 3
  let m : List Bool := [false]
  let m' : List Bool := [false, false]
  have hm_hash : gmHash 5 five_gt_three 2 g m = ssGen0 5 five_gt_three := by
    rw [gmHash_eq_ssGroupHash_of_lt 5 five_gt_three 2 g (by decide : m.length < 2)]
    simp [m]
  have hm'_hash : gmHash 5 five_gt_three 2 g m' = ssGen0 5 five_gt_three := by
    simpa [m', g] using gmHash_f5_t2_f0_cube_replicate_false 1
  have hcol : IsCollision (gmHash 5 five_gt_three 2 g) m m' := by
    rw [isCollision_iff]
    exact ⟨by decide, hm_hash.trans hm'_hash.symm⟩
  let u : List Bool := encode (ssGen0 5 five_gt_three)
  have hu_pos : 0 < u.length := henc
  rcases Nat.even_or_odd u.length with ⟨q, hq⟩ | ⟨q, hq⟩
  · -- Even length `u.length = q + q` with `q ≥ 1`: choose suffix `s = 0^{2q-1} ++ [true]`
    have hq_eq : u.length = 2 * q := by rw [hq]; omega
    let s : List Bool := List.replicate (u.length - 1) false ++ [true]
    have hs_len : u.length = s.length := by
      simp only [s, List.length_append, List.length_replicate, List.length_singleton]
      omega
    let c_rnd : List Bool := bitvecXor u s
    have hpad_m : xorPad encode c_rnd (gmHash 5 five_gt_three 2 g m) = s := by
      rw [hm_hash, xorPad_apply]
      simpa [bitvecXor_apply, u, c_rnd] using bitvecXor_self_left u s hs_len
    have hpad_m' : xorPad encode c_rnd (gmHash 5 five_gt_three 2 g m') = s := by
      rw [hm'_hash, xorPad_apply]
      simpa [bitvecXor_apply, u, c_rnd] using bitvecXor_self_left u s hs_len
    refine ⟨g, c_rnd, m, m', isGMParam_five_two_f0_cube, length_bitvecXor_eq hs_len, hcol, ?_⟩
    rw [gmHash2_apply, gmHash2_apply, hpad_m, hpad_m']
    have hms : m ++ s = List.replicate (2 * q) false ++ [true] := by
      simp only [m, s, hq_eq, ← List.append_assoc]
      rw [show [false] = List.replicate 1 false from rfl, ← List.replicate_add]
      congr 2
      omega
    have hm's : m' ++ s = List.replicate (2 * q) false ++ [false, true] := by
      simp only [m', s, hq_eq]
      rw [← List.append_assoc, show [false, false] = List.replicate 2 false from rfl,
        ← List.replicate_add, show 2 + (2 * q - 1) = 2 * q + 1 by omega,
        List.replicate_add, List.append_assoc]
      rfl
    rw [hms, hm's,
      gmHash_append_of_dvd 5 five_gt_three 2 g [true]
        (by rw [List.length_replicate]; exact ⟨q, rfl⟩),
      gmHash_append_of_dvd 5 five_gt_three 2 g [false, true]
        (by rw [List.length_replicate]; exact ⟨q, rfl⟩)]
    intro heq
    have htail := mul_left_cancel heq
    rw [gmHash_eq_ssGroupHash_of_lt 5 five_gt_three 2 g (by decide : [true].length < 2),
      gmHash_eq_ssGroupHash_mul_of_length_eq 5 five_gt_three (by decide) g
        (by decide : [false, true].length = 2)] at htail
    simp only [ssGroupHash_cons, ssGroupHash_nil, ssGen_false, ssGen_true, mul_one] at htail
    have hcomm : ssGen0 5 five_gt_three * ssGen1 5 five_gt_three =
        ssGen1 5 five_gt_three * ssGen0 5 five_gt_three := by
      have hmul := congrArg (· * ssGen0 5 five_gt_three) htail
      have h4 : ssGen0 5 five_gt_three ^ 3 * ssGen0 5 five_gt_three = 1 := by
        rw [show ssGen0 5 five_gt_three ^ 3 * ssGen0 5 five_gt_three =
          (ssGen0 5 five_gt_three) ^ 4 by group, ssGen0_five_pow_four]
      simpa only [g, mul_assoc, h4, mul_one] using hmul.symm
    exact ssGen0_mul_ssGen1_ne_ssGen1_mul_ssGen0 five_gt_three hcomm
  · -- Odd length `u.length = 2q + 1`: choose suffix `s = 0^{2q+1}`
    let s : List Bool := List.replicate u.length false
    have hs_len : u.length = s.length := by simp [s]
    let c_rnd : List Bool := bitvecXor u s
    have hpad_m : xorPad encode c_rnd (gmHash 5 five_gt_three 2 g m) = s := by
      rw [hm_hash, xorPad_apply]
      simpa [bitvecXor_apply, u, c_rnd] using bitvecXor_self_left u s hs_len
    have hpad_m' : xorPad encode c_rnd (gmHash 5 five_gt_three 2 g m') = s := by
      rw [hm'_hash, xorPad_apply]
      simpa [bitvecXor_apply, u, c_rnd] using bitvecXor_self_left u s hs_len
    refine ⟨g, c_rnd, m, m', isGMParam_five_two_f0_cube, length_bitvecXor_eq hs_len, hcol, ?_⟩
    rw [gmHash2_apply, gmHash2_apply, hpad_m, hpad_m']
    have hms : m ++ s = List.replicate (2 * (q + 1)) false := by
      rw [show m = List.replicate 1 false from rfl, ← List.replicate_add]
      congr 1
      omega
    have hm's : m' ++ s = List.replicate (2 * (q + 1)) false ++ [false] := by
      rw [show m' = List.replicate 2 false from rfl, ← List.replicate_add,
        show 2 + u.length = 2 * (q + 1) + 1 by omega, List.replicate_add]
      rfl
    rw [hms, hm's,
      gmHash_append_of_dvd 5 five_gt_three 2 g [false]
        (by rw [List.length_replicate]; exact ⟨q + 1, rfl⟩),
      gmHash_eq_ssGroupHash_of_lt 5 five_gt_three 2 g (by decide : [false].length < 2)]
    intro heq
    have h1 : gmHash 5 five_gt_three 2 g (List.replicate (2 * (q + 1)) false) * 1 =
        gmHash 5 five_gt_three 2 g (List.replicate (2 * (q + 1)) false) *
          ssGen0 5 five_gt_three := by
      simpa using heq
    exact ssGen0_ne_one five_gt_three (mul_left_cancel h1).symm

/-- **Note 1 (concrete counterexample with injective 6-bit encoding)**
(`main.tex`, lines 267–284):
With the injective 6-bit encoding `f5CanonicalEncode` on `TauCeti.AffineGroup (ZMod 5)`,
there exist valid parameters `t = 2`, `g = f₀³`, a 6-bit random mask `c_rnd`, and a collision
`(m, m')` for `Ĥ` that is NOT a collision for `Ĥ₂`. -/
theorem lemma1_unconditioned_counterexample :
    ∃ (g : TauCeti.AffineGroup (ZMod 5)) (c_rnd m m' : List Bool),
      IsGMParam 5 five_gt_three 2 g ∧
      c_rnd.length = 6 ∧
      IsCollision (gmHash 5 five_gt_three 2 g) m m' ∧
      gmHash2 5 five_gt_three 2 g f5CanonicalEncode c_rnd m ≠
        gmHash2 5 five_gt_three 2 g f5CanonicalEncode c_rnd m' := by
  have hlen : (f5CanonicalEncode (ssGen0 5 five_gt_three)).length = 6 :=
    f5CanonicalEncode_length _
  obtain ⟨g, c_rnd, m, m', hparam, hc_len, hcol, hne⟩ :=
    lemma1_unconditioned_counterexample_of_nonempty f5CanonicalEncode (by rw [hlen]; decide)
  exact ⟨g, c_rnd, m, m', hparam, hc_len.trans hlen, hcol, hne⟩

/-! ## Note 2: Raw `H(b') = g⁻¹` in Bit-Level `Ĥ` (`main.tex`, lines 313–329) -/

/-- **Note 2 (counterexample to raw `H(b') = g⁻¹` at bit-string level)**
(`main.tex`, lines 313–329):
Over `𝔽₅` with valid Ghaffari–Mostaghim parameters `t = 2`, `g = f₀² ∈ G \ {1, f₀, f₁}`,
the string `b' = [false, false]` satisfies `H(b') = g⁻¹` (and `2 ∣ |b'|`), yet for
`m = [false, false]`, `Ĥ(spliceEvery 2 b' m) = (f₀² g)² = 1 ≠ f₀² = H(m)`. -/
theorem theorem_proof_raw_H_preimage_counterexample :
    ∃ (g : TauCeti.AffineGroup (ZMod 5)) (b' m : List Bool),
      IsGMParam 5 five_gt_three 2 g ∧
      ssGroupHash 5 five_gt_three b' = g⁻¹ ∧
      gmHash 5 five_gt_three 2 g (spliceEvery 2 b' m) ≠ ssGroupHash 5 five_gt_three m := by
  let g : TauCeti.AffineGroup (ZMod 5) := ssGen0 5 five_gt_three ^ 2
  let b' : List Bool := [false, false]
  let m : List Bool := [false, false]
  have hparam : IsGMParam 5 five_gt_three 2 g := by
    rw [isGMParam_iff]
    refine ⟨by decide, Subgroup.pow_mem _ (ssGen0_mem_ssSubgroup 5 five_gt_three) 2,
      ?_, ?_, ?_⟩ <;> intro h <;> rw [affineGroup_ext_iff] at h <;>
      simp only [g, pow_succ, pow_zero, one_mul, affineLinear_mul, affineTranslation_mul,
        affineLinear_ssGen0, affineTranslation_ssGen0, affineLinear_ssGen1,
        affineTranslation_ssGen1, affineLinear_one, affineTranslation_one] at h <;>
      revert h <;> decide
  have hb' : ssGroupHash 5 five_gt_three b' = g⁻¹ := by
    have hmul : g * ssGroupHash 5 five_gt_three b' = 1 := by
      simp only [g, b', ssGroupHash_cons, ssGroupHash_nil, ssGen_false, mul_one]
      have h4 : ssGen0 5 five_gt_three ^ 2 *
          (ssGen0 5 five_gt_three * ssGen0 5 five_gt_three) =
          (ssGen0 5 five_gt_three) ^ 4 := by
        group
      rw [h4, ssGen0_five_pow_four]
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hsp : spliceEvery 2 b' m = [false, false] ++ [false, false] := by
    have hB : m.length = 2 := by decide
    have h1 := spliceEvery_append_of_length_eq (by decide : 0 < 2) b' hB []
    simpa [m, b'] using h1
  have hgm_block : gmHash 5 five_gt_three 2 g [false, false] = 1 := by
    rw [gmHash_eq_ssGroupHash_mul_of_length_eq 5 five_gt_three (by decide) g
      (by decide : [false, false].length = 2)]
    simp only [g, ssGroupHash_cons, ssGroupHash_nil, ssGen_false, mul_one]
    have h4 : ssGen0 5 five_gt_three * ssGen0 5 five_gt_three *
        ssGen0 5 five_gt_three ^ 2 = (ssGen0 5 five_gt_three) ^ 4 := by
      group
    rw [h4, ssGen0_five_pow_four]
  have hne : gmHash 5 five_gt_three 2 g (spliceEvery 2 b' m) ≠ ssGroupHash 5 five_gt_three m := by
    rw [hsp, gmHash_append_of_dvd 5 five_gt_three 2 g [false, false]
      (by decide : 2 ∣ [false, false].length), hgm_block, one_mul]
    intro h
    rw [affineGroup_ext_iff] at h
    simp only [m, ssGroupHash_cons, ssGroupHash_nil, ssGen_false, mul_one,
      affineLinear_mul, affineTranslation_mul, affineLinear_ssGen0, affineTranslation_ssGen0,
      affineLinear_one, affineTranslation_one] at h
    revert h
    decide
  exact ⟨g, b', m, hparam, hb', hne⟩

/-! ## Note 3: Non-Existence of Splicing Preimage `b'` for `(p = 5, t = 3, g = f₀ f₁²)` -/

private theorem isGMParam_five_three_f0_f1_sq :
    IsGMParam 5 five_gt_three 3 (ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2) := by
  rw [isGMParam_iff]
  refine ⟨by decide,
    Subgroup.mul_mem _ (ssGen0_mem_ssSubgroup 5 five_gt_three)
      (Subgroup.pow_mem _ (ssGen1_mem_ssSubgroup 5 five_gt_three) 2),
    ?_, ?_, ?_⟩ <;> intro h <;> rw [affineGroup_ext_iff] at h <;>
    simp only [pow_succ, pow_zero, one_mul, affineLinear_mul, affineTranslation_mul,
      affineLinear_ssGen0, affineTranslation_ssGen0, affineLinear_ssGen1,
      affineTranslation_ssGen1, affineLinear_one, affineTranslation_one] at h <;>
    revert h <;> decide

private theorem affineLinear_gmHash_f5_t3_block (b₀ b₁ b₂ : Bool) :
    affineLinear (gmHash 5 five_gt_three 3
      (ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2) [b₀, b₁, b₂]) = 1 ∨
    affineLinear (gmHash 5 five_gt_three 3
      (ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2) [b₀, b₁, b₂]) = 4 := by
  rw [gmHash_eq_ssGroupHash_mul_of_length_eq 5 five_gt_three (by decide) _
    (by simp : [b₀, b₁, b₂].length = 3)]
  cases b₀ <;> cases b₁ <;> cases b₂ <;>
    simp only [ssGroupHash_cons, ssGroupHash_nil, ssGen_false, ssGen_true, mul_one,
      pow_succ, pow_zero, one_mul, affineLinear_mul, affineLinear_ssGen0, affineLinear_ssGen1] <;>
    decide

private theorem affineLinear_gmHash_f5_t3_of_dvd {w : List Bool} (hdvd : 3 ∣ w.length) :
    affineLinear (gmHash 5 five_gt_three 3
      (ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2) w) = 1 ∨
    affineLinear (gmHash 5 five_gt_three 3
      (ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2) w) = 4 := by
  rcases hdvd with ⟨q, hq⟩
  induction q generalizing w with
  | zero =>
    have hnil : w = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hnil
    left
    simp
  | succ q ih =>
    have hlen : w.length = 3 + 3 * q := by omega
    have h3le : 3 ≤ w.length := by omega
    have htake_len : (w.take 3).length = 3 := List.length_take_of_le h3le
    have hdrop_len : (w.drop 3).length = 3 * q := by
      rw [List.length_drop]
      omega
    obtain ⟨b₀, b₁, b₂, htake_eq⟩ : ∃ b₀ b₁ b₂, w.take 3 = [b₀, b₁, b₂] := by
      match h : w.take 3 with
      | [b₀, b₁, b₂] => exact ⟨b₀, b₁, b₂, rfl⟩
      | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ =>
        simp [h] at htake_len
    have hw : w = [b₀, b₁, b₂] ++ w.drop 3 := by
      rw [← htake_eq, List.take_append_drop]
    have h3dvd : 3 ∣ [b₀, b₁, b₂].length := by simp
    rw [hw, gmHash_append_of_dvd 5 five_gt_three 3 _ (w.drop 3) h3dvd, affineLinear_mul]
    have hhead := affineLinear_gmHash_f5_t3_block b₀ b₁ b₂
    have htail := ih hdrop_len
    rcases hhead with h1 | h1 <;> rcases htail with h2 | h2 <;> rw [h1, h2] <;> decide

/-- **Note 3 (non-existence of a splicing preimage `b'` for valid parameters)**
(`main.tex`, lines 313–339):
Over `𝔽₅` with period `t = 3 > 1` and perturbation `g = f₀ f₁² ∈ G \ {1, f₀, f₁}`, every 3-bit
block hash has linear slope in `{1, 4} ⊂ (ZMod 5)ˣ`, whereas `g⁻¹` has linear slope `2 ∉ {1, 4}`.
Consequently:
1. `g` satisfies all standing Ghaffari–Mostaghim parameter requirements (`IsGMParam`, which includes
   `g ∈ ssSubgroup 5 five_gt_three`),
2. there is NO `b'` with `3 ∣ |b'|` and `Ĥ(b') = g⁻¹`, and
3. by `gmHash_spliceEvery_eq_ssGroupHash_iff`, there is NO `b'` at all satisfying
   `∀ m, Ĥ(spliceEvery 3 b' m) = H(m)`. -/
theorem spliceEvery_preimage_nonexistence_counterexample :
    ∃ g : TauCeti.AffineGroup (ZMod 5),
      IsGMParam 5 five_gt_three 3 g ∧
      (¬ ∃ b' : List Bool, 3 ∣ b'.length ∧ gmHash 5 five_gt_three 3 g b' = g⁻¹) ∧
      (¬ ∃ b' : List Bool, ∀ m : List Bool,
        gmHash 5 five_gt_three 3 g (spliceEvery 3 b' m) = ssGroupHash 5 five_gt_three m) := by
  let g : TauCeti.AffineGroup (ZMod 5) := ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2
  have hparam : IsGMParam 5 five_gt_three 3 g := isGMParam_five_three_f0_f1_sq
  have hg_ne_one : g ≠ 1 := ((isGMParam_iff _ _ _ _).mp hparam).2.2.1
  have hlin_g : affineLinear g = 3 := by
    simp only [g, pow_succ, pow_zero, one_mul, affineLinear_mul, affineLinear_ssGen0,
      affineLinear_ssGen1]
    decide
  have hlin_inv : affineLinear g⁻¹ = 2 := by
    have hprod : affineLinear g * affineLinear g⁻¹ = 1 := by
      rw [← affineLinear_mul, mul_inv_cancel, affineLinear_one]
    rw [hlin_g] at hprod
    have hmul2 : (2 : ZMod 5) * (3 * affineLinear g⁻¹) = 2 * 1 := congrArg ((2 : ZMod 5) * ·) hprod
    have h23 : (2 : ZMod 5) * 3 = 1 := by decide
    simpa [← mul_assoc, h23] using hmul2
  have hno_pre : ¬ ∃ b' : List Bool, 3 ∣ b'.length ∧ gmHash 5 five_gt_three 3 g b' = g⁻¹ := by
    rintro ⟨b', hdvd, hhash⟩
    have hlin_eq : affineLinear (gmHash 5 five_gt_three 3 g b') = 2 := by
      rw [hhash, hlin_inv]
    have hcases : affineLinear (gmHash 5 five_gt_three 3 g b') = 1 ∨
        affineLinear (gmHash 5 five_gt_three 3 g b') = 4 :=
      affineLinear_gmHash_f5_t3_of_dvd hdvd
    rw [hlin_eq] at hcases
    revert hcases
    decide
  have hno_splice : ¬ ∃ b' : List Bool, ∀ m : List Bool,
      gmHash 5 five_gt_three 3 g (spliceEvery 3 b' m) = ssGroupHash 5 five_gt_three m := by
    rintro ⟨b', hall⟩
    exact hno_pre ⟨b',
      (gmHash_spliceEvery_eq_ssGroupHash_iff 5 five_gt_three (by decide) hg_ne_one b').mp hall⟩
  exact ⟨g, hparam, hno_pre, hno_splice⟩

/-! ## Concrete Positive End-to-End Witnesses Over `𝔽₅` -/

/-- End-to-end concrete witness of the repaired block-splicing cryptanalysis over `𝔽₅` with
valid parameters `t = 2`, `g = f₀³`:
`b' = [false, false]` satisfies `2 ∣ |b'|` and `Ĥ(b') = g⁻¹`, and splicing `b'` into the
`H`-collision `([false, false, false, false], [])` produces explicit simultaneous collisions for
both `Ĥ` and `Ĥ₂` for every `encode` and `c_rnd`. -/
theorem f5_end_to_end_splice_collision
    (encode : TauCeti.AffineGroup (ZMod 5) → List Bool) (c_rnd : List Bool) :
    ∃ (g : TauCeti.AffineGroup (ZMod 5)) (b' m m' : List Bool),
      IsGMParam 5 five_gt_three 2 g ∧
      2 ∣ b'.length ∧
      gmHash 5 five_gt_three 2 g b' = g⁻¹ ∧
      IsCollision (ssGroupHash 5 five_gt_three) m m' ∧
      IsCollision (gmHash 5 five_gt_three 2 g) (spliceEvery 2 b' m) (spliceEvery 2 b' m') ∧
      IsCollision (gmHash2 5 five_gt_three 2 g encode c_rnd)
        (spliceEvery 2 b' m) (spliceEvery 2 b' m') := by
  let g : TauCeti.AffineGroup (ZMod 5) := ssGen0 5 five_gt_three ^ 3
  let b' : List Bool := [false, false]
  let m : List Bool := [false, false, false, false]
  let m' : List Bool := []
  have hb'_hash : gmHash 5 five_gt_three 2 g b' = g⁻¹ := by
    have hval : gmHash 5 five_gt_three 2 g b' = ssGen0 5 five_gt_three := by
      simpa [b', g] using gmHash_f5_t2_f0_cube_replicate_false 1
    rw [hval]
    have hmul : g * ssGen0 5 five_gt_three = 1 := by
      have h4 : ssGen0 5 five_gt_three ^ 3 * ssGen0 5 five_gt_three =
          (ssGen0 5 five_gt_three) ^ 4 := by
        group
      simpa only [g, h4] using ssGen0_five_pow_four
    exact (inv_eq_of_mul_eq_one_right hmul).symm
  have hcol : IsCollision (ssGroupHash 5 five_gt_three) m m' := by
    rw [isCollision_iff]
    refine ⟨by decide, ?_⟩
    simp only [m, m', ssGroupHash_cons, ssGroupHash_nil, ssGen_false, mul_one]
    have h4 : ssGen0 5 five_gt_three *
        (ssGen0 5 five_gt_three * (ssGen0 5 five_gt_three * ssGen0 5 five_gt_three)) =
        (ssGen0 5 five_gt_three) ^ 4 := by
      simp [pow_succ, mul_assoc]
    rw [h4, ssGen0_five_pow_four]
  refine ⟨g, b', m, m', isGMParam_five_two_f0_cube, by decide, hb'_hash, hcol, ?_, ?_⟩
  · exact isCollision_gmHash_spliceEvery 5 five_gt_three (by decide) g (by decide) hb'_hash hcol
  · exact isCollision_gmHash2_spliceEvery 5 five_gt_three (by decide) g encode c_rnd
      (by decide) hb'_hash hcol (by decide)

/-- End-to-end concrete witness of the direct Monico `gmSwapWord` attack at the exact parameter
triple `(p = 5, t = 3, g = f₀ f₁²)` where no `spliceEvery` preimage exists:
the 6-bit messages `[false, true, false, true, false, false]` and
`[true, false, false, false, true, false]` form a simultaneous collision for both `Ĥ` and `Ĥ₂`
for every `encode` and `c_rnd`. -/
theorem f5_t3_direct_swap_collision
    (encode : TauCeti.AffineGroup (ZMod 5) → List Bool) (c_rnd : List Bool) :
    let g := ssGen0 5 five_gt_three * ssGen1 5 five_gt_three ^ 2
    let m := [false, true, false, true, false, false]
    let m' := [true, false, false, false, true, false]
    IsGMParam 5 five_gt_three 3 g ∧
    IsCollision (gmHash 5 five_gt_three 3 g) m m' ∧
    IsCollision (gmHash2 5 five_gt_three 3 g encode c_rnd) m m' := by
  intro g m m'
  have hm_eq : m = gmSwapWord 3 [false, true] := by
    simp [m]
  have hm'_eq : m' = gmSwapWord 3 [true, false] := by
    simp [m']
  have hratio : gmSwapStepRatio 5 3 g = 1 := by
    simp only [gmSwapStepRatio_apply, g, pow_succ, pow_zero, one_mul, affineLinear_mul,
      affineLinear_ssGen0, affineLinear_ssGen1]
    decide
  have hsum : modularSubsetSum 5 (gmSwapStepRatio 5 3 g) [false, true] =
      modularSubsetSum 5 (gmSwapStepRatio 5 3 g) [true, false] := by
    rw [hratio]
    simp [modularSubsetSum_cons]
  refine ⟨isGMParam_five_three_f0_f1_sq, ?_, ?_⟩
  · rw [hm_eq, hm'_eq]
    exact isCollision_gmHash_gmSwapWord 5 five_gt_three (by decide) g rfl (by decide) hsum
  · rw [hm_eq, hm'_eq]
    exact isCollision_gmHash2_gmSwapWord 5 five_gt_three (by decide) g encode c_rnd
      rfl (by decide) hsum

end Papers.arxiv_2308_15765
