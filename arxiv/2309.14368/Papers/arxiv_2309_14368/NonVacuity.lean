module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yinsong Xu, Wenjie Liu, Wenbin Yu, "Quantum
   forgery attacks on COPA,AES-COPA and marble authenticated encryption algorithms",
   arXiv:2309.14368, https://arxiv.org/abs/2309.14368, DOI:
   https://doi.org/10.1007/s11128-021-03036-w. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Cslib.Foundations.Data.BitString
public import CslibFrontier.Computability.QueryComplexity.Quantum.SimonSearch
public import Papers.arxiv_2309_14368.AESCOPA
public import Papers.arxiv_2309_14368.COPA
public import Papers.arxiv_2309_14368.Marble
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Concrete 128-Bit Joint Non-Vacuity Witnesses (`arXiv:2309.14368`, Sections 3–6)

This module instantiates EVERY headline quantum forgery attack across COPA (Section 3),
AES-COPA v.1 and v.2 (Section 4), and Marble (Section 5) on the genuine 128-bit domain `GF128`
($|\mathrm{GF}(2^{128})| = 2^{128}$) using the non-degenerate AES-style shifted inverse cipher
`E = invPerm 1` ($x \mapsto (x + 1)^{-1}$, $L = E(0) = 1 \neq 0$) and the concrete 64-bit
fractional mixing bijection `xlsDemo` at the Section 6 parameter setting $c = 4, n = 128$
($m = 512$ Simon queries).

Because `card_invPerm_diff_collision_le` bounds off-period collisions by at most $4$ out of
$2^{128}$ inputs, the collision parameter $p_0 = 4 / 2^{128} \le 0.2908$ satisfies Shi et al.'s
`0.6454` threshold unconditionally, proving simultaneous quantum period-recovery probability
strictly greater than $1 - 2^{-128}$ AND concrete distinct forged inputs with matching tags for
every attack in the paper.

## Main definitions

* `Papers.arxiv_2309_14368.xlsDemo`: concrete invertible 64-bit-fractional mixing bijection on
  `Cslib.BitString 64 × GF128` for AES-COPA v.1 witnesses.
* `Papers.arxiv_2309_14368.marbleDemoParams`: concrete 128-bit Marble `v1.2` parameters with
  `E₁ = E₂ = E₃ = invPerm 1` and `L = 1`.

## Main results

* `Papers.arxiv_2309_14368.nonvacuity_copa_noAD_one`,
  `Papers.arxiv_2309_14368.nonvacuity_copa_noAD_ge_two`,
  `Papers.arxiv_2309_14368.nonvacuity_copa_ad_two_full`,
  `Papers.arxiv_2309_14368.nonvacuity_copa_ad_two_frac`,
  `Papers.arxiv_2309_14368.nonvacuity_copa_ad_ge_three`
* `Papers.arxiv_2309_14368.nonvacuity_aesCopaV1_two`,
  `Papers.arxiv_2309_14368.nonvacuity_aesCopaV1_ge_three`
* `Papers.arxiv_2309_14368.nonvacuity_aesCopaV2_one`,
  `Papers.arxiv_2309_14368.nonvacuity_aesCopaV2_two`,
  `Papers.arxiv_2309_14368.nonvacuity_aesCopaV2_ge_three`
* `Papers.arxiv_2309_14368.nonvacuity_marble_lu_and_fuhr`
-/

public section

namespace Papers.arxiv_2309_14368

open Cslib.QueryComplexity Cslib.Quantum Finset

/-! ### Reusable Collision-Peeling and $10^*$-Domain Helpers -/

private lemma add_left_injective_gf128 (k : GF128) : Function.Injective (fun z : GF128 => z + k) :=
  fun _ _ h => by simpa [gf128_add_cancel_right] using congrArg (· + k) h

private lemma invPerm_one_pair_collision_le {g f : GF128 → GF128}
    (hf : Function.Injective f) (a b s : GF128) (hab : a + b = s) (hs : s ≠ 0)
    (hg : ∀ x, g x = f (invPerm 1 (x + a) + invPerm 1 (x + b)))
    (t : GF128) (ht0 : t ≠ 0) (hts : t ≠ s) :
    (#{x : GF128 | g x = g (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 := by
  have hab_ne : a ≠ b := by
    intro h; subst h; exact hs (by rw [← hab, gf128_add_self])
  have hfilt : (univ.filter fun x : GF128 => g x = g (x + t)) =
      (univ.filter fun x : GF128 =>
        invPerm 1 (x + a) + invPerm 1 (x + b) =
          invPerm 1 (x + t + a) + invPerm 1 (x + t + b)) := by
    ext x
    simp [hg, hf.eq_iff]
  have hcard : #{x : GF128 | g x = g (x + t)} ≤ 4 := by
    rw [hfilt]
    exact card_invPerm_diff_collision_le 1 a b t hab_ne ht0 (by rw [hab]; exact hts)
  have hle : (#{x : GF128 | g x = g (x + t)} : ℝ) ≤ 4 := by exact_mod_cast hcard
  calc (#{x : GF128 | g x = g (x + t)} : ℝ) / 2 ^ 128
      ≤ 4 / 2 ^ 128 := div_le_div_of_nonneg_right hle (by positivity)
    _ ≤ 2908 / 10000 := by norm_num

private lemma invPerm_one_outer_injective (k1 k2 : GF128) :
    Function.Injective (fun z : GF128 => invPerm 1 (z + k1) + k2) :=
  (add_left_injective_gf128 k2).comp
    ((invPerm 1).injective.comp (add_left_injective_gf128 k1))

private lemma exists_good_frac_block (δ : GF128) :
    ∃ m : List Bool, 1 ≤ m.length ∧ m.length < 128 ∧
      pad10StarBlock m + δ ≠ 0 ∧ pad10StarBlock m + δ ≠ pad10StarBlock [] := by
  let m₁ : List Bool := [false]
  let m₂ : List Bool := [true]
  let m₃ : List Bool := [false, false]
  have h12 : pad10StarBlock m₁ ≠ pad10StarBlock m₂ := by
    intro h
    have hu := congrArg unpad10StarBlock h
    rw [unpad10StarBlock_pad10StarBlock (by decide),
      unpad10StarBlock_pad10StarBlock (by decide)] at hu
    simp only [m₁, m₂] at hu
    cases hu
  have h13 : pad10StarBlock m₁ ≠ pad10StarBlock m₃ := by
    intro h
    have hu := congrArg unpad10StarBlock h
    rw [unpad10StarBlock_pad10StarBlock (by decide),
      unpad10StarBlock_pad10StarBlock (by decide)] at hu
    simp only [m₁, m₃] at hu
    cases hu
  have h23 : pad10StarBlock m₂ ≠ pad10StarBlock m₃ := by
    intro h
    have hu := congrArg unpad10StarBlock h
    rw [unpad10StarBlock_pad10StarBlock (by decide),
      unpad10StarBlock_pad10StarBlock (by decide)] at hu
    simp only [m₂, m₃] at hu
    cases hu
  by_cases h1 : pad10StarBlock m₁ + δ ≠ 0 ∧ pad10StarBlock m₁ + δ ≠ pad10StarBlock []
  · exact ⟨m₁, by decide, by decide, h1.1, h1.2⟩
  · by_cases h2 : pad10StarBlock m₂ + δ ≠ 0 ∧ pad10StarBlock m₂ + δ ≠ pad10StarBlock []
    · exact ⟨m₂, by decide, by decide, h2.1, h2.2⟩
    · refine ⟨m₃, by decide, by decide, ?_, ?_⟩
      · intro h30
        rw [not_and_or, not_not, not_not] at h1 h2
        rcases h1 with h10 | h1p <;> rcases h2 with h20 | h2p
        · exact h12 (add_left_injective_gf128 δ (h10.trans h20.symm))
        · exact h13 (add_left_injective_gf128 δ (h10.trans h30.symm))
        · exact h23 (add_left_injective_gf128 δ (h20.trans h30.symm))
        · exact h12 (add_left_injective_gf128 δ (h1p.trans h2p.symm))
      · intro h3p
        rw [not_and_or, not_not, not_not] at h1 h2
        rcases h1 with h10 | h1p <;> rcases h2 with h20 | h2p
        · exact h12 (add_left_injective_gf128 δ (h10.trans h20.symm))
        · exact h23 (add_left_injective_gf128 δ (h2p.trans h3p.symm))
        · exact h13 (add_left_injective_gf128 δ (h1p.trans h3p.symm))
        · exact h12 (add_left_injective_gf128 δ (h1p.trans h2p.symm))

private lemma one_sub_shi_gt_one_sub_inv_pow128 :
    1 - (1 : ℝ) / 2 ^ 128 < 1 - (2 ^ 128 - 2) * ((1 + (2908 : ℝ) / 10000) / 2) ^ (4 * 128) := by
  have h1 := shi_bound_c4_gt (n := 128) (by omega)
  have hhalf : (1 / 2 : ℝ) ^ 128 = 1 / 2 ^ 128 := by rw [one_div, inv_pow, one_div]
  rw [hhalf] at h1
  have h2 : (1 + (2908 : ℝ) / 10000) / 2 = 6454 / 10000 := by norm_num
  rw [h2]
  have hlt : (2 ^ 128 - 2 : ℝ) * (6454 / 10000) ^ (4 * 128) ≤
      (2 ^ 128 : ℝ) * (6454 / 10000) ^ (4 * 128) :=
    mul_le_mul_of_nonneg_right (sub_le_self _ (by norm_num)) (by positivity)
  exact lt_of_lt_of_le h1 (sub_le_sub_left hlt 1)

private lemma exact_simon_512_gt_inv_pow128 :
    1 - (1 : ℝ) / 2 ^ 128 < 1 - (2 ^ 129 - 1 : ℝ) / 2 ^ (4 * 128) := by
  have hpos : (0 : ℝ) < 2 ^ (4 * 128) := by positivity
  have h1 : (2 ^ 129 - 1 : ℝ) * 2 ^ 128 < 2 ^ 129 * 2 ^ 128 :=
    mul_lt_mul_of_pos_right (sub_lt_self _ zero_lt_one) (by positivity)
  have h2 : (2 : ℝ) ^ 129 * 2 ^ 128 = 2 ^ 257 := by rw [← pow_add]
  have h3 : (2 : ℝ) ^ 257 < 2 ^ (4 * 128) :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by omega)
  have hmul : (2 ^ 129 - 1 : ℝ) * 2 ^ 128 < 2 ^ (4 * 128) := by
    rw [h2] at h1
    exact lt_trans h1 h3
  have hdiv : (2 ^ 129 - 1 : ℝ) / 2 ^ (4 * 128) < 1 / 2 ^ 128 := by
    rw [div_lt_div_iff₀ hpos (by positivity), one_mul]
    exact hmul
  exact sub_lt_sub_left hdiv 1

private lemma zero_ne_c5_mul_copaL_invPerm_one : (0 : GF128) ≠ c5 * copaL (invPerm 1) := by
  rw [copaL_invPerm_one, mul_one]
  exact c5_ne_zero.symm

/-! ### Concrete 64-Bit Fractional `XLS` Mixing Permutation for AES-COPA v.1 -/

private noncomputable def lo64 (u : GF128) : Cslib.BitString 64 :=
  fun i => gf128EquivBitString u ⟨i.1, by omega⟩

private noncomputable def hi64 (b : Cslib.BitString 64) : GF128 :=
  gf128EquivBitString.symm fun i : Fin 128 =>
    if h : i.1 < 64 then false else b ⟨i.1 - 64, by omega⟩

private lemma lo64_add (u v : GF128) : lo64 (u + v) = lo64 u + lo64 v := by
  funext i
  simp [lo64, map_add]

private lemma lo64_hi64 (b : Cslib.BitString 64) : lo64 (hi64 b) = 0 := by
  funext i
  simp [lo64, hi64, AddEquiv.apply_symm_apply, i.isLt, Bool.zero_eq_false]

/-- Concrete invertible two-step Feistel/XLS-style bijection on `Cslib.BitString 64 × GF128`
genuinely mixing the 64-bit fractional block `M[d]` and the 128-bit pre-tag `T'`. -/
noncomputable def xlsDemo : Equiv.Perm (Cslib.BitString 64 × GF128) where
  toFun p :=
    let b' := p.1 + lo64 p.2
    (b', p.2 + hi64 b')
  invFun q :=
    let t := q.2 + hi64 q.1
    (q.1 + lo64 t, t)
  left_inv p := by
    rcases p with ⟨b, t⟩
    dsimp only
    have ht : t + hi64 (b + lo64 t) + hi64 (b + lo64 t) = t := gf128_add_cancel_right _ _
    rw [ht]
    ext i
    · simp only [Pi.add_apply, Bool.add_eq_xor]
      cases b i <;> cases lo64 t i <;> rfl
    · rfl
  right_inv q := by
    rcases q with ⟨b', t'⟩
    dsimp only
    have hb : b' + lo64 (t' + hi64 b') + lo64 (t' + hi64 b') = b' := by
      funext i
      simp only [Pi.add_apply, Bool.add_eq_xor]
      cases b' i <;> cases lo64 (t' + hi64 b') i <;> rfl
    rw [hb]
    ext i
    · rfl
    · exact congrArg GF128.val (gf128_add_cancel_right t' (hi64 b'))

private lemma xlsDemo_snd_injective (b : Cslib.BitString 64) :
    Function.Injective (fun t : GF128 => (xlsDemo (b, t)).2) := by
  intro t₁ t₂ h
  change t₁ + hi64 (b + lo64 t₁) = t₂ + hi64 (b + lo64 t₂) at h
  have hlo : lo64 t₁ = lo64 t₂ := by
    have h1 := congrArg lo64 h
    rw [lo64_add, lo64_add, lo64_hi64, lo64_hi64, add_zero, add_zero] at h1
    exact h1
  rw [hlo] at h
  exact add_left_injective_gf128 (hi64 (b + lo64 t₂)) h

/-! ### Section 3 (COPA) Joint Non-Vacuity Witnesses -/

/-- **128-bit joint non-vacuity for COPA without AD, $d = 1$** (`arXiv:2309.14368`, Section 3.2,
Case 1 & Section 6 Table 3): on `E = invPerm 1` ($L = 1 \neq 0$) at $m = 4 \cdot 128 = 512$ Simon
queries, `copa_noAD_one_quantum_attack` achieves recovery probability $> 1 - 2^{-128}$ AND forges
`[c6] ≠ [0]` with the exact same tag. -/
theorem nonvacuity_copa_noAD_one {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaNoADOneOracle E))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (c6 * copaL E))) ∧
    copaTag E 0 [0 + c6 * copaL E] = copaTag E 0 [0] ∧
    (0 + c6 * copaL E : GF128) ≠ 0 := by
  have hL0 : copaL (invPerm 1) ≠ 0 := by rw [copaL_invPerm_one]; exact one_ne_zero
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c6 * copaL (invPerm 1) →
      (#{x : GF128 | copaNoADOneOracle (invPerm 1) x =
        copaNoADOneOracle (invPerm 1) (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le (invPerm_one_outer_injective 1 c7) c5 c3 c6
      c5_add_c3 c6_ne_zero
      (fun x => by rw [copaNoADOneOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one])
      t ht0 (by rw [copaL_invPerm_one, mul_one] at hts; exact hts)
  have hres := copa_noAD_one_quantum_attack (m := 4 * 128) E_idx i₀ (invPerm 1) hL0 hcoll
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1, (hres.2 0).1,
    fun heq => (hres.2 0).2 (by rw [heq])⟩

/-- **128-bit joint non-vacuity for COPA without AD, $d \ge 2$** (`arXiv:2309.14368`, Section 3.2,
Case 2 & Section 6 Table 3). -/
theorem nonvacuity_copa_noAD_ge_two {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaNoADTwoOracle E 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c5 * copaL E))) ∧
    copaTag E 0 [0 + c5 * copaL E, 0 + c5 * copaL E] = copaTag E 0 [0, 0] ∧
    ([0 + c5 * copaL E, 0 + c5 * copaL E] : List GF128) ≠ [0, 0] := by
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c5 * copaL (invPerm 1) →
      (#{x : GF128 | copaNoADTwoOracle (invPerm 1) 0 x =
        copaNoADTwoOracle (invPerm 1) 0 (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le
      (invPerm_one_outer_injective (invPerm 1 c10 + 1) c14) c3 c6 c5
      (by rw [add_comm, c6_add_c3]) c5_ne_zero
      (fun x => by
        rw [copaNoADTwoOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one, mul_one,
          zero_add, add_zero]
        congr 1; congr 1; ring)
      t ht0 (by rw [copaL_invPerm_one, mul_one, zero_add] at hts; exact hts)
  have hres := copa_noAD_ge_two_quantum_attack (m := 4 * 128) E_idx i₀ (invPerm 1) 0
    zero_ne_c5_mul_copaL_invPerm_one hcoll
  have h00 : (0 : GF128) + 0 ≠ c5 * copaL (invPerm 1) := by
    rw [add_zero]; exact zero_ne_c5_mul_copaL_invPerm_one
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1,
    (hres.2.2 0 0 [] h00).1, (hres.2.2 0 0 [] h00).2⟩

/-- **128-bit joint non-vacuity for COPA with full AD ($a = d = 2$)** (`arXiv:2309.14368`,
Section 3.3, Case 1): exact Simon promise, zero extra collisions, recovery probability
$> 1 - 2^{-128}$ at $m = 512$, and distinct forged AD + message with identical tag. -/
theorem nonvacuity_copa_ad_two_full {N : ℕ}
    (E_idx : Fin N ≃ (Fin 129 → Bool) × Fin 129) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (embedBoolProd (toBoolBitOracle (copaADTwoFullOracle E 0 1 0))))
          ((4 * 128) * 129))
        (simonFound (4 * 128)
          (boolProdEquivBitString 128 (true, gf128EquivBitString (copaADTwoShift E 0 1)))) ∧
    copaTag E (copaPMAC E [1, 0 + copaADTwoShift E 0 1] false)
        [0 + c5 * copaL E, 0 + c5 * copaL E] =
      copaTag E (copaPMAC E [0, 0] false) [0, 0] ∧
    ([1, 0 + copaADTwoShift E 0 1] : List GF128) ≠ [0, 0] := by
  have hres := copa_ad_two_full_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1) 0 1 0
  refine ⟨lt_of_lt_of_le exact_simon_512_gt_inv_pow128 hres.1, hres.2 0 0 0, ?_⟩
  intro h
  exact one_ne_zero (List.cons.inj h).1

/-- **128-bit joint non-vacuity for COPA with fractional AD ($a = d = 2$)** (`arXiv:2309.14368`,
Section 3.3, Case 2): exact Simon promise AND genuine nonempty unpadded fractional AD block `a₂'`.
-/
theorem nonvacuity_copa_ad_two_frac {N : ℕ}
    (E_idx : Fin N ≃ (Fin 129 → Bool) × Fin 129) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (embedBoolProd (toBoolBitOracle (copaADTwoFracOracle E 0 1 0))))
          ((4 * 128) * 129))
        (simonFound (4 * 128)
          (boolProdEquivBitString 128 (true, gf128EquivBitString (copaADTwoShift E 0 1)))) ∧
    ∃ (a₂ a₂' : List Bool), 1 ≤ a₂.length ∧ a₂.length < 128 ∧
      1 ≤ a₂'.length ∧ a₂'.length < 128 ∧
      copaTag E (copaPMACFrac E [1] a₂') [0 + c5 * copaL E, 0 + c5 * copaL E] =
        copaTag E (copaPMACFrac E [0] a₂) [0, 0] ∧
      ([1] : List GF128) ≠ [0] := by
  refine ⟨lt_of_lt_of_le exact_simon_512_gt_inv_pow128
    (copa_ad_two_frac_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1) 0 1 0), ?_⟩
  obtain ⟨a₂, ha2_pos, ha2_lt, hne0, hne1⟩ :=
    exists_good_frac_block (copaADTwoShift (invPerm 1) 0 1)
  obtain ⟨a₂', ha2'_pos, ha2'_lt, _, htag⟩ :=
    copaTag_ad_two_frac_forgery (invPerm 1) 0 1 0 0 a₂ hne0 hne1
  exact ⟨a₂, a₂', ha2_pos, ha2_lt, ha2'_pos, ha2'_lt, htag,
    fun h => one_ne_zero (List.cons.inj h).1⟩

/-- **128-bit joint non-vacuity for COPA with AD ($a, d > 2$)** (`arXiv:2309.14368`, Section 3.3,
Case 3). -/
theorem nonvacuity_copa_ad_ge_three {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (copaADGeThreeOracle E 0 0 false 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c17 * copaL E))) ∧
    copaTag E (copaPMAC E [0 + c17 * copaL E, 0 + c17 * copaL E, 0] false)
        [0 + c5 * copaL E, 0 + c5 * copaL E, 0] =
      copaTag E (copaPMAC E [0, 0, 0] false) [0, 0, 0] ∧
    ([0 + c17 * copaL E, 0 + c17 * copaL E, 0] : List GF128) ≠ [0, 0, 0] := by
  have hσ : (0 : GF128) ≠ c17 * copaL (invPerm 1) := by
    rw [copaL_invPerm_one, mul_one]; exact c17_ne_zero.symm
  set k1 := c2 ^ 2 * c3 ^ 4
  set k2 := invPerm 1 (copaChecksum [0, 0, 0] + c2 ^ 2 * c3 ^ 2) + 1 +
    copaMsgSum (invPerm 1) 0 [0, 0, 0]
  set k3 := c2 ^ 2 * c7
  have hinj : Function.Injective (fun z : GF128 => invPerm 1 (invPerm 1 (z + k1) + k2) + k3) :=
    (invPerm_one_outer_injective k2 k3).comp
      ((invPerm 1).injective.comp (add_left_injective_gf128 k1))
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c17 * copaL (invPerm 1) →
      (#{x : GF128 | copaADGeThreeOracle (invPerm 1) 0 0 false 0 x =
        copaADGeThreeOracle (invPerm 1) 0 0 false 0 (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le hinj c15 c30 c17
      (by rw [← c17_add_c15, add_comm c17 c15, gf128_add_cancel_left]) c17_ne_zero
      (fun x => by
        rw [copaADGeThreeOracle_eq, copaL_invPerm_one]
        simp only [mul_one, add_zero, Bool.false_eq_true, ↓reduceIte, k1, k2, k3])
      t ht0 (by rw [copaL_invPerm_one, mul_one, zero_add] at hts; exact hts)
  have hres := copa_ad_ge_three_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1)
    0 0 false 0 hσ hcoll
  refine ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1, hres.2.2 0 0 [] 0 0 0 [], ?_⟩
  intro h
  have h0 := (List.cons.inj h).1
  rw [zero_add] at h0
  exact hσ h0.symm

/-! ### Section 4 (AES-COPA v.1 and v.2) Joint Non-Vacuity Witnesses -/

/-- **128-bit joint non-vacuity for AES-COPA v.1 ($d = 2$, fractional $M[2]$)** (`arXiv:2309.14368`,
Section 4.1, Case 1) using the concrete invertible 64-bit mixing permutation `xlsDemo`. -/
theorem nonvacuity_aesCopaV1_two {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV1TwoOracle E xlsDemo 0 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (c6 * copaL E))) ∧
    aesCopaV1Tag E xlsDemo 0 [0 + c6 * copaL E] 0 = aesCopaV1Tag E xlsDemo 0 [0] 0 ∧
    (0 + c6 * copaL E : GF128) ≠ 0 := by
  have hL0 : copaL (invPerm 1) ≠ 0 := by rw [copaL_invPerm_one]; exact one_ne_zero
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c6 * copaL (invPerm 1) →
      (#{x : GF128 | aesCopaV1TwoOracle (invPerm 1) xlsDemo 0 0 x =
        aesCopaV1TwoOracle (invPerm 1) xlsDemo 0 0 (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le
      ((xlsDemo_snd_injective 0).comp (invPerm_one_outer_injective 1 c7)) c5 c3 c6
      c5_add_c3 c6_ne_zero
      (fun x => by
        rw [aesCopaV1TwoOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one, add_zero]
        rfl)
      t ht0 (by rw [copaL_invPerm_one, mul_one] at hts; exact hts)
  have hres := aesCopaV1_two_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1) xlsDemo
    0 0 hL0 hcoll
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1, (hres.2 0).1, (hres.2 0).2⟩

/-- **128-bit joint non-vacuity for AES-COPA v.1 ($d > 2$, fractional $M[d]$)** (`arXiv:2309.14368`,
Section 4.1, Case 2). -/
theorem nonvacuity_aesCopaV1_ge_three {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV1GeThreeOracle E xlsDemo 0 0 0)))
          ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c5 * copaL E))) ∧
    aesCopaV1Tag E xlsDemo 0 [0 + c5 * copaL E, 0 + c5 * copaL E] 0 =
      aesCopaV1Tag E xlsDemo 0 [0, 0] 0 ∧
    ([0 + c5 * copaL E, 0 + c5 * copaL E] : List GF128) ≠ [0, 0] := by
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c5 * copaL (invPerm 1) →
      (#{x : GF128 | aesCopaV1GeThreeOracle (invPerm 1) xlsDemo 0 0 0 x =
        aesCopaV1GeThreeOracle (invPerm 1) xlsDemo 0 0 0 (x + t)} : ℝ) / 2 ^ 128 ≤
          2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le
      ((xlsDemo_snd_injective 0).comp (invPerm_one_outer_injective (invPerm 1 c10 + 1) c14))
      c6 c3 c5 c6_add_c3 c5_ne_zero
      (fun x => by
        rw [aesCopaV1GeThreeOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one, mul_one,
          zero_add, add_zero, add_zero]
        have harg : invPerm 1 c10 + invPerm 1 (x + c6) + invPerm 1 (x + c3) + 1 =
            invPerm 1 (x + c6) + invPerm 1 (x + c3) + (invPerm 1 c10 + 1) := by ring
        rw [harg]
        rfl)
      t ht0 (by rw [copaL_invPerm_one, mul_one, zero_add] at hts; exact hts)
  have hres := aesCopaV1_ge_three_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1)
    xlsDemo 0 0 0 zero_ne_c5_mul_copaL_invPerm_one hcoll
  have h00 : (0 : GF128) + 0 ≠ c5 * copaL (invPerm 1) := by
    rw [add_zero]; exact zero_ne_c5_mul_copaL_invPerm_one
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1,
    (hres.2.2 0 0 [] h00).1, (hres.2.2 0 0 [] h00).2⟩

/-- **128-bit joint non-vacuity for AES-COPA v.2 ($d = 1$, fractional $M[1]$)** (`arXiv:2309.14368`,
Section 4.2, Case 1). -/
theorem nonvacuity_aesCopaV2_one {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2OneOracle E 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (c24 * copaL E))) ∧
    ∃ (m₁ m₁' : List Bool), 1 ≤ m₁.length ∧ m₁.length < 128 ∧
      1 ≤ m₁'.length ∧ m₁'.length < 128 ∧
      aesCopaV2TagFrac E 0 [] m₁' = aesCopaV2TagFrac E 0 [] m₁ ∧ m₁' ≠ m₁ := by
  have hL0 : copaL (invPerm 1) ≠ 0 := by rw [copaL_invPerm_one]; exact one_ne_zero
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ c24 * copaL (invPerm 1) →
      (#{x : GF128 | aesCopaV2OneOracle (invPerm 1) 0 x =
        aesCopaV2OneOracle (invPerm 1) 0 (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le (invPerm_one_outer_injective 1 c14) c27 c3 c24
      (by rw [← c24_add_c27, add_comm c24 c27, gf128_add_cancel_left]) c24_ne_zero
      (fun x => by rw [aesCopaV2OneOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one,
        add_zero])
      t ht0 (by rw [copaL_invPerm_one, mul_one] at hts; exact hts)
  have hres := aesCopaV2_one_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1) 0 hL0 hcoll
  obtain ⟨m₁, hm1_pos, hm1_lt, hne0, hne1⟩ := exists_good_frac_block (c24 * copaL (invPerm 1))
  obtain ⟨m₁', hm1'_pos, hm1'_lt, htag, hne⟩ := hres.2 m₁ hne0 hne1
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1,
    m₁, m₁', hm1_pos, hm1_lt, hm1'_pos, hm1'_lt, htag, hne⟩

/-- **128-bit joint non-vacuity for AES-COPA v.2 ($d = 2$, fractional $M[2]$)** (`arXiv:2309.14368`,
Section 4.2, Case 2). -/
theorem nonvacuity_aesCopaV2_two {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2TwoOracle E 0 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c17 * copaL E))) ∧
    ∃ (m₁ : GF128) (m₂ m₂' : List Bool), 1 ≤ m₂.length ∧ m₂.length < 128 ∧
      1 ≤ m₂'.length ∧ m₂'.length < 128 ∧
      aesCopaV2TagFrac E 0 [pad10StarBlock m₂ + c17 * copaL E] m₂' =
        aesCopaV2TagFrac E 0 [m₁] m₂ ∧
      pad10StarBlock m₂ + c17 * copaL E ≠ m₁ := by
  have hσ : (0 : GF128) ≠ c17 * copaL (invPerm 1) := by
    rw [copaL_invPerm_one, mul_one]; exact c17_ne_zero.symm
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c17 * copaL (invPerm 1) →
      (#{x : GF128 | aesCopaV2TwoOracle (invPerm 1) 0 0 x =
        aesCopaV2TwoOracle (invPerm 1) 0 0 (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le
      (invPerm_one_outer_injective (invPerm 1 c54 + 1) c28) c3 c18 c17
      (by rw [← c17_add_c3, add_comm c17 c3, gf128_add_cancel_left]) c17_ne_zero
      (fun x => by
        rw [aesCopaV2TwoOracle_eq, copaL_invPerm_one, mul_one, mul_one, mul_one, mul_one,
          zero_add, add_zero, add_zero]
        congr 1; congr 1; ring)
      t ht0 (by rw [copaL_invPerm_one, mul_one, zero_add] at hts; exact hts)
  have hres := aesCopaV2_two_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1) 0 0 hσ hcoll
  obtain ⟨m₂, hm2_pos, hm2_lt, hne0, hne1⟩ := exists_good_frac_block (c17 * copaL (invPerm 1))
  obtain ⟨m₂', hm2'_pos, hm2'_lt, _, htag, hne⟩ :=
    aesCopaV2_two_forgery (invPerm 1) 0 (pad10StarBlock m₂) m₂ hne0 hne1
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1,
    pad10StarBlock m₂, m₂, m₂', hm2_pos, hm2_lt, hm2'_pos, hm2'_lt, htag,
    hne (by rw [gf128_add_self]; exact hσ)⟩

/-- **128-bit joint non-vacuity for AES-COPA v.2 ($d > 2$, fractional $M[d]$)** (`arXiv:2309.14368`,
Section 4.2, Case 3, repaired to the `5L` swap). -/
theorem nonvacuity_aesCopaV2_ge_three {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let E := invPerm 1
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (aesCopaV2GeThreeOracle E 0 0 [true]))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c5 * copaL E))) ∧
    aesCopaV2TagFrac E 0 [0 + c5 * copaL E, 0 + c5 * copaL E] [true] =
      aesCopaV2TagFrac E 0 [0, 0] [true] ∧
    ([0 + c5 * copaL E, 0 + c5 * copaL E] : List GF128) ≠ [0, 0] := by
  set k1 := invPerm 1 (pad10StarBlock [true] + c2 ^ 2 * c3 ^ 2 * c7) + 0 + 1 +
    invPerm 1 (pad10StarBlock [true] + c2 ^ 2 * c3 * c7)
  set k2 := c2 ^ 3 * c7
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c5 * copaL (invPerm 1) →
      (#{x : GF128 | aesCopaV2GeThreeOracle (invPerm 1) 0 0 [true] x =
        aesCopaV2GeThreeOracle (invPerm 1) 0 0 [true] (x + t)} : ℝ) / 2 ^ 128 ≤ 2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le (invPerm_one_outer_injective k1 k2) c3 c6 c5
      (by rw [add_comm, c6_add_c3]) c5_ne_zero
      (fun x => by
        rw [aesCopaV2GeThreeOracle_eq, copaL_invPerm_one]
        simp only [mul_one, add_zero, zero_add, k1, k2])
      t ht0 (by rw [copaL_invPerm_one, mul_one, zero_add] at hts; exact hts)
  have hres := aesCopaV2_ge_three_quantum_attack (m_rounds := 4 * 128) E_idx i₀ (invPerm 1)
    0 0 [true] zero_ne_c5_mul_copaL_invPerm_one hcoll
  have h00 : (0 : GF128) + 0 ≠ c5 * copaL (invPerm 1) := by
    rw [add_zero]; exact zero_ne_c5_mul_copaL_invPerm_one
  exact ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1,
    (hres.2.2 0 0 [] h00).1, (hres.2.2 0 0 [] h00).2⟩

/-! ### Section 5 (Marble) Joint Non-Vacuity Witness -/

/-- Concrete 128-bit Marble `v1.2` parameters instantiated with `invPerm 1` and `L = 1`. -/
noncomputable def marbleDemoParams : MarbleParams where
  E₁ := invPerm 1
  E₂ := invPerm 1
  E₃ := invPerm 1
  L := 1
  const₀ := 0
  const₁ := 0
  const₂ := 0
  τ := 0
  version := .v1_2

/-- **128-bit joint non-vacuity for Marble (`arXiv:2309.14368`, Section 5 & Table 3)**: on
`marbleDemoParams` at $m = 4 \cdot 128 = 512$ Simon queries, `marble_quantum_attack_lu_forgery`
recovers $s = 6L$ with probability $> 1 - 2^{-128}$, algebraically recovers $L = 1$, forges
`(C, T)` for `[0, 1]` via Lu's single query, AND produces a distinct 8-block Fuhr AD forgery. -/
theorem nonvacuity_marble_lu_and_fuhr {N : ℕ}
    (E_idx : Fin N ≃ (Fin 128 → Bool) × Fin 128) (i₀ : Fin N) :
    let p := marbleDemoParams
    1 - (1 : ℝ) / 2 ^ 128 <
      measureProb (run (simonAlg (4 * 128) E_idx i₀) (simonInit i₀)
          (simonInput E_idx (toBitOracle (marbleS1Oracle p 0))) ((4 * 128) * 128))
        (simonFound (4 * 128) (gf128EquivBitString (0 + c6 * p.L))) ∧
    c6⁻¹ * ((0 + c6 * p.L) + 0) = p.L ∧
    (∃ c_last : GF128,
      let m_ext := copaChecksum [0, 1] + c2 ^ 3 * p.L + c2 ^ 2 * c7 * p.L
      (marbleEncrypt p [] false ([0, 1] ++ [m_ext])).1 =
        (marbleEncrypt p [] false [0, 1]).1 ++ [c_last] ∧
      (marbleEncrypt p [] false [0, 1]).2 =
        c_last + c2 ^ 2 * c3 * p.L + c2 ^ 1 * c3 * c7 * p.L) ∧
    (let B := marbleEightBlockChunk p false 0 0
     B.length = 8 ∧ B ≠ [] ∧ marbleEncrypt p B false [0, 1] = marbleEncrypt p [] false [0, 1]) := by
  let p := marbleDemoParams
  have hσ : (0 : GF128) ≠ c6 * p.L := by
    change (0 : GF128) ≠ c6 * 1
    rw [mul_one]
    exact c6_ne_zero.symm
  set k := invPerm 1 0 + invPerm 1 c28
  have hcoll : ∀ t : GF128, t ≠ 0 → t ≠ 0 + c6 * p.L →
      (#{x : GF128 | marbleS1Oracle p 0 x = marbleS1Oracle p 0 (x + t)} : ℝ) / 2 ^ 128 ≤
        2908 / 10000 :=
    fun t ht0 hts => invPerm_one_pair_collision_le (add_left_injective_gf128 k) c2 c4 c6
      (by rw [← c6_add_c2, add_comm c6 c2, gf128_add_cancel_left]) c6_ne_zero
      (fun x => by
        rw [marbleS1Oracle_eq]
        change 0 + invPerm 1 0 + invPerm 1 (x + c2 * 1) + invPerm 1 (x + 0 + c4 * 1) +
          invPerm 1 (0 + 0 + c28 * 1) = _
        simp only [mul_one, zero_add, add_zero, k]
        ring)
      t ht0 (by change t ≠ 0 + c6 * 1 at hts; rw [mul_one, zero_add] at hts; exact hts)
  have hres := marble_quantum_attack_lu_forgery (m_rounds := 4 * 128) E_idx i₀ p 0 hσ hcoll
  refine ⟨lt_of_lt_of_le one_sub_shi_gt_one_sub_inv_pow128 hres.1, hres.2.1, ?_,
    marble_fuhr_ad_forgery_empty_AD p false [0, 1] 0⟩
  simpa using marble_lu_forgery_zero_tau p rfl [0, 1]

end Papers.arxiv_2309_14368
