module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sabri Najafi, Shaban Ghalandarzadeh, Arezou Ranjbar Nejad Esfahani, Fateme Olia,
"phi-delta-S-primary submodule", arXiv:2307.16175v1 (2023-07-30),
https://arxiv.org/abs/2307.16175v1. Original paper copyright (c) 2023 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.GroupTheory.Torsion.CoHopfian
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Data.ZMod.Defs
public import Papers.arxiv_2307_16175.DirectProducts

import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Int.Basic

/-!
# Concrete Examples from `arXiv:2307.16175v1`

This module formalizes every concrete example in Sections 2 and 4 of `arXiv:2307.16175v1`
(`main.tex:211-567`) strictly inside `namespace Papers.arxiv_2307_16175` under standard Lean
axioms:

- `idealSmulReduction`: ideal-scaling reduction $\phi_J(K) = J \cdot K$.
- **Example 2.7** (`main.tex:211-213`): $3\mathbb{Z}_{18} \le \mathbb{Z}_{18}$ is
  $\phi_{2\mathbb{Z}}$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary.
- **Example 2.8** (`main.tex:215-217`): $2\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
  \mathbb{Q}$ is not $\phi_0$-$\delta_{\mathrm{rad}}$-$(\mathbb{Z} \setminus \{0\})$-primary.
- **Example 2.9** (`main.tex:219-221`, repaired to $t \ge 1$): inside the Prüfer $p$-group
  $\mathbb{Z}_{p^\infty}$ (`Rat.PruferGroup p`), $G_t = \langle \frac{1}{p^t} + \mathbb{Z}
  \rangle$ is not $\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary for $t \ge 1$ and $S = \{q^n\}$
  (proved for every $q \in \mathbb{N}$).
- **Example 2.10** (, `main.tex:228-229`): $\{0\} \le \mathbb{Z}_2 \times
  \mathbb{Z}_3 \times \mathbb{Z}$ is $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$(\mathbb{Z} \setminus
  \{0\})$-primary associated to $6$ but not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-primary.
- **Example 2.13** (`main.tex:247-252`): in $3\mathbb{Z}$ over $\mathbb{Z}$, $6\mathbb{Z}$ and
  $15\mathbb{Z}$ are $\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary while their
  intersection $30\mathbb{Z}$ is not.
- **Example 2.22** (`main.tex:325-326`): for $N = p\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
  \mathbb{Q}$ over $\mathbb{Z} \times \mathbb{Z}$, $(N : M) = \{(0, 0)\}$ is a
  $\phi_0$-$\delta_{\mathrm{rad}}$-$\{(1, 1)\}$-primary ideal while $N$ is not a
  $\phi_0$-$\delta_{\mathrm{rad}}$-$\{(1, 1)\}$-primary submodule.
- **Example 2.24** (, `main.tex:334-337`): $\langle 4 \rangle \le \mathbb{Z}_{12}$
  is $\phi_{4\mathbb{Z}}$-$\delta_{\mathrm{id}}$-$\{1\}$-primary but not
  $\delta_{\mathrm{id}}$-$\{1\}$-primary.
- **Example 2.30** (`main.tex:386-390`): $(4 X)\mathbb{Z} \le \mathbb{Z}[X]$ is
  $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S_2$-primary for $S_2 = \{2^n\}$ associated to $4$
  but not $\phi_\emptyset$-$\delta_{\mathrm{id}}$-$\{1\}$-primary.
- **Example 4.5** (, `main.tex:565-567`): $p\mathbb{Z}$ and $q\mathbb{Z}$ are
  $\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$S_i$-primary over $\mathbb{Z}$ for distinct primes
  $p, q$ ($S_1 = \{q^n\}$, $S_2 = \{p^n\}$), yet $p\mathbb{Z} \times q\mathbb{Z}$ is not
  $\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary.

## Main declarations

- `idealSmulReduction`, `evalSet_idealSmulReduction`.
- `ex2_7_N`, `ex2_7_isPhiDeltaSPrimary`, `ex2_8_N`, `ex2_8_not_isPhiDeltaSPrimary`,
  `pruferSubmodule`, `pruferSubmodule_zero_eq_bot`, `pruferSubmodule_colon_eq_bot`,
  `ex2_9_not_isPhiDeltaSPrimary`, `ex2_10_isPhiDeltaSPrimary`, `ex2_10_not_isPhiDeltaPrimary`,
  `ex2_13_sub`, `ex2_13_left_isPhiDeltaSPrimary`, `ex2_13_right_isPhiDeltaSPrimary`,
  `ex2_13_inf_not_isPhiDeltaSPrimary`, `ex2_22_N`, `ex2_22_colon_univ_isPhiDeltaSPrimaryIdeal`,
  `ex2_22_not_isPhiDeltaSPrimary`, `ex2_24_N`, `ex2_24_isPhiDeltaSPrimary`,
  `ex2_24_not_isDeltaSPrimary`, `ex2_30_N`, `ex2_30_isPhiDeltaSPrimary`,
  `ex2_30_not_isPhiDeltaSPrimary`, `ex4_5_left_isPhiDeltaSPrimary`,
  `ex4_5_right_isPhiDeltaSPrimary`, `ex4_5_prod_not_isPhiDeltaSPrimary`.

## Source correspondence

- `main.tex` (`arXiv:2307.16175v1`): lines 211--252, 325--337,
  386--390, and 565--567.

## Formalization Notes

See `README.md#formalization-notes` and `Papers/arxiv_2307_16175/Counterexamples.lean` for
Example 2.9 at $t = 0$.
-/

public section

namespace Papers.arxiv_2307_16175

open Submodule

/-- Submodule reduction defined by scaling by a fixed ideal $J$: $\phi_J(K) = J \cdot K$. -/
@[expose]
def idealSmulReduction (R M : Type*) [CommSemiring R] [AddCommMonoid M] [Module R M]
    (J : Ideal R) : SubmoduleReduction R M where
  toFun K := some (J • K)
  mono' h := Submodule.smul_mono le_rfl h
  le_apply' _ := Submodule.smul_le_right

@[simp]
theorem evalSet_idealSmulReduction {R M : Type*} [CommSemiring R] [AddCommMonoid M] [Module R M]
    (J : Ideal R) (K : Submodule R M) :
    (idealSmulReduction R M J).evalSet K = ((J • K : Submodule R M) : Set M) :=
  rfl

section Helpers

private lemma int_prime_of_nat {p : ℕ} (hp : p.Prime) : Prime (p : ℤ) :=
  Int.prime_iff_natAbs_prime.mpr (by simpa using hp)

private lemma ideal_span_int_radical {p : ℕ} (hp : p.Prime) :
    (Ideal.span {(p : ℤ)}).radical = Ideal.span {(p : ℤ)} :=
  ((Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hp.ne_zero)).mpr
    (int_prime_of_nat hp)).isRadical.radical

private lemma mem_span_zmod_iff {n d : ℕ} [NeZero n] (hd : d ∣ n) (m : ZMod n) :
    m ∈ Submodule.span ℤ {(d : ZMod n)} ↔ d ∣ m.val := by
  rw [Submodule.mem_span_singleton]
  constructor
  · rintro ⟨c, rfl⟩
    rw [zsmul_eq_mul, ← Int.cast_natCast d, ← Int.cast_mul]
    have hval : (((c * (d : ℤ) : ℤ) : ZMod n).val : ℤ) = (c * (d : ℤ)) % (n : ℤ) := by
      rw [ZMod.val_intCast]
    have hdvd_z : (d : ℤ) ∣ ((c * (d : ℤ)) % (n : ℤ)) := by
      rw [Int.emod_def]
      exact dvd_sub (dvd_mul_left _ _) (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _)
    exact Int.natCast_dvd_natCast.mp (hval.symm ▸ hdvd_z)
  · rintro ⟨k, hk⟩
    refine ⟨(k : ℤ), ?_⟩
    rw [zsmul_eq_mul, Int.cast_natCast, mul_comm, ← Nat.cast_mul, ← hk, ZMod.natCast_zmod_val]

private lemma colon_span_zmod {n d : ℕ} [NeZero n] (hd : d ∣ n) :
    (Submodule.span ℤ {(d : ZMod n)}).colon Set.univ = Ideal.span {(d : ℤ)} := by
  ext a
  rw [mem_colon_univ_iff, Ideal.mem_span_singleton]
  constructor
  · intro ha
    have h1 := (mem_span_zmod_iff hd (a • (1 : ZMod n))).mp (ha 1)
    rw [zsmul_eq_mul, mul_one] at h1
    have hmod : (d : ℤ) ∣ a % (n : ℤ) := by
      have h' : (d : ℤ) ∣ ((a : ZMod n).val : ℤ) := Int.natCast_dvd_natCast.mpr h1
      rwa [ZMod.val_intCast] at h'
    have hadd : (d : ℤ) ∣ (n : ℤ) * (a / (n : ℤ)) + a % (n : ℤ) :=
      dvd_add (dvd_mul_of_dvd_left (Int.natCast_dvd_natCast.mpr hd) _) hmod
    simpa [Int.emod_def] using hadd
  · rintro ⟨k, rfl⟩ m
    have hm : m = (m.val : ℤ) • (1 : ZMod n) := by
      rw [zsmul_eq_mul, mul_one, Int.cast_natCast, ZMod.natCast_zmod_val]
    rw [hm, smul_smul]
    have hmem : (((d : ℤ) * k) * (m.val : ℤ)) • (1 : ZMod n) =
        (k * (m.val : ℤ)) • (d : ZMod n) := by
      rw [mul_assoc, mul_comm (d : ℤ), ← smul_smul]
      simp [zsmul_eq_mul]
    rw [hmem]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton _))

private lemma disjoint_span_bot_of_pos {d : ℕ} (hd : 1 < d) :
    Disjoint (Ideal.span {(d : ℤ)} : Set ℤ) ((⊥ : Submonoid ℤ) : Set ℤ) := by
  rw [Set.disjoint_left]
  intro r hr h1
  rw [Submonoid.coe_bot, Set.mem_singleton_iff] at h1
  subst h1
  rw [SetLike.mem_coe, Ideal.mem_span_singleton] at hr
  have hle : d ≤ 1 := Nat.le_of_dvd Nat.one_pos (Int.natCast_dvd_natCast.mp hr)
  omega

end Helpers

/-! ### Example 2.7 (`main.tex:211-213`): $3\mathbb{Z}_{18} \le \mathbb{Z}_{18}$ -/

section Example2_7

/-- The proper submodule $3\mathbb{Z}_{18} = \langle 3 \rangle \le \mathbb{Z}_{18}$. -/
def ex2_7_N : Submodule ℤ (ZMod 18) :=
  Submodule.span ℤ {(3 : ZMod 18)}

private lemma ex2_7_mem_iff (m : ZMod 18) : m ∈ ex2_7_N ↔ 3 ∣ m.val := by
  simpa [ex2_7_N] using mem_span_zmod_iff (n := 18) (d := 3) (by decide) m

private lemma ex2_7_colon : ex2_7_N.colon Set.univ = Ideal.span {(3 : ℤ)} := by
  simpa [ex2_7_N] using colon_span_zmod (n := 18) (d := 3) (by decide)

/-- **Example 2.7 (`main.tex:211-213`)**: Over $\mathbb{Z}$, $N = 3\mathbb{Z}_{18} \le
\mathbb{Z}_{18}$ is $\phi_{2\mathbb{Z}}$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary. -/
theorem ex2_7_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (idealSmulReduction ℤ (ZMod 18) (Ideal.span {(2 : ℤ)}))
      (IdealExpansion.radical ℤ) ⊥ ex2_7_N 1 := by
  have hcol : (IdealExpansion.radical ℤ) (ex2_7_N.colon Set.univ) = Ideal.span {(3 : ℤ)} := by
    rw [IdealExpansion.radical_apply, ex2_7_colon]
    simpa using ideal_span_int_radical (p := 3) (by decide)
  have hne : ex2_7_N ≠ ⊤ := fun htop ↦ by
    have h1 := (ex2_7_mem_iff 1).mp (htop ▸ mem_top)
    revert h1; decide
  refine ⟨hne, hcol ▸ disjoint_span_bot_of_pos (by decide), fun {a m} ham _ ↦ ?_⟩
  rw [ex2_7_mem_iff] at ham
  have hmul : (3 : ℤ) ∣ a * (m.val : ℤ) := by
    have hprod : (a • m : ZMod 18) = ((a * (m.val : ℤ) : ℤ) : ZMod 18) := by
      rw [zsmul_eq_mul, Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
    have hval : ((a • m : ZMod 18).val : ℤ) = (a * (m.val : ℤ)) % (18 : ℤ) := by
      rw [hprod, ZMod.val_intCast, Nat.cast_ofNat]
    have h3 : (3 : ℤ) ∣ (a * (m.val : ℤ)) % (18 : ℤ) := by
      have h' : (3 : ℤ) ∣ ((a • m).val : ℤ) := Int.natCast_dvd_natCast.mpr ham
      rwa [hval] at h'
    have hadd : (3 : ℤ) ∣ (18 : ℤ) * (a * (m.val : ℤ) / 18) + (a * (m.val : ℤ)) % 18 :=
      dvd_add (dvd_mul_of_dvd_left (by decide) _) h3
    simpa [Int.emod_def] using hadd
  rcases (int_prime_of_nat (by decide : Nat.Prime 3)).dvd_or_dvd hmul with ha | hm
  · rw [hcol, OneMemClass.coe_one, one_mul, Ideal.mem_span_singleton]
    exact Or.inl (by simpa using ha)
  · refine Or.inr ?_
    rw [OneMemClass.coe_one, one_smul, ex2_7_mem_iff]
    exact Int.natCast_dvd_natCast.mp hm

end Example2_7

/-! ### Example 2.8 (`main.tex:215-217`): $2\mathbb{Z} \times \{0\}$ in $\mathbb{Q}^2$ -/

section Example2_8

/-- The submodule $2\mathbb{Z} \times \{0\} \le \mathbb{Q} \times \mathbb{Q}$ over $\mathbb{Z}$. -/
def ex2_8_N : Submodule ℤ (ℚ × ℚ) :=
  Submodule.span ℤ {((2 : ℚ), (0 : ℚ))}

private lemma ex2_8_mem_N_iff (x : ℚ × ℚ) :
    x ∈ ex2_8_N ↔ (∃ k : ℤ, x.1 = (2 * k : ℤ)) ∧ x.2 = 0 := by
  rw [ex2_8_N, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    exact ⟨⟨k, by simp [zsmul_eq_mul, mul_comm]⟩, by simp⟩
  · rintro ⟨⟨k, hk1⟩, hk2⟩
    exact ⟨k, Prod.ext (by simp [zsmul_eq_mul, mul_comm, hk1]) (by simp [hk2])⟩

private lemma ex2_8_colon_eq : ex2_8_N.colon Set.univ = ⊥ := by
  ext a
  rw [mem_colon_univ_iff, Ideal.mem_bot]
  refine ⟨fun ha ↦ ?_, fun h m ↦ by simp [h]⟩
  by_contra ha0
  rcases ((ex2_8_mem_N_iff _).mp (ha ((1 : ℚ) / (2 * (a.natAbs + 1)), 0))).1 with ⟨m, hm⟩
  have hm' : (a : ℚ) * (1 / (2 * ((a.natAbs : ℚ) + 1))) = 2 * (m : ℚ) := by
    simpa [zsmul_eq_mul] using hm
  have hden : 2 * ((a.natAbs : ℚ) + 1) ≠ 0 := by positivity
  have hq' : (a : ℚ) = (m : ℚ) * (4 * ((a.natAbs : ℚ) + 1)) := by
    field_simp [hden] at hm'
    linarith
  have hi : a = m * ((4 * (a.natAbs + 1) : ℕ) : ℤ) := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one]
    exact hq'
  have hm0 : m ≠ 0 := fun hm0 ↦ ha0 (by rw [hi, hm0, zero_mul])
  have hnat : a.natAbs = (m * ((4 * (a.natAbs + 1) : ℕ) : ℤ)).natAbs := congrArg Int.natAbs hi
  rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
  have hle : 4 * (a.natAbs + 1) ≤ a.natAbs := by
    calc 4 * (a.natAbs + 1) ≤ m.natAbs * (4 * (a.natAbs + 1)) :=
          Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm0)
      _ = a.natAbs := hnat.symm
  omega

/-- **Example 2.8 (`main.tex:215-217`)**: $2\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
\mathbb{Q}$ is not $\phi_0$-$\delta_{\mathrm{rad}}$-$(\mathbb{Z} \setminus \{0\})$-primary. -/
theorem ex2_8_not_isPhiDeltaSPrimary (s : nonZeroDivisors ℤ) :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ (ℚ × ℚ)) (IdealExpansion.radical ℤ)
      (nonZeroDivisors ℤ) ex2_8_N s := by
  intro hN
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (s.1.natAbs + 3)
  have hps : ¬ (p : ℤ) ∣ s.1 := by
    intro hdvd
    have hs0 : s.1 ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp s.2
    have hle : p ≤ s.1.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hs0) (Int.natCast_dvd.mp hdvd)
    omega
  have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp_prime.ne_zero
  have ham : (p : ℤ) • ((2 / (p : ℚ), (0 : ℚ))) ∈ ex2_8_N := by
    rw [ex2_8_mem_N_iff]
    refine ⟨⟨1, ?_⟩, by simp⟩
    simp [zsmul_eq_mul]
    field_simp
  have hnotφ : (p : ℤ) • ((2 / (p : ℚ), (0 : ℚ))) ∉
      (SubmoduleReduction.zero ℤ (ℚ × ℚ)).evalSet ex2_8_N := by
    rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff]
    intro heq
    have h1 : (p : ℚ) * (2 / (p : ℚ)) = 0 := by
      simpa [zsmul_eq_mul] using congrArg Prod.fst heq
    rw [mul_div_cancel₀ _ hpq] at h1
    norm_num at h1
  rcases hN.2.2 ham hnotφ with ha | hm
  · rw [IdealExpansion.radical_apply, ex2_8_colon_eq, Ideal.radical_bot_of_isReduced,
      Ideal.mem_bot] at ha
    exact mul_ne_zero (mem_nonZeroDivisors_iff_ne_zero.mp s.2)
      (Int.natCast_ne_zero.mpr hp_prime.ne_zero) ha
  · rw [ex2_8_mem_N_iff] at hm
    rcases hm.1 with ⟨k, hk⟩
    have hk' : (s.1 : ℚ) * (2 / (p : ℚ)) = 2 * (k : ℚ) := by simpa [zsmul_eq_mul] using hk
    have hq : 2 * (s.1 : ℚ) = 2 * ((k : ℚ) * (p : ℚ)) := by
      field_simp [hpq] at hk'
      linarith
    have hi : 2 * s.1 = 2 * (k * (p : ℤ)) := by exact_mod_cast hq
    have hs : s.1 = k * (p : ℤ) := mul_left_cancel₀ (by decide : (2 : ℤ) ≠ 0) hi
    exact hps ⟨k, by rw [hs, mul_comm]⟩

end Example2_8

/-! ### Example 2.9 (`main.tex:219-221`): Prüfer $p$-group $\mathbb{Z}_{p^\infty}$ -/

section Example2_9

/-- The cyclic submodule
$G_t = \langle \frac{1}{p^t} + \mathbb{Z} \rangle \le \mathbb{Z}_{p^\infty}$. -/
def pruferSubmodule (p t : ℕ) : Submodule ℤ (Rat.PruferGroup p) :=
  Submodule.span ℤ {Rat.pruferGen p t}

private lemma pow_smul_eq_zero_of_mem_pruferSubmodule (p t : ℕ)
    {x : Rat.PruferGroup p} (hx : x ∈ pruferSubmodule p t) :
    ((p : ℤ) ^ t) • x = 0 := by
  rw [pruferSubmodule, Submodule.mem_span_singleton] at hx
  obtain ⟨c, rfl⟩ := hx
  rw [smul_comm, ← Nat.cast_pow, natCast_zsmul, Rat.pow_nsmul_pruferGen, smul_zero]

/-- At $t = 0$, $G_0 = \langle 1 + \mathbb{Z} \rangle = \{0\} \le \mathbb{Z}_{p^\infty}$. -/
theorem pruferSubmodule_zero_eq_bot (p : ℕ) : pruferSubmodule p 0 = ⊥ := by
  rw [pruferSubmodule, Rat.pruferGen_zero, Submodule.span_singleton_eq_bot]

/-- The full-module colon ideal of $G_t \le \mathbb{Z}_{p^\infty}$ is $(0)$. -/
theorem pruferSubmodule_colon_eq_bot {p t : ℕ} (hp : p.Prime) :
    (pruferSubmodule p t).colon Set.univ = ⊥ := by
  ext r
  rw [mem_colon_univ_iff, Ideal.mem_bot]
  refine ⟨fun hr ↦ ?_, fun h m ↦ by simp [h]⟩
  by_contra hr0
  let k : ℕ := r.natAbs + 1
  have hz : ((p : ℤ) ^ t * r) • Rat.pruferGen p (t + k) = 0 := by
    rw [mul_smul]
    exact pow_smul_eq_zero_of_mem_pruferSubmodule p t (hr (Rat.pruferGen p (t + k)))
  have hns : (p ^ t * r.natAbs) • Rat.pruferGen p (t + k) = 0 := by
    rcases Int.natAbs_eq r with h | h
    · have h1 : ((p ^ t * r.natAbs : ℕ) : ℤ) • Rat.pruferGen p (t + k) =
          ((p : ℤ) ^ t * r) • Rat.pruferGen p (t + k) := by
        rw [Nat.cast_mul, Nat.cast_pow, ← h]
      rw [← natCast_zsmul, h1]
      exact hz
    · have hr' : (r.natAbs : ℤ) = -r := by omega
      have h1 : ((p ^ t * r.natAbs : ℕ) : ℤ) • Rat.pruferGen p (t + k) =
          -(((p : ℤ) ^ t * r) • Rat.pruferGen p (t + k)) := by
        rw [Nat.cast_mul, Nat.cast_pow, hr', mul_neg, neg_zsmul]
      rw [← natCast_zsmul, h1, hz, neg_zero]
  have hdvd : p ^ (t + k) ∣ p ^ t * r.natAbs := by
    rw [← Rat.addOrderOf_pruferGen hp (t + k), addOrderOf_dvd_iff_nsmul_eq_zero]
    exact hns
  rw [pow_add] at hdvd
  have hdvd' : p ^ k ∣ r.natAbs := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos t)).mp hdvd
  have hle : p ^ k ≤ r.natAbs := Nat.le_of_dvd (Int.natAbs_pos.mpr hr0) hdvd'
  have hlt : r.natAbs < p ^ k := lt_of_lt_of_le (Nat.lt_succ_self _)
    (Nat.lt_pow_self hp.one_lt).le
  omega

/-- **Example 2.9 (`main.tex:219-221`, repaired to $t \ge 1$)**: For every prime $p$, every
$q \in \mathbb{N}$ (in particular $p \ne q$), and every $t \ge 1$,
$G_t = \langle \frac{1}{p^t} + \mathbb{Z} \rangle \le \mathbb{Z}_{p^\infty}$ is not
$\phi_0$-$\delta_{\mathrm{rad}}$-$S$-primary for $S = \{q^n\}$. -/
theorem ex2_9_not_isPhiDeltaSPrimary {p q t : ℕ} (hp : p.Prime) (ht : 1 ≤ t)
    (s : Submonoid.powers (q : ℤ)) :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.zero ℤ (Rat.PruferGroup p))
      (IdealExpansion.radical ℤ) (Submonoid.powers (q : ℤ)) (pruferSubmodule p t) s := by
  intro hN
  rcases eq_or_ne q 0 with rfl | hq0
  · exact Set.disjoint_left.mp hN.2.1 (Ideal.zero_mem _) ⟨1, pow_one _⟩
  · obtain ⟨n, hn⟩ := s.2
    dsimp only at hn
    have hqn : q ^ n ≠ 0 := pow_ne_zero n hq0
    let k : ℕ := (q ^ n).factorization p + 1
    have ham : (p : ℤ) ^ k • Rat.pruferGen p (t + k) ∈ pruferSubmodule p t := by
      rw [← Nat.cast_pow, natCast_zsmul, Rat.pow_nsmul_pruferGen_add hp t k]
      exact Submodule.subset_span (Set.mem_singleton _)
    have hnotφ : (p : ℤ) ^ k • Rat.pruferGen p (t + k) ∉
        (SubmoduleReduction.zero ℤ (Rat.PruferGroup p)).evalSet (pruferSubmodule p t) := by
      rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff, ← Nat.cast_pow, natCast_zsmul,
        Rat.pow_nsmul_pruferGen_add hp t k]
      intro h0
      have hord := congrArg addOrderOf h0
      rw [Rat.addOrderOf_pruferGen hp t, addOrderOf_zero] at hord
      have hgt : 1 < p ^ t := one_lt_pow₀ hp.one_lt (by omega)
      omega
    rcases hN.2.2 ham hnotφ with ha | hm
    · rw [IdealExpansion.radical_apply, pruferSubmodule_colon_eq_bot hp,
        Ideal.radical_bot_of_isReduced, Ideal.mem_bot, ← hn] at ha
      exact mul_ne_zero (pow_ne_zero n (Int.natCast_ne_zero.mpr hq0))
        (pow_ne_zero k (Int.natCast_ne_zero.mpr hp.ne_zero)) ha
    · have hzm : ((p : ℤ) ^ t) • ((s : ℤ) • Rat.pruferGen p (t + k)) = 0 :=
        pow_smul_eq_zero_of_mem_pruferSubmodule p t hm
      have hns : (p ^ t * q ^ n) • Rat.pruferGen p (t + k) = 0 := by
        rw [← natCast_zsmul, Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, hn, mul_smul]
        exact hzm
      have hdvd : p ^ (t + k) ∣ p ^ t * q ^ n := by
        rw [← Rat.addOrderOf_pruferGen hp (t + k), addOrderOf_dvd_iff_nsmul_eq_zero]
        exact hns
      rw [pow_add] at hdvd
      have hdvd' : p ^ k ∣ q ^ n := (Nat.mul_dvd_mul_iff_left (pow_pos hp.pos t)).mp hdvd
      have hle : k ≤ (q ^ n).factorization p := (hp.pow_dvd_iff_le_factorization hqn).mp hdvd'
      omega

end Example2_9

/-! ### Example 2.10 (, `main.tex:228-229`) -/

section Example2_10

/-- The ambient $\mathbb{Z}$-module $\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}$. -/
abbrev Ex2_10_M : Type := ZMod 2 × ZMod 3 × ℤ

/-- **Example 2.10 (, `main.tex:228-229`)**: Over $\mathbb{Z}$, $\{0\} \le
\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$(\mathbb{Z} \setminus \{0\})$-primary associated to
$s = 6$. -/
theorem ex2_10_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ Ex2_10_M) (IdealExpansion.id ℤ)
      (nonZeroDivisors ℤ) (⊥ : Submodule ℤ Ex2_10_M)
      ⟨(6 : ℤ), mem_nonZeroDivisors_iff_ne_zero.mpr (by decide)⟩ := by
  have hcol : (⊥ : Submodule ℤ Ex2_10_M).colon Set.univ = ⊥ := by
    ext a
    rw [mem_colon_univ_iff, Ideal.mem_bot]
    refine ⟨fun ha ↦ ?_, fun h m ↦ by simp [h]⟩
    simpa [zsmul_eq_mul] using congrArg (fun x : Ex2_10_M ↦ x.2.2) (ha (0, 0, 1))
  have hdisj : Disjoint ((IdealExpansion.id ℤ) ((⊥ : Submodule ℤ Ex2_10_M).colon Set.univ) : Set ℤ)
      ((nonZeroDivisors ℤ : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, hcol, Set.disjoint_left]
    intro r hr hS
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    exact mem_nonZeroDivisors_iff_ne_zero.mp hS hr
  refine ⟨bot_ne_top, hdisj, fun {a m} ham _ ↦ ?_⟩
  rcases m with ⟨m₁, m₂, r⟩
  have har : a * r = 0 := by
    simpa [zsmul_eq_mul] using congrArg (fun x : Ex2_10_M ↦ x.2.2) ham
  rcases mul_eq_zero.mp har with rfl | rfl
  · exact Or.inl (by simp [hcol])
  · refine Or.inr ?_
    change ((6 : ℤ) • (m₁, m₂, (0 : ℤ)) : Ex2_10_M) = 0
    have h62 : ((6 : ℤ) : ZMod 2) = 0 := by decide
    have h63 : ((6 : ℤ) : ZMod 3) = 0 := by decide
    rw [Prod.smul_mk, Prod.smul_mk, zsmul_eq_mul, zsmul_eq_mul, smul_zero, h62, h63, zero_mul,
      zero_mul]
    rfl

/-- **Example 2.10 (, `main.tex:228-229`)**: $\{0\} \le
\mathbb{Z}_2 \times \mathbb{Z}_3 \times \mathbb{Z}$ is not
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-primary. -/
theorem ex2_10_not_isPhiDeltaPrimary :
    ¬ IsPhiDeltaPrimary (SubmoduleReduction.empty ℤ Ex2_10_M) (IdealExpansion.id ℤ)
      (⊥ : Submodule ℤ Ex2_10_M) := by
  intro hN
  have ham : (6 : ℤ) • ((1 : ZMod 2), (1 : ZMod 3), (0 : ℤ)) ∈
      (⊥ : Submodule ℤ Ex2_10_M) := by
    change ((6 : ℤ) • ((1 : ZMod 2), (1 : ZMod 3), (0 : ℤ)) : Ex2_10_M) = 0
    rw [Prod.smul_mk, Prod.smul_mk]
    refine Prod.ext (by decide) (Prod.ext (by decide) (by norm_num))
  rcases hN.2 ham (SubmoduleReduction.mem_optToSet_none _) with hm | ha
  · have := congrArg Prod.fst hm
    revert this; decide
  · rw [IdealExpansion.id_apply, mem_colon_univ_iff] at ha
    have hz := congrArg (fun x : Ex2_10_M ↦ x.2.2) (ha (0, 0, 1))
    simp at hz

end Example2_10

/-! ### Example 2.13 (`main.tex:247-252`): intersection in $3\mathbb{Z}$ -/

section Example2_13

/-- The $\mathbb{Z}$-module $3\mathbb{Z}$. -/
abbrev Ex2_13_M : Type := ↥(Ideal.span {(3 : ℤ)})

/-- The submodule $k\mathbb{Z}$ inside $3\mathbb{Z}$ (when $3 \mid k$). -/
def ex2_13_sub (k : ℤ) : Submodule ℤ Ex2_13_M :=
  Submodule.comap ((Ideal.span {(3 : ℤ)} : Ideal ℤ) : Submodule ℤ ℤ).subtype
    (Ideal.span {k} : Submodule ℤ ℤ)

private lemma ex2_13_mem_sub (k : ℤ) (m : Ex2_13_M) : m ∈ ex2_13_sub k ↔ k ∣ m.1 := by
  rw [ex2_13_sub, Submodule.mem_comap, Submodule.coe_subtype, Ideal.mem_span_singleton]

private lemma ex2_13_colon_eq {k : ℤ} (hk : 3 ∣ k) :
    (ex2_13_sub k).colon Set.univ = Ideal.span {k / 3} := by
  ext a
  rw [mem_colon_univ_iff, Ideal.mem_span_singleton]
  constructor
  · intro ha
    have hm := (ex2_13_mem_sub k (a • ⟨3, Ideal.subset_span rfl⟩)).mp
      (ha ⟨3, Ideal.subset_span rfl⟩)
    obtain ⟨c, rfl⟩ := hk
    have h' : c * 3 ∣ a * 3 := by simpa [zsmul_eq_mul, mul_comm] using hm
    have hac : c ∣ a := by
      rcases h' with ⟨d, hd⟩
      exact ⟨d, by linarith⟩
    simpa [Int.mul_ediv_cancel _ (by decide : (3 : ℤ) ≠ 0)] using hac
  · rintro ⟨d, rfl⟩ m
    rw [ex2_13_mem_sub]
    obtain ⟨c, hc⟩ := hk
    obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp m.2
    refine ⟨d * t, ?_⟩
    rw [Submodule.coe_smul_of_tower, smul_eq_mul, ht, hc,
      Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0)]
    ring

private lemma ex2_13_prime_isPhiDeltaSPrimary {p : ℕ} (hp : p.Prime) :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ Ex2_13_M) (IdealExpansion.radical ℤ) ⊥
      (ex2_13_sub (3 * p)) 1 := by
  have hcol : (IdealExpansion.radical ℤ) ((ex2_13_sub (3 * p)).colon Set.univ) =
      Ideal.span {(p : ℤ)} := by
    rw [IdealExpansion.radical_apply, ex2_13_colon_eq ⟨p, rfl⟩,
      Int.mul_ediv_cancel_left _ (by decide : (3 : ℤ) ≠ 0), ideal_span_int_radical hp]
  have hne : ex2_13_sub (3 * p) ≠ ⊤ := fun htop ↦ by
    have hmem := (ex2_13_mem_sub (3 * p) ⟨3, Ideal.subset_span rfl⟩).mp (htop ▸ mem_top)
    rcases hmem with ⟨d, hd⟩
    have hp1 : (p : ℤ) * d = 1 :=
      mul_left_cancel₀ (by decide : (3 : ℤ) ≠ 0) (by rw [mul_one, ← mul_assoc]; exact hd.symm)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨d, hp1.symm⟩)
  refine ⟨hne, hcol ▸ disjoint_span_bot_of_pos hp.one_lt, fun {a m} ham _ ↦ ?_⟩
  rw [ex2_13_mem_sub] at ham
  obtain ⟨t, ht⟩ := Ideal.mem_span_singleton.mp m.2
  have h3p : (3 * (p : ℤ)) ∣ a * (3 * t) := by simpa [zsmul_eq_mul, ht] using ham
  have hpat : (p : ℤ) ∣ a * t := by
    rcases h3p with ⟨d, hd⟩
    exact ⟨d, by linarith⟩
  rcases (int_prime_of_nat hp).dvd_or_dvd hpat with ha | ht'
  · refine Or.inl ?_
    rw [hcol, OneMemClass.coe_one, one_mul, Ideal.mem_span_singleton]
    exact ha
  · refine Or.inr ?_
    rw [OneMemClass.coe_one, one_smul, ex2_13_mem_sub, ht]
    rcases ht' with ⟨d, hd⟩
    exact ⟨d, by rw [hd]; ring⟩

/-- **Example 2.13 (`main.tex:247-252`)**: $6\mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary in $3\mathbb{Z}$. -/
theorem ex2_13_left_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ Ex2_13_M) (IdealExpansion.radical ℤ) ⊥
      (ex2_13_sub 6) 1 :=
  ex2_13_prime_isPhiDeltaSPrimary (p := 2) (by decide)

/-- **Example 2.13 (`main.tex:247-252`)**: $15\mathbb{Z}$ is
$\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary in $3\mathbb{Z}$. -/
theorem ex2_13_right_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ Ex2_13_M) (IdealExpansion.radical ℤ) ⊥
      (ex2_13_sub 15) 1 :=
  ex2_13_prime_isPhiDeltaSPrimary (p := 5) (by decide)

/-- **Example 2.13 (`main.tex:247-252`)**: $6\mathbb{Z} \cap 15\mathbb{Z} = 30\mathbb{Z}$ is not
$\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$\{1\}$-primary in $3\mathbb{Z}$. -/
theorem ex2_13_inf_not_isPhiDeltaSPrimary :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ Ex2_13_M) (IdealExpansion.radical ℤ) ⊥
      (ex2_13_sub 6 ⊓ ex2_13_sub 15) 1 := by
  intro hN
  have hinf : ex2_13_sub 6 ⊓ ex2_13_sub 15 = ex2_13_sub 30 := by
    ext m
    simp only [Submodule.mem_inf, ex2_13_mem_sub]
    omega
  have ham : (6 : ℤ) • ⟨15, Ideal.mem_span_singleton.mpr (by decide)⟩ ∈
      ex2_13_sub 6 ⊓ ex2_13_sub 15 := by
    rw [hinf, ex2_13_mem_sub]
    decide
  rcases hN.2.2 ham (SubmoduleReduction.mem_optToSet_none _) with ha | hm
  · rw [hinf, IdealExpansion.radical_apply, ex2_13_colon_eq (by decide),
      show (30 : ℤ) / 3 = 10 by decide, OneMemClass.coe_one, one_mul,
      Ideal.mem_radical_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [Ideal.mem_span_singleton] at hn
    have h5 : 5 ∣ 6 ^ n := Int.natCast_dvd_natCast.mp (dvd_trans (by decide : (5 : ℤ) ∣ 10) hn)
    have h65 := (by decide : Nat.Prime 5).dvd_of_dvd_pow h5
    revert h65; decide
  · rw [hinf, OneMemClass.coe_one, one_smul, ex2_13_mem_sub] at hm
    revert hm; decide

end Example2_13

/-! ### Example 2.22 (`main.tex:325-326`): $(N :_{\mathbb{Z} \times \mathbb{Z}} M) = 0$ -/

section Example2_22

open scoped ProdModule

/-- The $(\mathbb{Z} \times \mathbb{Z})$-submodule $p\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
\mathbb{Q}$. -/
def ex2_22_N (p : ℕ) : Submodule (ℤ × ℤ) (ℚ × ℚ) :=
  prodSubmodule (Submodule.span ℤ {((p : ℚ))}) (⊥ : Submodule ℤ ℚ)

private lemma ex2_22_colon_eq {p : ℕ} (hp : p ≠ 0) :
    (ex2_22_N p).colon Set.univ = ⊥ := by
  rw [ex2_22_N, colon_univ_prodSubmodule]
  ext ⟨r₁, r₂⟩
  rw [Ideal.mem_prod, Ideal.mem_bot, Prod.ext_iff]
  simp only [mem_colon_univ_iff, Submodule.mem_bot, Submodule.mem_span_singleton,
    Prod.fst_zero, Prod.snd_zero]
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨?_, by simpa [zsmul_eq_mul] using h2 1⟩
    by_contra hr1
    obtain ⟨m, hm⟩ := h1 ((1 : ℚ) / ((p : ℚ) * (r₁.natAbs + 1)))
    have hpq : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp
    have hdq : (r₁.natAbs : ℚ) + 1 ≠ 0 := by positivity
    have hm' : (r₁ : ℚ) * (1 / ((p : ℚ) * ((r₁.natAbs : ℚ) + 1))) = (m : ℚ) * (p : ℚ) := by
      simpa [zsmul_eq_mul] using hm.symm
    have hq' : (r₁ : ℚ) = (m : ℚ) * ((p : ℚ) ^ 2 * ((r₁.natAbs : ℚ) + 1)) := by
      field_simp at hm'
      linarith
    have hi : r₁ = m * ((p ^ 2 * (r₁.natAbs + 1) : ℕ) : ℤ) := by
      apply Int.cast_injective (α := ℚ)
      rw [Int.cast_mul, Int.cast_natCast, Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_one]
      exact hq'
    have hm0 : m ≠ 0 := fun hm0 ↦ hr1 (by rw [hi, hm0, zero_mul])
    have hnat : r₁.natAbs = (m * ((p ^ 2 * (r₁.natAbs + 1) : ℕ) : ℤ)).natAbs :=
      congrArg Int.natAbs hi
    rw [Int.natAbs_mul, Int.natAbs_natCast] at hnat
    have hle : p ^ 2 * (r₁.natAbs + 1) ≤ r₁.natAbs := by
      calc p ^ 2 * (r₁.natAbs + 1) ≤ m.natAbs * (p ^ 2 * (r₁.natAbs + 1)) :=
            Nat.le_mul_of_pos_left _ (Int.natAbs_pos.mpr hm0)
        _ = r₁.natAbs := hnat.symm
    have hp2 : 1 ≤ p ^ 2 := Nat.one_le_pow 2 p (Nat.pos_of_ne_zero hp)
    have hle' : r₁.natAbs + 1 ≤ r₁.natAbs := le_trans (Nat.le_mul_of_pos_left _ hp2) hle
    omega
  · rintro ⟨rfl, rfl⟩
    exact ⟨fun _ ↦ ⟨0, by simp⟩, fun _ ↦ by simp⟩

/-- **Example 2.22 (`main.tex:325-326`)**: For $N = p\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
\mathbb{Q}$ over $\mathbb{Z} \times \mathbb{Z}$, $(N : M) = \{(0, 0)\}$ is a
$\phi_0$-$\delta_{\mathrm{rad}}$-$\{(1, 1)\}$-primary ideal. -/
theorem ex2_22_colon_univ_isPhiDeltaSPrimaryIdeal {p : ℕ} (hp : p.Prime) :
    IsPhiDeltaSPrimaryIdeal (SubmoduleReduction.zero (ℤ × ℤ) (ℤ × ℤ))
      (IdealExpansion.radical (ℤ × ℤ)) ⊥ ((ex2_22_N p).colon Set.univ) 1 := by
  rw [ex2_22_colon_eq hp.ne_zero]
  refine ⟨bot_ne_top, ?_, fun {a b} hab hnot ↦ ?_⟩
  · rw [Set.disjoint_left]
    intro r hr h1
    rw [Submonoid.coe_bot, Set.mem_singleton_iff] at h1
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    subst hr
    exact (by decide : (0 : ℤ × ℤ) ≠ 1) h1
  · rw [Ideal.mem_bot] at hab
    rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff] at hnot
    exact False.elim (hnot hab)

/-- **Example 2.22 (`main.tex:325-326`)**: $N = p\mathbb{Z} \times \{0\} \le \mathbb{Q} \times
\mathbb{Q}$ is not a $\phi_0$-$\delta_{\mathrm{rad}}$-$\{(1, 1)\}$-primary
$(\mathbb{Z} \times \mathbb{Z})$-submodule. -/
theorem ex2_22_not_isPhiDeltaSPrimary {p : ℕ} (hp : p.Prime) :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.zero (ℤ × ℤ) (ℚ × ℚ))
      (IdealExpansion.radical (ℤ × ℤ)) ⊥ (ex2_22_N p) 1 := by
  intro hN
  have ham : ((p : ℤ), (1 : ℤ)) • ((1 : ℚ), (0 : ℚ)) ∈ ex2_22_N p := by
    rw [ex2_22_N, mem_prodSubmodule, ProdModule.prod_smul_def, Submodule.mem_span_singleton]
    exact ⟨⟨1, by simp [zsmul_eq_mul]⟩, by simp⟩
  have hnotφ : ((p : ℤ), (1 : ℤ)) • ((1 : ℚ), (0 : ℚ)) ∉
      (SubmoduleReduction.zero (ℤ × ℤ) (ℚ × ℚ)).evalSet (ex2_22_N p) := by
    rw [SubmoduleReduction.evalSet_zero, Set.mem_singleton_iff]
    intro h0
    have h1 := congrArg Prod.fst h0
    simp only [ProdModule.prod_smul_def, zsmul_eq_mul, mul_one, Prod.fst_zero] at h1
    exact hp.ne_zero (by exact_mod_cast h1)
  rcases hN.2.2 ham hnotφ with ha | hm
  · rw [IdealExpansion.radical_apply, ex2_22_colon_eq hp.ne_zero, Ideal.mem_radical_iff] at ha
    obtain ⟨n, hn⟩ := ha
    rw [Ideal.mem_bot, OneMemClass.coe_one, one_mul, Prod.pow_def, Prod.ext_iff] at hn
    simp at hn
  · rw [OneMemClass.coe_one, one_smul, ex2_22_N, mem_prodSubmodule,
      Submodule.mem_span_singleton] at hm
    obtain ⟨k, hk⟩ := hm.1
    have hi : k * (p : ℤ) = 1 := by
      exact_mod_cast (by simpa [zsmul_eq_mul] using hk : (k : ℚ) * p = 1)
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp ⟨k, by rw [Nat.cast_one, ← hi, mul_comm]⟩)

end Example2_22

/-! ### Example 2.24 (, `main.tex:334-337`): $\langle 4 \rangle \le \mathbb{Z}_{12}$
-/

section Example2_24

/-- The submodule $\langle 4 \rangle \le \mathbb{Z}_{12}$. -/
def ex2_24_N : Submodule ℤ (ZMod 12) :=
  Submodule.span ℤ {(4 : ZMod 12)}

private lemma ex2_24_mem_iff (m : ZMod 12) : m ∈ ex2_24_N ↔ 4 ∣ m.val := by
  simpa [ex2_24_N] using mem_span_zmod_iff (n := 12) (d := 4) (by decide) m

private lemma ex2_24_colon : ex2_24_N.colon Set.univ = Ideal.span {(4 : ℤ)} := by
  simpa [ex2_24_N] using colon_span_zmod (n := 12) (d := 4) (by decide)

/-- **Example 2.24 (, `main.tex:334-337`)**: $N = \langle 4 \rangle \le
\mathbb{Z}_{12}$ is $\phi_{4\mathbb{Z}}$-$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem ex2_24_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (idealSmulReduction ℤ (ZMod 12) (ex2_24_N.colon Set.univ))
      (IdealExpansion.id ℤ) ⊥ ex2_24_N 1 := by
  have hcol : ex2_24_N.colon Set.univ = Ideal.span {(4 : ℤ)} := ex2_24_colon
  have hne : ex2_24_N ≠ ⊤ := fun htop ↦ by
    have h1 := (ex2_24_mem_iff 1).mp (htop ▸ mem_top)
    revert h1; decide
  refine ⟨hne, ?_, fun {a m} ham hnot ↦ ?_⟩
  · rw [IdealExpansion.id_apply, hcol]
    exact disjoint_span_bot_of_pos (by decide)
  · exfalso
    apply hnot
    rw [evalSet_idealSmulReduction, SetLike.mem_coe]
    have heq : (ex2_24_N.colon Set.univ) • ex2_24_N = ex2_24_N := by
      refine le_antisymm Submodule.smul_le_right (Submodule.span_le.mpr ?_)
      rintro _ rfl
      have h4 : (4 : ZMod 12) = (4 : ℤ) • (4 : ZMod 12) := by decide
      rw [h4]
      exact Submodule.smul_mem_smul (hcol ▸ Ideal.mem_span_singleton.mpr dvd_rfl)
        (Submodule.subset_span (Set.mem_singleton _))
    rwa [heq]

/-- **Example 2.24 (, `main.tex:334-337`)**: $N = \langle 4 \rangle \le
\mathbb{Z}_{12}$ is not $\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem ex2_24_not_isDeltaSPrimary :
    ¬ IsDeltaSPrimary (IdealExpansion.id ℤ) ⊥ ex2_24_N 1 := by
  intro hN
  have ham : (2 : ℤ) • (2 : ZMod 12) ∈ ex2_24_N := by
    rw [ex2_24_mem_iff]
    decide
  rcases hN.2.2 ham with ha | hm
  · rw [IdealExpansion.id_apply, ex2_24_colon, OneMemClass.coe_one, one_mul,
      Ideal.mem_span_singleton] at ha
    omega
  · rw [OneMemClass.coe_one, one_smul, ex2_24_mem_iff] at hm
    revert hm; decide

end Example2_24

/-! ### Example 2.30 (`main.tex:386-390`): $(4X)\mathbb{Z} \le \mathbb{Z}[X]$ -/

section Example2_30

/-- The $\mathbb{Z}$-submodule $(4 X)\mathbb{Z} \le \mathbb{Z}[X]$. -/
noncomputable def ex2_30_N : Submodule ℤ (Polynomial ℤ) :=
  Submodule.span ℤ {4 * Polynomial.X}

private lemma ex2_30_mem_N_iff (f : Polynomial ℤ) :
    f ∈ ex2_30_N ↔ (∀ i ≠ 1, f.coeff i = 0) ∧ 4 ∣ f.coeff 1 := by
  rw [ex2_30_N, Submodule.mem_span_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    refine ⟨fun i hi ↦ ?_, ⟨m, ?_⟩⟩
    · simp [zsmul_eq_mul, Polynomial.coeff_X, hi.symm]
    · simp [zsmul_eq_mul, mul_comm]
  · rintro ⟨hcoeff, ⟨m, hm⟩⟩
    refine ⟨m, ?_⟩
    ext i
    rcases eq_or_ne i 1 with rfl | hi
    · simp [zsmul_eq_mul, hm, mul_comm]
    · simp [zsmul_eq_mul, Polynomial.coeff_X, hi.symm, hcoeff i hi]

private lemma ex2_30_colon_eq : ex2_30_N.colon Set.univ = ⊥ := by
  ext a
  rw [mem_colon_univ_iff, Ideal.mem_bot]
  refine ⟨fun ha ↦ ?_, fun h f ↦ by simp [h]⟩
  have h0 := ((ex2_30_mem_N_iff (a • (1 : Polynomial ℤ))).mp (ha 1)).1 0 (by decide)
  simpa [zsmul_eq_mul] using h0

/-- **Example 2.30 (`main.tex:386-390`)**: $(4X)\mathbb{Z} \le \mathbb{Z}[X]$ is
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$S_2$-primary for $S_2 = \{2^n\}$ associated to $4$. -/
theorem ex2_30_isPhiDeltaSPrimary :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ (Polynomial ℤ)) (IdealExpansion.id ℤ)
      (Submonoid.powers (2 : ℤ)) ex2_30_N ⟨(4 : ℤ), 2, by norm_num⟩ := by
  have hne : ex2_30_N ≠ ⊤ := fun htop ↦ by
    have h0 := ((ex2_30_mem_N_iff 1).mp (htop ▸ mem_top)).1 0 (by decide)
    simp at h0
  have hdisj : Disjoint ((IdealExpansion.id ℤ) (ex2_30_N.colon Set.univ) : Set ℤ)
      ((Submonoid.powers (2 : ℤ) : Submonoid ℤ) : Set ℤ) := by
    rw [IdealExpansion.id_apply, ex2_30_colon_eq, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    rw [SetLike.mem_coe, Ideal.mem_bot] at hr
    subst hr
    exact pow_ne_zero n (by decide : (2 : ℤ) ≠ 0) hn
  refine ⟨hne, hdisj, fun {r f} hrf _ ↦ ?_⟩
  rw [ex2_30_mem_N_iff] at hrf
  rcases eq_or_ne r 0 with rfl | hr0
  · exact Or.inl (by simp [ex2_30_colon_eq])
  · refine Or.inr ?_
    rw [ex2_30_mem_N_iff]
    refine ⟨fun i hi ↦ ?_, ?_⟩
    · have hi' := hrf.1 i hi
      rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul] at hi' ⊢
      exact mul_eq_zero_of_right _ ((mul_eq_zero.mp hi').resolve_left hr0)
    · rw [AddMonoidAlgebra.coeff_smul_apply, zsmul_eq_mul]
      exact dvd_mul_right 4 (f.coeff 1)

/-- **Example 2.30 (`main.tex:386-390`)**: $(4X)\mathbb{Z} \le \mathbb{Z}[X]$ is not
$\phi_\emptyset$-$\delta_{\mathrm{id}}$-$\{1\}$-primary. -/
theorem ex2_30_not_isPhiDeltaSPrimary :
    ¬ IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ (Polynomial ℤ)) (IdealExpansion.id ℤ)
      ⊥ ex2_30_N 1 := by
  intro hN
  have ham : (2 : ℤ) • (2 • Polynomial.X) ∈ ex2_30_N := by
    rw [ex2_30_mem_N_iff]
    refine ⟨fun i hi ↦ ?_, ⟨1, ?_⟩⟩
    · simp [zsmul_eq_mul, Polynomial.coeff_X, hi.symm]
    · simp [zsmul_eq_mul]
  rcases hN.2.2 ham (SubmoduleReduction.mem_optToSet_none _) with ha | hm
  · rw [IdealExpansion.id_apply, ex2_30_colon_eq, Ideal.mem_bot] at ha
    norm_num at ha
  · rw [OneMemClass.coe_one, one_smul, ex2_30_mem_N_iff] at hm
    have hc := hm.2
    simp at hc

end Example2_30

/-! ### Example 4.5 (, `main.tex:565-567`): $p\mathbb{Z} \times q\mathbb{Z}$ -/

section Example4_5

open scoped ProdModule

private lemma isPhiDeltaSPrimary_prime_span_powers {p q : ℕ} (hp : p.Prime) (hq : q.Prime)
    (hpq : p ≠ q) :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.radical ℤ)
      (Submonoid.powers (q : ℤ)) (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ) 1 := by
  have hcol : ((Ideal.span {(p : ℤ)} : Submodule ℤ ℤ).colon Set.univ) = Ideal.span {(p : ℤ)} :=
    Submodule.colon_univ
  have hrad : (IdealExpansion.radical ℤ) ((Ideal.span {(p : ℤ)} : Submodule ℤ ℤ).colon Set.univ) =
      Ideal.span {(p : ℤ)} := by
    rw [IdealExpansion.radical_apply, hcol, ideal_span_int_radical hp]
  have hne : (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ) ≠ ⊤ := fun htop ↦ by
    have h1 : (1 : ℤ) ∈ Ideal.span {(p : ℤ)} := htop ▸ mem_top
    rw [Ideal.mem_span_singleton] at h1
    exact hp.not_dvd_one (Int.natCast_dvd_natCast.mp h1)
  have hdisj : Disjoint ((IdealExpansion.radical ℤ)
      ((Ideal.span {(p : ℤ)} : Submodule ℤ ℤ).colon Set.univ) : Set ℤ)
      ((Submonoid.powers (q : ℤ) : Submonoid ℤ) : Set ℤ) := by
    rw [hrad, Set.disjoint_left]
    rintro r hr ⟨n, hn⟩
    dsimp only at hn
    rw [SetLike.mem_coe, Ideal.mem_span_singleton, ← hn] at hr
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hr)))
  refine ⟨hne, hdisj, fun {a m} ham _ ↦ ?_⟩
  rw [Ideal.mem_span_singleton] at ham
  rcases (int_prime_of_nat hp).dvd_or_dvd ham with ha | hm
  · refine Or.inl ?_
    rw [hrad, OneMemClass.coe_one, one_mul, Ideal.mem_span_singleton]
    exact ha
  · exact Or.inr (by simpa [Ideal.mem_span_singleton] using hm)

/-- **Example  (`main.tex:565-567`)**: For distinct primes $p \ne q$, $p\mathbb{Z}$
is $\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$S_1$-primary over $\mathbb{Z}$ for
$S_1 = \{q^n\}$. -/
theorem ex4_5_left_isPhiDeltaSPrimary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.radical ℤ)
      (Submonoid.powers (q : ℤ)) (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ) 1 :=
  isPhiDeltaSPrimary_prime_span_powers hp hq hpq

/-- **Example  (`main.tex:565-567`)**: For distinct primes $p \ne q$, $q\mathbb{Z}$
is $\phi_\emptyset$-$\delta_{\mathrm{rad}}$-$S_2$-primary over $\mathbb{Z}$ for
$S_2 = \{p^n\}$. -/
theorem ex4_5_right_isPhiDeltaSPrimary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q) :
    IsPhiDeltaSPrimary (SubmoduleReduction.empty ℤ ℤ) (IdealExpansion.radical ℤ)
      (Submonoid.powers (p : ℤ)) (Ideal.span {(q : ℤ)} : Submodule ℤ ℤ) 1 :=
  isPhiDeltaSPrimary_prime_span_powers hq hp hpq.symm

/-- **Example  (`main.tex:565-567`)**: For distinct primes $p \ne q$,
$p\mathbb{Z} \times q\mathbb{Z}$ is not
$\phi_\times$-$\delta_\times$-$(S_1 \times S_2)$-primary for $S_1 = \{q^n\}$ and
$S_2 = \{p^n\}$. -/
theorem ex4_5_prod_not_isPhiDeltaSPrimary {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hpq : p ≠ q)
    (s : (Submonoid.powers (q : ℤ)).prod (Submonoid.powers (p : ℤ))) :
    ¬ IsPhiDeltaSPrimary
        (submoduleReductionProd (SubmoduleReduction.empty ℤ ℤ) (SubmoduleReduction.empty ℤ ℤ))
        (idealExpansionProd (IdealExpansion.radical ℤ) (IdealExpansion.radical ℤ))
        ((Submonoid.powers (q : ℤ)).prod (Submonoid.powers (p : ℤ)))
        (prodSubmodule (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ)
          (Ideal.span {(q : ℤ)} : Submodule ℤ ℤ)) s := by
  intro hN
  have ham : ((p : ℤ), (1 : ℤ)) • ((1 : ℤ), (q : ℤ)) ∈
      prodSubmodule (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ)
        (Ideal.span {(q : ℤ)} : Submodule ℤ ℤ) := by
    rw [mem_prodSubmodule, ProdModule.prod_smul_def]
    exact ⟨Ideal.mem_span_singleton.mpr (by simp), Ideal.mem_span_singleton.mpr (by simp)⟩
  have hnotφ : ((p : ℤ), (1 : ℤ)) • ((1 : ℤ), (q : ℤ)) ∉
      (submoduleReductionProd (SubmoduleReduction.empty ℤ ℤ)
        (SubmoduleReduction.empty ℤ ℤ)).evalSet
        (prodSubmodule (Ideal.span {(p : ℤ)} : Submodule ℤ ℤ)
          (Ideal.span {(q : ℤ)} : Submodule ℤ ℤ)) := by
    rw [evalSet_submoduleReductionProd, SubmoduleReduction.evalSet_empty, Set.empty_prod]
    exact Set.notMem_empty _
  obtain ⟨⟨n, hn⟩, ⟨k, hk⟩⟩ := s.2
  dsimp only at hn hk
  rcases hN.2.2 ham hnotφ with ha | hm
  · rw [colon_univ_prodSubmodule, Submodule.colon_univ, Submodule.colon_univ,
      idealExpansionProd_apply, IdealExpansion.radical_apply, IdealExpansion.radical_apply,
      ideal_span_int_radical hp, ideal_span_int_radical hq, Ideal.mem_prod,
      Prod.snd_mul, Ideal.mem_span_singleton] at ha
    have hq_dvd : (q : ℤ) ∣ (p : ℤ) ^ k := by
      have h2 : (q : ℤ) ∣ (s.1.2 : ℤ) := Ideal.mem_span_singleton.mp (by simpa using ha.2)
      rwa [← hk] at h2
    exact hpq.symm ((Nat.prime_dvd_prime_iff_eq hq hp).mp
      (hq.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp hq_dvd)))
  · rw [mem_prodSubmodule, ProdModule.prod_smul_def, Ideal.mem_span_singleton] at hm
    have hp_dvd : (p : ℤ) ∣ (q : ℤ) ^ n * 1 := by
      have h1 : (p : ℤ) ∣ (s.1.1 : ℤ) * 1 := by simpa [smul_eq_mul] using hm.1
      rwa [← hn] at h1
    exact hpq ((Nat.prime_dvd_prime_iff_eq hp hq).mp
      (hp.dvd_of_dvd_pow (Int.natCast_dvd_natCast.mp (by simpa using hp_dvd))))

end Example4_5

end Papers.arxiv_2307_16175
