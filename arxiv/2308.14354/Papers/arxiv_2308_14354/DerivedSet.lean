module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "Some remarks related to the
   density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$", arXiv:2308.14354,
   https://arxiv.org/abs/2308.14354v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_14354.Defs
public import Mathlib.Topology.DerivedSet
public import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Derived Set of $\mathcal{S}_{b,q}$ and Density of $\mathcal{S}_b$ (`arXiv:2308.14354`)

Formalizes Lemma 8, Theorem 1, and Corollary 2 from
Martin Lind, *Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$*
(`arXiv:2308.14354`), proving that for $b \ge 2$ and every prime $q > b^2$, the derived set
$\mathcal{S}_{b,q}'$ equals $\{k/q : 0 \le k < q\}$, and deducing that $\mathcal{S}_b$ is dense
in $[0, 1]$.

## Main declarations

- `Papers.arxiv_2308_14354.prime_pow_mod_eq_of_mem_solSet`: exact residue formula
  $b^{qp} \bmod qp = b^q + kp$ for large primes $p \equiv x \pmod{q(q-1)}$ with $x \in Z_k$.
- `Papers.arxiv_2308_14354.solSet_nonempty_of_gt_sq`: nonemptiness of every congruence fiber
  $Z_k$ for $q > b^2$ (Lemma 8(i), eq. (9)).
- `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_eq_of_forall_nonempty`: general bridge
  deducing $\mathcal{S}_{b,q}' = \{k/q : 0 \le k < q\}$ from nonemptiness of all fibers $Z_k$.
- `Papers.arxiv_2308_14354.derivedSet_primePairSeqSet_eq`: determination of the derived set
  $\mathcal{S}_{b,q}' = \{k/q : 0 \le k < q\}$ for prime $q > b^2$ (Theorem 1).
- `Papers.arxiv_2308_14354.dense_seqSet_Icc` /
  `Papers.arxiv_2308_14354.closure_seqSet_eq_Icc`: density of $\mathcal{S}_b$ in $[0, 1]$
  (Corollary 2).

## Source correspondence

-  /  (Section 2, Lemma 8(i), eq. (9)):
  `solSet_nonempty_of_gt_sq`.
-  /  /  /  (Section 1,
  Theorem 1, eq. (3); Section 2, eqs. (15)–(16)):
  `prime_pow_mod_eq_of_mem_solSet`, `derivedSet_primePairSeqSet_eq`.
- Corollary 2 (Section 1): `dense_seqSet_Icc`, `closure_seqSet_eq_Icc`.

## Formalization Notes

None in this module; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2308_14354

/-! ### Fermat Congruences and Remainder Formula for $b^{qp} \bmod qp$ -/

/-- If $a^d = 1$ in a monoid and $m \equiv n \pmod{d}$, then $a^m = a^n$. -/
lemma pow_eq_of_modEq_of_pow_eq_one {M : Type*} [Monoid M] {a : M} {d m n : ℕ}
    (hd : a ^ d = 1) (hmn : m ≡ n [MOD d]) : a ^ m = a ^ n := by
  have hreduce : ∀ r : ℕ, a ^ r = a ^ (r % d) := by
    intro r
    conv_lhs => rw [← Nat.div_add_mod r d]
    rw [pow_add, pow_mul, hd, one_pow, one_mul]
  rw [hreduce m, hreduce n, hmn]

/-- By Fermat's little theorem, $(b : \mathbb{Z}/q\mathbb{Z})^{q - 1} = 1$ when $q$ is prime and
$\gcd(b, q) = 1$. -/
lemma zmod_pow_sub_one_eq_one {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q) :
    (b : ZMod q) ^ (q - 1) = 1 := by
  have : Fact q.Prime := ⟨hq⟩
  have hb0 : (b : ZMod q) ≠ 0 := by
    intro h0
    rw [ZMod.natCast_eq_zero_iff] at h0
    have hdvd : q ∣ Nat.gcd b q := Nat.dvd_gcd h0 (dvd_refl q)
    rw [hbq.gcd_eq_one] at hdvd
    exact hq.not_dvd_one hdvd
  exact ZMod.pow_card_sub_one_eq_one hb0

/-- If $m \equiv n \pmod{q - 1}$ with $q$ prime and $\gcd(b, q) = 1$, then
$(b : \mathbb{Z}/q\mathbb{Z})^m = (b : \mathbb{Z}/q\mathbb{Z})^n$. -/
lemma zmod_pow_eq_of_modEq_sub_one {b q m n : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    (hmn : m ≡ n [MOD q - 1]) : (b : ZMod q) ^ m = (b : ZMod q) ^ n :=
  pow_eq_of_modEq_of_pow_eq_one (zmod_pow_sub_one_eq_one hq hbq) hmn

/-- If $x \in Z_k$ and $p > b^q$ is a prime with $p \equiv x \pmod{q(q-1)}$, then
$b^{qp} \bmod qp = b^q + kp$. -/
theorem prime_pow_mod_eq_of_mem_solSet {b q p : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hbq : b.Coprime q) (hp : p.Prime) (hpb : b ^ q < p) [NeZero q] [NeZero (q * (q - 1))]
    {k : ZMod q} {x : (ZMod (q * (q - 1)))ˣ} (hx : x ∈ solSet b q k)
    (hpx : (p : ZMod (q * (q - 1))) = x.val) :
    b ^ (q * p) % (q * p) = b ^ q + k.val * p := by
  have hlt_qp : b ^ q + k.val * p < q * p := by
    have hk_le : k.val ≤ q - 1 := Nat.le_sub_one_of_lt (ZMod.val_lt k)
    have h1 : k.val * p ≤ (q - 1) * p := Nat.mul_le_mul_right p hk_le
    have h2 : (q - 1) * p + p = q * p := by
      have hq1 : q - 1 + 1 = q := Nat.sub_add_cancel hq.pos
      calc
        (q - 1) * p + p = (q - 1 + 1) * p := by ring
        _ = q * p := by rw [hq1]
    omega
  have hle_pow : b ^ q + k.val * p ≤ b ^ (q * p) := by
    have hqp_lt_pow : q * p < b ^ (q * p) :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb (q * p))
    omega
  have hpq_cop : Nat.Coprime p q := by
    rw [hp.coprime_iff_not_dvd]
    intro hdvd
    have hp_le_q : p ≤ q := Nat.le_of_dvd hq.pos hdvd
    have hq_lt_bq : q < b ^ q :=
      lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb q)
    omega
  have hdvd_p : p ∣ b ^ (q * p) - (b ^ q + k.val * p) := by
    have : Fact p.Prime := ⟨hp⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_pow, sub_eq_zero]
    push_cast
    rw [mul_comm q p, pow_mul, ZMod.pow_card, ZMod.natCast_self, mul_zero, add_zero]
  have hdvd_q : q ∣ b ^ (q * p) - (b ^ q + k.val * p) := by
    have : Fact q.Prime := ⟨hq⟩
    rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub hle_pow, sub_eq_zero]
    have hmod_qp : p ≡ x.val.val [MOD q * (q - 1)] := by
      rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, hpx]
    have hmod_q : (p : ZMod q) = (x.val.val : ZMod q) := by
      rw [ZMod.natCast_eq_natCast_iff]
      exact hmod_qp.of_dvd (dvd_mul_right q (q - 1))
    have hmod_q1 : p ≡ x.val.val [MOD q - 1] := hmod_qp.of_dvd (dvd_mul_left (q - 1) q)
    push_cast
    rw [pow_mul, ZMod.pow_card, ZMod.natCast_zmod_val,
      zmod_pow_eq_of_modEq_sub_one hq hbq hmod_q1, mem_solSet_iff.mp hx, hmod_q]
    ring
  have hdvd_qp : q * p ∣ b ^ (q * p) - (b ^ q + k.val * p) := by
    have hmul_dvd : p * q ∣ b ^ (q * p) - (b ^ q + k.val * p) :=
      hpq_cop.mul_dvd_of_dvd_of_dvd hdvd_p hdvd_q
    rwa [mul_comm p q] at hmul_dvd
  obtain ⟨M, hM⟩ := hdvd_qp
  have heq : b ^ (q * p) = (b ^ q + k.val * p) + (q * p) * M := by omega
  rw [heq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hlt_qp]

/-- Real-valued normalized remainder identity for primes $p > b^q$ with
$p \equiv x \pmod{q(q-1)}$ and $x \in Z_k$. -/
theorem prime_pow_div_eq_of_mem_solSet {b q p : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hbq : b.Coprime q) (hp : p.Prime) (hpb : b ^ q < p) [NeZero q] [NeZero (q * (q - 1))]
    {k : ZMod q} {x : (ZMod (q * (q - 1)))ˣ} (hx : x ∈ solSet b q k)
    (hpx : (p : ZMod (q * (q - 1))) = x.val) :
    ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ) =
      (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) + (k.val : ℝ) / (q : ℝ) := by
  rw [prime_pow_mod_eq_of_mem_solSet hb hq hbq hp hpb hx hpx]
  have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hq.ne_zero
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  push_cast
  field_simp

/-! ### Multiplicative Order Lower Bound and Nonemptiness of $Z_k$ (Lemma 6) -/

/-- If $q$ is prime, $\gcd(b, q) = 1$, and $b^2 \not\equiv 1 \pmod{q}$, then the multiplicative
order $\delta = \mathrm{ord}_q(b)$ exceeds $2$. -/
theorem two_lt_baseOrder_of_sq_ne_one {b q : ℕ} (hq : q.Prime) (hbq : b.Coprime q)
    (hb2 : (b ^ 2 : ZMod q) ≠ 1) : 2 < baseOrder b q hbq := by
  have : NeZero q := ⟨hq.ne_zero⟩
  set u := baseUnit b q hbq
  have hpos : 0 < orderOf u := orderOf_pos u
  have hne1 : orderOf u ≠ 1 := by
    intro h1
    rw [orderOf_eq_one_iff] at h1
    have hval : (b : ZMod q) = 1 := by simpa [u] using congrArg Units.val h1
    apply hb2
    rw [hval, one_pow]
  have hne2 : orderOf u ≠ 2 := by
    intro h2
    have hpow : u ^ 2 = 1 := h2 ▸ pow_orderOf_eq_one u
    apply hb2
    simpa [u] using congrArg Units.val hpow
  rw [baseOrder_def]
  change 2 < orderOf u
  omega

/-- Coprimality of $b$ with any prime $q > b^2$ for $b \ge 2$. -/
lemma coprime_of_gt_sq {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime) (hqb : b ^ 2 < q) :
    b.Coprime q := by
  rw [Nat.coprime_comm, hq.coprime_iff_not_dvd]
  intro hdvd
  have hle : q ≤ b := Nat.le_of_dvd (by omega) hdvd
  nlinarith

/-- Nonemptiness of every congruence fiber $Z_k$ ($k \in \mathbb{Z}/q\mathbb{Z}$) when $b \ge 2$
and $q > b^2$ is prime. -/
theorem solSet_nonempty_of_gt_sq {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime) (hqb : b ^ 2 < q)
    [NeZero (q * (q - 1))] (k : ZMod q) : (solSet b q k).Nonempty := by
  have : Fact q.Prime := ⟨hq⟩
  have hb4 : 4 ≤ b ^ 2 := by nlinarith
  have hq5 : 5 ≤ q := by omega
  have : Fact (1 < q - 1) := ⟨by omega⟩
  have hbq : b.Coprime q := coprime_of_gt_sq hb hq hqb
  by_cases hk : k = 0
  · subst hk
    refine ⟨crtUnit q (by omega) 1 1, ?_⟩
    rw [mem_solSet_iff, zero_mul, zero_add]
    obtain ⟨hmod, _⟩ := crtUnit_val_modEq (by omega : 3 ≤ q) (1 : (ZMod (q - 1))ˣ) (1 : (ZMod q)ˣ)
    have h1 : (1 : (ZMod (q - 1))ˣ).val.val = 1 := ZMod.val_one (q - 1)
    rw [h1] at hmod
    rw [zmod_pow_eq_of_modEq_sub_one hq hbq hmod, pow_one]
  · have hb2 : (b ^ 2 : ZMod q) ≠ 1 := by
      intro h1
      have hsub_pos : 0 < b ^ 2 - 1 := by omega
      have hdvd : q ∣ b ^ 2 - 1 := by
        rw [← ZMod.natCast_eq_zero_iff, Nat.cast_sub (by omega)]
        push_cast
        rw [h1, sub_self]
      have hle : q ≤ b ^ 2 - 1 := Nat.le_of_dvd hsub_pos hdvd
      omega
    set u := baseUnit b q hbq
    set δ := baseOrder b q hbq
    have hδ_gt : 2 < δ := two_lt_baseOrder_of_sq_ne_one hq hbq hb2
    have hδ_pow : (b : ZMod q) ^ δ = 1 := by
      have hu_pow : u ^ δ = 1 := pow_orderOf_eq_one u
      simpa [u] using congrArg Units.val hu_pow
    have hδ_dvd : δ ∣ q - 1 := by
      have hdvd_card : orderOf u ∣ Fintype.card (ZMod q)ˣ := orderOf_dvd_card
      rwa [ZMod.card_units_eq_totient, Nat.totient_prime hq] at hdvd_card
    have hq2_mod : q - 2 ≡ δ - 1 [MOD δ] := by
      obtain ⟨N, hN⟩ := hδ_dvd
      have hN_pos : 1 ≤ N := by
        rcases Nat.eq_zero_or_pos N with rfl | hpos
        · omega
        · exact hpos
      have heq : (q - 2) + δ = (δ - 1) + δ * N := by omega
      have hmod_eq := congrArg (fun n ↦ n % δ) heq
      rwa [Nat.add_mod_right, Nat.add_mul_mod_self_left] at hmod_eq
    have hpow_ne : (b : ZMod q) ^ (δ - 1) ≠ (b : ZMod q) := by
      intro heq
      have hu_eq : u ^ (δ - 1) = u := by
        ext
        simpa [u] using heq
      have hu_sub : u ^ (δ - 2) = 1 := by
        have hmul : u ^ (δ - 2) * u = 1 * u := by
          rw [← pow_succ, show δ - 2 + 1 = δ - 1 by omega, hu_eq, one_mul]
        exact mul_right_cancel hmul
      have hle := orderOf_le_of_pow_eq_one (by omega : 0 < δ - 2) hu_sub
      change δ ≤ δ - 2 at hle
      omega
    have hβ_ne : ((b : ZMod q) - (b : ZMod q) ^ (δ - 1)) * k⁻¹ ≠ 0 :=
      mul_ne_zero (sub_ne_zero.mpr hpow_ne.symm) (inv_ne_zero hk)
    let β : (ZMod q)ˣ := (Ne.isUnit hβ_ne).unit
    have hq2_cop : Nat.Coprime (q - 2) (q - 1) := by
      have hsum : (q - 2) + 1 = q - 1 := by omega
      rw [← hsum]
      exact (Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (q - 2))).symm
    let α : (ZMod (q - 1))ˣ := ZMod.unitOfCoprime (q - 2) hq2_cop
    let x : (ZMod (q * (q - 1)))ˣ := crtUnit q (by omega) α β
    refine ⟨x, ?_⟩
    rw [mem_solSet_iff]
    obtain ⟨hx_mod1, hx_modq⟩ := crtUnit_val_modEq (by omega : 3 ≤ q) α β
    have hα_val : α.val.val = q - 2 := by
      change (ZMod.unitOfCoprime (q - 2) hq2_cop).val.val = q - 2
      rw [ZMod.coe_unitOfCoprime]
      exact ZMod.val_natCast_of_lt (by omega)
    rw [hα_val] at hx_mod1
    have hβ_eq : (b : ZMod q) - k * β.val = (b : ZMod q) ^ (δ - 1) := by
      have hval : β.val = ((b : ZMod q) - (b : ZMod q) ^ (δ - 1)) * k⁻¹ := rfl
      rw [hval]
      calc
        (b : ZMod q) - k * (((b : ZMod q) - (b : ZMod q) ^ (δ - 1)) * k⁻¹) =
            (b : ZMod q) - (k * k⁻¹) * ((b : ZMod q) - (b : ZMod q) ^ (δ - 1)) := by ring
        _ = (b : ZMod q) - 1 * ((b : ZMod q) - (b : ZMod q) ^ (δ - 1)) := by
            rw [mul_inv_cancel₀ hk]
        _ = (b : ZMod q) ^ (δ - 1) := by ring
    calc
      (b : ZMod q) ^ x.val.val = (b : ZMod q) ^ (q - 2) :=
        zmod_pow_eq_of_modEq_sub_one hq hbq hx_mod1
      _ = (b : ZMod q) ^ (δ - 1) :=
        pow_eq_of_modEq_of_pow_eq_one hδ_pow hq2_mod
      _ = (b : ZMod q) - k * β.val := hβ_eq.symm
      _ = k * (-β.val) + (b : ZMod q) := by ring
      _ = k * (x.val.val : ZMod q) + (b : ZMod q) := by rw [← hx_modq]

/-! ### Derived Set of $\mathcal{S}_{b,q}$ and Density of $\mathcal{S}_b$ -/

/-- Helper: if a sequence of primes $(p_n)$ has $p_n \le M$ infinitely often while
$((b^{q p_n} \bmod q p_n)/(q p_n)) \to l$, then $l$ equals one of those finitely many values. -/
lemma eq_of_frequently_prime_le {b q : ℕ} (p : ℕ → ℕ) {l : ℝ}
    (hlim : ∀ n, dist (((b ^ (q * p n) % (q * p n) : ℕ) : ℝ) / ((q * p n : ℕ) : ℝ)) l <
      1 / (n + 1 : ℝ))
    (M : ℕ) (hfreq : {n : ℕ | p n ≤ M}.Infinite) :
    ∃ n₀, p n₀ ≤ M ∧
      ((b ^ (q * p n₀) % (q * p n₀) : ℕ) : ℝ) / ((q * p n₀ : ℕ) : ℝ) = l := by
  let S : Set ℕ := {n : ℕ | p n ≤ M}
  have hinf_S : Infinite S := hfreq.to_subtype
  let f : S → Set.Iic M := fun n ↦ ⟨p n.1, n.2⟩
  obtain ⟨⟨m₀, hm₀⟩, hfib⟩ := Finite.exists_infinite_fiber f
  have hfib_set : (f ⁻¹' {⟨m₀, hm₀⟩}).Infinite := Set.infinite_coe_iff.mp hfib
  have hfib_inf : {n : S | p n.1 = m₀}.Infinite := by
    refine hfib_set.mono ?_
    intro n hn
    exact congrArg Subtype.val hn
  obtain ⟨n₀, hn₀⟩ := hfib_inf.nonempty
  have hpn₀ : p n₀.1 = m₀ := hn₀
  refine ⟨n₀.1, n₀.2, ?_⟩
  set c := ((b ^ (q * m₀) % (q * m₀) : ℕ) : ℝ) / ((q * m₀ : ℕ) : ℝ)
  have hc_eq : ((b ^ (q * p n₀.1) % (q * p n₀.1) : ℕ) : ℝ) / ((q * p n₀.1 : ℕ) : ℝ) = c := by
    simp [c, hpn₀]
  rw [hc_eq]
  by_contra hne
  have hpos : 0 < dist c l := dist_pos.mpr hne
  obtain ⟨K, hK⟩ := exists_nat_gt (1 / dist c l)
  have hK_pos : (0 : ℝ) < K := lt_trans (one_div_pos.mpr hpos) hK
  have hfin : {n : S | n.1 ≤ K}.Finite :=
    (Set.finite_le_nat K).preimage Subtype.val_injective.injOn
  obtain ⟨n₁, hn₁_mem, hn₁_not⟩ := (hfib_inf.sdiff hfin).nonempty
  simp only [Set.mem_ofPred_eq, not_le] at hn₁_mem hn₁_not
  have hdist1 : dist c l < 1 / (n₁.1 + 1 : ℝ) := by
    have h1 := hlim n₁.1
    have h2 : ((b ^ (q * p n₁.1) % (q * p n₁.1) : ℕ) : ℝ) / ((q * p n₁.1 : ℕ) : ℝ) = c := by
      simp [c, hn₁_mem]
    rwa [h2] at h1
  have hK_lt : (K : ℝ) < n₁.1 + 1 := by
    have : (K : ℝ) < n₁.1 := Nat.cast_lt.mpr hn₁_not
    linarith
  have h1_lt : 1 / (n₁.1 + 1 : ℝ) < 1 / (K : ℝ) := one_div_lt_one_div_of_lt hK_pos hK_lt
  have h2_lt : 1 / (K : ℝ) < dist c l := by
    have hmul : 1 < (K : ℝ) * dist c l := (div_lt_iff₀ hpos).mp hK
    rw [div_lt_iff₀ hK_pos]
    linarith
  linarith

/-- Whenever $b \ge 2$, $q$ is prime, $\gcd(b, q) = 1$, and every fiber $Z_k$
($k \in \mathbb{Z}/q\mathbb{Z}$) is nonempty, the derived set $\mathcal{S}_{b,q}'$ equals
$\{k/q : 0 \le k < q\}$. -/
theorem derivedSet_primePairSeqSet_eq_of_forall_nonempty {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime)
    (hbq : b.Coprime q) [NeZero (q * (q - 1))] (hne : ∀ k : ZMod q, (solSet b q k).Nonempty) :
    derivedSet (primePairSeqSet b q) = limitRationalSet q := by
  have : NeZero q := ⟨hq.ne_zero⟩
  ext l
  rw [mem_derivedSet, accPt_iff_nhds, mem_limitRationalSet_iff]
  constructor
  · intro hl
    have hseq : ∀ n : ℕ, ∃ p : ℕ, p.Prime ∧
        dist (((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)) l < 1 / (n + 1 : ℝ) ∧
        ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ) ≠ l := by
      intro n
      have hball : Metric.ball l (1 / (n + 1 : ℝ)) ∈ nhds l :=
        Metric.ball_mem_nhds l (by positivity)
      obtain ⟨s, ⟨hs_ball, hs_mem⟩, hs_ne⟩ := hl _ hball
      obtain ⟨p, hp, rfl⟩ := hs_mem
      exact ⟨p, hp, hs_ball, hs_ne⟩
    choose p hp_prime hp_dist hp_ne using hseq
    let M := max q (b ^ q)
    have hfin_M : {n : ℕ | p n ≤ M}.Finite := by
      by_contra hinf
      obtain ⟨n₀, _, hn₀_eq⟩ := eq_of_frequently_prime_le p hp_dist M hinf
      exact hp_ne n₀ hn₀_eq
    obtain ⟨N₀, hN₀⟩ := hfin_M.bddAbove
    have hp_gt : ∀ n ≥ N₀ + 1, M < p n := by
      intro n hn
      by_contra hle
      simp only [not_lt] at hle
      have : n ≤ N₀ := hN₀ hle
      omega
    have hcop_tail : ∀ n : ℕ, Nat.Coprime (p (n + (N₀ + 1))) (q * (q - 1)) := by
      intro n
      have hgt : max q (b ^ q) < p (n + (N₀ + 1)) := hp_gt _ (by omega)
      have hgt_q : q < p (n + (N₀ + 1)) := lt_of_le_of_lt (le_max_left _ _) hgt
      refine Nat.Coprime.mul_right ?_ ?_
      · rw [(hp_prime _).coprime_iff_not_dvd]
        intro hdvd
        have := Nat.le_of_dvd hq.pos hdvd
        omega
      · rw [(hp_prime _).coprime_iff_not_dvd]
        intro hdvd
        have := Nat.le_of_dvd (by have := hq.two_le; omega) hdvd
        omega
    let u : ℕ → (ZMod (q * (q - 1)))ˣ :=
      fun n ↦ ZMod.unitOfCoprime (p (n + (N₀ + 1))) (hcop_tail n)
    obtain ⟨x, hfib⟩ := Finite.exists_infinite_fiber u
    have hx_mem : x ∈ Finset.univ.biUnion (solSet b q) := by
      rw [biUnion_solSet hq]
      exact Finset.mem_univ x
    rw [Finset.mem_biUnion] at hx_mem
    obtain ⟨k, -, hxk⟩ := hx_mem
    refine ⟨k.val, ZMod.val_lt k, ?_⟩
    by_contra hne_lim
    set ε := dist l ((k.val : ℝ) / (q : ℝ)) / 2
    have hε : 0 < ε := half_pos (dist_pos.mpr hne_lim)
    obtain ⟨K, hK⟩ := exists_nat_gt ((b ^ q : ℝ) / ((q : ℝ) * ε))
    obtain ⟨K', hK'⟩ := exists_nat_gt (1 / ε)
    have hfin_K : {n : ℕ | p (n + (N₀ + 1)) ≤ K}.Finite := by
      have h1 : {m : ℕ | p m ≤ K}.Finite := by
        by_contra hinf
        obtain ⟨n₀, _, hn₀_eq⟩ := eq_of_frequently_prime_le p hp_dist K hinf
        exact hp_ne n₀ hn₀_eq
      exact h1.preimage (add_left_injective (N₀ + 1)).injOn
    have hfib_set : (u ⁻¹' {x}).Infinite := Set.infinite_coe_iff.mp hfib
    obtain ⟨n₁, hn₁_mem, hn₁_notK'⟩ :=
      ((hfib_set.sdiff hfin_K).sdiff (Set.finite_Iic K')).nonempty
    obtain ⟨hn₁_fib, hn₁_notK⟩ := hn₁_mem
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_ofPred_eq, Set.mem_Iic,
      not_le] at hn₁_fib hn₁_notK hn₁_notK'
    set m := n₁ + (N₀ + 1)
    have hpb : b ^ q < p m := lt_of_le_of_lt (le_max_right _ _) (hp_gt m (by omega))
    have hpmx : (p m : ZMod (q * (q - 1))) = x.val := by
      have := congrArg Units.val hn₁_fib
      simpa [u, m] using this
    have hdiv_eq := prime_pow_div_eq_of_mem_solSet hb hq hbq (hp_prime m) hpb hxk hpmx
    have hbq_pos : (0 : ℝ) < (b ^ q : ℝ) := pow_pos (by norm_cast; omega) q
    have hdist_r : dist (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ))
        ((k.val : ℝ) / (q : ℝ)) < ε := by
      have hqp_pos : (0 : ℝ) < ((q * p m : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hq.pos (hp_prime m).pos)
      rw [hdiv_eq, Real.dist_eq, add_sub_cancel_right, abs_of_pos (div_pos hbq_pos hqp_pos)]
      have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
      have hK_pos : (0 : ℝ) < K := lt_of_le_of_lt (by positivity) hK
      have hpm_gt : (K : ℝ) < p m := Nat.cast_lt.mpr hn₁_notK
      calc
        (b ^ q : ℝ) / ((q * p m : ℕ) : ℝ) =
            (b ^ q : ℝ) / ((q : ℝ) * (p m : ℝ)) := by push_cast; rfl
        _ < (b ^ q : ℝ) / ((q : ℝ) * (K : ℝ)) :=
          div_lt_div_of_pos_left hbq_pos (by positivity)
            (mul_lt_mul_of_pos_left hpm_gt hq_pos)
        _ < ε := by
          rw [div_lt_iff₀ (by positivity)] at hK
          rw [div_lt_iff₀ (by positivity)]
          linarith
    have hdist_l : dist (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ)) l < ε := by
      have hK'_pos : (0 : ℝ) < K' := lt_trans (one_div_pos.mpr hε) hK'
      have hm_gt : (K' : ℝ) < (m : ℝ) + 1 := by
        have : (K' : ℝ) < n₁ := Nat.cast_lt.mpr hn₁_notK'
        have : (n₁ : ℝ) ≤ m := Nat.cast_le.mpr (by omega)
        linarith
      have hinv_lt : 1 / ((m : ℝ) + 1) < ε := by
        have hmul' : 1 < (K' : ℝ) * ε := (div_lt_iff₀ hε).mp hK'
        calc
          1 / ((m : ℝ) + 1) < 1 / (K' : ℝ) := one_div_lt_one_div_of_lt hK'_pos hm_gt
          _ < ε := by rw [div_lt_iff₀ hK'_pos]; linarith
      exact lt_trans (hp_dist m) hinv_lt
    have htri := dist_triangle_left l ((k.val : ℝ) / (q : ℝ))
      (((b ^ (q * p m) % (q * p m) : ℕ) : ℝ) / ((q * p m : ℕ) : ℝ))
    have hε_def : ε = dist l ((k.val : ℝ) / (q : ℝ)) / 2 := rfl
    linarith
  · rintro ⟨k, hk, rfl⟩ U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hU
    let kZ : ZMod q := (k : ZMod q)
    obtain ⟨x, hxk⟩ := hne kZ
    obtain ⟨N, hN⟩ := exists_nat_gt (max (b ^ q : ℝ) ((b ^ q : ℝ) / ((q : ℝ) * ε)))
    obtain ⟨p, hp_gt, hp_prime, hpx⟩ := Nat.forall_exists_prime_gt_and_eq_mod x.isUnit N
    have hN_bq : (b ^ q : ℝ) < N := lt_of_le_of_lt (le_max_left _ _) hN
    have hpb : b ^ q < p := lt_trans (Nat.cast_lt.mp (by exact_mod_cast hN_bq)) hp_gt
    have hkZ_val : kZ.val = k := ZMod.val_natCast_of_lt hk
    let s : ℝ := ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)
    have hs_eq : s = (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) + (k : ℝ) / (q : ℝ) := by
      have h1 := prime_pow_div_eq_of_mem_solSet hb hq hbq hp_prime hpb hxk hpx
      rwa [hkZ_val] at h1
    have hbq_pos : (0 : ℝ) < (b ^ q : ℝ) := pow_pos (by norm_cast; omega) q
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
    have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr hp_prime.pos
    have hqp_pos : (0 : ℝ) < ((q * p : ℕ) : ℝ) :=
      Nat.cast_pos.mpr (Nat.mul_pos hq.pos hp_prime.pos)
    have hs_gt : (k : ℝ) / (q : ℝ) < s := by
      rw [hs_eq]
      have : (0 : ℝ) < (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) := div_pos hbq_pos hqp_pos
      linarith
    have hs_lt : s - (k : ℝ) / (q : ℝ) < ε := by
      rw [hs_eq, add_sub_cancel_right]
      have hN_eps : (b ^ q : ℝ) / ((q : ℝ) * ε) < N := lt_of_le_of_lt (le_max_right _ _) hN
      have hN_pos : (0 : ℝ) < N := lt_trans (by positivity) hN_eps
      have hp_gt_N : (N : ℝ) < p := Nat.cast_lt.mpr hp_gt
      calc
        (b ^ q : ℝ) / ((q * p : ℕ) : ℝ) =
            (b ^ q : ℝ) / ((q : ℝ) * (p : ℝ)) := by push_cast; rfl
        _ < (b ^ q : ℝ) / ((q : ℝ) * (N : ℝ)) :=
          div_lt_div_of_pos_left (by positivity) (by positivity)
            (mul_lt_mul_of_pos_left hp_gt_N hq_pos)
        _ < ε := by
          rw [div_lt_iff₀ (by positivity)] at hN_eps
          rw [div_lt_iff₀ (by positivity)]
          linarith
    refine ⟨s, ⟨hball ?_, ⟨p, hp_prime, rfl⟩⟩, ne_of_gt hs_gt⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hs_gt)]
    exact hs_lt

/-- For any integer $b \ge 2$ and any prime $q > b^2$, the derived set of
$\mathcal{S}_{b,q} = \{(b^{qp} \bmod qp)/(qp) : p \text{ prime}\}$ equals
$\{k/q : k = 0, 1, \dots, q - 1\}$. -/
theorem derivedSet_primePairSeqSet_eq {b q : ℕ} (hb : 2 ≤ b) (hq : q.Prime) (hqb : b ^ 2 < q) :
    derivedSet (primePairSeqSet b q) = limitRationalSet q := by
  have hq5 : 5 ≤ q := by nlinarith
  have : NeZero (q * (q - 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  exact derivedSet_primePairSeqSet_eq_of_forall_nonempty hb hq (coprime_of_gt_sq hb hq hqb)
    (solSet_nonempty_of_gt_sq hb hq hqb)

/-- For every integer $b \ge 2$, the unit interval $[0, 1]$ is contained in the closure of
$\mathcal{S}_b = \{(b^n \bmod n)/n : n \ge 1\}$. -/
theorem dense_seqSet_Icc {b : ℕ} (hb : 2 ≤ b) : Set.Icc (0 : ℝ) 1 ⊆ closure (seqSet b) := by
  intro y hy
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨q, hq_ge, hq⟩ := Nat.exists_infinite_primes (max (b ^ 2 + 1) (Nat.ceil (2 / ε) + 1))
  have hqb : b ^ 2 < q := by
    have := le_trans (le_max_left _ _) hq_ge
    omega
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq.pos
  have hq_inv : 1 / (q : ℝ) < ε / 2 := by
    have h1 : (Nat.ceil (2 / ε) + 1 : ℕ) ≤ q := le_trans (le_max_right _ _) hq_ge
    have h2 : 2 / ε < (q : ℝ) := by
      have hceil : 2 / ε ≤ Nat.ceil (2 / ε) := Nat.le_ceil (2 / ε)
      have hlt : (Nat.ceil (2 / ε) : ℝ) < q := by exact_mod_cast (by omega : Nat.ceil (2 / ε) < q)
      linarith
    rw [div_lt_iff₀ hε] at h2
    rw [div_lt_div_iff₀ hq_pos two_pos]
    linarith
  let k : ℕ := min (Nat.floor (y * (q : ℝ))) (q - 1)
  have hk_lt : k < q := Nat.lt_of_le_of_lt (Nat.min_le_right _ _) (Nat.sub_lt hq.pos zero_lt_one)
  have hdist_yk : dist y ((k : ℝ) / (q : ℝ)) ≤ 1 / (q : ℝ) := by
    rw [Real.dist_eq, abs_le]
    by_cases hfl : Nat.floor (y * (q : ℝ)) ≤ q - 1
    · have hk_eq : k = Nat.floor (y * (q : ℝ)) := Nat.min_eq_left hfl
      rw [hk_eq]
      have hle1 : (Nat.floor (y * (q : ℝ)) : ℝ) ≤ y * (q : ℝ) :=
        Nat.floor_le (mul_nonneg hy.1 hq_pos.le)
      have hlt2 : y * (q : ℝ) < (Nat.floor (y * (q : ℝ)) : ℝ) + 1 :=
        Nat.lt_floor_add_one (y * (q : ℝ))
      have hdiv1 : (Nat.floor (y * (q : ℝ)) : ℝ) / (q : ℝ) ≤ y := (div_le_iff₀ hq_pos).mpr hle1
      have hdiv2 : y < (Nat.floor (y * (q : ℝ)) : ℝ) / (q : ℝ) + 1 / (q : ℝ) := by
        rw [← add_div, lt_div_iff₀ hq_pos]
        exact hlt2
      constructor <;> linarith
    · have hk_eq : k = q - 1 := Nat.min_eq_right (by omega)
      rw [hk_eq]
      have hq_le_fl : q ≤ Nat.floor (y * (q : ℝ)) := by omega
      have hq_le_yq : (q : ℝ) ≤ y * (q : ℝ) :=
        le_trans (Nat.cast_le.mpr hq_le_fl) (Nat.floor_le (mul_nonneg hy.1 hq_pos.le))
      have hy_ge1 : 1 ≤ y := by nlinarith
      have hy_eq1 : y = 1 := le_antisymm hy.2 hy_ge1
      rw [hy_eq1, Nat.cast_sub hq.pos, Nat.cast_one]
      have hsub : 1 - ((q : ℝ) - 1) / (q : ℝ) = 1 / (q : ℝ) := by
        field_simp
        ring
      rw [hsub]
      have h1q_nonneg : 0 ≤ 1 / (q : ℝ) := div_nonneg zero_le_one hq_pos.le
      exact ⟨by linarith, le_rfl⟩
  have hrat_mem : (k : ℝ) / (q : ℝ) ∈ closure (primePairSeqSet b q) := by
    apply derivedSet_subset_closure
    rw [derivedSet_primePairSeqSet_eq hb hq hqb]
    exact ⟨k, hk_lt, rfl⟩
  rw [Metric.mem_closure_iff] at hrat_mem
  obtain ⟨s, hs_mem, hs_dist⟩ := hrat_mem (ε / 2) (half_pos hε)
  refine ⟨s, primePairSeqSet_subset_seqSet b hq.pos hs_mem, ?_⟩
  calc
    dist y s ≤ dist y ((k : ℝ) / (q : ℝ)) + dist ((k : ℝ) / (q : ℝ)) s := dist_triangle _ _ _
    _ ≤ 1 / (q : ℝ) + dist ((k : ℝ) / (q : ℝ)) s := by linarith
    _ < ε / 2 + ε / 2 := add_lt_add hq_inv hs_dist
    _ = ε := add_halves ε

/-- For every integer $b \ge 2$, the topological closure of $\mathcal{S}_b$ is $[0, 1]$. -/
theorem closure_seqSet_eq_Icc {b : ℕ} (hb : 2 ≤ b) : closure (seqSet b) = Set.Icc (0 : ℝ) 1 :=
  Set.Subset.antisymm (isClosed_Icc.closure_subset_iff.mpr (seqSet_subset_Icc b))
    (dense_seqSet_Icc hb)

end Papers.arxiv_2308_14354
