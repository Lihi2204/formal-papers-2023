module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fatemeh Zamiri, Ali Ghaffari, Marjan
   Sheibani, "New additive results on *-DMP elements in Banach algebras", arXiv:2307.09849 (v1),
   https://arxiv.org/abs/2307.09849. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.RingTheory.CoreInverse.StarDMP

/-!
# Djordjević–Stanimirović Upper-Triangular Peirce Drazin Theory

This module develops power expansions, off-diagonal Drazin formulas, and forward/backward Drazin
invertibility criteria for upper-triangular Peirce decompositions `(1 - p) x p = 0` relative to an
idempotent `p` in an associative ring, supporting Section 2 of Fatemeh Zamiri, Ali Ghaffari, and
Marjan Sheibani, *New additive results on \*-DMP elements in Banach algebras*
(`arXiv:2307.09849v1`).

## Main declarations

- `Papers.arxiv_2307_09849.peirce_upper_offDiag_sum_symm`,
  `Papers.arxiv_2307_09849.peirce_upper_pow`: off-diagonal index reversal and exact `m`-th power
  expansion for upper-triangular Peirce elements.
- `Papers.arxiv_2307_09849.peirceUpperDrazinOffDiag`,
  `Papers.arxiv_2307_09849.isDrazinInvertible_peirce_upper_of_diag`,
  `Papers.arxiv_2307_09849.drazinInverse_peirce_upper_of_diag`,
  `Papers.arxiv_2307_09849.peirce_upper_drazin_props_of_diag`,
  `Papers.arxiv_2307_09849.peirce_upper_diag_isDrazinInvertible_of_or`: Djordjević–Stanimirović
  backward and forward Drazin theorems and index bounds.
-/

@[expose] public section

namespace Papers.arxiv_2307_09849

section UpperTriangularPeirceRing

variable {A : Type*} [Ring A]

private lemma mem_corner_of_commute_of_mul_self {p : A} (he : IsIdempotentElem p)
    {x y : A} (hpx : p * x = x) (hxp : x * p = x) (hc : Commute x y) (hyxy : y * x * y = y) :
    y ∈ Subsemigroup.corner p := by
  have hy1 : y = x * (y * y) := by rw [← mul_assoc x y y, hc.eq, hyxy]
  have hy2 : y = (y * y) * x := by rw [mul_assoc y y x, ← hc.eq, ← mul_assoc, hyxy]
  exact (Subsemigroup.mem_corner_iff he).mpr
    ⟨by conv_lhs => rw [hy1]; rw [← mul_assoc, hpx, ← hy1],
     by conv_lhs => rw [hy2]; rw [mul_assoc, hxp, ← hy2]⟩

/-- Index-reversal identity for the off-diagonal sum in an upper-triangular Peirce power:
`∑ i ∈ Icc 1 m, a^(i - 1) * b * d^(m - i) = ∑ i ∈ Icc 1 m, a^(m - i) * b * d^(i - 1)`. -/
theorem peirce_upper_offDiag_sum_symm (a b d : A) (m : ℕ) :
    ∑ i ∈ Finset.Icc 1 m, a ^ (i - 1) * b * d ^ (m - i) =
      ∑ i ∈ Finset.Icc 1 m, a ^ (m - i) * b * d ^ (i - 1) := by
  refine Finset.sum_bij (fun i _ ↦ m + 1 - i) (fun i hi ↦ ?_) (fun i₁ hi₁ i₂ hi₂ _ ↦ ?_)
    (fun j hj ↦ ?_) (fun i hi ↦ ?_)
  · rw [Finset.mem_Icc] at hi ⊢; omega
  · rw [Finset.mem_Icc] at hi₁ hi₂; omega
  · rw [Finset.mem_Icc] at hj; exact ⟨m + 1 - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
  · rw [Finset.mem_Icc] at hi
    rw [show i - 1 = m - (m + 1 - i) by omega, show m - i = m + 1 - i - 1 by omega]

private lemma peirce_upper_decomp {p x : A} (hxp : (1 - p) * x * p = 0) :
    x = p * x * p + p * x * (1 - p) + (1 - p) * x * (1 - p) := by
  have h1 : x = (p + (1 - p)) * x * (p + (1 - p)) := by rw [add_sub_cancel, one_mul, mul_one]
  conv_lhs => rw [h1]; rw [add_mul, mul_add, add_mul, add_mul, hxp]
  abel

private lemma peirce_block_orth {p : A} (hp : IsIdempotentElem p) {u v : A}
    (hup : u * p = u) (hqv : (1 - p) * v = v) : u * v = 0 := by
  rw [← hup, ← hqv, mul_assoc u p, ← mul_assoc p (1 - p) v, hp.mul_one_sub_self, zero_mul, mul_zero]

private lemma peirce_block_orth_swap {p : A} (hp : IsIdempotentElem p) {u v : A}
    (huq : u * (1 - p) = u) (hpv : p * v = v) : u * v = 0 := by
  rw [← huq, ← hpv, mul_assoc u (1 - p), ← mul_assoc (1 - p) p v, hp.one_sub_mul_self, zero_mul,
    mul_zero]

private lemma peirce_mul_block {p : A} (hp : IsIdempotentElem p) (e₁ u v e₂ : A) :
    e₁ * (u * v) * e₂ = (e₁ * u * p) * (p * v * e₂) + (e₁ * u * (1 - p)) * ((1 - p) * v * e₂) := by
  have h : u * v = u * p * (p * v) + u * (1 - p) * ((1 - p) * v) := by
    conv_lhs => rw [show u * v = u * (p + (1 - p)) * v by rw [add_sub_cancel, mul_one]]
    rw [mul_add u, add_mul, ← mul_assoc (u * p) p v, mul_assoc u p p, hp.eq,
      ← mul_assoc (u * (1 - p)) (1 - p) v, mul_assoc u (1 - p) (1 - p), hp.one_sub.eq]
  rw [h, mul_add e₁, add_mul]; simp only [mul_assoc]

/-- Exact `m`-th power expansion (`1 ≤ m`) of an element `x` with upper-triangular Peirce
decomposition `(1 - p) * x * p = 0` relative to an idempotent `p`. -/
theorem peirce_upper_pow {p x : A} (hp : IsIdempotentElem p) (hxp : (1 - p) * x * p = 0)
    {m : ℕ} (hm : 1 ≤ m) :
    x ^ m = (p * x * p) ^ m +
      (∑ i ∈ Finset.Icc 1 m,
        (p * x * p) ^ (i - 1) * (p * x * (1 - p)) * ((1 - p) * x * (1 - p)) ^ (m - i)) +
      ((1 - p) * x * (1 - p)) ^ m := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  have hx : x = a + b + d := peirce_upper_decomp hxp
  have hq : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hap : a * p = a := by rw [mul_assoc, hp.eq]
  have hpb : p * b = b := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hbq : b * (1 - p) = b := by rw [mul_assoc, hq.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  have hba : b * a = 0 := peirce_block_orth_swap hp hbq hpa
  have hbb : b * b = 0 := peirce_block_orth_swap hp hbq hpb
  have hda : d * a = 0 := peirce_block_orth_swap hp hdq hpa
  have hdb : d * b = 0 := peirce_block_orth_swap hp hdq hpb
  have had : a * d = 0 := peirce_block_orth hp hap hqd
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hm)
  induction k with
  | zero =>
    rw [show Finset.Icc 1 1 = {1} from rfl, Finset.sum_singleton]
    simpa only [Nat.sub_self, pow_zero, one_mul, mul_one, pow_one] using hx
  | succ n ih =>
    set S := ∑ i ∈ Finset.Icc 1 (n + 1), a ^ (i - 1) * b * d ^ (n + 1 - i)
    have hSu : ∀ u : A, b * u = 0 → d * u = 0 → S * u = 0 := fun u hbu hdu ↦ by
      rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i hi ↦ ?_
      rcases Nat.eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hlt
      · rw [Nat.sub_self, pow_zero, mul_one, mul_assoc, hbu, mul_zero]
      · obtain ⟨t, ht⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n + 1 - i ≠ 0)
        rw [ht, pow_succ, mul_assoc (a ^ (i - 1) * b), mul_assoc (d ^ t) d u, hdu,
          mul_zero, mul_zero]
    have hSd : a ^ (n + 1) * b + S * d =
        ∑ i ∈ Finset.Icc 1 (n + 2), a ^ (i - 1) * b * d ^ (n + 2 - i) := by
      have hsplit : Finset.Icc 1 (n + 2) = insert (n + 2) (Finset.Icc 1 (n + 1)) := by
        ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega),
        show n + 2 - 1 = n + 1 by omega, Nat.sub_self, pow_zero, mul_one]
      congr 1; rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have := (Finset.mem_Icc.mp hi).2
      rw [mul_assoc (a ^ (i - 1) * b), ← pow_succ, show n + 1 - i + 1 = n + 2 - i by omega]
    rw [pow_succ x (n + 1), ih (Nat.succ_pos n)]; conv_lhs => rw [hx]
    simp only [add_mul, mul_add]
    rw [← pow_succ a (n + 1), ← pow_succ d (n + 1),
      show a ^ (n + 1) * d = 0 by rw [pow_succ, mul_assoc, had, mul_zero],
      show d ^ (n + 1) * a = 0 by rw [pow_succ, mul_assoc, hda, mul_zero],
      show d ^ (n + 1) * b = 0 by rw [pow_succ, mul_assoc, hdb, mul_zero],
      hSu a hba hda, hSu b hbb hdb, ← hSd]
    abel

private lemma drazinInverse_peirce_mem {p a : A} (hp : IsIdempotentElem p)
    (hpa : p * a = a) (hap : a * p = a) :
    p * drazinInverse a = drazinInverse a ∧ drazinInverse a * p = drazinInverse a :=
  (Subsemigroup.mem_corner_iff hp).mp (mem_corner_of_commute_of_mul_self hp hpa hap
    (commute_drazinInverse a) (drazinInverse_mul_self a))

private lemma peirce_drazin_telescoping_left (a b d : A) (s : ℕ) :
    let z₁ := ∑ n ∈ Finset.range s, drazinInverse a ^ (n + 2) * b * d ^ n *
      drazinSpectralIdempotent d
    a * z₁ - z₁ * d = a * drazinInverse a * (drazinInverse a * b * drazinSpectralIdempotent d) -
      drazinInverse a ^ (s + 1) * b * d ^ s * drazinSpectralIdempotent d := by
  intro z₁; induction s with
  | zero =>
    simp only [z₁, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, sub_zero, pow_zero,
      zero_add, pow_one, mul_one]
    rw [← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a) (drazinInverse a),
      (commute_drazinInverse a).eq, drazinInverse_mul_self, sub_self]
  | succ s ih =>
    set f := fun n : ℕ ↦ drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d
    have haf : a * f s = drazinInverse a ^ (s + 1) * b * d ^ s * drazinSpectralIdempotent d := by
      simp only [f]; rw [← mul_assoc a, ← mul_assoc a, ← mul_assoc a (drazinInverse a ^ (s + 2)),
        show s + 2 = 2 + s by omega, pow_add, ← mul_assoc a, sq (drazinInverse a), ← mul_assoc a,
        (commute_drazinInverse a).eq, drazinInverse_mul_self, ← pow_succ']
    have hfd : f s * d =
        drazinInverse a ^ (s + 2) * b * d ^ (s + 1) * drazinSpectralIdempotent d := by
      simp only [f]
      rw [mul_assoc (drazinInverse a ^ (s + 2) * b) (d ^ s),
        mul_assoc (drazinInverse a ^ (s + 2) * b), mul_assoc (d ^ s),
        (commute_drazinSpectralIdempotent d).symm.eq, ← mul_assoc (d ^ s) d, ← pow_succ,
        ← mul_assoc]
    change a * (∑ n ∈ Finset.range (s + 1), f n) - (∑ n ∈ Finset.range (s + 1), f n) * d = _
    rw [Finset.sum_range_succ, mul_add, add_mul,
      show a * (∑ n ∈ Finset.range s, f n) + a * f s - ((∑ n ∈ Finset.range s, f n) * d + f s * d) =
        (a * ∑ n ∈ Finset.range s, f n - (∑ n ∈ Finset.range s, f n) * d) + (a * f s - f s * d) by
        abel, ih, haf, hfd]; abel

private lemma peirce_drazin_telescoping_right (a b d : A) (r : ℕ) :
    let z₂ := ∑ n ∈ Finset.range r, a ^ n * drazinSpectralIdempotent a * b *
      drazinInverse d ^ (n + 2)
    a * z₂ - z₂ * d = a ^ r * drazinSpectralIdempotent a * b * drazinInverse d ^ (r + 1) -
      (drazinSpectralIdempotent a * b * drazinInverse d) * (d * drazinInverse d) := by
  intro z₂; induction r with
  | zero =>
    simp only [z₂, Finset.range_zero, Finset.sum_empty, mul_zero, zero_mul, sub_zero, pow_zero,
      one_mul, zero_add, pow_one]
    rw [mul_assoc (drazinSpectralIdempotent a * b), ← mul_assoc (drazinInverse d) d,
      drazinInverse_mul_self, sub_self]
  | succ r ih =>
    set g := fun n : ℕ ↦ a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2)
    have hag : a * g r =
        a ^ (r + 1) * drazinSpectralIdempotent a * b * drazinInverse d ^ (r + 2) := by
      simp only [g]; rw [← mul_assoc a, ← mul_assoc a, ← mul_assoc a (a ^ r), ← pow_succ' a r]
    have hgd : g r * d = a ^ r * drazinSpectralIdempotent a * b * drazinInverse d ^ (r + 1) := by
      simp only [g]; rw [mul_assoc _ (drazinInverse d ^ (r + 2)) d,
        pow_succ (drazinInverse d) (r + 1), pow_succ (drazinInverse d) r,
        mul_assoc (drazinInverse d ^ r * drazinInverse d), (commute_drazinInverse d).symm.eq,
        mul_assoc (drazinInverse d ^ r) (drazinInverse d), ← mul_assoc (drazinInverse d) d,
        drazinInverse_mul_self, ← pow_succ]
    change a * (∑ n ∈ Finset.range (r + 1), g n) - (∑ n ∈ Finset.range (r + 1), g n) * d = _
    rw [Finset.sum_range_succ, mul_add, add_mul,
      show a * (∑ n ∈ Finset.range r, g n) + a * g r - ((∑ n ∈ Finset.range r, g n) * d + g r * d) =
        (a * ∑ n ∈ Finset.range r, g n - (∑ n ∈ Finset.range r, g n) * d) + (a * g r - g r * d) by
        abel, ih, hag, hgd]; abel

/-- Explicit off-diagonal block `p * drazinInverse x * (1 - p)` in the Djordjević–Stanimirović
formula for an upper-triangular Peirce decomposition `(1 - p) * x * p = 0`. -/
noncomputable def peirceUpperDrazinOffDiag (p x : A) : A :=
  let a := p * x * p; let b := p * x * (1 - p); let d := (1 - p) * x * (1 - p)
  (∑ n ∈ Finset.range (posDrazinIndex d),
      drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d) +
    (∑ n ∈ Finset.range (posDrazinIndex a),
      a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2)) -
    drazinInverse a * b * drazinInverse d

/-- Definitional unfolding of `peirceUpperDrazinOffDiag`. -/
theorem peirceUpperDrazinOffDiag_def (p x : A) :
    peirceUpperDrazinOffDiag p x =
      (∑ n ∈ Finset.range (posDrazinIndex ((1 - p) * x * (1 - p))),
          drazinInverse (p * x * p) ^ (n + 2) * (p * x * (1 - p)) *
            ((1 - p) * x * (1 - p)) ^ n * drazinSpectralIdempotent ((1 - p) * x * (1 - p))) +
        (∑ n ∈ Finset.range (posDrazinIndex (p * x * p)),
          (p * x * p) ^ n * drazinSpectralIdempotent (p * x * p) * (p * x * (1 - p)) *
            drazinInverse ((1 - p) * x * (1 - p)) ^ (n + 2)) -
        drazinInverse (p * x * p) * (p * x * (1 - p)) *
          drazinInverse ((1 - p) * x * (1 - p)) := rfl

/-- Peirce corner containment and explicit index-`(i(a) + i(d))` Drazin inverse witness
`drazinInverse a + z + drazinInverse d` for an upper-triangular Peirce element `(1 - p) * x * p = 0`
when both diagonal Peirce blocks are Drazin invertible. -/
theorem isDrazinInverseOf_peirce_upper_of_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (ha : IsDrazinInvertible (p * x * p))
    (hd : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    let a := p * x * p; let d := (1 - p) * x * (1 - p); let z := peirceUpperDrazinOffDiag p x
    (p * z = z ∧ z * (1 - p) = z) ∧
      IsDrazinInverseOf x (drazinInverse a + z + drazinInverse d)
        (posDrazinIndex a + posDrazinIndex d) := by
  set a := p * x * p; set b := p * x * (1 - p); set d := (1 - p) * x * (1 - p)
  set r := posDrazinIndex a; set s := posDrazinIndex d; set z := peirceUpperDrazinOffDiag p x
  have hq : IsIdempotentElem (1 - p) := hp.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hap : a * p = a := by rw [mul_assoc, hp.eq]
  have hpb : p * b = b := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hbq : b * (1 - p) = b := by rw [mul_assoc, hq.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  obtain ⟨hp_da, hda_p⟩ := drazinInverse_peirce_mem hp hpa hap
  obtain ⟨hq_dd, hdd_q⟩ := drazinInverse_peirce_mem hq hqd hdq
  have hpz : p * z = z := by
    change p * peirceUpperDrazinOffDiag p x = peirceUpperDrazinOffDiag p x
    rw [peirceUpperDrazinOffDiag_def, mul_sub, mul_add, Finset.mul_sum, Finset.mul_sum]
    have h1 : ∀ n ∈ Finset.range s,
        p * (drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d) =
          drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d := fun n _ ↦ by
      rw [← mul_assoc, ← mul_assoc, ← mul_assoc, pow_succ' (drazinInverse a) (n + 1),
        ← mul_assoc p (drazinInverse a), hp_da]
    have h2 : ∀ n ∈ Finset.range r,
        p * (a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2)) =
          a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2) := fun n _ ↦ by
      rcases n with _ | m
      · simp only [pow_zero, one_mul, drazinSpectralIdempotent_def]
        rw [← mul_assoc p, ← mul_assoc p, mul_sub, mul_one, ← mul_assoc p a, hpa,
          sub_mul, hpb, sub_mul (1 : A) (a * drazinInverse a) b, one_mul, sub_mul]
      · rw [← mul_assoc p, ← mul_assoc p, ← mul_assoc p, pow_succ' a m, ← mul_assoc p a, hpa]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, ← mul_assoc, ← mul_assoc, hp_da]
  have hzq : z * (1 - p) = z := by
    change peirceUpperDrazinOffDiag p x * (1 - p) = peirceUpperDrazinOffDiag p x
    rw [peirceUpperDrazinOffDiag_def, sub_mul, add_mul, Finset.sum_mul, Finset.sum_mul]
    have h1 : ∀ n ∈ Finset.range s,
        drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d * (1 - p) =
          drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d := fun n _ ↦ by
      rcases n with _ | m
      · simp only [pow_zero, mul_one, drazinSpectralIdempotent_def]
        rw [mul_assoc (drazinInverse a ^ (0 + 2) * b), sub_mul, one_mul, mul_assoc d,
          hdd_q, mul_sub (drazinInverse a ^ (0 + 2) * b), mul_assoc (drazinInverse a ^ (0 + 2)) b,
          hbq, mul_sub (drazinInverse a ^ (0 + 2) * b), mul_one]
      · have hcomm_m := (commute_drazinSpectralIdempotent d).pow_left (m + 1)
        rw [mul_assoc (drazinInverse a ^ (m + 1 + 2) * b) (d ^ (m + 1)), hcomm_m.eq,
          mul_assoc (drazinInverse a ^ (m + 1 + 2) * b), mul_assoc (drazinSpectralIdempotent d),
          pow_succ d m, mul_assoc (d ^ m) d (1 - p), hdq, ← pow_succ d m, ← hcomm_m.eq, ← mul_assoc]
    have h2 : ∀ n ∈ Finset.range r,
        a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2) * (1 - p) =
          a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2) := fun n _ ↦ by
      rw [mul_assoc _ (drazinInverse d ^ (n + 2)) (1 - p), pow_succ (drazinInverse d) (n + 1),
        mul_assoc _ (drazinInverse d) (1 - p), hdd_q, ← pow_succ]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, mul_assoc _ (drazinInverse d), hdd_q]
  refine ⟨⟨hpz, hzq⟩, ?_⟩
  have hx_eq : x = a + b + d := peirce_upper_decomp hxp
  set y := drazinInverse a + z + drazinInverse d
  have ha_nil : a ^ r * drazinSpectralIdempotent a = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse a).eq,
      ← mul_assoc (a ^ r), ha.isDrazinInverseOf_posDrazinIndex.pow_mul_self, sub_self]
  have hd_nil : d ^ s * drazinSpectralIdempotent d = 0 := by
    rw [drazinSpectralIdempotent_def, mul_sub, mul_one, (commute_drazinInverse d).eq,
      ← mul_assoc (d ^ s), hd.isDrazinInverseOf_posDrazinIndex.pow_mul_self, sub_self]
  set z₁ := ∑ n ∈ Finset.range s, drazinInverse a ^ (n + 2) * b * d ^ n * drazinSpectralIdempotent d
  set z₂ := ∑ n ∈ Finset.range r, a ^ n * drazinSpectralIdempotent a * b * drazinInverse d ^ (n + 2)
  have hz_def : z = z₁ + z₂ - drazinInverse a * b * drazinInverse d := rfl
  have hmid_eq : a * z + b * drazinInverse d = drazinInverse a * b + z * d := by
    have ht1 : a * z₁ - z₁ * d = drazinInverse a * b * (1 - d * drazinInverse d) := by
      have h := peirce_drazin_telescoping_left a b d s; dsimp only at h
      rw [h, mul_assoc (drazinInverse a ^ (s + 1) * b) (d ^ s), hd_nil, mul_zero, sub_zero,
        ← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a),
        (commute_drazinInverse a).eq, drazinInverse_mul_self, drazinSpectralIdempotent_def]
    have ht2 : a * z₂ - z₂ * d = -((1 - a * drazinInverse a) * b * drazinInverse d) := by
      have h := peirce_drazin_telescoping_right a b d r; dsimp only at h
      rw [h, ha_nil, zero_mul, zero_mul, zero_sub, mul_assoc (drazinSpectralIdempotent a * b),
        ← mul_assoc (drazinInverse d) d, drazinInverse_mul_self, drazinSpectralIdempotent_def]
    have h3 : a * (drazinInverse a * b * drazinInverse d) -
        (drazinInverse a * b * drazinInverse d) * d =
        (a * drazinInverse a) * b * drazinInverse d -
          drazinInverse a * b * (d * drazinInverse d) := by
      rw [← mul_assoc a (drazinInverse a * b), ← mul_assoc a (drazinInverse a) b,
        mul_assoc (drazinInverse a * b) (drazinInverse d) d, (commute_drazinInverse d).symm.eq]
    have hz_comm : a * z - z * d = drazinInverse a * b - b * drazinInverse d := by
      rw [show a * z - z * d = (a * z₁ - z₁ * d) + (a * z₂ - z₂ * d) -
          (a * (drazinInverse a * b * drazinInverse d) -
            (drazinInverse a * b * drazinInverse d) * d) by
          rw [hz_def, mul_sub, mul_add, sub_mul, add_mul]; abel, ht1, ht2, h3]
      simp only [mul_sub, sub_mul, mul_one, one_mul]; abel
    calc a * z + b * drazinInverse d = (a * z - z * d) + (z * d + b * drazinInverse d) := by abel
      _ = drazinInverse a * b + z * d := by rw [hz_comm]; abel
  have hxy_eq : x * y = a * drazinInverse a + (a * z + b * drazinInverse d) +
      d * drazinInverse d := by
    rw [hx_eq]; change (a + b + d) * (drazinInverse a + z + drazinInverse d) = _
    simp only [add_mul, mul_add]
    rw [peirce_block_orth hp hap hq_dd, peirce_block_orth_swap hp hbq hp_da,
      peirce_block_orth_swap hp hbq hpz, peirce_block_orth_swap hp hdq hp_da,
      peirce_block_orth_swap hp hdq hpz]; abel
  have hyx_eq : y * x = a * drazinInverse a + (drazinInverse a * b + z * d) +
      d * drazinInverse d := by
    rw [hx_eq]; change (drazinInverse a + z + drazinInverse d) * (a + b + d) = _
    simp only [add_mul, mul_add]
    rw [peirce_block_orth hp hda_p hqd, peirce_block_orth_swap hp hzq hpa,
      peirce_block_orth_swap hp hzq hpb, peirce_block_orth_swap hp hdd_q hpa,
      peirce_block_orth_swap hp hdd_q hpb, (commute_drazinInverse a).symm.eq,
      (commute_drazinInverse d).symm.eq]; abel
  have hcomm_xy : Commute x y := by change x * y = y * x; rw [hxy_eq, hyx_eq, hmid_eq]
  have hyxy : y * x * y = y := by
    rw [hcomm_xy.symm.eq, hxy_eq]
    change (a * drazinInverse a + (a * z + b * drazinInverse d) + d * drazinInverse d) *
      (drazinInverse a + z + drazinInverse d) = drazinInverse a + z + drazinInverse d
    have hada_z₁ : a * drazinInverse a * z₁ = z₁ := by
      simp only [z₁, Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a),
        ← mul_assoc (a * drazinInverse a) (drazinInverse a ^ (n + 2)),
        pow_succ' (drazinInverse a) (n + 1), ← mul_assoc (a * drazinInverse a),
        (commute_drazinInverse a).eq, drazinInverse_mul_self]
    have hada_z₂ : a * drazinInverse a * z₂ = 0 := by
      simp only [z₂, Finset.mul_sum]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [← mul_assoc (a * drazinInverse a), ← mul_assoc (a * drazinInverse a),
        (commute_drazinSpectralIdempotent a).pow_left n,
        ← mul_assoc (a * drazinInverse a) (drazinSpectralIdempotent a),
        mul_assoc a (drazinInverse a) (drazinSpectralIdempotent a),
        drazinInverse_mul_drazinSpectralIdempotent, mul_zero, zero_mul, zero_mul, zero_mul]
    have hz₁_ddd : z₁ * (d * drazinInverse d) = 0 := by
      simp only [z₁, Finset.sum_mul]; refine Finset.sum_eq_zero fun n _ ↦ ?_
      rw [mul_assoc _ (drazinSpectralIdempotent d), ← mul_assoc (drazinSpectralIdempotent d) d,
        (commute_drazinSpectralIdempotent d).symm.eq, mul_assoc d,
        drazinSpectralIdempotent_mul_drazinInverse, mul_zero, mul_zero]
    have hz₂_ddd : z₂ * (d * drazinInverse d) = z₂ := by
      simp only [z₂, Finset.sum_mul]; refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_assoc _ (drazinInverse d ^ (n + 2)), pow_succ (drazinInverse d) (n + 1),
        mul_assoc (drazinInverse d ^ (n + 1)), ← mul_assoc (drazinInverse d) d,
        drazinInverse_mul_self]
    have hz_sum :
        a * drazinInverse a * z + (drazinInverse a * b + z * d) * drazinInverse d = z := by
      rw [add_mul (drazinInverse a * b), mul_assoc z d, hz_def, mul_sub, mul_add, hada_z₁, hada_z₂,
        sub_mul, add_mul, hz₁_ddd, hz₂_ddd,
        show a * drazinInverse a * (drazinInverse a * b * drazinInverse d) =
          drazinInverse a * b * drazinInverse d by
          rw [← mul_assoc, ← mul_assoc, (commute_drazinInverse a).eq, drazinInverse_mul_self],
        show (drazinInverse a * b * drazinInverse d) * (d * drazinInverse d) =
          drazinInverse a * b * drazinInverse d by
          rw [mul_assoc (drazinInverse a * b), ← mul_assoc (drazinInverse d) d,
            drazinInverse_mul_self]]
      abel
    calc (a * drazinInverse a + (a * z + b * drazinInverse d) + d * drazinInverse d) *
          (drazinInverse a + z + drazinInverse d)
        = drazinInverse a + (a * drazinInverse a * z +
            (drazinInverse a * b + z * d) * drazinInverse d) + drazinInverse d := by
          rw [add_mul, add_mul]; simp only [mul_add]
          rw [show a * drazinInverse a * drazinInverse a = drazinInverse a by
                rw [(commute_drazinInverse a).eq, drazinInverse_mul_self],
            show d * drazinInverse d * drazinInverse d = drazinInverse d by
              rw [(commute_drazinInverse d).eq, drazinInverse_mul_self],
            show a * drazinInverse a * drazinInverse d = 0 by
              rw [mul_assoc, peirce_block_orth hp hda_p hq_dd, mul_zero],
            show d * drazinInverse d * drazinInverse a = 0 by
              rw [mul_assoc, peirce_block_orth_swap hp hdd_q hp_da, mul_zero],
            show d * drazinInverse d * z = 0 by
              rw [mul_assoc, peirce_block_orth_swap hp hdd_q hpz, mul_zero],
            show (a * z + b * drazinInverse d) * drazinInverse a = 0 by
              rw [add_mul, mul_assoc a z, peirce_block_orth_swap hp hzq hp_da, mul_zero,
                mul_assoc b, peirce_block_orth_swap hp hdd_q hp_da, mul_zero, add_zero],
            show (a * z + b * drazinInverse d) * z = 0 by
              rw [add_mul, mul_assoc a z z, peirce_block_orth_swap hp hzq hpz, mul_zero,
                mul_assoc b, peirce_block_orth_swap hp hdd_q hpz, mul_zero, add_zero],
            hmid_eq]
          abel
      _ = drazinInverse a + z + drazinInverse d := by rw [hz_sum]
  have hrs_pos : 1 ≤ r + s := by have := ha.one_le_posDrazinIndex; omega
  refine (isDrazinInverseOf_iff_pow_sub_sq_mul_eq_zero hrs_pos).mpr ⟨hcomm_xy, hyxy, ?_⟩
  set w := x - x ^ 2 * y
  have hqw_p : (1 - p) * w * p = 0 := by
    have hqyp : (1 - p) * y * p = 0 := by
      change (1 - p) * (drazinInverse a + z + drazinInverse d) * p = 0
      rw [mul_add, mul_add, add_mul, add_mul, peirce_block_orth_swap hp hq.eq hp_da,
        peirce_block_orth_swap hp hq.eq hpz, zero_mul, add_zero, zero_add, mul_assoc (1 - p),
        peirce_block_orth_swap hp hdd_q hp.eq, mul_zero]
    have hqx2p : (1 - p) * x ^ 2 * p = 0 := by
      rw [sq, peirce_mul_block hp (1 - p) x x p, hxp, zero_mul, mul_zero, add_zero]
    change (1 - p) * (x - x ^ 2 * y) * p = 0
    rw [mul_sub, sub_mul, hxp, peirce_mul_block hp (1 - p) (x ^ 2) y p, hqx2p, hqyp,
      zero_mul, mul_zero, add_zero, sub_self]
  have haw : p * w * p = a - a ^ 2 * drazinInverse a := by
    have hpx2 : p * x ^ 2 = a ^ 2 + (a * b + b * d) := by
      rw [sq x, hx_eq]; change p * ((a + b + d) * (a + b + d)) = _
      simp only [mul_add, add_mul, ← mul_assoc p]
      rw [hpa, hpb, peirce_block_orth hp hp.eq hqd, zero_mul, zero_mul, zero_mul,
        peirce_block_orth hp hap hqd, peirce_block_orth_swap hp hbq hpa,
        peirce_block_orth_swap hp hbq hpb, ← sq]; abel
    have hpyp : y * p = drazinInverse a := by
      change (drazinInverse a + z + drazinInverse d) * p = _
      rw [add_mul, add_mul, hda_p, peirce_block_orth_swap hp hzq hp.eq,
        peirce_block_orth_swap hp hdd_q hp.eq, add_zero, add_zero]
    change p * (x - x ^ 2 * y) * p = _
    rw [mul_sub, sub_mul, ← mul_assoc p (x ^ 2) y, hpx2, mul_assoc _ y p, hpyp, add_mul, add_mul,
      mul_assoc a b, peirce_block_orth_swap hp hbq hp_da, mul_zero, mul_assoc b d,
      peirce_block_orth_swap hp hdq hp_da, mul_zero, add_zero, add_zero]
  have hdw : (1 - p) * w * (1 - p) = d - d ^ 2 * drazinInverse d := by
    have hx2q : x ^ 2 * (1 - p) = (a * b + b * d) + d ^ 2 := by
      rw [sq x, hx_eq]; change ((a + b + d) * (a + b + d)) * (1 - p) = _
      simp only [add_mul, mul_add, mul_assoc _ _ (1 - p)]
      rw [peirce_block_orth hp hap hq.eq, hbq, hdq, mul_zero, mul_zero, mul_zero,
        peirce_block_orth hp hap hqd, peirce_block_orth_swap hp hbq hpb,
        peirce_block_orth_swap hp hdq hpb, ← sq]; abel
    have hqy : (1 - p) * y = drazinInverse d := by
      change (1 - p) * (drazinInverse a + z + drazinInverse d) = _
      rw [mul_add, mul_add, peirce_block_orth_swap hp hq.eq hp_da,
        peirce_block_orth_swap hp hq.eq hpz, hq_dd, zero_add, zero_add]
    set q := 1 - p; change q * (x - x ^ 2 * y) * q = d - d ^ 2 * drazinInverse d
    rw [(hcomm_xy.pow_left 2).eq, mul_sub q, sub_mul, show q * x * q = d from rfl,
      ← mul_assoc q y (x ^ 2), hqy, mul_assoc (drazinInverse d) (x ^ 2) q, hx2q, mul_add, mul_add,
      ← mul_assoc (drazinInverse d) a, peirce_block_orth_swap hp hdd_q hpa, zero_mul,
      ← mul_assoc (drazinInverse d) b, peirce_block_orth_swap hp hdd_q hpb, zero_mul, add_zero,
      zero_add, (commute_drazinInverse d).pow_left 2 |>.symm.eq]
  have haw_r : (p * w * p) ^ r = 0 :=
    haw ▸ ha.isDrazinInverseOf_posDrazinIndex.pow_sub_sq_mul_eq_zero ha.one_le_posDrazinIndex
  have hdw_s : ((1 - p) * w * (1 - p)) ^ s = 0 :=
    hdw ▸ hd.isDrazinInverseOf_posDrazinIndex.pow_sub_sq_mul_eq_zero hd.one_le_posDrazinIndex
  rw [peirce_upper_pow hp hqw_p hrs_pos, show (p * w * p) ^ (r + s) = 0 by
      rw [pow_add, haw_r, zero_mul],
    show ((1 - p) * w * (1 - p)) ^ (r + s) = 0 by rw [add_comm r s, pow_add, hdw_s, zero_mul],
    zero_add, add_zero]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  by_cases hir : i ≤ r
  · rw [← Nat.add_sub_of_le (by omega : s ≤ r + s - i), pow_add _ s, hdw_s, zero_mul, mul_zero]
  · rw [← Nat.add_sub_of_le (by omega : r ≤ i - 1), pow_add _ r, haw_r, zero_mul, zero_mul,
      zero_mul]

/-- **Djordjević–Stanimirović backward theorem**: if `(1 - p) * x * p = 0` relative to an
idempotent `p` and both diagonal Peirce blocks `p * x * p` and `(1 - p) * x * (1 - p)` are Drazin
invertible, then `x` is Drazin invertible. -/
theorem isDrazinInvertible_peirce_upper_of_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (ha : IsDrazinInvertible (p * x * p))
    (hd : IsDrazinInvertible ((1 - p) * x * (1 - p))) : IsDrazinInvertible x :=
  ⟨_, _, (isDrazinInverseOf_peirce_upper_of_diag hp hxp ha hd).2⟩

/-- Explicit Drazin inverse formula `x^D = a^D + z + d^D` for an upper-triangular Peirce
decomposition `(1 - p) * x * p = 0` when both diagonal blocks are Drazin invertible. -/
theorem drazinInverse_peirce_upper_of_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (ha : IsDrazinInvertible (p * x * p))
    (hd : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    drazinInverse x = drazinInverse (p * x * p) + peirceUpperDrazinOffDiag p x +
      drazinInverse ((1 - p) * x * (1 - p)) :=
  ((isDrazinInverseOf_peirce_upper_of_diag hp hxp ha hd).2).eq_drazinInverse.symm

private lemma peirce_upper_pow_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) {k : ℕ} (hk : 1 ≤ k) :
    (1 - p) * x ^ k * p = 0 ∧ p * x ^ k * p = (p * x * p) ^ k ∧
      (1 - p) * x ^ k * (1 - p) = ((1 - p) * x * (1 - p)) ^ k := by
  set a := p * x * p; set d := (1 - p) * x * (1 - p); have hq := hp.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hap : a * p = a := by rw [mul_assoc, hp.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  have hpow := peirce_upper_pow hp hxp hk
  obtain ⟨t, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.one_le_iff_ne_zero.mp hk)
  have ha_q : (1 - p) * a ^ (t + 1) = 0 := by
    rw [pow_succ', ← mul_assoc (1 - p) a, peirce_block_orth_swap hp hq.eq hpa, zero_mul]
  have hd_p : d ^ (t + 1) * p = 0 := by
    rw [pow_succ, mul_assoc (d ^ t) d p, peirce_block_orth_swap hp hdq hp.eq, mul_zero]
  have hq_mid : (1 - p) *
      (∑ i ∈ Finset.Icc 1 (t + 1), a ^ (i - 1) * (p * x * (1 - p)) * d ^ (t + 1 - i)) = 0 := by
    rw [Finset.mul_sum]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rcases i with _ | _ | m'
    · simp only [Nat.zero_sub, pow_zero, one_mul]
      rw [← mul_assoc (1 - p), ← mul_assoc (1 - p) (p * x), ← mul_assoc (1 - p) p,
        hp.one_sub_mul_self, zero_mul, zero_mul, zero_mul]
    · simp only [Nat.sub_self, pow_zero, one_mul]
      rw [← mul_assoc (1 - p), ← mul_assoc (1 - p) (p * x), ← mul_assoc (1 - p) p,
        hp.one_sub_mul_self, zero_mul, zero_mul, zero_mul]
    · simp only [Nat.add_sub_cancel]; rw [pow_succ' a m', ← mul_assoc (1 - p),
        ← mul_assoc (1 - p), ← mul_assoc (1 - p) a, peirce_block_orth_swap hp hq.eq hpa,
        zero_mul, zero_mul, zero_mul]
  have hmid_p :
      (∑ i ∈ Finset.Icc 1 (t + 1), a ^ (i - 1) * (p * x * (1 - p)) * d ^ (t + 1 - i)) * p = 0 := by
    rw [Finset.sum_mul]; refine Finset.sum_eq_zero fun i hi ↦ ?_
    rcases Nat.eq_or_lt_of_le (Finset.mem_Icc.mp hi).2 with rfl | hlt
    · rw [Nat.sub_self, pow_zero, mul_one, mul_assoc (a ^ _) (p * x * (1 - p)) p,
        mul_assoc (p * x) (1 - p) p, hp.one_sub_mul_self, mul_zero, mul_zero]
    · obtain ⟨s, hs⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : t + 1 - i ≠ 0)
      rw [hs, pow_succ, mul_assoc _ (d ^ s * d) p, mul_assoc (d ^ s) d p,
        peirce_block_orth_swap hp hdq hp.eq, mul_zero, mul_zero]
  refine ⟨?_, ?_, ?_⟩ <;> rw [hpow, mul_add, mul_add, add_mul, add_mul]
  · rw [ha_q, zero_mul, hq_mid, zero_mul, mul_assoc (1 - p) (d ^ (t + 1)) p, hd_p, mul_zero,
      add_zero, add_zero]
  · rw [pow_succ' a t, ← mul_assoc p a, hpa, ← pow_succ' a t, pow_succ a t,
      mul_assoc (a ^ t) a p, hap, ← pow_succ a t, mul_assoc p _ p, hmid_p, mul_zero,
      mul_assoc p (d ^ (t + 1)) p, hd_p, mul_zero, add_zero, add_zero]
  · rw [ha_q, zero_mul, hq_mid, zero_mul, pow_succ' d t, ← mul_assoc (1 - p) d, hqd,
      ← pow_succ' d t, pow_succ d t, mul_assoc (d ^ t) d (1 - p), hdq, ← pow_succ d t,
      zero_add, zero_add]

/-- Peirce block projections and positive Drazin index bounds for `drazinInverse x` when
`(1 - p) * x * p = 0` and both diagonal Peirce blocks are Drazin invertible. -/
theorem peirce_upper_drazin_props_of_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (ha : IsDrazinInvertible (p * x * p))
    (hd : IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    p * drazinInverse x * p = drazinInverse (p * x * p) ∧
      (1 - p) * drazinInverse x * (1 - p) = drazinInverse ((1 - p) * x * (1 - p)) ∧
      (1 - p) * drazinInverse x * p = 0 ∧
      p * drazinInverse x * (1 - p) = peirceUpperDrazinOffDiag p x ∧
      max (posDrazinIndex (p * x * p)) (posDrazinIndex ((1 - p) * x * (1 - p))) ≤
        posDrazinIndex x ∧
      posDrazinIndex x ≤ posDrazinIndex (p * x * p) + posDrazinIndex ((1 - p) * x * (1 - p)) := by
  set a := p * x * p; set d := (1 - p) * x * (1 - p); set z := peirceUpperDrazinOffDiag p x
  have hq := hp.one_sub
  have hpa : p * a = a := by rw [← mul_assoc, ← mul_assoc, hp.eq]
  have hap : a * p = a := by rw [mul_assoc, hp.eq]
  have hqd : (1 - p) * d = d := by rw [← mul_assoc, ← mul_assoc, hq.eq]
  have hdq : d * (1 - p) = d := by rw [mul_assoc, hq.eq]
  obtain ⟨hp_da, hda_p⟩ := drazinInverse_peirce_mem hp hpa hap
  obtain ⟨hq_dd, hdd_q⟩ := drazinInverse_peirce_mem hq hqd hdq
  obtain ⟨⟨hpz, hzq⟩, hy_draz⟩ := isDrazinInverseOf_peirce_upper_of_diag hp hxp ha hd
  have hdx := hy_draz.eq_drazinInverse.symm
  have h11 : p * drazinInverse x * p = drazinInverse a := by
    rw [hdx, mul_add, mul_add, add_mul, add_mul, hp_da, hda_p, hpz,
      peirce_block_orth_swap hp hzq hp.eq, peirce_block_orth hp hp.eq hq_dd, zero_mul,
      add_zero, add_zero]
  have h22 : (1 - p) * drazinInverse x * (1 - p) = drazinInverse d := by
    rw [hdx, mul_add, mul_add, add_mul, add_mul, peirce_block_orth_swap hp hq.eq hp_da,
      peirce_block_orth_swap hp hq.eq hpz, hq_dd, zero_mul, add_zero, zero_add, hdd_q]
  have h21 : (1 - p) * drazinInverse x * p = 0 := by
    rw [hdx, mul_add, mul_add, add_mul, add_mul, peirce_block_orth_swap hp hq.eq hp_da,
      peirce_block_orth_swap hp hq.eq hpz, hq_dd, zero_mul, add_zero, zero_add,
      peirce_block_orth_swap hp hdd_q hp.eq]
  have h12 : p * drazinInverse x * (1 - p) = z := by
    rw [hdx, mul_add, mul_add, add_mul, add_mul, hp_da, peirce_block_orth hp hda_p hq.eq, hpz, hzq,
      peirce_block_orth hp hp.eq hq_dd, zero_mul, zero_add, add_zero]
  have hx_inv : IsDrazinInvertible x := ⟨_, _, hy_draz⟩
  have hmax_le : max (posDrazinIndex a) (posDrazinIndex d) ≤ posDrazinIndex x := by
    set k := posDrazinIndex x; have hk1 := hx_inv.one_le_posDrazinIndex
    obtain ⟨hqxk_p, hp_xk_p, hq_xk_q⟩ := peirce_upper_pow_diag hp hxp hk1
    have hx_abs := hx_inv.isDrazinInverseOf_posDrazinIndex.2.2
    have ha_ik : IsDrazinInverseOf a (drazinInverse a) k := ⟨commute_drazinInverse a,
      drazinInverse_mul_self a, by
        have h1 : p * (x ^ k * drazinInverse x) * p = a ^ k * drazinInverse a := by
          rw [peirce_mul_block hp p (x ^ k) (drazinInverse x) p, hp_xk_p, h11, h21, mul_zero,
            add_zero]
        have h2 := peirce_mul_block hp p (x ^ k * drazinInverse x) x p
        rw [h1, hxp, mul_zero, add_zero, hx_abs, hp_xk_p] at h2; exact h2.symm⟩
    have hd_ik : IsDrazinInverseOf d (drazinInverse d) k := ⟨commute_drazinInverse d,
      drazinInverse_mul_self d, by
        have h0 : (1 - p) * (x ^ k * drazinInverse x) * p = 0 := by
          rw [peirce_mul_block hp (1 - p) (x ^ k) (drazinInverse x) p, hqxk_p, zero_mul, h21,
            mul_zero, add_zero]
        have h1 : (1 - p) * (x ^ k * drazinInverse x) * (1 - p) = d ^ k * drazinInverse d := by
          rw [peirce_mul_block hp (1 - p) (x ^ k) (drazinInverse x) (1 - p), hqxk_p, zero_mul,
            zero_add, hq_xk_q, h22]
        have h2 := peirce_mul_block hp (1 - p) (x ^ k * drazinInverse x) x (1 - p)
        rw [h0, zero_mul, zero_add, h1, hx_abs, hq_xk_q] at h2; exact h2.symm⟩
    exact max_le (ha_ik.posDrazinIndex_le hk1) (hd_ik.posDrazinIndex_le hk1)
  exact ⟨h11, h22, h21, h12, hmax_le,
    hy_draz.posDrazinIndex_le (by have := ha.one_le_posDrazinIndex; omega)⟩

private lemma peirce_upper_right_diag_of_left_diag {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (hx : IsDrazinInvertible x)
    (ha : IsDrazinInvertible (p * x * p)) :
    IsDrazinInvertible ((1 - p) * x * (1 - p)) := by
  set a := p * x * p; set d := (1 - p) * x * (1 - p); set y := drazinInverse x
  set y₂₁ := (1 - p) * y * p; set y₂₂ := (1 - p) * y * (1 - p)
  have hxy : x * y = y * x := commute_drazinInverse x
  set m := max (posDrazinIndex x) (posDrazinIndex a)
  have hm_x : posDrazinIndex x ≤ m := le_max_left _ _
  have hm_a : posDrazinIndex a ≤ m := le_max_right _ _
  have hy_pow_x : ∀ n : ℕ, y = y ^ (n + 1) * x ^ n := fun n ↦ by
    induction n with
    | zero => simp
    | succ n ih =>
      have hy2x : y = y ^ 2 * x := by rw [sq, mul_assoc, ← hxy, ← mul_assoc, drazinInverse_mul_self]
      calc y = y ^ n * (y ^ 2 * x) * x ^ n := by rw [← hy2x, ← pow_succ y n]; exact ih
        _ = y ^ (n + 2) * x ^ (n + 1) := by
            rw [sq, ← mul_assoc (y ^ n) (y * y) x, ← mul_assoc (y ^ n) y y,
              ← pow_succ y n, ← pow_succ y (n + 1), mul_assoc (y ^ (n + 2)) x, ← pow_succ' x n]
  obtain ⟨hqxmp, _, hqxmq⟩ :=
    peirce_upper_pow_diag hp hxp (le_trans hx.one_le_posDrazinIndex hm_x)
  obtain ⟨hqxm1p, hpxm1p, _⟩ := peirce_upper_pow_diag hp hxp (Nat.succ_pos m)
  have hy₂₁_am1 : y₂₁ * a ^ (m + 1) = 0 := by
    have h := peirce_mul_block hp (1 - p) y (x ^ (m + 1)) p
    rw [pow_succ x m, ← mul_assoc y (x ^ m) x, ((commute_drazinInverse x).pow_left m).symm.eq,
      (hx.isDrazinInverseOf_posDrazinIndex.mono hm_x).2.2, hqxmp, ← pow_succ x m, hpxm1p, hqxm1p,
      mul_zero, add_zero] at h
    exact h.symm
  have hy₂₁_factor : y₂₁ = ((1 - p) * y ^ (m + 2) * p) * a ^ (m + 1) := by
    have h := peirce_mul_block hp (1 - p) (y ^ (m + 2)) (x ^ (m + 1)) p
    rw [← hy_pow_x (m + 1), hpxm1p, hqxm1p, mul_zero, add_zero] at h; exact h
  have hy₂₁_zero : y₂₁ = 0 := by
    have hada_pow : a * drazinInverse a = a ^ (m + 1) * drazinInverse a ^ (m + 1) := by
      rw [← (commute_drazinInverse a).mul_pow (m + 1),
        (isIdempotentElem_mul_of_mul_self (drazinInverse_mul_self a)).pow_succ_eq m]
    have ham1_ada : a ^ (m + 1) * (a * drazinInverse a) = a ^ (m + 1) := by
      rw [(commute_drazinInverse a).eq, ← mul_assoc (a ^ (m + 1)) (drazinInverse a) a]
      exact (ha.isDrazinInverseOf_posDrazinIndex.mono (by omega : posDrazinIndex a ≤ m + 1)).2.2
    calc y₂₁ = ((1 - p) * y ^ (m + 2) * p) * (a ^ (m + 1) * (a * drazinInverse a)) := by
            rw [ham1_ada]; exact hy₂₁_factor
      _ = 0 := by rw [← mul_assoc, ← hy₂₁_factor, hada_pow, ← mul_assoc, hy₂₁_am1, zero_mul]
  have hq_xy_q : (1 - p) * (x * y) * (1 - p) = d * y₂₂ := by
    rw [peirce_mul_block hp (1 - p) x y (1 - p), hxp, zero_mul, zero_add]
  have hq_yx_q : (1 - p) * (y * x) * (1 - p) = y₂₂ * d := by
    rw [peirce_mul_block hp (1 - p) y x (1 - p), show (1 - p) * y * p = y₂₁ from rfl,
      hy₂₁_zero, zero_mul, zero_add]
  have hq_yx_p : (1 - p) * (y * x) * p = 0 := by
    rw [peirce_mul_block hp (1 - p) y x p, show (1 - p) * y * p = y₂₁ from rfl,
      hy₂₁_zero, hxp, zero_mul, mul_zero, add_zero]
  have hq_xmy_p : (1 - p) * (x ^ m * y) * p = 0 := by
    rw [peirce_mul_block hp (1 - p) (x ^ m) y p, hqxmp, show (1 - p) * y * p = y₂₁ from rfl,
      hy₂₁_zero, zero_mul, mul_zero, add_zero]
  have hq_xmy_q : (1 - p) * (x ^ m * y) * (1 - p) = d ^ m * y₂₂ := by
    rw [peirce_mul_block hp (1 - p) (x ^ m) y (1 - p), hqxmp, zero_mul, zero_add, hqxmq]
  refine ⟨y₂₂, m, by change d * y₂₂ = y₂₂ * d; rw [← hq_xy_q, hxy, hq_yx_q], ?_, ?_⟩
  · have h := peirce_mul_block hp (1 - p) (y * x) y (1 - p)
    rw [drazinInverse_mul_self, hq_yx_p, zero_mul, zero_add, hq_yx_q] at h; exact h.symm
  · have h := peirce_mul_block hp (1 - p) (x ^ m * y) x (1 - p)
    rw [(hx.isDrazinInverseOf_posDrazinIndex.mono hm_x).2.2, hqxmq, hq_xmy_p, zero_mul,
      zero_add, hq_xmy_q] at h; exact h.symm

private lemma isDrazinInvertible_op_iff {z : A} :
    IsDrazinInvertible (MulOpposite.op z) ↔ IsDrazinInvertible z := by
  have hop : ∀ (u v : A) (k : ℕ),
      IsDrazinInverseOf (MulOpposite.op u) (MulOpposite.op v) k ↔ IsDrazinInverseOf u v k := by
    intro u v k; refine ⟨fun ⟨hc, h1, h2⟩ ↦ ?_, fun ⟨hc, h1, h2⟩ ↦ ?_⟩
    · have hvu : Commute u v := (congrArg MulOpposite.unop hc.eq).symm
      refine ⟨hvu, ?_, ?_⟩
      · simpa only [MulOpposite.unop_mul, MulOpposite.unop_op, mul_assoc] using
          congrArg MulOpposite.unop h1
      · have h2' : u * (v * u ^ k) = u ^ k := by
          simpa only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op] using
            congrArg MulOpposite.unop h2
        rw [mul_assoc, hvu.symm.eq, ← mul_assoc (u ^ k) u v, ← pow_succ u k, pow_succ' u k,
          mul_assoc u (u ^ k) v, (hvu.pow_left k).eq, h2']
    · refine ⟨MulOpposite.unop_injective (by simpa only [MulOpposite.unop_mul,
          MulOpposite.unop_op] using hc.symm.eq),
        MulOpposite.unop_injective (by simpa only [MulOpposite.unop_mul,
          MulOpposite.unop_op, ← mul_assoc] using h1), ?_⟩
      apply MulOpposite.unop_injective
      simp only [MulOpposite.unop_mul, MulOpposite.unop_pow, MulOpposite.unop_op]
      rw [(hc.pow_left k).symm.eq, ← mul_assoc u (u ^ k) v, ← pow_succ' u k, pow_succ u k,
        mul_assoc (u ^ k) u v, hc.eq, ← mul_assoc, h2]
  exact ⟨fun ⟨yw, k, hyw⟩ ↦ ⟨yw.unop, k, (hop z yw.unop k).mp hyw⟩,
    fun ⟨y, k, hy⟩ ↦ ⟨MulOpposite.op y, k, (hop z y k).mpr hy⟩⟩

/-- **Djordjević–Stanimirović forward theorem**: if `(1 - p) * x * p = 0`, `x` is Drazin
invertible, and at least one of the diagonal Peirce blocks `p * x * p` or `(1 - p) * x * (1 - p)`
is Drazin invertible, then both diagonal Peirce blocks are Drazin invertible. -/
theorem peirce_upper_diag_isDrazinInvertible_of_or {p x : A} (hp : IsIdempotentElem p)
    (hxp : (1 - p) * x * p = 0) (hx : IsDrazinInvertible x)
    (hdiag : IsDrazinInvertible (p * x * p) ∨ IsDrazinInvertible ((1 - p) * x * (1 - p))) :
    IsDrazinInvertible (p * x * p) ∧ IsDrazinInvertible ((1 - p) * x * (1 - p)) := by
  rcases hdiag with ha | hd
  · exact ⟨ha, peirce_upper_right_diag_of_left_diag hp hxp hx ha⟩
  · refine ⟨?_, hd⟩
    set q : Aᵐᵒᵖ := MulOpposite.op (1 - p)
    have hq_idem : IsIdempotentElem q := by
      change MulOpposite.op (1 - p) * MulOpposite.op (1 - p) = MulOpposite.op (1 - p)
      rw [← MulOpposite.op_mul, hp.one_sub.eq]
    have h1q : 1 - q = MulOpposite.op p := by
      change MulOpposite.op 1 - MulOpposite.op (1 - p) = MulOpposite.op p
      rw [← MulOpposite.op_sub, sub_sub_cancel]
    have hop_upper : (1 - q) * MulOpposite.op x * q = 0 := by
      rw [h1q, ← MulOpposite.op_mul, ← MulOpposite.op_mul, ← mul_assoc, hxp, MulOpposite.op_zero]
    have hq_diag : q * MulOpposite.op x * q = MulOpposite.op ((1 - p) * x * (1 - p)) := by
      change MulOpposite.op (1 - p) * MulOpposite.op x * MulOpposite.op (1 - p) = _
      rw [← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc]
    have h1q_diag : (1 - q) * MulOpposite.op x * (1 - q) = MulOpposite.op (p * x * p) := by
      rw [h1q, ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc]
    have hop_a := peirce_upper_right_diag_of_left_diag hq_idem hop_upper
      (isDrazinInvertible_op_iff.mpr hx) (hq_diag ▸ isDrazinInvertible_op_iff.mpr hd)
    exact isDrazinInvertible_op_iff.mp (h1q_diag ▸ hop_a)

end UpperTriangularPeirceRing

end Papers.arxiv_2307_09849
