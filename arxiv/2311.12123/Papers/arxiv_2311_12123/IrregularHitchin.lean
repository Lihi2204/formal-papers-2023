module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher Beem, Mario Martone, Matteo
   Sacchi, Palash Singh, Jake Stedman, "Simplifying the Type $A$ Argyres-Douglas Landscape",
   arXiv:2311.12123 (v1), https://arxiv.org/abs/2311.12123. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.Enumerative.Partition.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Int.GCD
public import TauCeti.Combinatorics.Enumerative.Partition.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Irregular Hitchin Systems, Type IIB Hypersurfaces, and Notation Dictionary

Formalizes the irregular Hitchin parameter data, Type IIB quasi-homogeneous hypersurface scaling
weights, and the literature naming dictionary from `arXiv:2311.12123v2`. See
`Papers.arxiv_2311_12123.IrregularGrading` for the inner order-$n$ grading automorphisms of
$\mathfrak{sl}_N(\mathbb{C})$ and their graded Cartan coefficient matrices.

## Main declarations

* `IrregularHitchinDatum`, `IrregularHitchinDatum.b`, `IrregularHitchinDatum.q`,
  `IrregularHitchinDatum.p`, `IrregularHitchinDatum.IsTypeI`, `IrregularHitchinDatum.IsTypeII`,
  `IrregularHitchinDatum.HasMaximalPuncture`, `IrregularHitchinDatum.HasEmptyPuncture`,
  `IrregularHitchinDatum.m_eq_gcd_b_p`, `IrregularHitchinDatum.ofPBN`,
  `IrregularHitchinDatum.ofPBN_roundTrip`, `IrregularHitchinDatum.mkTypeI`,
  `IrregularHitchinDatum.mkTypeII`.
* `QuasiHomogWeights`, `cduValPoly`, `cduValWeights`, `cduValPoly_scale`,
  `typeIEmptyWeights`, `typeIIEmptyWeights`, `typeIIEmptyBWeights`, `typeIMaximalWeights`,
  `typeIIMaximalWeights`.
* `fromCDZG`, `WangXieLabel`, `WangXieLabel.toDatum`, `IrregularHitchinDatum.toWangXie`,
  `fromXieGeneral`, `fromCecottiIN`, `fromA1DN`.
* Intended-domain datum witnesses: `witness644`, `witness866`, `witness345`, `witness424`,
  `witness424_spec`.

## Source correspondence (`main.tex`, `arXiv:2311.12123v2`)

* `subsec:hitchin_review` (`eq:Higgsexpori`, `eq:bmnpq`): `IrregularHitchinDatum`, `ofPBN`,
  `ofPBN_roundTrip`, `mkTypeI`, `mkTypeII`, `mkMaximal`, `mkTypeIMaximal`.
* `subsec:hitchin_review` (`eq:hypersurfN` and $\mathbb{C}^3 \times \mathbb{C}^*$ hypersurfaces):
  `QuasiHomogWeights`, `cduValPoly`, `cduValWeights`, `cduValPoly_scale`, `typeIEmptyWeights`,
  `typeIIEmptyWeights`, `typeIIEmptyBWeights`, `typeIMaximalWeights`, `typeIIMaximalWeights`.
* `app:notations`: `fromCDZG`, `WangXieLabel`, `fromXieGeneral`, `fromCecottiIN`, `fromA1DN`.

## Source notes

Both the literal exponent `p - N` and the `p - (N - 1)` shift for the Type II empty-puncture
hypersurface (`eq:hypersurfN`, line 264) are provided via `typeIIEmptyWeights` and
`typeIIEmptyBWeights` (see `CentralCharges.lean` and `README.md`).
-/

public section

namespace Papers.arxiv_2311_12123

/-! ### 1. Irregular Hitchin Parameter Datum -/

/-- Parameter datum for an untwisted type-$A_{N-1}$ irregular Hitchin system on $\mathbb{CP}^1$
with ramification order `n`, block count `m`, leading pole numerator `k` satisfying `-n < k` and
`gcd(|k|, n) = 1`, and regular puncture partition `Y` of `N`. -/
@[ext]
structure IrregularHitchinDatum (N : ℕ) where
  /-- Order of the inner grading automorphism $\sigma$. -/
  n : ℕ
  /-- Number of length-`n` permutation cycles (diagonal blocks). -/
  m : ℕ
  /-- Numerator of the leading fractional pole order $2 + k/n$. -/
  k : ℤ
  /-- Positivity of the ramification order `n`. -/
  hn : 0 < n
  /-- Positivity of the block count `m`. -/
  hm : 0 < m
  /-- The `m` blocks of size `n` fit inside $\mathfrak{sl}_N$. -/
  hmn : m * n ≤ N
  /-- Lower bound `-n < k` ensuring positive effective parameter $q = n + k$. -/
  hk : -(n : ℤ) < k
  /-- Coprimality of `|k|` and `n`. -/
  hcop : Nat.Coprime k.natAbs n
  /-- Integer partition of `N` encoding the regular puncture nilpotent orbit. -/
  Y : Nat.Partition N

namespace IrregularHitchinDatum

variable {N : ℕ}

/-- The irregular-singularity block size `b = m * n`. -/
@[expose] def b (d : IrregularHitchinDatum N) : ℕ := d.m * d.n

/-- Definitional unfolding of `IrregularHitchinDatum.b`. -/
theorem b_def (d : IrregularHitchinDatum N) : d.b = d.m * d.n := by rfl

/-- The integer effective pole parameter `qInt = n + k`. -/
def qInt (d : IrregularHitchinDatum N) : ℤ := (d.n : ℤ) + d.k

/-- Definitional unfolding of `IrregularHitchinDatum.qInt`. -/
@[simp] theorem qInt_def (d : IrregularHitchinDatum N) : d.qInt = (d.n : ℤ) + d.k := by rfl

/-- Positivity of `qInt = n + k`. -/
theorem qInt_pos (d : IrregularHitchinDatum N) : 0 < d.qInt := by
  have := d.hk; rw [qInt_def]; omega

/-- Natural-number version of `q = n + k`. -/
def q (d : IrregularHitchinDatum N) : ℕ := d.qInt.toNat

/-- Casting `d.q` back to `ℤ` recovers `d.qInt = n + k`. -/
@[simp] theorem q_coe_eq_qInt (d : IrregularHitchinDatum N) : (d.q : ℤ) = d.qInt :=
  Int.toNat_of_nonneg (le_of_lt d.qInt_pos)

/-- Positivity of `d.q`. -/
theorem q_pos (d : IrregularHitchinDatum N) : 0 < d.q := by
  have h := d.qInt_pos; rw [← d.q_coe_eq_qInt] at h; exact Int.natCast_pos.mp h

/-- The irregular-singularity numerator parameter `p = m * q = m * (n + k)`. -/
def p (d : IrregularHitchinDatum N) : ℕ := d.m * d.q

/-- Definitional unfolding of `IrregularHitchinDatum.p`. -/
theorem p_def (d : IrregularHitchinDatum N) : d.p = d.m * d.q := by rfl

/-- Positivity of `d.b`. -/
theorem b_pos (d : IrregularHitchinDatum N) : 0 < d.b := Nat.mul_pos d.hm d.hn

/-- Upper bound `d.b ≤ N`. -/
theorem b_le (d : IrregularHitchinDatum N) : d.b ≤ N := d.hmn

/-- Positivity of the ambient rank `N`. -/
theorem N_pos (d : IrregularHitchinDatum N) : 0 < N := lt_of_lt_of_le d.b_pos d.b_le

/-- Positivity of `d.p`. -/
theorem p_pos (d : IrregularHitchinDatum N) : 0 < d.p := Nat.mul_pos d.hm d.q_pos

/-- Integer expression for `d.p` as `m * (n + k)`. -/
theorem p_coe_eq (d : IrregularHitchinDatum N) :
    (d.p : ℤ) = (d.m : ℤ) * ((d.n : ℤ) + d.k) := by
  rw [p_def, Nat.cast_mul, d.q_coe_eq_qInt, qInt_def]

/-- Difference `p - b = m * k` in `ℤ`. -/
theorem p_sub_b_coe (d : IrregularHitchinDatum N) :
    (d.p : ℤ) - (d.b : ℤ) = (d.m : ℤ) * d.k := by
  rw [d.p_coe_eq, b_def, Nat.cast_mul]; ring

/-- Predicate characterizing type I theories (`b = N`). -/
def IsTypeI (d : IrregularHitchinDatum N) : Prop := d.b = N

theorem isTypeI_iff (d : IrregularHitchinDatum N) : d.IsTypeI ↔ d.b = N := Iff.rfl

/-- Predicate characterizing type II theories (`b = N - 1`, written `b + 1 = N`). -/
def IsTypeII (d : IrregularHitchinDatum N) : Prop := d.b + 1 = N

theorem isTypeII_iff (d : IrregularHitchinDatum N) : d.IsTypeII ↔ d.b + 1 = N := Iff.rfl

/-- Predicate characterizing a maximal (full) regular puncture `[Y] = [1^N]`. -/
def HasMaximalPuncture (d : IrregularHitchinDatum N) : Prop :=
  d.Y = TauCeti.Nat.Partition.ones N

theorem hasMaximalPuncture_iff (d : IrregularHitchinDatum N) :
    d.HasMaximalPuncture ↔ d.Y = TauCeti.Nat.Partition.ones N := Iff.rfl

/-- Predicate characterizing an empty regular puncture `[Y] = [N]`. -/
def HasEmptyPuncture (d : IrregularHitchinDatum N) : Prop :=
  d.Y = Nat.Partition.indiscrete N

theorem hasEmptyPuncture_iff (d : IrregularHitchinDatum N) :
    d.HasEmptyPuncture ↔ d.Y = Nat.Partition.indiscrete N := Iff.rfl

/-- Type I and type II are mutually exclusive. -/
theorem not_isTypeI_and_isTypeII (d : IrregularHitchinDatum N) :
    ¬ (d.IsTypeI ∧ d.IsTypeII) := by
  rintro ⟨h1, h2⟩; rw [isTypeI_iff] at h1; rw [isTypeII_iff] at h2; omega

/-- The cycle-type partition `[n^m, 1^{N - m*n}]` of `N` associated to the grading automorphism. -/
def gradingPartition (d : IrregularHitchinDatum N) : Nat.Partition N where
  parts := Multiset.replicate d.m d.n + Multiset.replicate (N - d.b) 1
  parts_pos := by
    intro i hi
    rcases Multiset.mem_add.mp hi with h | h
    · rw [Multiset.mem_replicate.mp h |>.2]; exact d.hn
    · rw [Multiset.mem_replicate.mp h |>.2]; exact Nat.one_pos
  parts_sum := by
    rw [Multiset.sum_add, Multiset.sum_replicate, Multiset.sum_replicate,
      smul_eq_mul, smul_eq_mul, mul_one, ← b_def, Nat.add_sub_of_le d.b_le]

theorem gradingPartition_parts (d : IrregularHitchinDatum N) :
    (d.gradingPartition).parts = Multiset.replicate d.m d.n + Multiset.replicate (N - d.b) 1 := by
  rfl

private theorem coprime_natAbs_iff_of_add {q n : ℕ} {k : ℤ} (h : (q : ℤ) = (n : ℤ) + k) :
    Nat.Coprime k.natAbs n ↔ Nat.Coprime q n := by
  constructor
  · intro hcop
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have h1 : Nat.gcd q n ∣ q := Nat.gcd_dvd_left q n
    have h2 : Nat.gcd q n ∣ n := Nat.gcd_dvd_right q n
    have h1z : (Nat.gcd q n : ℤ) ∣ (q : ℤ) := Int.natCast_dvd_natCast.mpr h1
    have h2z : (Nat.gcd q n : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr h2
    have hkz : (Nat.gcd q n : ℤ) ∣ k := by
      have hk : k = (q : ℤ) - (n : ℤ) := by omega
      rw [hk]; exact dvd_sub h1z h2z
    have hkabs : Nat.gcd q n ∣ k.natAbs := Int.natCast_dvd.mp hkz
    exact hcop ▸ Nat.dvd_gcd hkabs h2
  · intro hcop
    refine Nat.coprime_iff_gcd_eq_one.mpr (Nat.eq_one_of_dvd_one ?_)
    have h1 : Nat.gcd k.natAbs n ∣ k.natAbs := Nat.gcd_dvd_left k.natAbs n
    have h2 : Nat.gcd k.natAbs n ∣ n := Nat.gcd_dvd_right k.natAbs n
    have h1z : (Nat.gcd k.natAbs n : ℤ) ∣ k := Int.natCast_dvd.mpr h1
    have h2z : (Nat.gcd k.natAbs n : ℤ) ∣ (n : ℤ) := Int.natCast_dvd_natCast.mpr h2
    have hqz : (Nat.gcd k.natAbs n : ℤ) ∣ (q : ℤ) := by
      rw [h]; exact dvd_add h2z h1z
    have hq : Nat.gcd k.natAbs n ∣ q := Int.natCast_dvd_natCast.mp hqz
    exact hcop ▸ Nat.dvd_gcd hq h2

/-- Coprimality of `d.q` and `d.n`, equivalent to `Nat.Coprime k.natAbs n`. -/
theorem coprime_q_n (d : IrregularHitchinDatum N) : Nat.Coprime d.q d.n :=
  (coprime_natAbs_iff_of_add d.q_coe_eq_qInt).mp d.hcop

/-- The block count `m` is recovered as `Nat.gcd b p`. -/
theorem m_eq_gcd_b_p (d : IrregularHitchinDatum N) : d.m = Nat.gcd d.b d.p := by
  rw [b_def, p_def, Nat.gcd_mul_left, d.coprime_q_n.symm.gcd_eq_one, mul_one]

/-- Simplification of `Nat.gcd d.b d.p` to `d.m`. -/
@[simp] theorem gcd_b_p (d : IrregularHitchinDatum N) : Nat.gcd d.b d.p = d.m :=
  d.m_eq_gcd_b_p.symm

/-- Recovery of `d.n` from `d.b` and `Nat.gcd d.b d.p`. -/
theorem n_eq_b_div_gcd (d : IrregularHitchinDatum N) : d.n = d.b / Nat.gcd d.b d.p := by
  rw [d.gcd_b_p, b_def, Nat.mul_div_cancel_left _ d.hm]

/-- Recovery of `d.q` from `d.p` and `Nat.gcd d.b d.p`. -/
theorem q_eq_p_div_gcd (d : IrregularHitchinDatum N) : d.q = d.p / Nat.gcd d.b d.p := by
  rw [d.gcd_b_p, p_def, Nat.mul_div_cancel_left _ d.hm]

/-- Canonical constructor recovering `(n, m, k)` from `(p, b, N, Y)` with `0 < b ≤ N` and
`0 < p`, setting `m = gcd b p`, `n = b / m`, `q = p / m`, and `k = q - n`. -/
def ofPBN (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) (Y : Nat.Partition N) :
    IrregularHitchinDatum N where
  n := b / Nat.gcd b p
  m := Nat.gcd b p
  k := ((p / Nat.gcd b p : ℕ) : ℤ) - ((b / Nat.gcd b p : ℕ) : ℤ)
  hn := Nat.div_pos (Nat.le_of_dvd hb (Nat.gcd_dvd_left b p)) (Nat.gcd_pos_of_pos_left p hb)
  hm := Nat.gcd_pos_of_pos_left p hb
  hmn := by
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left b p)]
    exact hbN
  hk := by
    have hq : 0 < p / Nat.gcd b p :=
      Nat.div_pos (Nat.le_of_dvd hp (Nat.gcd_dvd_right b p)) (Nat.gcd_pos_of_pos_left p hb)
    omega
  hcop := by
    have hcop_nq : Nat.Coprime (b / Nat.gcd b p) (p / Nat.gcd b p) :=
      Nat.coprime_div_gcd_div_gcd (Nat.gcd_pos_of_pos_left p hb)
    exact (coprime_natAbs_iff_of_add (q := p / Nat.gcd b p) (n := b / Nat.gcd b p)
      (by omega)).mpr hcop_nq.symm
  Y := Y

@[simp] theorem ofPBN_m (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).m = Nat.gcd b p := by rfl

@[simp] theorem ofPBN_n (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).n = b / Nat.gcd b p := by rfl

@[simp] theorem ofPBN_k (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) :
    (ofPBN p b N hb hbN hp Y).k = ((p / Nat.gcd b p : ℕ) : ℤ) - ((b / Nat.gcd b p : ℕ) : ℤ) := by
  rfl

@[simp] theorem ofPBN_b (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).b = b := by
  rw [b_def, ofPBN_m, ofPBN_n]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_left b p)

@[simp] theorem ofPBN_q (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).q = p / Nat.gcd b p := by
  rw [q, qInt_def, ofPBN_n, ofPBN_k]; simp only [add_sub_cancel, Int.toNat_natCast]

@[simp] theorem ofPBN_p (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).p = p := by
  rw [p_def, ofPBN_m, ofPBN_q]; exact Nat.mul_div_cancel' (Nat.gcd_dvd_right b p)

@[simp] theorem ofPBN_Y (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p)
    (Y : Nat.Partition N) : (ofPBN p b N hb hbN hp Y).Y = Y := by rfl

/-- Round-trip theorem: reconstructing a datum from its derived `(p, b, N, Y)` recovers it. -/
theorem ofPBN_roundTrip (d : IrregularHitchinDatum N) :
    ofPBN d.p d.b N d.b_pos d.b_le d.p_pos d.Y = d := by
  ext
  · exact d.n_eq_b_div_gcd.symm
  · exact d.gcd_b_p
  · rw [ofPBN_k, ← d.q_eq_p_div_gcd, ← d.n_eq_b_div_gcd, d.q_coe_eq_qInt, qInt_def]; ring
  · rfl

/-- Two irregular Hitchin data of the same rank `N` agree iff their `(p, b, Y)` labels agree. -/
theorem ext_of_p_b_Y {d₁ d₂ : IrregularHitchinDatum N}
    (hp : d₁.p = d₂.p) (hb : d₁.b = d₂.b) (hY : d₁.Y = d₂.Y) : d₁ = d₂ := by
  have hm : d₁.m = d₂.m := by rw [d₁.m_eq_gcd_b_p, d₂.m_eq_gcd_b_p, hb, hp]
  have hn : d₁.n = d₂.n := by rw [d₁.n_eq_b_div_gcd, d₂.n_eq_b_div_gcd, hb, hp]
  have hq : d₁.q = d₂.q := by rw [d₁.q_eq_p_div_gcd, d₂.q_eq_p_div_gcd, hb, hp]
  have hk : d₁.k = d₂.k := by
    have h1 := d₁.q_coe_eq_qInt; have h2 := d₂.q_coe_eq_qInt; rw [qInt_def] at h1 h2; omega
  exact IrregularHitchinDatum.ext hn hm hk hY

/-- Smart constructor for type I data $D_p(\mathfrak{sl}_N, [Y]) = D_p^N(\mathfrak{sl}_N, [Y])$. -/
def mkTypeI (p N : ℕ) (hN : 0 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    IrregularHitchinDatum N :=
  ofPBN p N N hN le_rfl hp Y

theorem mkTypeI_isTypeI (p N : ℕ) (hN : 0 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeI p N hN hp Y).IsTypeI := by
  rw [isTypeI_iff, mkTypeI, ofPBN_b]

@[simp] theorem mkTypeI_p (p N : ℕ) (hN : 0 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeI p N hN hp Y).p = p := ofPBN_p p N N hN le_rfl hp Y

@[simp] theorem mkTypeI_b (p N : ℕ) (hN : 0 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeI p N hN hp Y).b = N := ofPBN_b p N N hN le_rfl hp Y

@[simp] theorem mkTypeI_Y (p N : ℕ) (hN : 0 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeI p N hN hp Y).Y = Y := by rfl

/-- Smart constructor for type II data $D_p^{N-1}(\mathfrak{sl}_N, [Y])$ with `1 < N`. -/
def mkTypeII (p N : ℕ) (hN : 1 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    IrregularHitchinDatum N :=
  ofPBN p (N - 1) N (Nat.sub_pos_of_lt hN) (Nat.sub_le N 1) hp Y

theorem mkTypeII_isTypeII (p N : ℕ) (hN : 1 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeII p N hN hp Y).IsTypeII := by
  rw [isTypeII_iff, mkTypeII, ofPBN_b]; exact Nat.sub_add_cancel hN.le

@[simp] theorem mkTypeII_p (p N : ℕ) (hN : 1 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeII p N hN hp Y).p = p :=
  ofPBN_p p (N - 1) N (Nat.sub_pos_of_lt hN) (Nat.sub_le N 1) hp Y

@[simp] theorem mkTypeII_b (p N : ℕ) (hN : 1 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeII p N hN hp Y).b = N - 1 :=
  ofPBN_b p (N - 1) N (Nat.sub_pos_of_lt hN) (Nat.sub_le N 1) hp Y

@[simp] theorem mkTypeII_Y (p N : ℕ) (hN : 1 < N) (hp : 0 < p) (Y : Nat.Partition N) :
    (mkTypeII p N hN hp Y).Y = Y := by rfl

/-- Shorthand $D_p^b(\mathfrak{sl}_N) := D_p^b(\mathfrak{sl}_N, [1^N])$ with maximal puncture. -/
def mkMaximal (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) : IrregularHitchinDatum N :=
  ofPBN p b N hb hbN hp (TauCeti.Nat.Partition.ones N)

@[simp] theorem mkMaximal_p (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).p = p := ofPBN_p p b N hb hbN hp _

@[simp] theorem mkMaximal_b (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).b = b := ofPBN_b p b N hb hbN hp _

@[simp] theorem mkMaximal_m (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).m = Nat.gcd b p := by rfl

@[simp] theorem mkMaximal_n (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).n = b / Nat.gcd b p := by rfl

@[simp] theorem mkMaximal_k (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).k =
      ((p / Nat.gcd b p : ℕ) : ℤ) - ((b / Nat.gcd b p : ℕ) : ℤ) := by rfl

@[simp] theorem mkMaximal_q (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).q = p / Nat.gcd b p := ofPBN_q p b N hb hbN hp _

@[simp] theorem mkMaximal_Y (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).Y = TauCeti.Nat.Partition.ones N := by rfl

/-- Shorthand $D_p(\mathfrak{sl}_N) := D_p^N(\mathfrak{sl}_N, [1^N])$ (type I, maximal puncture). -/
def mkTypeIMaximal (p N : ℕ) (hN : 0 < N) (hp : 0 < p) : IrregularHitchinDatum N :=
  mkTypeI p N hN hp (TauCeti.Nat.Partition.ones N)

@[simp] theorem mkTypeIMaximal_p (p N : ℕ) (hN : 0 < N) (hp : 0 < p) :
    (mkTypeIMaximal p N hN hp).p = p := mkTypeI_p p N hN hp _

@[simp] theorem mkTypeIMaximal_b (p N : ℕ) (hN : 0 < N) (hp : 0 < p) :
    (mkTypeIMaximal p N hN hp).b = N := mkTypeI_b p N hN hp _

theorem mkMaximal_hasMaximalPuncture (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (mkMaximal p b N hb hbN hp).HasMaximalPuncture := by
  rw [hasMaximalPuncture_iff, mkMaximal_Y]

theorem mkTypeIMaximal_isTypeI (p N : ℕ) (hN : 0 < N) (hp : 0 < p) :
    (mkTypeIMaximal p N hN hp).IsTypeI :=
  mkTypeI_isTypeI p N hN hp (TauCeti.Nat.Partition.ones N)

theorem mkTypeIMaximal_hasMaximalPuncture (p N : ℕ) (hN : 0 < N) (hp : 0 < p) :
    (mkTypeIMaximal p N hN hp).HasMaximalPuncture := by
  rw [hasMaximalPuncture_iff, mkTypeIMaximal, mkTypeI_Y]

end IrregularHitchinDatum

/-! ### 2. Type IIB Hypersurface Quasi-Homogeneity Weights -/

/-- Rational quasi-homogeneous coordinate weights `(w, t, x, z)` for a Type IIB threefold
hypersurface $W(w, t, x, z) = 0$. -/
@[ext]
structure QuasiHomogWeights where
  /-- Scaling weight of `w`. -/
  w : ℚ
  /-- Scaling weight of `t`. -/
  t : ℚ
  /-- Scaling weight of `x`. -/
  x : ℚ
  /-- Scaling weight of `z`. -/
  z : ℚ

namespace QuasiHomogWeights

/-- Weighted degree of the monomial $w^{a_w} t^{a_t} x^{a_x} z^{a_z}$. -/
def monomialWeight (q : QuasiHomogWeights) (aw at_ ax az : ℕ) : ℚ :=
  aw * q.w + at_ * q.t + ax * q.x + az * q.z

/-- Scaling weight of the $\mathbb{C}^4$ holomorphic three-form
$\Omega_3 = \mathrm{d}w\,\mathrm{d}t\,\mathrm{d}x\,\mathrm{d}z / \mathrm{d}W$. -/
def threeFormWeightC4 (q : QuasiHomogWeights) (dW : ℚ) : ℚ :=
  q.w + q.t + q.x + q.z - dW

/-- Scaling weight of the $\mathbb{C}^3 \times \mathbb{C}^*$ holomorphic three-form
$\Omega_3 = \mathrm{d}w\,\mathrm{d}t\,\mathrm{d}x\,\mathrm{d}z / (z\,\mathrm{d}W)$. -/
def threeFormWeightC3CStar (q : QuasiHomogWeights) (dW : ℚ) : ℚ :=
  q.w + q.t + q.x - dW

end QuasiHomogWeights

/-- Compound du Val polynomial $W_{N, c, e}(w, t, x, z) = t w + x^N + x^c z^e$. -/
def cduValPoly (N c e : ℕ) (w t x z : ℂ) : ℂ :=
  t * w + x ^ N + x ^ c * z ^ e

/-- Normalized quasi-homogeneous weights (`d_W = 1`) for $W_{N, c, e} = t w + x^N + x^c z^e$:
`q_w = q_t = 1/2`, `q_x = 1/N`, and `q_z = (N - c) / (N * e)`. -/
def cduValWeights (N c e : ℕ) : QuasiHomogWeights where
  w := 1 / 2
  t := 1 / 2
  x := 1 / (N : ℚ)
  z := ((N : ℚ) - (c : ℚ)) / ((N : ℚ) * (e : ℚ))

/-- The quadratic term `t * w` has normalized weight `1`. -/
theorem cduValWeights_monomial_tw (N c e : ℕ) :
    (cduValWeights N c e).monomialWeight 1 1 0 0 = 1 := by
  dsimp [QuasiHomogWeights.monomialWeight, cduValWeights]; norm_num

/-- The leading term `x ^ N` has normalized weight `1` for `0 < N`. -/
theorem cduValWeights_monomial_xN {N : ℕ} (hN : 0 < N) (c e : ℕ) :
    (cduValWeights N c e).monomialWeight 0 0 N 0 = 1 := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  dsimp [QuasiHomogWeights.monomialWeight, cduValWeights]; field_simp; ring

/-- The third monomial `x ^ c * z ^ e` has normalized weight `1` for `0 < N` and `0 < e`. -/
theorem cduValWeights_monomial_xcz {N e : ℕ} (hN : 0 < N) (he : 0 < e) (c : ℕ) :
    (cduValWeights N c e).monomialWeight 0 0 c e = 1 := by
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have he0 : (e : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr he.ne'
  dsimp [QuasiHomogWeights.monomialWeight, cduValWeights]; field_simp; ring

/-- Algebraic quasi-homogeneity of `cduValPoly N c e` under integer-weight $\mathbb{C}^*$-scaling
with weights `(N*e, N*e, 2*e, 2*(N-c))` and total degree `2*N*e`. -/
theorem cduValPoly_scale (N c e : ℕ) (hc : c ≤ N) (lam w t x z : ℂ) :
    cduValPoly N c e (lam ^ (N * e) * w) (lam ^ (N * e) * t)
        (lam ^ (2 * e) * x) (lam ^ (2 * (N - c)) * z) =
      lam ^ (2 * N * e) * cduValPoly N c e w t x z := by
  have h1 : N * e + N * e = 2 * N * e := by ring
  have h2 : 2 * e * N = 2 * N * e := by ring
  have h3 : 2 * e * c + 2 * (N - c) * e = 2 * N * e := by
    have : c + (N - c) = N := Nat.add_sub_of_le hc
    calc 2 * e * c + 2 * (N - c) * e = 2 * (c + (N - c)) * e := by ring
      _ = 2 * N * e := by rw [this]
  dsimp [cduValPoly]
  rw [mul_pow, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul, h2]
  calc lam ^ (N * e) * t * (lam ^ (N * e) * w) + lam ^ (2 * N * e) * x ^ N +
        lam ^ (2 * e * c) * x ^ c * (lam ^ (2 * (N - c) * e) * z ^ e)
      = (lam ^ (N * e) * lam ^ (N * e)) * (t * w) + lam ^ (2 * N * e) * x ^ N +
          (lam ^ (2 * e * c) * lam ^ (2 * (N - c) * e)) * (x ^ c * z ^ e) := by ring
    _ = lam ^ (N * e + N * e) * (t * w) + lam ^ (2 * N * e) * x ^ N +
          lam ^ (2 * e * c + 2 * (N - c) * e) * (x ^ c * z ^ e) := by rw [pow_add, pow_add]
    _ = lam ^ (2 * N * e) * (t * w + x ^ N + x ^ c * z ^ e) := by rw [h1, h3]; ring

/-- Quasi-homogeneous weights of the $\mathbb{C}^4$ type I empty-puncture hypersurface
$W = t w + x^N + z^{p - N}$. -/
def typeIEmptyWeights (N p : ℕ) : QuasiHomogWeights := cduValWeights N 0 (p - N)

/-- Quasi-homogeneous weights of $W = t w + x^N + x z^{p - N}$ on $\mathbb{C}^4$. -/
def typeIIEmptyWeights (N p : ℕ) : QuasiHomogWeights := cduValWeights N 1 (p - N)

/-- Quasi-homogeneous weights of $W = t w + x^N + x z^{p - (N - 1)}$ on $\mathbb{C}^4$ with
$z$-exponent `p - b` at `b = N - 1`. -/
def typeIIEmptyBWeights (N p : ℕ) : QuasiHomogWeights := cduValWeights N 1 (p - (N - 1))

/-- Quasi-homogeneous weights of the $\mathbb{C}^3 \times \mathbb{C}^*$ type I maximal-puncture
hypersurface $W = t w + x^N + z^p$. -/
def typeIMaximalWeights (N p : ℕ) : QuasiHomogWeights := cduValWeights N 0 p

/-- Quasi-homogeneous weights of the $\mathbb{C}^3 \times \mathbb{C}^*$ type II maximal-puncture
hypersurface $W = t w + x^N + x z^p$. -/
def typeIIMaximalWeights (N p : ℕ) : QuasiHomogWeights := cduValWeights N 1 p

/-- Holomorphic three-form weight and physical scaling dimensions $\Delta[x] = (p - N) / p$,
$\Delta[z] = N / p$ for $D_p^N(\mathfrak{sl}_N, [N])$ on $\mathbb{C}^4$. -/
theorem typeIEmptyWeights_scaling {N p : ℕ} (hN : 0 < N) (hNp : N < p) :
    let q := typeIEmptyWeights N p
    let ω3 := q.threeFormWeightC4 1
    ω3 = (p : ℚ) / ((N : ℚ) * ((p : ℚ) - (N : ℚ))) ∧
      q.x / ω3 = ((p : ℚ) - (N : ℚ)) / (p : ℚ) ∧
      q.z / ω3 = (N : ℚ) / (p : ℚ) ∧
      q.x / ω3 + q.z / ω3 = 1 := by
  intro q ω3
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (lt_trans hN hNp).ne'
  have hsub : ((p - N : ℕ) : ℚ) = (p : ℚ) - (N : ℚ) := Nat.cast_sub (le_of_lt hNp)
  have hsub0 : (p : ℚ) - (N : ℚ) ≠ 0 := by
    have : (N : ℚ) < (p : ℚ) := by exact_mod_cast hNp
    linarith
  have hω3 : ω3 = (p : ℚ) / ((N : ℚ) * ((p : ℚ) - (N : ℚ))) := by
    dsimp [ω3, q, typeIEmptyWeights, cduValWeights, QuasiHomogWeights.threeFormWeightC4]
    rw [hsub]; field_simp; ring
  have hqx : q.x / ω3 = ((p : ℚ) - (N : ℚ)) / (p : ℚ) := by
    rw [hω3]; dsimp [q, typeIEmptyWeights, cduValWeights]; field_simp
  have hqz : q.z / ω3 = (N : ℚ) / (p : ℚ) := by
    rw [hω3]; dsimp [q, typeIEmptyWeights, cduValWeights]; rw [hsub]; field_simp; ring
  exact ⟨hω3, hqx, hqz, by rw [hqx, hqz]; field_simp; ring⟩

/-- Holomorphic three-form weight and physical scaling dimensions for $W = t w + x^N + x z^{p-N}$
on $\mathbb{C}^4$. -/
theorem typeIIEmptyWeights_scaling {N p : ℕ} (hN : 1 < N) (hNp : N < p) :
    let q := typeIIEmptyWeights N p
    let ω3 := q.threeFormWeightC4 1
    ω3 = ((p : ℚ) - 1) / ((N : ℚ) * ((p : ℚ) - (N : ℚ))) ∧
      q.x / ω3 = ((p : ℚ) - (N : ℚ)) / ((p : ℚ) - 1) ∧
      q.z / ω3 = ((N : ℚ) - 1) / ((p : ℚ) - 1) := by
  intro q ω3
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp1 : (p : ℚ) - 1 ≠ 0 := by
    have : (1 : ℚ) < (p : ℚ) := by exact_mod_cast lt_trans hN hNp
    linarith
  have hsub : ((p - N : ℕ) : ℚ) = (p : ℚ) - (N : ℚ) := Nat.cast_sub (le_of_lt hNp)
  have hsub0 : (p : ℚ) - (N : ℚ) ≠ 0 := by
    have : (N : ℚ) < (p : ℚ) := by exact_mod_cast hNp
    linarith
  have hω3 : ω3 = ((p : ℚ) - 1) / ((N : ℚ) * ((p : ℚ) - (N : ℚ))) := by
    dsimp [ω3, q, typeIIEmptyWeights, cduValWeights, QuasiHomogWeights.threeFormWeightC4]
    rw [hsub]; field_simp; ring
  refine ⟨hω3, ?_, ?_⟩
  · rw [hω3]; dsimp [q, typeIIEmptyWeights, cduValWeights]; field_simp
  · rw [hω3]; dsimp [q, typeIIEmptyWeights, cduValWeights]; rw [hsub]; field_simp

/-- Holomorphic three-form weight and physical scaling dimensions $\Delta[x] = (p - (N - 1)) / p$,
$\Delta[z] = (N - 1) / p$ for $W = t w + x^N + x z^{p - (N - 1)}$ on $\mathbb{C}^4$. -/
theorem typeIIEmptyBWeights_scaling {N p : ℕ} (hN : 1 < N) (hbp : N - 1 < p) :
    let q := typeIIEmptyBWeights N p
    let ω3 := q.threeFormWeightC4 1
    ω3 = (p : ℚ) / ((N : ℚ) * ((p : ℚ) - ((N : ℚ) - 1))) ∧
      q.x / ω3 = ((p : ℚ) - ((N : ℚ) - 1)) / (p : ℚ) ∧
      q.z / ω3 = ((N : ℚ) - 1) / (p : ℚ) ∧
      q.x / ω3 + q.z / ω3 = 1 := by
  intro q ω3
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hN1 : ((N - 1 : ℕ) : ℚ) = (N : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsub : ((p - (N - 1) : ℕ) : ℚ) = (p : ℚ) - ((N : ℚ) - 1) := by
    rw [Nat.cast_sub (le_of_lt hbp), hN1]
  have hsub0 : (p : ℚ) - ((N : ℚ) - 1) ≠ 0 := by
    have : ((N - 1 : ℕ) : ℚ) < (p : ℚ) := by exact_mod_cast hbp
    rw [hN1] at this; linarith
  have hω3 : ω3 = (p : ℚ) / ((N : ℚ) * ((p : ℚ) - ((N : ℚ) - 1))) := by
    dsimp [ω3, q, typeIIEmptyBWeights, cduValWeights, QuasiHomogWeights.threeFormWeightC4]
    rw [hsub]; field_simp; ring
  have hqx : q.x / ω3 = ((p : ℚ) - ((N : ℚ) - 1)) / (p : ℚ) := by
    rw [hω3]; dsimp [q, typeIIEmptyBWeights, cduValWeights]; field_simp
  have hqz : q.z / ω3 = ((N : ℚ) - 1) / (p : ℚ) := by
    rw [hω3]; dsimp [q, typeIIEmptyBWeights, cduValWeights]; rw [hsub]; field_simp
  exact ⟨hω3, hqx, hqz, by rw [hqx, hqz]; field_simp; ring⟩

/-- Holomorphic three-form weight and physical scaling dimensions $\Delta[x] = 1$,
$\Delta[z] = N / p$ for $D_p^N(\mathfrak{sl}_N, [1^N])$ on $\mathbb{C}^3 \times \mathbb{C}^*$. -/
theorem typeIMaximalWeights_scaling {N p : ℕ} (hN : 0 < N) (hp : 0 < p) :
    let q := typeIMaximalWeights N p
    let ω3 := q.threeFormWeightC3CStar 1
    ω3 = 1 / (N : ℚ) ∧ q.x / ω3 = 1 ∧ q.z / ω3 = (N : ℚ) / (p : ℚ) := by
  intro q ω3
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hω3 : ω3 = 1 / (N : ℚ) := by
    dsimp [ω3, q, typeIMaximalWeights, cduValWeights, QuasiHomogWeights.threeFormWeightC3CStar]
    field_simp; ring
  refine ⟨hω3, ?_, ?_⟩
  · rw [hω3]; dsimp [q, typeIMaximalWeights, cduValWeights]; field_simp
  · rw [hω3]; dsimp [q, typeIMaximalWeights, cduValWeights]; field_simp; ring

/-- Holomorphic three-form weight and physical scaling dimensions $\Delta[x] = 1$,
$\Delta[z] = (N - 1) / p$ for $D_p^{N-1}(\mathfrak{sl}_N, [1^N])$ on
$\mathbb{C}^3 \times \mathbb{C}^*$. -/
theorem typeIIMaximalWeights_scaling {N p : ℕ} (hN : 1 < N) (hp : 0 < p) :
    let q := typeIIMaximalWeights N p
    let ω3 := q.threeFormWeightC3CStar 1
    ω3 = 1 / (N : ℚ) ∧ q.x / ω3 = 1 ∧ q.z / ω3 = ((N : ℚ) - 1) / (p : ℚ) := by
  intro q ω3
  have hN0 : (N : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne'
  have hω3 : ω3 = 1 / (N : ℚ) := by
    dsimp [ω3, q, typeIIMaximalWeights, cduValWeights, QuasiHomogWeights.threeFormWeightC3CStar]
    field_simp; ring
  refine ⟨hω3, ?_, ?_⟩
  · rw [hω3]; dsimp [q, typeIIMaximalWeights, cduValWeights]; field_simp
  · rw [hω3]; dsimp [q, typeIIMaximalWeights, cduValWeights]; field_simp

/-! ### 3. Naming Convention Dictionary -/

/-- Conversion from Cecotti--Del Zotto--Giacomelli notation $D_p^b(\mathrm{SU}(N))$ to
$D_p^b(\mathfrak{sl}_N, [1^N])$. -/
def fromCDZG (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) : IrregularHitchinDatum N :=
  IrregularHitchinDatum.mkMaximal p b N hb hbN hp

theorem fromCDZG_spec (p b N : ℕ) (hb : 0 < b) (hbN : b ≤ N) (hp : 0 < p) :
    (fromCDZG p b N hb hbN hp).p = p ∧
      (fromCDZG p b N hb hbN hp).b = b ∧
      (fromCDZG p b N hb hbN hp).HasMaximalPuncture :=
  ⟨IrregularHitchinDatum.mkMaximal_p p b N hb hbN hp,
    IrregularHitchinDatum.mkMaximal_b p b N hb hbN hp,
    IrregularHitchinDatum.mkMaximal_hasMaximalPuncture p b N hb hbN hp⟩

/-- Parameter label $(A_{\mathrm{rank}}^b[k], [Y])$ in the Wang--Xie convention, with
$N = \mathrm{rank} + 1$, $0 < b \le N$, $-b < k$, and regular puncture partition $Y$ of $N$. -/
@[ext]
structure WangXieLabel (rank : ℕ) where
  /-- Irregular-singularity block parameter `b`. -/
  b : ℕ
  /-- Shift parameter `k = p - b` satisfying `-b < k`. -/
  k : ℤ
  /-- Positivity of `b`. -/
  hb : 0 < b
  /-- Bound `b ≤ rank + 1`. -/
  hbN : b ≤ rank + 1
  /-- Lower bound `-b < k` ensuring `p = b + k > 0`. -/
  hk : -(b : ℤ) < k
  /-- Regular puncture partition of `rank + 1`. -/
  Y : Nat.Partition (rank + 1)

/-- Conversion from Wang--Xie label $(A_{N-1}^b[k], [Y])$ to $D_{b+k}^b(\mathfrak{sl}_N, [Y])$. -/
def WangXieLabel.toDatum {rank : ℕ} (w : WangXieLabel rank) :
    IrregularHitchinDatum (rank + 1) :=
  IrregularHitchinDatum.ofPBN ((w.b : ℤ) + w.k).toNat w.b (rank + 1) w.hb w.hbN
    (by have := w.hk; omega) w.Y

/-- Inverse conversion from $D_p^b(\mathfrak{sl}_{\mathrm{rank}+1}, [Y])$ to the Wang--Xie
label $(A_{\mathrm{rank}}^b[p - b], [Y])$. -/
def IrregularHitchinDatum.toWangXie {rank : ℕ} (d : IrregularHitchinDatum (rank + 1)) :
    WangXieLabel rank where
  b := d.b
  k := (d.p : ℤ) - (d.b : ℤ)
  hb := d.b_pos
  hbN := d.b_le
  hk := by have := d.p_pos; omega
  Y := d.Y

/-- Parameter identities for the Wang--Xie dictionary $(A_{N-1}^b[k], [Y]) =
D_{b+k}^b(\mathfrak{sl}_N, [Y])$. -/
theorem WangXieLabel.toDatum_spec {rank : ℕ} (w : WangXieLabel rank) :
    (w.toDatum.p : ℤ) = (w.b : ℤ) + w.k ∧ w.toDatum.b = w.b ∧ w.toDatum.Y = w.Y := by
  refine ⟨?_, IrregularHitchinDatum.ofPBN_b _ _ _ _ _ _ _, by rfl⟩
  rw [toDatum, IrregularHitchinDatum.ofPBN_p]
  have := w.hk; omega

/-- Round-trip identity `d.toWangXie.toDatum = d`. -/
theorem IrregularHitchinDatum.toDatum_toWangXie {rank : ℕ}
    (d : IrregularHitchinDatum (rank + 1)) : d.toWangXie.toDatum = d := by
  apply IrregularHitchinDatum.ext_of_p_b_Y
  · apply Int.natCast_inj.mp
    rw [d.toWangXie.toDatum_spec.1]; dsimp [toWangXie]; ring
  · exact d.toWangXie.toDatum_spec.2.1
  · rfl

/-- Round-trip identity `w.toDatum.toWangXie = w`. -/
theorem WangXieLabel.toWangXie_toDatum {rank : ℕ} (w : WangXieLabel rank) :
    w.toDatum.toWangXie = w := by
  ext
  · exact w.toDatum_spec.2.1
  · dsimp [IrregularHitchinDatum.toWangXie]; rw [w.toDatum_spec.1, w.toDatum_spec.2.1]; ring
  · rfl

/-- Conversion from the label $\mathcal{T}_{\mathfrak{sl}_N, b, k, \mathfrak{f}_{[Y]}} =
\langle \mathfrak{sl}_N, b, k, \mathfrak{f}_{[Y]} \rangle$ to $D_{b+k}^b(\mathfrak{sl}_N, [Y])$. -/
def fromXieGeneral (N b : ℕ) (k : ℤ) (hb : 0 < b) (hbN : b ≤ N) (hk : -(b : ℤ) < k)
    (Y : Nat.Partition N) : IrregularHitchinDatum N :=
  IrregularHitchinDatum.ofPBN ((b : ℤ) + k).toNat b N hb hbN (by omega) Y

/-- Agreement of the Xie--Yan general label and the Wang--Xie label at `N = rank + 1`. -/
theorem fromXieGeneral_eq_wangXie {rank : ℕ} (w : WangXieLabel rank) :
    fromXieGeneral (rank + 1) w.b w.k w.hb w.hbN w.hk w.Y = w.toDatum := by rfl

/-- Conversion from $(A_{N-1}, A_{k-1}) = I_{N, k}$ to $D_{N+k}(\mathfrak{sl}_N, [N])$. -/
def fromCecottiIN (N k : ℕ) (hN : 0 < N) (hk : 0 < k) : IrregularHitchinDatum N :=
  IrregularHitchinDatum.mkTypeI (N + k) N hN (Nat.add_pos_right N hk) (Nat.Partition.indiscrete N)

/-- Exact parameter identification for $(A_{N-1}, A_{k-1}) = I_{N, k} =
D_{N+k}(\mathfrak{sl}_N, [N])$. -/
theorem fromCecottiIN_spec (N k : ℕ) (hN : 0 < N) (hk : 0 < k) :
    let d := fromCecottiIN N k hN hk
    d.p = N + k ∧ d.b = N ∧ d.IsTypeI ∧ d.HasEmptyPuncture ∧ d.m = Nat.gcd N k := by
  refine ⟨IrregularHitchinDatum.mkTypeI_p _ _ _ _ _,
    IrregularHitchinDatum.mkTypeI_b _ _ _ _ _,
    IrregularHitchinDatum.mkTypeI_isTypeI _ _ _ _ _,
    by rw [IrregularHitchinDatum.hasEmptyPuncture_iff, fromCecottiIN,
      IrregularHitchinDatum.mkTypeI_Y], ?_⟩
  rw [IrregularHitchinDatum.m_eq_gcd_b_p, fromCecottiIN, IrregularHitchinDatum.mkTypeI_b,
    IrregularHitchinDatum.mkTypeI_p, add_comm N k, Nat.gcd_add_self_right]

/-- Conversion from $(A_1, D_N)$ to $D_N(\mathfrak{sl}_2) = D_N^2(\mathfrak{sl}_2, [1^2])$. -/
def fromA1DN (N : ℕ) (hN : 0 < N) : IrregularHitchinDatum 2 :=
  IrregularHitchinDatum.mkTypeIMaximal N 2 (by decide) hN

/-- Exact parameter identification for $(A_1, D_N) = D_N(\mathfrak{sl}_2)$. -/
theorem fromA1DN_spec (N : ℕ) (hN : 0 < N) :
    let d := fromA1DN N hN
    d.p = N ∧ d.b = 2 ∧ d.IsTypeI ∧ d.HasMaximalPuncture :=
  ⟨IrregularHitchinDatum.mkTypeIMaximal_p N 2 (by decide) hN,
    IrregularHitchinDatum.mkTypeIMaximal_b N 2 (by decide) hN,
    IrregularHitchinDatum.mkTypeIMaximal_isTypeI N 2 (by decide) hN,
    IrregularHitchinDatum.mkTypeIMaximal_hasMaximalPuncture N 2 (by decide) hN⟩

/-! ### 4. Intended-Domain Concrete Datum Witnesses -/

/-- Concrete type I witness for `(p, b, N) = (6, 4, 4)` (`n = 2`, `m = 2`, `k = 1`). -/
def witness644 : IrregularHitchinDatum 4 :=
  IrregularHitchinDatum.mkMaximal 6 4 4 (by decide) (by decide) (by decide)

@[simp] theorem witness644_p : witness644.p = 6 :=
  IrregularHitchinDatum.mkMaximal_p 6 4 4 (by decide) (by decide) (by decide)

@[simp] theorem witness644_b : witness644.b = 4 :=
  IrregularHitchinDatum.mkMaximal_b 6 4 4 (by decide) (by decide) (by decide)

@[simp] theorem witness644_n : witness644.n = 2 :=
  IrregularHitchinDatum.mkMaximal_n 6 4 4 (by decide) (by decide) (by decide)

@[simp] theorem witness644_m : witness644.m = 2 :=
  IrregularHitchinDatum.mkMaximal_m 6 4 4 (by decide) (by decide) (by decide)

@[simp] theorem witness644_k : witness644.k = 1 :=
  IrregularHitchinDatum.mkMaximal_k 6 4 4 (by decide) (by decide) (by decide)

/-- Concrete type I witness for `(p, b, N) = (8, 6, 6)` (`n = 3`, `m = 2`, `k = 1`). -/
def witness866 : IrregularHitchinDatum 6 :=
  IrregularHitchinDatum.mkMaximal 8 6 6 (by decide) (by decide) (by decide)

@[simp] theorem witness866_p : witness866.p = 8 :=
  IrregularHitchinDatum.mkMaximal_p 8 6 6 (by decide) (by decide) (by decide)

@[simp] theorem witness866_b : witness866.b = 6 :=
  IrregularHitchinDatum.mkMaximal_b 8 6 6 (by decide) (by decide) (by decide)

@[simp] theorem witness866_n : witness866.n = 3 :=
  IrregularHitchinDatum.mkMaximal_n 8 6 6 (by decide) (by decide) (by decide)

@[simp] theorem witness866_m : witness866.m = 2 :=
  IrregularHitchinDatum.mkMaximal_m 8 6 6 (by decide) (by decide) (by decide)

@[simp] theorem witness866_k : witness866.k = 1 :=
  IrregularHitchinDatum.mkMaximal_k 8 6 6 (by decide) (by decide) (by decide)

/-- Concrete type II witness with negative `k` for `(p, b, N) = (3, 4, 5)`
(`n = 4`, `m = 1`, `k = -1`). -/
def witness345 : IrregularHitchinDatum 5 :=
  IrregularHitchinDatum.mkMaximal 3 4 5 (by decide) (by decide) (by decide)

@[simp] theorem witness345_p : witness345.p = 3 :=
  IrregularHitchinDatum.mkMaximal_p 3 4 5 (by decide) (by decide) (by decide)

@[simp] theorem witness345_b : witness345.b = 4 :=
  IrregularHitchinDatum.mkMaximal_b 3 4 5 (by decide) (by decide) (by decide)

@[simp] theorem witness345_n : witness345.n = 4 :=
  IrregularHitchinDatum.mkMaximal_n 3 4 5 (by decide) (by decide) (by decide)

@[simp] theorem witness345_m : witness345.m = 1 :=
  IrregularHitchinDatum.mkMaximal_m 3 4 5 (by decide) (by decide) (by decide)

@[simp] theorem witness345_k : witness345.k = -1 :=
  IrregularHitchinDatum.mkMaximal_k 3 4 5 (by decide) (by decide) (by decide)

/-- Concrete unramified non-type-I/II witness for `(p, b, N) = (4, 2, 4)`
(`n = 1`, `m = 2`, `k = 1`). -/
def witness424 : IrregularHitchinDatum 4 :=
  IrregularHitchinDatum.mkMaximal 4 2 4 (by decide) (by decide) (by decide)

@[simp] theorem witness424_p : witness424.p = 4 :=
  IrregularHitchinDatum.mkMaximal_p 4 2 4 (by decide) (by decide) (by decide)

@[simp] theorem witness424_b : witness424.b = 2 :=
  IrregularHitchinDatum.mkMaximal_b 4 2 4 (by decide) (by decide) (by decide)

@[simp] theorem witness424_n : witness424.n = 1 :=
  IrregularHitchinDatum.mkMaximal_n 4 2 4 (by decide) (by decide) (by decide)

@[simp] theorem witness424_m : witness424.m = 2 :=
  IrregularHitchinDatum.mkMaximal_m 4 2 4 (by decide) (by decide) (by decide)

@[simp] theorem witness424_k : witness424.k = 1 :=
  IrregularHitchinDatum.mkMaximal_k 4 2 4 (by decide) (by decide) (by decide)

theorem witness424_spec :
    witness424.p = 4 ∧ witness424.b = 2 ∧ witness424.n = 1 ∧
      witness424.m = 2 ∧ witness424.k = 1 ∧
      ¬ witness424.IsTypeI ∧ ¬ witness424.IsTypeII := by
  simp only [witness424_p, witness424_b, witness424_n, witness424_m, witness424_k,
    IrregularHitchinDatum.isTypeI_iff, IrregularHitchinDatum.isTypeII_iff]
  decide

end Papers.arxiv_2311_12123
