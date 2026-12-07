module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Martin Lind, "Some remarks related to the
   density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$", arXiv:2308.14354,
   https://arxiv.org/abs/2308.14354v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Nat.Totient
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Data.ZMod.Units
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Data.ZMod.QuotientRing
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Core Definitions and Chinese Remainder Bijection for `arXiv:2308.14354`

Formalizes the sequence sets $\mathcal{S}_b$, $\mathcal{S}_{b,q}$, the limit candidate set
$\{k/q : 0 \le k < q\}$, the modular solution sets
$Z_k \subseteq (\mathbb{Z}/q(q-1)\mathbb{Z})^\times$, the unit decomposition bijection between
$(\mathbb{Z}/(N-1)\mathbb{Z})^\times \times (\mathbb{Z}/N\mathbb{Z})^\times$ and
$(\mathbb{Z}/N(N-1)\mathbb{Z})^\times$, and the subgroup-order invariants $\delta$, $\mathcal{N}$,
and $m_b(q)$ from Martin Lind,
*Some remarks related to the density of $\{(b^n\pmod n)/n:n\in\mathbb{N}\}$* (`arXiv:2308.14354`).

## Main declarations

- `Papers.arxiv_2308_14354.seqSet`: the normalized fractional-part set
  $\{(b^n \bmod n)/n : n \ge 1\}$.
- `Papers.arxiv_2308_14354.primePairSeqSet`: the prime-indexed slice $\mathcal{S}_{b,q}$.
- `Papers.arxiv_2308_14354.limitRationalSet`: the finite rational set $\{k/q : 0 \le k < q\}$.
- `Papers.arxiv_2308_14354.solSet`: the unit congruence fibers $Z_k$ modulo $q(q-1)$, together
  with disjointness and full partition (`solSet_disjoint`, `biUnion_solSet`).
- `Papers.arxiv_2308_14354.crtUnit` / `Papers.arxiv_2308_14354.crtUnitEquiv`: the unit
  bijection $(\mathbb{Z}/(N-1)\mathbb{Z})^\times \times (\mathbb{Z}/N\mathbb{Z})^\times \simeq
  (\mathbb{Z}/N(N-1)\mathbb{Z})^\times$ for $N \ge 3$ (Lemma 6).
- `Papers.arxiv_2308_14354.normalUnits` / `Papers.arxiv_2308_14354.normalUnitCount`: the
  congruence subset $\mathcal{N}$ and count $m_b(q) = |\mathcal{N}|$ (Section 3, eq. (21)).

## Source correspondence

-  (Section 1, eq. (1)): `seqSet`.
-  /  (Section 1, Theorem 1, eq. (3)): `primePairSeqSet`,
  `limitRationalSet`.
-  /  (Section 1, eqs. (4)–(5)): `solSet`.
-  /  /  (Section 2,
  Lemma 6, eq. (8)): `crtCombine_coprime`, `crtUnit`, `existsUnique_crtUnit`, `crtUnitEquiv`.
-  (Section 2, Lemma 8(ii), eq. (10)): `solSet_disjoint`, `biUnion_solSet`.
-  (Section 3, eq. (21)): `baseUnit`, `baseOrder`, `normalUnits`, `normalUnitCount`.

## Formalization Notes

None in this module; see `README.md#formalization-notes` for quantifier-domain notes on
Theorem 9(2) and Proposition 3(i).
-/

@[expose] public section

namespace Papers.arxiv_2308_14354

/-! ### Normalized Remainder Sets -/

/-- The normalized remainder set
$\mathcal{S}_b = \{(b^n \bmod n)/n : n \in \mathbb{N}, n \ge 1\}$. -/
def seqSet (b : ℕ) : Set ℝ :=
  {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = ((b ^ n % n : ℕ) : ℝ) / (n : ℝ)}

lemma seqSet_def (b : ℕ) :
    seqSet b = {x : ℝ | ∃ n : ℕ, 1 ≤ n ∧ x = ((b ^ n % n : ℕ) : ℝ) / (n : ℝ)} :=
  rfl

@[simp]
lemma mem_seqSet_iff {b : ℕ} {x : ℝ} :
    x ∈ seqSet b ↔ ∃ n : ℕ, 1 ≤ n ∧ x = ((b ^ n % n : ℕ) : ℝ) / (n : ℝ) :=
  Iff.rfl

/-- Every element of $\mathcal{S}_b$ lies in $[0, 1)$. -/
theorem seqSet_subset_Ico (b : ℕ) : seqSet b ⊆ Set.Ico (0 : ℝ) 1 := by
  rintro x ⟨n, hn, rfl⟩
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  refine ⟨div_nonneg (Nat.cast_nonneg _) hn_pos.le, ?_⟩
  rw [div_lt_one hn_pos]
  exact Nat.cast_lt.mpr (Nat.mod_lt _ hn)

/-- Every element of $\mathcal{S}_b$ lies in $[0, 1]$. -/
theorem seqSet_subset_Icc (b : ℕ) : seqSet b ⊆ Set.Icc (0 : ℝ) 1 :=
  (seqSet_subset_Ico b).trans Set.Ico_subset_Icc_self

/-- For fixed $b$ and $q$, the prime-indexed slice
$\mathcal{S}_{b,q} = \{(b^{qp} \bmod qp)/(qp) : p \text{ prime}\}$. -/
def primePairSeqSet (b q : ℕ) : Set ℝ :=
  {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)}

lemma primePairSeqSet_def (b q : ℕ) :
    primePairSeqSet b q =
      {x : ℝ | ∃ p : ℕ, p.Prime ∧ x = ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ)} :=
  rfl

@[simp]
lemma mem_primePairSeqSet_iff {b q : ℕ} {x : ℝ} :
    x ∈ primePairSeqSet b q ↔
      ∃ p : ℕ, p.Prime ∧ x = ((b ^ (q * p) % (q * p) : ℕ) : ℝ) / ((q * p : ℕ) : ℝ) :=
  Iff.rfl

/-- For any $q \ge 1$, the prime-indexed slice $\mathcal{S}_{b,q}$ is a subset of
$\mathcal{S}_b$. -/
theorem primePairSeqSet_subset_seqSet (b : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    primePairSeqSet b q ⊆ seqSet b := by
  rintro x ⟨p, hp, rfl⟩
  exact ⟨q * p, Nat.mul_pos hq hp.pos, rfl⟩

/-- Every element of $\mathcal{S}_{b,q}$ lies in $[0, 1)$. -/
theorem primePairSeqSet_subset_Ico (b : ℕ) {q : ℕ} (hq : 1 ≤ q) :
    primePairSeqSet b q ⊆ Set.Ico (0 : ℝ) 1 :=
  (primePairSeqSet_subset_seqSet b hq).trans (seqSet_subset_Ico b)

/-- The finite set of rationals $\{k/q : k \in \{0, 1, \dots, q - 1\}\}$. -/
def limitRationalSet (q : ℕ) : Set ℝ :=
  {x : ℝ | ∃ k < q, x = (k : ℝ) / (q : ℝ)}

lemma limitRationalSet_def (q : ℕ) :
    limitRationalSet q = {x : ℝ | ∃ k < q, x = (k : ℝ) / (q : ℝ)} :=
  rfl

@[simp]
lemma mem_limitRationalSet_iff {q : ℕ} {x : ℝ} :
    x ∈ limitRationalSet q ↔ ∃ k < q, x = (k : ℝ) / (q : ℝ) :=
  Iff.rfl

/-- Every element of $\{k/q : 0 \le k < q\}$ lies in $[0, 1]$. -/
theorem limitRationalSet_subset_Icc {q : ℕ} (hq : 1 ≤ q) :
    limitRationalSet q ⊆ Set.Icc (0 : ℝ) 1 := by
  rintro x ⟨k, hk, rfl⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  refine ⟨div_nonneg (Nat.cast_nonneg _) hq_pos.le, ?_⟩
  rw [div_le_one hq_pos]
  exact Nat.cast_le.mpr hk.le

/-! ### Modular Solution Sets $Z_k$ -/

/-- The congruence fiber $Z_k = \{x \in (\mathbb{Z}/q(q-1)\mathbb{Z})^\times :
b^x \equiv k x + b \pmod{q}\}$. -/
def solSet (b q : ℕ) [NeZero (q * (q - 1))] (k : ZMod q) : Finset (ZMod (q * (q - 1)))ˣ :=
  Finset.univ.filter fun x ↦ (b : ZMod q) ^ x.val.val = k * (x.val.val : ZMod q) + (b : ZMod q)

lemma solSet_def (b q : ℕ) [NeZero (q * (q - 1))] (k : ZMod q) :
    solSet b q k = Finset.univ.filter
      fun x ↦ (b : ZMod q) ^ x.val.val = k * (x.val.val : ZMod q) + (b : ZMod q) :=
  rfl

@[simp]
lemma mem_solSet_iff {b q : ℕ} [NeZero (q * (q - 1))] {k : ZMod q}
    {x : (ZMod (q * (q - 1)))ˣ} :
    x ∈ solSet b q k ↔
      (b : ZMod q) ^ x.val.val = k * (x.val.val : ZMod q) + (b : ZMod q) := by
  simp [solSet]

/-- Membership in $Z_k$ expressed as a natural-number congruence modulo $q$. -/
lemma mem_solSet_iff_modEq {b q : ℕ} [NeZero q] [NeZero (q * (q - 1))] {k : ZMod q}
    {x : (ZMod (q * (q - 1)))ˣ} :
    x ∈ solSet b q k ↔ b ^ x.val.val ≡ k.val * x.val.val + b [MOD q] := by
  rw [mem_solSet_iff, ← ZMod.natCast_eq_natCast_iff]
  simp

/-- A unit $x \in (\mathbb{Z}/q(q-1)\mathbb{Z})^\times$ reduces to a unit in
$(\mathbb{Z}/q\mathbb{Z})^\times$ for prime $q$. -/
lemma unit_natCast_zmod_ne_zero {q : ℕ} (hq : q.Prime) [NeZero (q * (q - 1))]
    (x : (ZMod (q * (q - 1)))ˣ) : (x.val.val : ZMod q) ≠ 0 := by
  have : Fact q.Prime := ⟨hq⟩
  intro h0
  rw [ZMod.natCast_eq_zero_iff] at h0
  have hcop : Nat.Coprime x.val.val (q * (q - 1)) :=
    (ZMod.isUnit_iff_coprime x.val.val (q * (q - 1))).1 (by simp)
  have hq_cop : Nat.Coprime x.val.val q :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right q _) hcop
  have hdvd1 : q ∣ Nat.gcd q x.val.val := Nat.dvd_gcd (dvd_refl q) h0
  rw [hq_cop.symm.gcd_eq_one] at hdvd1
  exact hq.not_dvd_one hdvd1

/-- The fibers $Z_k$ for distinct $k \in \mathbb{Z}/q\mathbb{Z}$ are pairwise disjoint when $q$
is prime. -/
theorem solSet_disjoint {b q : ℕ} (hq : q.Prime) [NeZero (q * (q - 1))] {k l : ZMod q}
    (hkl : k ≠ l) : Disjoint (solSet b q k) (solSet b q l) := by
  have : Fact q.Prime := ⟨hq⟩
  rw [Finset.disjoint_left]
  intro x hxk hxl
  rw [mem_solSet_iff] at hxk hxl
  have hsub : (k - l) * (x.val.val : ZMod q) = 0 := by
    calc
      (k - l) * (x.val.val : ZMod q) =
          (k * (x.val.val : ZMod q) + (b : ZMod q)) -
            (l * (x.val.val : ZMod q) + (b : ZMod q)) := by ring
      _ = (b : ZMod q) ^ x.val.val - (b : ZMod q) ^ x.val.val := by rw [← hxk, ← hxl]
      _ = 0 := sub_self _
  rcases mul_eq_zero.mp hsub with h1 | h2
  · exact hkl (sub_eq_zero.mp h1)
  · exact unit_natCast_zmod_ne_zero hq x h2

/-- Every $x \in (\mathbb{Z}/q(q-1)\mathbb{Z})^\times$ belongs to $Z_k$ for a unique
$k \in \mathbb{Z}/q\mathbb{Z}$ when $q$ is prime. -/
theorem existsUnique_mem_solSet {b q : ℕ} (hq : q.Prime) [NeZero (q * (q - 1))]
    (x : (ZMod (q * (q - 1)))ˣ) : ∃! k : ZMod q, x ∈ solSet b q k := by
  have : Fact q.Prime := ⟨hq⟩
  have hx0 : (x.val.val : ZMod q) ≠ 0 := unit_natCast_zmod_ne_zero hq x
  refine ⟨((b : ZMod q) ^ x.val.val - (b : ZMod q)) * (x.val.val : ZMod q)⁻¹, ?_, ?_⟩
  · dsimp only
    rw [mem_solSet_iff, mul_assoc, inv_mul_cancel₀ hx0, mul_one, sub_add_cancel]
  · intro l hl
    rw [mem_solSet_iff] at hl
    have h1 : l * (x.val.val : ZMod q) = (b : ZMod q) ^ x.val.val - (b : ZMod q) :=
      eq_sub_of_add_eq hl.symm
    calc
      l = l * ((x.val.val : ZMod q) * (x.val.val : ZMod q)⁻¹) := by
        rw [mul_inv_cancel₀ hx0, mul_one]
      _ = (l * (x.val.val : ZMod q)) * (x.val.val : ZMod q)⁻¹ := by ring
      _ = ((b : ZMod q) ^ x.val.val - (b : ZMod q)) * (x.val.val : ZMod q)⁻¹ := by rw [h1]

/-- For prime $q$, the disjoint union $\bigsqcup_{k \in \mathbb{Z}/q\mathbb{Z}} Z_k$ equals all of
$(\mathbb{Z}/q(q-1)\mathbb{Z})^\times$. -/
theorem biUnion_solSet {b q : ℕ} (hq : q.Prime) [NeZero q] [NeZero (q * (q - 1))] :
    Finset.univ.biUnion (solSet b q) = Finset.univ := by
  ext x
  simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true]
  exact (existsUnique_mem_solSet hq x).exists

/-! ### Chinese Remainder Bijection on Units Modulo $N(N - 1)$ -/

/-- The combination $\alpha N + \beta(N - 1) \pmod{N(N - 1)}$ for $\alpha \in
(\mathbb{Z}/(N-1)\mathbb{Z})^\times$ and $\beta \in (\mathbb{Z}/N\mathbb{Z})^\times$. -/
def crtCombine (N : ℕ) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) : ZMod (N * (N - 1)) :=
  ((α.val.val * N + β.val.val * (N - 1) : ℕ) : ZMod (N * (N - 1)))

lemma crtCombine_def (N : ℕ) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    crtCombine N α β = ((α.val.val * N + β.val.val * (N - 1) : ℕ) : ZMod (N * (N - 1))) :=
  rfl

/-- Reduction of `crtCombine N α β` modulo $N - 1$ equals $\alpha$. -/
lemma crtCombine_cast_sub_one {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    ((α.val.val * N + β.val.val * (N - 1) : ℕ) : ZMod (N - 1)) = α.val := by
  have : NeZero (N - 1) := ⟨by omega⟩
  have hN_eq : (N : ZMod (N - 1)) = 1 := by
    have h1 : ((N - 1 + 1 : ℕ) : ZMod (N - 1)) = (N : ZMod (N - 1)) := by
      congr 1; omega
    rw [← h1, Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
  push_cast
  rw [hN_eq, ZMod.natCast_self, mul_one, mul_zero, add_zero, ZMod.natCast_zmod_val]

/-- Reduction of `crtCombine N α β` modulo $N$ equals $-\beta$. -/
lemma crtCombine_cast_self {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    ((α.val.val * N + β.val.val * (N - 1) : ℕ) : ZMod N) = -β.val := by
  have : NeZero N := ⟨by omega⟩
  have hN1_eq : ((N - 1 : ℕ) : ZMod N) = -1 := by
    have h1 : ((N - 1 + 1 : ℕ) : ZMod N) = (N : ZMod N) := by congr 1; omega
    rw [Nat.cast_add, Nat.cast_one, ZMod.natCast_self] at h1
    exact eq_neg_of_add_eq_zero_left h1
  push_cast
  rw [ZMod.natCast_self, mul_zero, zero_add, hN1_eq, ZMod.natCast_zmod_val, mul_neg, mul_one]

/-- Coprimality of $\alpha N + \beta(N - 1)$ with $N(N - 1)$ for $N \ge 3$. -/
theorem crtCombine_coprime {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    Nat.Coprime (α.val.val * N + β.val.val * (N - 1)) (N * (N - 1)) := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N - 1) := ⟨by omega⟩
  refine Nat.Coprime.mul_right ?_ ?_
  · rw [← ZMod.isUnit_iff_coprime, crtCombine_cast_self hN]
    exact β.isUnit.neg
  · rw [← ZMod.isUnit_iff_coprime, crtCombine_cast_sub_one hN]
    exact α.isUnit

/-- If $\alpha \in (\mathbb{Z}/(N-1)\mathbb{Z})^\times$ and
$\beta \in (\mathbb{Z}/N\mathbb{Z})^\times$ with $N \ge 3$, then
$\alpha N + \beta(N - 1) \pmod{N(N - 1)}$ is a unit. -/
theorem crtCombine_isUnit {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    IsUnit (crtCombine N α β) := by
  rw [crtCombine, ZMod.isUnit_iff_coprime]
  exact crtCombine_coprime hN α β

/-- The unit in $(\mathbb{Z}/N(N-1)\mathbb{Z})^\times$ constructed from $\alpha$ and $\beta$. -/
def crtUnit (N : ℕ) (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    (ZMod (N * (N - 1)))ˣ :=
  ZMod.unitOfCoprime (α.val.val * N + β.val.val * (N - 1)) (crtCombine_coprime hN α β)

@[simp]
lemma crtUnit_val {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    (crtUnit N hN α β).val = crtCombine N α β :=
  ZMod.coe_unitOfCoprime _ _

/-- Congruences satisfied by the canonical representative of `crtUnit N hN α β`. -/
lemma crtUnit_val_modEq {N : ℕ} (hN : 3 ≤ N) (α : (ZMod (N - 1))ˣ) (β : (ZMod N)ˣ) :
    (crtUnit N hN α β).val.val ≡ α.val.val [MOD N - 1] ∧
      ((crtUnit N hN α β).val.val : ZMod N) = -β.val := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N - 1) := ⟨by omega⟩
  have : NeZero (N * (N - 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hdvd1 : N - 1 ∣ N * (N - 1) := dvd_mul_left (N - 1) N
  have hdvd2 : N ∣ N * (N - 1) := dvd_mul_right N (N - 1)
  have hmod :
      (crtUnit N hN α β).val.val ≡ α.val.val * N + β.val.val * (N - 1) [MOD N * (N - 1)] := by
    rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val, crtUnit_val, crtCombine]
  constructor
  · rw [← ZMod.natCast_eq_natCast_iff, ZMod.natCast_zmod_val]
    have h1 := hmod.of_dvd hdvd1
    rw [← ZMod.natCast_eq_natCast_iff] at h1
    exact h1.trans (crtCombine_cast_sub_one hN α β)
  · have h2 := hmod.of_dvd hdvd2
    rw [← ZMod.natCast_eq_natCast_iff] at h2
    exact h2.trans (crtCombine_cast_self hN α β)

/-- Injectivity of `crtUnit N hN`. -/
theorem crtUnit_injective {N : ℕ} (hN : 3 ≤ N) :
    Function.Injective fun p : (ZMod (N - 1))ˣ × (ZMod N)ˣ ↦ crtUnit N hN p.1 p.2 := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N - 1) := ⟨by omega⟩
  rintro ⟨α₁, β₁⟩ ⟨α₂, β₂⟩ h
  dsimp only at h
  obtain ⟨ha1, hb1⟩ := crtUnit_val_modEq hN α₁ β₁
  obtain ⟨ha2, hb2⟩ := crtUnit_val_modEq hN α₂ β₂
  rw [h] at ha1 hb1
  have hα : α₁ = α₂ := by
    ext
    rw [← ZMod.natCast_zmod_val α₁.val, ← ZMod.natCast_zmod_val α₂.val,
      ZMod.natCast_eq_natCast_iff]
    exact ha1.symm.trans ha2
  have hβ : β₁ = β₂ := by
    ext
    exact neg_inj.mp (hb1.symm.trans hb2)
  exact Prod.ext hα hβ

/-- Every unit $x \in (\mathbb{Z}/N(N-1)\mathbb{Z})^\times$ ($N \ge 3$) admits a unique
representation $x = \alpha N + \beta(N - 1) \pmod{N(N - 1)}$ with
$\alpha \in (\mathbb{Z}/(N-1)\mathbb{Z})^\times$ and $\beta \in (\mathbb{Z}/N\mathbb{Z})^\times$. -/
theorem existsUnique_crtUnit {N : ℕ} (hN : 3 ≤ N) (x : (ZMod (N * (N - 1)))ˣ) :
    ∃! p : (ZMod (N - 1))ˣ × (ZMod N)ˣ, crtUnit N hN p.1 p.2 = x := by
  have : NeZero N := ⟨by omega⟩
  have : NeZero (N - 1) := ⟨by omega⟩
  have : NeZero (N * (N - 1)) := ⟨Nat.mul_ne_zero (by omega) (by omega)⟩
  have hcop : Nat.Coprime x.val.val (N * (N - 1)) :=
    (ZMod.isUnit_iff_coprime x.val.val (N * (N - 1))).1 (by simp)
  have hα_cop : Nat.Coprime x.val.val (N - 1) :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_left _ _) hcop
  have hβ_cop : Nat.Coprime x.val.val N :=
    Nat.Coprime.coprime_dvd_right (dvd_mul_right _ _) hcop
  let p : (ZMod (N - 1))ˣ × (ZMod N)ˣ :=
    (ZMod.unitOfCoprime x.val.val hα_cop, -(ZMod.unitOfCoprime x.val.val hβ_cop))
  have hp : crtUnit N hN p.1 p.2 = x := by
    ext
    have hcop_N : Nat.Coprime N (N - 1) := by
      have h1 : N - 1 + 1 = N := by omega
      rw [← h1]
      exact Nat.coprime_self_add_left.mpr (Nat.coprime_one_left (N - 1))
    rw [← ZMod.natCast_zmod_val (crtUnit N hN p.1 p.2).val, ← ZMod.natCast_zmod_val x.val,
      ZMod.natCast_eq_natCast_iff, ← Nat.modEq_and_modEq_iff_modEq_mul hcop_N]
    constructor
    · rw [← ZMod.natCast_eq_natCast_iff]
      calc
        ((crtUnit N hN p.1 p.2).val.val : ZMod N) = -p.2.val :=
          (crtUnit_val_modEq hN p.1 p.2).2
        _ = (x.val.val : ZMod N) := by simp [p]
    · exact (crtUnit_val_modEq hN p.1 p.2).1.trans
        ((ZMod.natCast_eq_natCast_iff _ _ _).mp (by simp [p]))
  exact ⟨p, hp, fun q hq ↦ crtUnit_injective hN (hq.trans hp.symm)⟩

/-- The explicit equivalence
$(\mathbb{Z}/(N-1)\mathbb{Z})^\times \times (\mathbb{Z}/N\mathbb{Z})^\times
\simeq (\mathbb{Z}/N(N-1)\mathbb{Z})^\times$ for $N \ge 3$. -/
noncomputable def crtUnitEquiv (N : ℕ) (hN : 3 ≤ N) :
    (ZMod (N - 1))ˣ × (ZMod N)ˣ ≃ (ZMod (N * (N - 1)))ˣ :=
  Equiv.ofBijective (fun p ↦ crtUnit N hN p.1 p.2)
    ⟨crtUnit_injective hN, fun x ↦ (existsUnique_crtUnit hN x).exists⟩

@[simp]
lemma crtUnitEquiv_apply (N : ℕ) (hN : 3 ≤ N) (p : (ZMod (N - 1))ˣ × (ZMod N)ˣ) :
    crtUnitEquiv N hN p = crtUnit N hN p.1 p.2 :=
  rfl

/-! ### Multiplicative Order and Normal Congruence Subgroup Invariants -/

/-- The base $b$ viewed as a unit in $(\mathbb{Z}/q\mathbb{Z})^\times$ when $\gcd(b, q) = 1$. -/
def baseUnit (b q : ℕ) (hbq : b.Coprime q) : (ZMod q)ˣ :=
  ZMod.unitOfCoprime b hbq

@[simp]
lemma baseUnit_val (b q : ℕ) (hbq : b.Coprime q) :
    (baseUnit b q hbq).val = (b : ZMod q) :=
  ZMod.coe_unitOfCoprime b hbq

/-- The multiplicative order $\delta = |\langle b \rangle|$ of $b$ in
$(\mathbb{Z}/q\mathbb{Z})^\times$. -/
noncomputable def baseOrder (b q : ℕ) (hbq : b.Coprime q) : ℕ :=
  orderOf (baseUnit b q hbq)

lemma baseOrder_def (b q : ℕ) (hbq : b.Coprime q) :
    baseOrder b q hbq = orderOf (baseUnit b q hbq) :=
  rfl

/-- The subset $\mathcal{N} = \{\alpha \in (\mathbb{Z}/(q-1)\mathbb{Z})^\times :
\alpha \equiv 1 \pmod{\delta}\}$ where $\delta = \mathrm{ord}_q(b)$. -/
noncomputable def normalUnits (b q : ℕ) [NeZero (q - 1)] (hbq : b.Coprime q) :
    Finset (ZMod (q - 1))ˣ :=
  Finset.univ.filter fun α ↦ α.val.val ≡ 1 [MOD baseOrder b q hbq]

lemma normalUnits_def (b q : ℕ) [NeZero (q - 1)] (hbq : b.Coprime q) :
    normalUnits b q hbq =
      Finset.univ.filter fun α ↦ α.val.val ≡ 1 [MOD baseOrder b q hbq] :=
  rfl

@[simp]
lemma mem_normalUnits_iff {b q : ℕ} [NeZero (q - 1)] {hbq : b.Coprime q}
    {α : (ZMod (q - 1))ˣ} :
    α ∈ normalUnits b q hbq ↔ α.val.val ≡ 1 [MOD baseOrder b q hbq] := by
  simp [normalUnits]

/-- The cardinality function $m_b(q) = |\mathcal{N}|$. -/
noncomputable def normalUnitCount (b q : ℕ) [NeZero (q - 1)] (hbq : b.Coprime q) : ℕ :=
  (normalUnits b q hbq).card

lemma normalUnitCount_def (b q : ℕ) [NeZero (q - 1)] (hbq : b.Coprime q) :
    normalUnitCount b q hbq = (normalUnits b q hbq).card :=
  rfl

end Papers.arxiv_2308_14354
